//SPDX-License-Identifier: GPL-2.0
package me.phh.sip

import android.annotation.SuppressLint
import android.content.Context
import android.media.*
import android.net.*
import android.os.Handler
import android.os.HandlerThread
import android.telephony.CellInfoGsm
import android.telephony.CellInfoLte
import android.telephony.CellInfoNr
import android.telephony.CellInfoWcdma
import android.telephony.PhoneNumberUtils
import android.telephony.Rlog
import android.telephony.SmsManager
import android.telephony.SubscriptionManager
import android.telephony.TelephonyManager
import android.telephony.imsmedia.*
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.launch
import java.io.*
import java.net.*
import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.Executor
import java.util.concurrent.atomic.AtomicBoolean
import java.util.concurrent.atomic.AtomicInteger
import java.util.concurrent.locks.ReentrantLock
import kotlin.concurrent.thread
import kotlin.concurrent.withLock

private data class smsHeaders(
    val dest: String,
    val callId: String,
    val cseq: String,
)

class SipHandler(val ctxt: Context) {
    companion object {
        private const val TAG = "PHH SipHandler"
    }

    val myHandler = Handler(HandlerThread("PhhMmTelFeature").apply { start() }.looper)
    val myExecutor = Executor { p0 -> myHandler.post(p0) }
    val imsMediaManager = ImsMediaManager(ctxt, myExecutor, object:
        ImsMediaManager.OnConnectedCallback {
        override fun onConnected() {
            Rlog.d(TAG, "ImsMediaManager connected")
        }

        override fun onDisconnected() {
            Rlog.d(TAG, "ImsMediaManager disconnected")
        }
    })

    private val subscriptionManager: SubscriptionManager
    private val telephonyManager: TelephonyManager
    private val connectivityManager: ConnectivityManager
    private val ipSecManager: IpSecManager
    init {
        subscriptionManager = ctxt.getSystemService(SubscriptionManager::class.java)!!
        telephonyManager = ctxt.getSystemService(TelephonyManager::class.java)!!
        connectivityManager = ctxt.getSystemService(ConnectivityManager::class.java)!!
        ipSecManager = ctxt.getSystemService(IpSecManager::class.java)!!
    }

    @SuppressLint("MissingPermission")
    private val activeSubscription = subscriptionManager.activeSubscriptionInfoList!![0]
    private val imei = telephonyManager.getDeviceId(activeSubscription.simSlotIndex)
    private val subId = activeSubscription.subscriptionId
    private val mcc = telephonyManager.simOperator.substring(0 until 3)
    private var mnc =
        telephonyManager.simOperator.substring(3).let { if (it.length == 2) "0$it" else it }
    private val imsi = telephonyManager.subscriberId

    /* Carrier specific settings
     */
    val isControlSocketUdp = when(mcc + mnc) {
        "450006" -> true // LG U+ can only do UDP
        "208010" -> true // 20810 can do TCP and UDP. use this for testing
        else -> false
    }
    val forceSmsc = when(mcc + mnc) {
        "450006" -> "821080010585" // LG U+
        else -> null
    }
    // Sess is more secure so default to it
    val requireNonsessAka = when(mcc + mnc) {
        "450006" -> true
        else -> false
    }

    //private val realm = "ims.mnc$mnc.mcc$mcc.3gppnetwork.org"
    private val realm = "ims.mnc$mnc.mcc$mcc.3gppnetwork.org"
    private val user = "$imsi@$realm"
    private var akaDigest =
        """Digest username="$user",realm="$realm",nonce="",uri="sip:$realm",response="",algorithm=AKAv1-MD5"""

    fun generateCallId(): SipHeadersMap {
        val callId = randomBytes(12).toHex()
        return mapOf("call-id" to listOf(callId))
    }
    private var registerCounter = 1
    private var registerHeaders =
        """
        From: <sip:$user>
        To: <sip:$user>
        """.toSipHeadersMap() + generateCallId()
    private var commonHeaders = "".toSipHeadersMap()
    private var contact = ""
    private var mySip = ""
    private var myTel = ""

    // too many lateinit, bad separation?
    lateinit private var localAddr: InetAddress
    lateinit private var pcscfAddr: InetAddress

    data class SipIpsecSettings(
        val clientSpiC: IpSecManager.SecurityParameterIndex,
        val clientSpiS: IpSecManager.SecurityParameterIndex,
        val serverSpiC: IpSecManager.SecurityParameterIndex? = null,
        val serverSpiS: IpSecManager.SecurityParameterIndex? = null,
    )
    lateinit var ipsecSettings: SipIpsecSettings

    lateinit private var network: Network

    lateinit private var plainSocket: SipConnection
    lateinit private var socket: SipConnection
    lateinit private var serverSocket: SipConnectionTcpServer
    lateinit private var serverSocketUdp: SipConnectionUdpServer
    private var reliableSequenceCounter = 67

    private val cbLock = ReentrantLock()
    private var requestCallbacks: Map<SipMethod, ((SipRequest) -> Int)> = mapOf()
    private var responseCallbacks: Map<String, ((SipResponse) -> Boolean)> = mapOf()
    private var imsReady = false
    var imsReadyCallback: (() -> Unit)? = null
    var imsFailureCallback: (() -> Unit)? = null
    var onSmsReceived: ((Int, String, ByteArray) -> Unit)? = null
    var onSmsStatusReportReceived: ((Int, String, ByteArray) -> Unit)? = null
    var onIncomingCall: ((handle: Object, from: String, extras: Map<String, String>) -> Unit)? =
        null
    var onCallProgressing: ((callId: String) -> Unit)? = null
    var onCallConnected: ((callId: String) -> Unit)? = null
    var onCancelledCall: ((handle: Object, from: String, extras: Map<String, String>) -> Unit)? =
        null

    private val activeCalls = ConcurrentHashMap<String, Call>()
    private val mediaThreads = ConcurrentHashMap<Thread, String>()
    private val connectLock = Object()
    private val isConnecting = AtomicBoolean(false)
    private val connectionGeneration = AtomicInteger(0)
    @Volatile private var networkLost = false

    private val amrSpeechBits = intArrayOf(
        95,   // FT 0: 4.75 kbps
        103,  // FT 1: 5.15 kbps
        118,  // FT 2: 5.90 kbps
        134,  // FT 3: 6.70 kbps
        148,  // FT 4: 7.40 kbps
        159,  // FT 5: 7.95 kbps
        204,  // FT 6: 10.2 kbps
        244,  // FT 7: 12.2 kbps
        39,   // FT 8: SID
    )

    private fun amrBitsForFt(ft: Int): Int? = when {
        ft in 0..8 -> amrSpeechBits[ft]
        else -> null
    }

    private fun awaitPreviousMediaStopped(currentCallId: String) {
        val snapshot = mediaThreads.entries.toList()
        for ((t, cid) in snapshot) {
            if (cid != currentCallId && t.isAlive && t != Thread.currentThread()) {
                try {
                    t.join(500)
                } catch (_: InterruptedException) {
                }
            }
            if (!t.isAlive) {
                mediaThreads.remove(t, cid)
            }
        }
    }

    private fun notifyCallTerminated(call: Call, statusCode: Int = -1, statusString: String = "Terminated") {
        if (call.terminatedNotified.compareAndSet(false, true)) {
            val extras = mutableMapOf("call-id" to call.callId)
            if (statusCode >= 0) {
                extras["statusCode"] = statusCode.toString()
                extras["statusString"] = statusString
            }
            onCancelledCall?.invoke(Object(), "", extras)
        }
    }

    private fun stopCallResources(call: Call) {
        call.stopped.set(true)
        activeCalls.remove(call.callId, call)
        cbLock.withLock { responseCallbacks -= call.callId }
        call.imsMediaSession?.let {
            try {
                imsMediaManager.closeSession(it)
            } catch (_: Throwable) {
            }
        }
        try {
            call.rtpSocket.close()
        } catch (_: Throwable) {
        }
        if (currentCall === call) {
            currentCall = null
        }
    }
    private val smsLock = ReentrantLock()
    private var smsToken = 0
    private val smsHeadersMap = mutableMapOf<Int, smsHeaders>()

    fun setRequestCallback(method: SipMethod, cb: (SipRequest) -> Int) {
        cbLock.withLock { requestCallbacks += (method to cb) }
    }
    fun setResponseCallback(callId: String, cb: (SipResponse) -> Boolean) {
        cbLock.withLock { responseCallbacks += (callId to cb) }
    }

    fun parseMessage(reader: SipReader, writer: OutputStream): Boolean {
        val msg =
            try {
                reader.parseMessage()
            } catch (e: SocketException) {
                Rlog.d(TAG, "Got exception $e")
                if ("$e" == "java.net.SocketException: Try again") {
                    // we sometimes seem to get EAGAIN
                    return true
                }
                throw e
            }
        Rlog.d(TAG, "RObject() message $msg")
        if (msg is SipResponse) {
            return handleResponse(msg)
        }
        if (msg !is SipRequest) {
            // invalid message, stop trying
            Rlog.d(TAG, "Got invalid message! Closing socket (except main)")
            return false
        }

        val requestCb = cbLock.withLock { requestCallbacks[msg.method] }
        var status = 200
        // XXX default requestCb = notification?
        if (requestCb != null) {
            status = requestCb(msg)
        }
        if(status == 0) return true
        val reply =
            SipResponse(
                statusCode = status,
                statusString = if (status == 200) "OK" else if (status == 100) "Trying" else "ERROR",
                headersParam =
                    msg.headers.filter { (k, _) ->
                        k in listOf("cseq", "via", "from", "to", "call-id")
                    }
            )
        Rlog.d(TAG, "Replying back with $reply")
        synchronized(writer) { writer.write(reply.toByteArray()) }

        return true
    }

    fun handleResponse(response: SipResponse): Boolean {
        val callId = response.headers["call-id"]?.get(0)
        if (callId == null) {
            // message without call-id should never happen, close connection
            return false
        }
        val responseCb = cbLock.withLock { responseCallbacks[callId] }
        if (responseCb == null) {
            // nothing to do
            return true
        }

        if (responseCb(response)) {
            // remove callback if done
            cbLock.withLock { responseCallbacks -= callId }
        }
        return true
    }

    private fun resetSessionState() {
        imsReady = false
        mySip = ""
        myTel = ""
        contact = ""
        registerCounter = 1
        akaDigest =
            """Digest username="$user",realm="$realm",nonce="",uri="sip:$realm",response="",algorithm=AKAv1-MD5"""
        registerHeaders =
            """
            From: <sip:$user>
            To: <sip:$user>
            """.toSipHeadersMap() + generateCallId()
        commonHeaders = "".toSipHeadersMap()
        cbLock.withLock { responseCallbacks = mapOf() }
    }

    var abandonnedBecauseOfNoPcscf = false
    fun connect(pcscfIndex: Int = 0) {
        val myGen = connectionGeneration.incrementAndGet()
        cleanupSockets()
        resetSessionState()
        abandonnedBecauseOfNoPcscf = false
        Rlog.d(TAG, "Trying to connect to SIP server (attempt index $pcscfIndex)")
        val lp = connectivityManager.getLinkProperties(network)
        Rlog.d(TAG, "Got link properties $lp")
        val pcscfs = (lp!!.javaClass.getMethod("getPcscfServers").invoke(lp) as List<*>).sortedBy { if(it is Inet6Address) 0 else 1 }
        val pcscf = if (pcscfs.isNotEmpty()) {
            pcscfs[pcscfIndex % pcscfs.size] as InetAddress
        } else {
            Rlog.w(TAG, "Had no Pcscf Sever defined, aborting")
            val t = try { InetAddress.getByName("ims.mnc${mnc}.mcc${mcc}.pub.3gppnetwork.org") } catch(t: Throwable) { null }
            val t2 = try { InetAddress.getByName("ims.mnc${mnc}.mcc${mcc}.3gppnetwork.org") } catch(t: Throwable) { null }
            Rlog.d(TAG, "Resolved $t and $t2")
            //imsFailureCallback?.invoke()
            //abandonnedBecauseOfNoPcscf = true
            //return
            // For annoying broken Vince's RIL that can't report Pcscf
            InetAddress.getByName("2001:4c48:400:100::2") //,/2001:4c48:400::3:2
        }

        localAddr = lp.linkAddresses.map { it.address }.sortedBy { if(it is Inet6Address) 0 else 1 }.first()
        pcscfAddr = pcscf

        Rlog.w(TAG, "Connecting with address $localAddr to $pcscfAddr")

        val clientSpiC = ipSecManager.allocateSecurityParameterIndex(localAddr)
        val clientSpiS = ipSecManager.allocateSecurityParameterIndex(localAddr, clientSpiC.spi + 1)
        ipsecSettings = SipIpsecSettings(
            clientSpiS = clientSpiS,
            clientSpiC = clientSpiC)

        plainSocket = if (isControlSocketUdp)
            SipConnectionUdp(network, pcscfAddr, localAddr)
        else
            SipConnectionTcp(network, pcscfAddr, localAddr)
        val plainRegReply = try {
            plainSocket.setSoTimeout(20_000)
            plainSocket.connect(5060)
            var bindAttempts = 0
            while (true) {
                socket = if (plainSocket is SipConnectionTcp)
                    SipConnectionTcp(network, pcscfAddr, plainSocket.gLocalAddr())
                else
                    SipConnectionUdp(network, pcscfAddr, plainSocket.gLocalAddr())
                try {
                    serverSocket =
                        SipConnectionTcpServer(network, pcscfAddr, plainSocket.gLocalAddr(), socket.gLocalPort() + 1)
                    serverSocketUdp =
                        SipConnectionUdpServer(network, pcscfAddr, plainSocket.gLocalAddr(), socket.gLocalPort() + 1)
                    break
                } catch (e: BindException) {
                    try { socket.close() } catch (_: Throwable) {}
                    try { if (::serverSocket.isInitialized) serverSocket.close() } catch (_: Throwable) {}
                    bindAttempts += 1
                    if (bindAttempts >= 5) throw e
                }
            }

            Rlog.d(TAG, "Src port is ${socket.gLocalPort()}, TCP server port is ${serverSocket.localPort}, UDP server port is ${serverSocketUdp.localPort}")
            updateCommonHeaders(plainSocket)
            register(plainSocket.gWriter())
            if (plainSocket is SipConnectionTcp) {
                plainSocket.gReader().parseMessage()
            } else {
                // In some IMS servers, in UDP send mode, message might come back to plainSocket or to serverSocketUdp
                if (select(listOf(serverSocketUdp.getChannel(), plainSocket.getChannel())) == 0)
                    serverSocketUdp.gReader().parseMessage()
                else
                    plainSocket.gReader().parseMessage()
            }
        } finally {
            try { plainSocket.close() } catch (_: Throwable) {}
        }
        Rlog.d(TAG, "Received $plainRegReply")
        if (plainRegReply !is SipResponse || plainRegReply.statusCode != 401) {
            Rlog.w(TAG, "Didn't get expected response from initial register, aborting")
            cleanupSockets()
            throw IllegalStateException("Unexpected initial REGISTER reply: $plainRegReply")
        }

        val (wwwAuthenticateType, wwwAuthenticateParams) =
            plainRegReply.headers["www-authenticate"]!![0].getAuthValues()
        require(wwwAuthenticateType == "Digest")
        val nonceB64 = wwwAuthenticateParams["nonce"]!!

        Rlog.d(TAG, "Requesting AKA challenge")
        val akaResult = sipAkaChallenge(telephonyManager, nonceB64)
        akaDigest =
            if(requireNonsessAka)
                SipAkaDigest(
                    user = user,
                    realm = realm,
                    uri = "sip:$realm",
                    nonceB64 = nonceB64,
                    opaque = wwwAuthenticateParams["opaque"],
                    akaResult = akaResult
                )
                .toString()
            else
            SipAkaDigestSess(
                    user = user,
                    realm = realm,
                    uri = "sip:$realm",
                    nonceB64 = nonceB64,
                    opaque = wwwAuthenticateParams["opaque"],
                    akaResult = akaResult
                )
                .toString()

        var portS = 5060
        // Check if there is a security-server header in the reply
        if(plainRegReply.headers.containsKey("security-server")) {
            val securityServer = plainRegReply.headers["security-server"]!!
            commonHeaders += ("security-verify" to securityServer)
            registerHeaders += ("security-verify" to securityServer)
            val supported_alg = listOf("hmac-sha-1-96", "hmac-md5-96")
            val supported_ealg = listOf("aes-cbc", "null")
            val (securityServerType, securityServerParams) =
                securityServer
                    .map { it.getParams() }
                    .filter {
                        val thisEAlg = it.component2()["ealg"] ?: "null"
                        supported_ealg.contains(thisEAlg)
                    }
                    .filter { supported_alg.contains(it.component2()["alg"]) }
                    .sortedByDescending { it.component2()["q"]?.toFloat() ?: 0.toFloat() }[0]
            require(securityServerType == "ipsec-3gpp")

            portS = securityServerParams["port-s"]!!.toInt()
            // spi string is 32 bit unsigned, but ipSecManager wants an int...
            val spiS = securityServerParams["spi-s"]!!.toUInt().toInt()
            val serverSpiS = ipSecManager.allocateSecurityParameterIndex(pcscfAddr, spiS)

            val spiC = securityServerParams["spi-c"]!!.toUInt().toInt()
            val serverSpiC = ipSecManager.allocateSecurityParameterIndex(pcscfAddr, spiC)

            ipsecSettings = SipIpsecSettings(
                clientSpiS = clientSpiS,
                clientSpiC = clientSpiC,
                serverSpiC = serverSpiC,
                serverSpiS = serverSpiS)

            val ealg = securityServerParams["ealg"] ?: "null"
            val (alg, hmac_key) = if (securityServerParams["alg"] == "hmac-sha-1-96") {
                // sha-1-96 mac key must be 160 bits, pad ik
                IpSecAlgorithm.AUTH_HMAC_SHA1 to akaResult.ik + ByteArray(4)
            } else {
                IpSecAlgorithm.AUTH_HMAC_MD5 to akaResult.ik
            }
            val ipSecBuilder =
                IpSecTransform.Builder(ctxt)
                    .setAuthentication(IpSecAlgorithm(alg, hmac_key, 96))
                    .also {
                        if (ealg == "aes-cbc") {
                            it.setEncryption(IpSecAlgorithm(IpSecAlgorithm.CRYPT_AES_CBC, akaResult.ck))
                        }
                    }

            val serverInTransform = ipSecBuilder.buildTransportModeTransform(pcscfAddr, clientSpiS)
            val serverOutTransform = ipSecBuilder.buildTransportModeTransform(localAddr, serverSpiC)
            socket.enableIpsec(ipSecBuilder, ipSecManager, clientSpiC, serverSpiS)
            serverSocket.enableIpsec(ipSecManager, serverInTransform, serverOutTransform)
            serverSocketUdp.enableIpsec(ipSecManager, serverInTransform, serverOutTransform)
        }
        socket.setSoTimeout(20_000)
        socket.setKeepAlive(true)
        socket.connect(portS)
        updateCommonHeaders(socket)
        register()
        val regReply = (
            if (socket is SipConnectionTcp) socket.gReader()
            else if (socket is SipConnectionUdp) serverSocketUdp.gReader()
            else socket.gReader()
        ).parseMessage()
        Rlog.d(TAG, "Received $regReply")

        if (regReply !is SipResponse || regReply.statusCode != 200) {
            Rlog.w(TAG, "Could not connect, aborting SIP")
            cleanupSockets()
            throw IllegalStateException("Unexpected auth REGISTER reply: $regReply")
        }
        socket.setSoTimeout(0)

        setResponseCallback(registerHeaders["call-id"]!![0], ::registerCallback)
        setRequestCallback(SipMethod.MESSAGE, ::handleSms)
        setRequestCallback(SipMethod.INVITE, ::handleCall)
        setRequestCallback(SipMethod.PRACK, ::handlePrack)
        setRequestCallback(SipMethod.CANCEL, ::handleCancel)
        setRequestCallback(SipMethod.BYE, ::handleBye)
        setRequestCallback(SipMethod.UPDATE, ::handleUpdate)
        handleResponse(regReply)

        // two ways we'll get incoming messages:
        // - reply to normal socket (just read forever)
        // - connection to server socket
        // start both in threads as we're only called here from network
        // callback from which it's better to return
        if (socket is SipConnectionTcp) {
            CoroutineScope(Dispatchers.IO).launch {
                val keepAliveBytes = "\r\n\r\n".toByteArray()
                while (myGen == connectionGeneration.get() && !networkLost) {
                    try {
                        Thread.sleep(60_000L)
                    } catch (_: InterruptedException) {
                        break
                    }
                    if (myGen != connectionGeneration.get() || networkLost) break
                    try {
                        val writer = socket.gWriter()
                        synchronized(writer) {
                            writer.write(keepAliveBytes)
                            writer.flush()
                        }
                    } catch (t: Throwable) {
                        Rlog.d(TAG, "TCP keepalive write failed, closing socket", t)
                        try { socket.close() } catch (_: Throwable) {}
                        break
                    }
                }
            }
        }
        CoroutineScope(Dispatchers.IO).launch {
            try {
                while (parseMessage(socket.gReader(), socket.gWriter())) { }
            } catch(t: Throwable) {
                Rlog.d(TAG, "Got exception in main/control socket", t)
            }
            if (myGen == connectionGeneration.get()) {
                cleanupSockets()
                if (!networkLost) {
                    Rlog.w(TAG, "Main SIP socket closed unexpectedly, reconnecting...")
                    imsReady = false
                    Thread.sleep(500)
                    connectWithRetry()
                }
            }
        }
        CoroutineScope(Dispatchers.IO).launch {
            try {
                while (true) {
                    // XXX catch and reconnect on 'java.net.SocketException: Socket closed' ?
                    val client = serverSocket.serverSocket.accept()
                    // there can only be a single client at a time because
                    // both source and destination ports are fixed
                    val reader = client.getInputStream().sipReader()
                    val writer = client.getOutputStream()
                    while (parseMessage(reader, writer)) { }
                    client.close()
                }
            } catch(t: Throwable) {
                Rlog.d(TAG, "Got exception in TCP server socket", t)
            }
        }
        CoroutineScope(Dispatchers.IO).launch {
            try {
                val bufferIn = ByteArray(128 * 1024)
                val dgramPacketIn = DatagramPacket(bufferIn, bufferIn.size)
                val writer = ByteArrayOutputStream()
                while (true) {
                    dgramPacketIn.length = bufferIn.size
                    serverSocketUdp.socket.receive(dgramPacketIn)
                    Rlog.d(TAG, "Received dgram packet")
                    val baIs = ByteArrayInputStream(dgramPacketIn.data, dgramPacketIn.offset, dgramPacketIn.length)
                    val reader = baIs.sipReader()
                    while (parseMessage(reader, writer)) { }
                    val writerOut = writer.toByteArray()
                    val dgramPacketOut = DatagramPacket(writerOut, writerOut.size, dgramPacketIn.address, dgramPacketIn.port)
                    serverSocketUdp.socket.send(dgramPacketOut)
                    writer.reset()
                }
            } catch(t: Throwable) {
                Rlog.d(TAG, "Got exception in UDP server socket", t)
            }
        }
    }

    private fun cleanupSockets() {
        try { if (::plainSocket.isInitialized) plainSocket.close() } catch (_: Throwable) {}
        try { if (::socket.isInitialized) socket.close() } catch (_: Throwable) {}
        try { if (::serverSocket.isInitialized) serverSocket.close() } catch (_: Throwable) {}
        try { if (::serverSocketUdp.isInitialized) serverSocketUdp.close() } catch (_: Throwable) {}
        if (::ipsecSettings.isInitialized) {
            try { ipsecSettings.clientSpiC.close() } catch (_: Throwable) {}
            try { ipsecSettings.clientSpiS.close() } catch (_: Throwable) {}
            try { ipsecSettings.serverSpiC?.close() } catch (_: Throwable) {}
            try { ipsecSettings.serverSpiS?.close() } catch (_: Throwable) {}
        }
    }

    fun connectWithRetry() {
        if (!isConnecting.compareAndSet(false, true)) {
            Rlog.d(TAG, "Connect already in progress, skipping duplicate request")
            return
        }
        try {
            var attempt = 0
            var notifiedFailure = false
            while (!networkLost) {
                try {
                    connect(attempt)
                    return
                } catch (t: Throwable) {
                    Rlog.w(TAG, "SIP connect attempt ${attempt + 1} failed", t)
                    cleanupSockets()
                    if (networkLost) return
                    attempt += 1
                    if (attempt >= 2 && !notifiedFailure) {
                        notifiedFailure = true
                        imsReady = false
                        imsFailureCallback?.invoke()
                    }
                    val delayMs = if (attempt < 8) {
                        minOf(attempt * 1500L, 10_000L)
                    } else {
                        15_000L
                    }
                    try {
                        Thread.sleep(delayMs)
                    } catch (_: InterruptedException) {
                        return
                    }
                }
            }
        } finally {
            isConnecting.set(false)
        }
    }

    fun reRegisterOrReconnect() {
        if (networkLost || !this::network.isInitialized) return
        if (!imsReady || !this::socket.isInitialized) {
            Rlog.w(TAG, "Periodic register: SIP not ready, triggering reconnect")
            thread { connectWithRetry() }
            return
        }
        try {
            register()
        } catch (t: Throwable) {
            Rlog.w(TAG, "Periodic register failed, triggering reconnect", t)
            imsReady = false
            imsFailureCallback?.invoke()
            cleanupSockets()
            thread { connectWithRetry() }
        }
    }

    fun sendKeepAliveOrReconnect() {
        if (networkLost || !this::network.isInitialized) return
        if (!imsReady || !this::socket.isInitialized) {
            thread { connectWithRetry() }
            return
        }
        if (socket is SipConnectionTcp) {
            try {
                val writer = socket.gWriter()
                synchronized(writer) {
                    writer.write("\r\n\r\n".toByteArray())
                    writer.flush()
                }
            } catch (t: Throwable) {
                Rlog.w(TAG, "Alarm keepalive failed, triggering reconnect", t)
                cleanupSockets()
                thread { connectWithRetry() }
            }
        }
    }

    fun getVolteNetwork() {
        // TODO add something similar for VoWifi ipsec tunnel?
        Rlog.d(TAG, "Requesting IMS network")
        connectivityManager.requestNetwork(NetworkRequest.Builder()
            //.addTransportType(NetworkCapabilities.TRANSPORT_CELLULAR)
            //.addTransportType(NetworkCapabilities.TRANSPORT_WIFI)
            //.setNetworkSpecifier(subId.toString())
            .addCapability(NetworkCapabilities.NET_CAPABILITY_IMS)
            //.addCapability(NetworkCapabilities.NET_CAPABILITY_MMTEL)
            .build(),
            object : ConnectivityManager.NetworkCallback() {
                override fun onUnavailable() {
                    Rlog.d(TAG, "IMS network unavailable")
                }

                override fun onLost(_network: Network) {
                    if (this@SipHandler::network.isInitialized && network != _network) return
                    Rlog.d(TAG, "IMS network lost")
                    networkLost = true
                    imsReady = false
                    imsFailureCallback?.invoke()
                    cleanupSockets()
                }

                override fun onBlockedStatusChanged(network: Network, blocked: Boolean) {
                    Rlog.d(TAG, "IMS network blocked status changed $blocked")
                }

                override fun onCapabilitiesChanged(
                    network: Network,
                    networkCapabilities: NetworkCapabilities
                ) {
                    Rlog.d(TAG, "IMS network capabilities changed $networkCapabilities")
                }

                override fun onLosing(network: Network, maxMsToLive: Int) {
                    Rlog.d(TAG, "IMS network losing")
                }

                override fun onLinkPropertiesChanged(
                    _network: Network,
                    linkProperties: LinkProperties
                ) {
                    Rlog.d(TAG, "IMS network link properties changed $linkProperties")
                    val pcscfs = linkProperties.javaClass.getMethod("getPcscfServers").invoke(linkProperties) as List<*>
                    Rlog.d(TAG, "Got pcscfs $pcscfs")
                    val addrs = linkProperties.linkAddresses.map { it.address }
                    val localAddrChanged = this@SipHandler::localAddr.isInitialized && !addrs.contains(localAddr)
                    if (localAddrChanged) {
                        Rlog.w(TAG, "IMS local address changed, reconnecting")
                        imsReady = false
                        cleanupSockets()
                        thread { connectWithRetry() }
                    } else if (pcscfs.isNotEmpty() && (abandonnedBecauseOfNoPcscf || (!imsReady && !isConnecting.get() && !networkLost && this@SipHandler::network.isInitialized))) {
                        thread { connectWithRetry() }
                    }
                }

                override fun onAvailable(_network: Network) {
                    Rlog.d(TAG, "Got IMS network.")
                    val firstNetwork = !this@SipHandler::network.isInitialized
                    val networkChanged = !firstNetwork && network != _network
                    val wasLost = networkLost
                    networkLost = false
                    network = _network
                    if (firstNetwork || networkChanged || wasLost || (!imsReady && !isConnecting.get())) {
                        if (networkChanged || wasLost) {
                            cleanupSockets()
                        }
                        thread {
                            if (firstNetwork) Thread.sleep(4000)
                            connectWithRetry()
                        }
                    } else {
                        Rlog.d(TAG, "... already connected on same network")
                    }
                }
            }
        )
    }

    fun updateCommonHeaders(socket: SipConnection) {
        // Note: we are giving serverSocket (TCP) port, but TCP and UDP servers use the same port
        val local = if(socket.gLocalAddr() is Inet6Address)
            "[${socket.gLocalAddr().hostAddress}]:${serverSocket.localPort}"
        else
            "${socket.gLocalAddr().hostAddress}:${serverSocket.localPort}"

        val sipInstance = "<urn:gsma:imei:${imei.substring(0,8)}-${imei.substring(8,14)}-0>"
        val transport = if (socket is SipConnectionTcp) "tcp" else "udp"
        contact =
            """<sip:$imsi@$local;transport=$transport>;expires=600000;+sip.instance="$sipInstance";+g.3gpp.icsi-ref="urn%3Aurn-7%3A3gpp-service.ims.icsi.mmtel";+g.3gpp.smsip;audio"""
        val newHeaders =
            (if(socket is SipConnectionTcp) {
                """
                Via: SIP/2.0/TCP $local;rport
                """
            } else {
                """
                Via: SIP/2.0/UDP $local;rport
                """
            }).toSipHeadersMap()
        registerHeaders += newHeaders
        commonHeaders += newHeaders
    }

    @SuppressLint("MissingPermission")
    fun register(_writer: OutputStream? = null) {
        val tm = ctxt.getSystemService(Context.TELEPHONY_SERVICE) as TelephonyManager

        val cellInfoList = tm.getAllCellInfo()
        for(cell in cellInfoList) {
            if(cell is CellInfoLte) {
                val cellIdentity = cell.cellIdentity
                val cellSignalStrength = cell.cellSignalStrength
                Rlog.d(TAG, "LTE cell: ${cellIdentity.ci}, ${cellIdentity.pci}, ${cellIdentity.tac}, ${cellIdentity.mcc}, ${cellIdentity.mnc}, ${cellSignalStrength.dbm}")
            } else if(cell is CellInfoNr) {
                val cellIdentity = cell.cellIdentity
                val cellSignalStrength = cell.cellSignalStrength
                Rlog.d(TAG, "NR cell: ${cellIdentity.operatorAlphaLong}, ${cellIdentity.operatorAlphaShort}, ${cellIdentity}")
            } else if(cell is CellInfoWcdma) {
                val cellIdentity = cell.cellIdentity
                val cellSignalStrength = cell.cellSignalStrength
                Rlog.d(TAG, "WCDMA cell: ${cellIdentity.cid}, ${cellIdentity.lac}, ${cellIdentity.mcc}, ${cellIdentity.mnc}, ${cellSignalStrength.dbm}")
            } else if(cell is CellInfoGsm) {
                val cellIdentity = cell.cellIdentity
                val cellSignalStrength = cell.cellSignalStrength
                Rlog.d(TAG, "GSM cell: ${cellIdentity.cid}, ${cellIdentity.lac}, ${cellIdentity.mcc}, ${cellIdentity.mnc}, ${cellSignalStrength.dbm}")
            }
        }

        // XXX samsung rom apparently regenerates local SPIC/SPIS every register,
        // this doesn't affect current connections but possibly affects new incoming
        // connections ? Just keep it constant for now
        // XXX samsung doesn't increment cnonce but it would be better to avoid replays?
        // well that'd only matter if the server refused replays, so keep as is.
        // XXX timeout/retry? notification on fail? receive on thread?

        val writer = _writer ?: socket.gWriter()

        fun secClient(alg: String, ealg: String) =
            "ipsec-3gpp;prot=esp;mod=trans;spi-c=${ipsecSettings.clientSpiC.spi};spi-s=${ipsecSettings.clientSpiS.spi};port-c=${socket.gLocalPort()};port-s=${serverSocket.localPort};ealg=${ealg};alg=${alg}"

        val algs = listOf("hmac-sha-1-96", "hmac-md5-96")
        val ealgs = listOf("null", "aes-cbc")
        val secClients = algs.flatMap { alg -> ealgs.map { ealg -> secClient(alg, ealg) }}
        val secClientLine =
            "Security-Client: ${secClients.joinToString(", ")}"

                    //P-Access-Network-Info: 3GPP-E-UTRAN-FDD;utran-cell-id-3gpp=216302ee2003a107
        val msg =
            SipRequest(
                SipMethod.REGISTER,
                "sip:$realm",
                //"sip:lte-lguplus.co.kr",
                registerHeaders +
                    """
                    Expires: 600000
                    Cseq: $registerCounter REGISTER
                    Contact: $contact
                    Supported: path, gruu, sec-agree
                    Allow: INVITE, ACK, CANCEL, BYE, UPDATE, REFER, NOTIFY, MESSAGE, PRACK, OPTIONS
                    Authorization: $akaDigest
                    Require: sec-agree
                    Proxy-Require: sec-agree
                    $secClientLine
                    """.toSipHeadersMap()
            ) // route present on all calls except this
        Rlog.d(TAG, "Sending $msg")
        synchronized(writer) { writer.write(msg.toByteArray()) }
        registerCounter += 1
    }

    fun registerCallback(response: SipResponse): Boolean {
        // once we get there all register must be successful
        // on failure abort control socket so connectWithRetry() cleanly re-authenticates
        if (response.statusCode != 200) {
            Rlog.w(TAG, "REGISTER got status ${response.statusCode}, triggering reconnect")
            throw IllegalStateException("REGISTER failed with ${response.statusCode}")
        }

        val r =  Regex("lr;[^>]*")
        val route =
            (response.headers.getOrDefault("service-route", emptyList()) +
                    response.headers.getOrDefault("path", emptyList()))
                .toSet() // remove duplicates
                .toList()
                .map {
                    r.replace(it, "lr")
                }

        val associatedUri =
            response.headers["p-associated-uri"]!!
                .flatMap { it.split(",") }
                .map { it.trimStart('<').trimEnd('>').split(':') }
        val preSip = associatedUri.first { it[0] == "sip" }[1]

        mySip = "sip:" + preSip
        myTel = associatedUri.firstOrNull { it[0] == "tel" }?.get(1) ?: preSip.split("@")[0]
        commonHeaders +=
            mapOf(
                "route" to route,
                "from" to listOf("<$mySip>"),
                "to" to listOf("<$mySip>"),
            )

        subscribe()
        // always keep callback
        return false
    }

    fun subscribe() {
        val local =
            if(socket.gLocalAddr() is Inet6Address)
                "[${socket.gLocalAddr().hostAddress}]:${serverSocket.localPort}"
            else
                "${socket.gLocalAddr().hostAddress}:${serverSocket.localPort}"
        val sipInstance = "<urn:gsma:imei:${imei.substring(0,8)}-${imei.substring(8,14)}-0>"
        val transport = if (socket is SipConnectionTcp) "tcp" else "udp"
        val contactTel =
            """<sip:$myTel@$local;transport=$transport>;expires=600000;+sip.instance="$sipInstance";+g.3gpp.icsi-ref="urn%3Aurn-7%3A3gpp-service.ims.icsi.mmtel";+g.3gpp.smsip;audio"""
        val msg =
            SipRequest(
                SipMethod.SUBSCRIBE,
                "$mySip",
                commonHeaders +
                    """
                    Contact: $contactTel
                    P-Preferred-Identity: <$mySip>
                    Event: reg
                    Expires: 600000
                    Supported: sec-agree
                    Require: sec-agree
                    Proxy-Require: sec-agree
                    Allow: INVITE, ACK, CANCEL, BYE, UPDATE, REFER, NOTIFY, INFO, MESSAGE, PRACK, OPTIONS
                    Accept: application/reginfo+xml
                    P-Access-Network-Info: 3GPP-E-UTRAN-FDD;utran-cell-id-3gpp=20810b8c49752501
                    """.toSipHeadersMap()
            )
        if (!imsReady) {
            setResponseCallback(msg.headers["call-id"]!![0], ::subscribeCallback)
        }
        Rlog.d(TAG, "Sending $msg")
        synchronized(socket.gWriter()) { socket.gWriter().write(msg.toByteArray()) }
    }

    fun subscribeCallback(response: SipResponse): Boolean {
        /*if (response.statusCode != 200) {
            imsFailureCallback?.invoke()
            return true
        }*/
        imsReadyCallback?.invoke()
        imsReady = true
        return true
    }

    fun waitPrack(v: Int) {
        synchronized(prAckWaitLock) {
            while (prAckWait.contains(v)) {
                prAckWaitLock.wait(1000)
            }
        }
    }

    fun handlePrack(request: SipRequest): Int {
        Rlog.d(TAG, "Received PRACK for ${request.headers["rack"]!![0]}")
        synchronized(prAckWaitLock) {
            val id = request.headers["rack"]!![0].split(" ")[0].toInt()
            prAckWait -= id
            prAckWaitLock.notifyAll()
        }
        return 200
    }

    fun handleUpdate(request: SipRequest): Int {
        val callId = request.headers["call-id"]?.firstOrNull() ?: return 481
        val call = activeCalls[callId] ?: return 481
        val ipType = if(call.rtpRemoteAddr is Inet6Address) "IP6" else "IP4"
        val allTracks = listOf(call.amrTrack, call.dtmfTrack).sorted()
        val mySdp = """
v=0
o=- 1 2 IN $ipType ${socket.gLocalAddr().hostAddress}
s=phh voice call
c=IN $ipType ${socket.gLocalAddr().hostAddress}
b=AS:38
b=RS:0
b=RR:0
t=0 0
m=audio ${call.rtpSocket.localPort} RTP/AVP ${allTracks.joinToString(" ")}
b=AS:38
b=RS:0
b=RR:0
a=rtpmap:${call.amrTrack} AMR/8000/1
a=rtpmap:${call.dtmfTrack} telephone-event/8000
a=${call.amrTrackDesc}
a=ptime:20
a=maxptime:240
a=${call.dtmfTrackDesc}
a=curr:qos local sendrecv
a=curr:qos remote sendrecv
a=des:qos mandatory local sendrecv
a=des:qos mandatory remote sendrecv
a=sendrecv
                       """.trim().toByteArray()

        val peerPrecondition = (request.headers["supported"].orEmpty() + request.headers["require"].orEmpty())
            .any { it.contains("precondition", ignoreCase = true) }

        if (request.body.isNotEmpty()) {
            call.sdp = request.body
        }

        val reqHeaders = request.headers.filter { (k, _) ->
            k in listOf("cseq", "via", "from", "to", "call-id")
        }
        val extraReplyHeaders = buildString {
            append("Content-Type: application/sdp\n")
            append("Supported: 100rel, replaces, timer\n")
            if (peerPrecondition) {
                append("Require: precondition\n")
            }
            append("Call-ID: $callId")
        }.toSipHeadersMap()

        val reply =
            SipResponse(
                statusCode = 200,
                statusString = "OK",
                headersParam = reqHeaders + extraReplyHeaders,
                body = mySdp
            )
        Rlog.d(TAG, "Replying back with $reply")
        synchronized(socket.gWriter()) { socket.gWriter().write(reply.toByteArray()) }

        if(!call.outgoing && !call.started.get()) {
            val myHeaders2 = call.callHeaders - "rseq" - "content-type" - "require"
            val msg2 =
                SipResponse(
                    statusCode = 180,
                    statusString = "Ringing",
                    headersParam = myHeaders2
                )
            Rlog.d(TAG, "Sending $msg2")
            synchronized(socket.gWriter()) { socket.gWriter().write(msg2.toByteArray()) }
        }

        return 0
    }

    fun handleCancel(request: SipRequest): Int {
        val callId = request.headers["call-id"]?.firstOrNull()
        Rlog.d(TAG, "Cancelled call $callId")
        val call = if (callId != null) activeCalls[callId] ?: currentCall else currentCall
        if (call != null) {
            stopCallResources(call)
            if (!call.outgoing && !call.started.get()) {
                val headers487 = call.callHeaders - "rseq" - "content-type" - "require" - "contact" - "allow" - "supported"
                val msg487 = SipResponse(
                    statusCode = 487,
                    statusString = "Request Terminated",
                    headersParam = headers487
                )
                Rlog.d(TAG, "Sending $msg487")
                try {
                    synchronized(socket.gWriter()) { socket.gWriter().write(msg487.toByteArray()) }
                } catch (_: Throwable) {}
            }
            notifyCallTerminated(call)
        }
        return 200
    }

    fun handleBye(request: SipRequest): Int {
        val callId = request.headers["call-id"]?.firstOrNull()
        Rlog.d(TAG, "Received BYE for call $callId")
        val call = if (callId != null) activeCalls[callId] ?: currentCall else currentCall
        if (call != null) {
            stopCallResources(call)
            notifyCallTerminated(call)
        }
        return 200
    }

    data class Call(
        val callId: String,
        val outgoing: Boolean,
        var callHeaders: SipHeadersMap,
        var inviteSentHeaders: SipHeadersMap = callHeaders,
        var remoteTarget: String = "",
        var inviteRequestUri: String = "",
        var sdp: ByteArray,
        val amrTrack: Int,
        val amrTrackDesc: String,
        val dtmfTrack: Int,
        val dtmfTrackDesc: String,
        var rtpRemoteAddr: InetAddress,
        var rtpRemotePort: Int,
        val rtpSocket: DatagramSocket,
        val hasEarlyMedia: Boolean,
        val imsMediaSession: ImsMediaSession? = null,
        val started: AtomicBoolean = AtomicBoolean(false),
        val connected: AtomicBoolean = AtomicBoolean(false),
        val stopped: AtomicBoolean = AtomicBoolean(false),
        val mediaStarted: AtomicBoolean = AtomicBoolean(false),
        val terminatedNotified: AtomicBoolean = AtomicBoolean(false),
        @Volatile var encodeThread: Thread? = null,
        @Volatile var decodeThread: Thread? = null,
    )


    @SuppressLint("MissingPermission")
    fun callEncodeThread(call: Call) {
        val t = thread(start = false) {
            mediaThreads[Thread.currentThread()] = call.callId
            awaitPreviousMediaStopped(call.callId)
            var sequenceNumber = 0

            val encoder = MediaCodec.createEncoderByType("audio/3gpp")
            val mediaFormat = MediaFormat.createAudioFormat("audio/3gpp", 8000, 1)
            mediaFormat.setInteger(MediaFormat.KEY_BIT_RATE, 12200)
            encoder.configure(mediaFormat, null, null, MediaCodec.CONFIGURE_FLAG_ENCODE)
            encoder.start()

            var audioRecord: AudioRecord? = null
            try {
                while (!call.started.get() && !call.stopped.get()) {
                    val timestamp = sequenceNumber * 160
                    Thread.sleep(20)
                    if (call.stopped.get() || call.started.get()) break
                    val rtpHeader = listOf(
                        // RTP
                        0x80, //rtp version
                        call.amrTrack, //payload type
                        (sequenceNumber shr 8), (sequenceNumber and 0xff),
                        (timestamp shr 24), ((timestamp shr 16) and 0xff), ((timestamp shr 8) and 0xff), (timestamp and 0xff),
                        0x03, 0x00, 0xd2, 0x00, //SSRC
                    )
                    val amrNothing = listOf(0x77, 0xc0) // CMR = 12.2kbps, F=0, FT=15=No TX/No RX, Q=1

                    val buf = (rtpHeader + amrNothing).map { it.toUByte() }.toUByteArray().toByteArray()

                    val dgramPacket =
                        DatagramPacket(buf, buf.size, call.rtpRemoteAddr, call.rtpRemotePort)
                    try {
                        call.rtpSocket.send(dgramPacket)
                    } catch (_: Throwable) {
                        if (call.stopped.get()) break
                    }
                    sequenceNumber++
                }

                if (call.stopped.get()) return@thread

                // DANGER: Don't open the mic before the user acknowledged opening the call!
                val frameBytes = 320 // 20ms @ 8kHz mono PCM16
                val minBufferSize = AudioRecord.getMinBufferSize(8000, AudioFormat.CHANNEL_IN_MONO, AudioFormat.ENCODING_PCM_16BIT)
                val recordBufSize = maxOf(minBufferSize, frameBytes * 4)
                audioRecord = AudioRecord(
                    MediaRecorder.AudioSource.VOICE_COMMUNICATION,
                    8000,
                    AudioFormat.CHANNEL_IN_MONO,
                    AudioFormat.ENCODING_PCM_16BIT,
                    recordBufSize
                )
                if (audioRecord.state != AudioRecord.STATE_INITIALIZED) {
                    Rlog.e(TAG, "AudioRecord failed to initialize")
                    return@thread
                }
                audioRecord.startRecording()

                var firstPacket = true
                val buffer = ByteArray(frameBytes)
                val outBufInfo = MediaCodec.BufferInfo()
                while (!call.stopped.get()) {
                    val nRead = audioRecord.read(buffer, 0, buffer.size)
                    if (nRead <= 0) {
                        Thread.sleep(10)
                        continue
                    }

                    val inBufIdx = encoder.dequeueInputBuffer(20_000)
                    if (inBufIdx >= 0) {
                        val inBuf = encoder.getInputBuffer(inBufIdx)!!
                        inBuf.clear()
                        inBuf.put(buffer, 0, nRead)
                        encoder.queueInputBuffer(inBufIdx, 0, nRead, System.nanoTime() / 1000, 0)
                    }

                    while (!call.stopped.get()) {
                        val outBufIdx = encoder.dequeueOutputBuffer(outBufInfo, 0)
                        if (outBufIdx < 0) break

                        val outBuf = encoder.getOutputBuffer(outBufIdx)!!
                        val encoderData = ByteArray(outBufInfo.size)
                        outBuf.get(encoderData)
                        encoder.releaseOutputBuffer(outBufIdx, false)

                        var bufPos = 0
                        while (bufPos < outBufInfo.size) {
                            val ft = (encoderData[bufPos].toInt() ushr 3) and 0xf
                            val bits = amrBitsForFt(ft)
                            if (bits == null) {
                                // FT 15 / unknown: 1-byte IF1 header only
                                bufPos += 1
                                continue
                            }
                            val speechBytes = (bits + 7) / 8
                            val frameSize = 1 + speechBytes
                            if (bufPos + frameSize > outBufInfo.size) break

                            // Every 20ms, at 8kHz, we have 160 samples
                            val timestamp = sequenceNumber * 160
                            val rtpHeader = listOf(
                                0x80, //rtp version
                                (if (firstPacket) 0x80 else 0) or call.amrTrack, //payload type
                                (sequenceNumber shr 8), (sequenceNumber and 0xff),
                                (timestamp shr 24), ((timestamp shr 16) and 0xff), ((timestamp shr 8) and 0xff), (timestamp and 0xff),
                                0x03, 0x00, 0xd2, 0x00, //SSRC
                            )
                            firstPacket = false

                            val cmr = 7 // 12.2kbps requested
                            val f = 0
                            val q = 1
                            val totalRtpPayloadBytes = (10 + bits + 7) / 8
                            val firstByte = (cmr shl 4) or (f shl 3) or (ft shr 1)
                            val secondByte = ((ft and 1) shl 7) or (q shl 6) or ((encoderData[bufPos + 1].toInt() and 0xff) ushr 2)

                            val nextBytes = (1 until (totalRtpPayloadBytes - 1)).map { i ->
                                val left = (encoderData[bufPos + i].toInt() and 0x3) shl 6
                                val right = if (i + 1 < frameSize) {
                                    (encoderData[bufPos + i + 1].toInt() and 0xff) ushr 2
                                } else {
                                    0
                                }
                                left or right
                            }

                            val buf = (rtpHeader + firstByte + secondByte + nextBytes).map { it.toUByte() }.toUByteArray().toByteArray()
                            val dgramPacket =
                                DatagramPacket(buf, buf.size, call.rtpRemoteAddr, call.rtpRemotePort)
                            try {
                                call.rtpSocket.send(dgramPacket)
                            } catch (_: Throwable) {
                                if (call.stopped.get()) break
                            }

                            sequenceNumber++
                            bufPos += frameSize
                        }
                    }
                }
            } catch (t: Throwable) {
                if (!call.stopped.get()) {
                    Rlog.e(TAG, "callEncodeThread error", t)
                }
            } finally {
                try { audioRecord?.stop() } catch (_: Throwable) {}
                try { audioRecord?.release() } catch (_: Throwable) {}
                try { encoder.stop() } catch (_: Throwable) {}
                try { encoder.release() } catch (_: Throwable) {}
                mediaThreads.remove(Thread.currentThread())
            }
        }
        call.encodeThread = t
        t.start()
    }

    var currentCall: Call? = null
    fun acceptCall(callId: String? = null) {
        val call = (if (callId != null) activeCalls[callId] else null) ?: currentCall ?: return
        thread {
            val local =
                if(socket.gLocalAddr() is Inet6Address)
                    "[${socket.gLocalAddr().hostAddress}]:${serverSocket.localPort}"
                else
                    "${socket.gLocalAddr().hostAddress}:${serverSocket.localPort}"
            val sipInstance = "<urn:gsma:imei:${imei.substring(0, 8)}-${imei.substring(8, 14)}-0>"
            val transport = if (socket is SipConnectionTcp) "tcp" else "udp"
            val evolvedContact =
                """<sip:$imsi@$local;transport=$transport>;expires=600000;+sip.instance="$sipInstance";+g.3gpp.icsi-ref="urn%3Aurn-7%3A3gpp-service.ims.icsi.mmtel";+g.3gpp.smsip;+g.3gpp.mid-call;+g.3gpp.srvcc-alerting;+g.3gpp.ps2cs-srvcc-orig-pre-alerting"""

            Rlog.d(TAG, "Accepting call ${call.callId}")
            val myHeaders = call.callHeaders
            val myHeaders3 = myHeaders - "rseq" - "security-verify" + """
                Session-Expires: 900;refresher=uas
                P-Preferred-Identity: <$mySip>
                Contact: $evolvedContact
                Content-Type: application/sdp
                """.toSipHeadersMap()

            // Normally we shouldn't send again the SDP. With "precondition" feature flag, the SDP in 183 Session Progress (then updated in UPDATE) should be used instead
            // But for some yet unknown reason, I need to do it (even though it contradicts my pcaps)
            val msg3 =
                SipResponse(
                    statusCode = 200,
                    statusString = "OK",
                    headersParam = myHeaders3,
                    body = call.sdp
                )
            Rlog.d(TAG, "Sending $msg3")
            synchronized(socket.gWriter()) { socket.gWriter().write(msg3.toByteArray()) }

            call.started.set(true)
            call.connected.set(true)
        }
    }

    fun prack(resp: SipResponse) {
        val who = extractDestinationFromContact(resp.headers["contact"]!![0])
        val callId = resp.headers["call-id"]!![0]
        val rseq = resp.headers["rseq"]!![0]
        val whatToPrack = "$rseq ${resp.headers["cseq"]!![0]}"
        val msg =
            SipRequest(
                SipMethod.PRACK,
                who,
                headersParam = commonHeaders + """
                    RAck: $whatToPrack
                    Require: sec-agree
                    To: ${resp.headers["to"]!![0]}
                    From: ${resp.headers["from"]!![0]}
                    Call-Id: $callId
                    """.toSipHeadersMap()
            )
        Rlog.d(TAG, "Sending $msg")
        synchronized(socket.gWriter()) { socket.gWriter().write(msg.toByteArray()) }
    }

    fun rejectCall(callId: String? = null) {
        val call = (if (callId != null) activeCalls[callId] else null) ?: currentCall ?: return
        stopCallResources(call)
        thread {
            val myHeaders = call.callHeaders - "rseq" - "content-type" - "require" - "supported" - "contact" - "allow"
            val msg =
                SipResponse(
                    statusCode = 486,
                    statusString = "Busy Here",
                    headersParam = myHeaders
                )
            Rlog.d(TAG, "Sending $msg")
            try {
                synchronized(socket.gWriter()) { socket.gWriter().write(msg.toByteArray()) }
            } catch (_: Throwable) {}

            notifyCallTerminated(call)
        }
    }

    fun terminateCall(callId: String? = null) {
        val call = (if (callId != null) activeCalls[callId] else null) ?: currentCall
        if (call == null) {
            return
        }
        val wasStarted = call.started.get()
        val wasConnected = call.connected.get()
        stopCallResources(call)

        thread {
            try {
                if (!call.outgoing && !wasStarted) {
                    val myHeaders = call.callHeaders - "rseq" - "content-type" - "require" - "supported" - "contact" - "allow"
                    val msg = SipResponse(486, "Busy Here", myHeaders)
                    Rlog.d(TAG, "Sending $msg")
                    synchronized(socket.gWriter()) { socket.gWriter().write(msg.toByteArray()) }
                } else if (call.outgoing && !wasConnected) {
                    val invCseq = call.inviteSentHeaders["cseq"]?.firstOrNull()?.split(" ")?.firstOrNull()
                    if (invCseq != null) {
                        val cancelHeaders = call.inviteSentHeaders - "content-type" - "content-length" +
                            mapOf("cseq" to listOf("$invCseq CANCEL"))
                        val cancelReq = SipRequest(
                            SipMethod.CANCEL,
                            call.inviteRequestUri,
                            cancelHeaders,
                            autofill = false
                        )
                        Rlog.d(TAG, "Sending $cancelReq")
                        synchronized(socket.gWriter()) { socket.gWriter().write(cancelReq.toByteArray()) }
                    }
                } else {
                    val fromHdr = if (call.outgoing) call.callHeaders["from"]!![0] else call.callHeaders["to"]!![0]
                    val toHdr = if (call.outgoing) call.callHeaders["to"]!![0] else call.callHeaders["from"]!![0]
                    val target = call.remoteTarget.ifEmpty { call.inviteRequestUri }
                    val byeHeaders = commonHeaders +
                        """
                        From: $fromHdr
                        To: $toHdr
                        Call-Id: ${call.callId}
                        Require: sec-agree
                        Proxy-Require: sec-agree
                        """.toSipHeadersMap()
                    val byeReq = SipRequest(
                        SipMethod.BYE,
                        target,
                        byeHeaders
                    )
                    Rlog.d(TAG, "Sending $byeReq")
                    synchronized(socket.gWriter()) { socket.gWriter().write(byeReq.toByteArray()) }
                }
            } catch (t: Throwable) {
                Rlog.w(TAG, "Failed sending call teardown SIP message", t)
            }
            notifyCallTerminated(call)
        }
    }

    /*
    Note: local/remote none/sendrecv are the precondition extension status.
    They basically mean that local/remote are pre-allocating resources before fulfilling the call

    Outgoing call process:
    (Note: If not specified, Requests are local => remote, response are remote => local)
    1. INVITE with SDP containing none current status, and all tracks we can support
    2. (useless) 100 Trying
    3. 183 Session Progress with SDP containing none current status, but selected one track and Rseq
    4. PRACK 183's RSeq and wait for its 200 OK PRACK
    5. UPDATE with SDP containing local sendrecv and remote none (We're starting decoding/encoding, but don't open mic)
    6. 200 OK UPDATE with SDP containing local sendrecv and remote sendrecv (precondition fullfilled)
    7. 183 Session Progress on the INVITE (no SDP, no PRACK)
    8. UPDATE from remote to local with final SDP (precondition infos can be absent)
    9. 200 OK UPDATE from local to remote with our final SDP
    10. 180 Ringing on INVITE (meaning it's actually ringing on the other side)
    11. 200 OK on INVITE (meaning the call is accepted) (opening mic)
    12. ACK (no answer?)

    Call is now running
    During call, remote will regularly send 200 OK on INVITE to keep alive (we have the timer extension enabled)
    We probably need to keep sending UPDATE-s regularly to keep alive
     */

    fun call(phoneNumber: String): String {
        val callIdMap = generateCallId()
        val callId = callIdMap["call-id"]!![0]
        val rtpSocket = DatagramSocket(0, localAddr)
        network.bindSocket(rtpSocket)

        val amrTrack = 97
        val amrTrackDesc = "fmtp:97 mode-change-capability=2;octet-align=0;max-red=0"
        val dtmfTrack = 100
        val dtmfTrackDesc = "fmtp:100 0-15"
        val allTracks = listOf(amrTrack, dtmfTrack).sorted()
        val to = "tel:$phoneNumber;phone-context=ims.mnc$mnc.mcc$mcc.3gppnetwork.org"

        val ipType = if (localAddr is Inet6Address) "IP6" else "IP4"
        val sdp = """
v=0
o=- 1 2 IN $ipType ${socket.gLocalAddr().hostAddress}
s=phh voice call
c=IN $ipType ${socket.gLocalAddr().hostAddress}
b=AS:38
b=RS:0
b=RR:0
t=0 0
m=audio ${rtpSocket.localPort} RTP/AVP ${allTracks.joinToString(" ")}
b=AS:38
b=RS:0
b=RR:0
a=ptime:20
a=maxptime:240
a=rtpmap:$amrTrack AMR/8000/1
a=rtpmap:$dtmfTrack telephone-event/8000
a=fmtp:$amrTrack mode-change-capability=2;octet-align=0;max-red=0
a=fmtp:$dtmfTrack 0-15
a=curr:qos local none
a=curr:qos remote none
a=des:qos optional local sendrecv
a=des:qos optional remote sendrecv
a=sendrecv
                   """.trim().toByteArray()

        val call = Call(
            callId = callId,
            outgoing = true,
            callHeaders = commonHeaders + callIdMap,
            remoteTarget = to,
            inviteRequestUri = to,
            sdp = sdp,
            amrTrack = amrTrack,
            amrTrackDesc = amrTrackDesc,
            dtmfTrack = dtmfTrack,
            dtmfTrackDesc = dtmfTrackDesc,
            rtpRemoteAddr = pcscfAddr,
            rtpRemotePort = 0,
            rtpSocket = rtpSocket,
            hasEarlyMedia = false
        )
        activeCalls[callId] = call
        currentCall = call

        thread {
            if (call.stopped.get()) return@thread

            val sipInstance = "<urn:gsma:imei:${imei.substring(0, 8)}-${imei.substring(8, 14)}-0>"
            val local =
                if (socket.gLocalAddr() is Inet6Address)
                    "[${socket.gLocalAddr().hostAddress}]:${serverSocket.localPort}"
                else
                    "${socket.gLocalAddr().hostAddress}:${serverSocket.localPort}"
            val transport = if (socket is SipConnectionTcp) "tcp" else "udp"
            val contactTel =
                """<sip:$myTel@$local;transport=$transport>;expires=600000;+sip.instance="$sipInstance";+g.3gpp.icsi-ref="urn%3Aurn-7%3A3gpp-service.ims.icsi.mmtel";+g.3gpp.smsip;audio"""
            val myHeaders = commonHeaders +
                """
                    From: <$mySip>
                    To: <$to>
                    P-Preferred-Identity: <$mySip>
                    P-Asserted-Identity: <$mySip>
                    Expires: 600000
                    Require: sec-agree
                    Proxy-Require: sec-agree
                    Allow: INVITE, ACK, CANCEL, BYE, UPDATE, REFER, NOTIFY, MESSAGE, PRACK, OPTIONS
                    P-Early-Media: supported
                    Content-Type: application/sdp
                    Session-Expires: 900
                    Supported: 100rel, replaces, timer, precondition
                    Accept: application/sdp
                    Min-SE: 90
                    Accept-Contact: *;+g.3gpp.icsi-ref="urn%3Aurn-7%3A3gpp-service.ims.icsi.mmtel"
                    P-Preferred-Service: urn:urn-7:3gpp-service.ims.icsi.mmtel
                    Contact: $contactTel
                    """.toSipHeadersMap() + callIdMap - "p-asserted-identity"
            val msg =
                SipRequest(
                    SipMethod.INVITE,
                    to,
                    myHeaders,
                    sdp
                )
            call.inviteSentHeaders = msg.headers
            call.callHeaders = myHeaders - "require" - "content-type" +
                ("from" to msg.headers["from"]!!) + ("to" to msg.headers["to"]!!) + ("call-id" to msg.headers["call-id"]!!)

            var respInFlight: SipResponse? = null
            setResponseCallback(callId) { r: SipResponse ->
                if (call.stopped.get()) return@setResponseCallback true
                var resp = r
                var cseq = resp.headers["cseq"]!![0]

                var rseqHandled = false
                if (cseq.contains("PRACK")) {
                    resp = respInFlight ?: return@setResponseCallback false
                    respInFlight = null
                    cseq = resp.headers["cseq"]!![0]
                    rseqHandled = true
                }

                if (cseq.contains("ACK") || cseq.contains("BYE") || cseq.contains("CANCEL")) {
                    return@setResponseCallback false
                }

                resp.headers["contact"]?.firstOrNull()?.let { c ->
                    call.remoteTarget = extractDestinationFromContact(c, call.remoteTarget)
                }
                resp.headers["from"]?.let { call.callHeaders += ("from" to it) }
                resp.headers["to"]?.let { call.callHeaders += ("to" to it) }

                if (cseq.contains("INVITE") && (resp.statusCode == 200 || resp.statusCode == 202)) {
                    val cseqLine = resp.headers["cseq"]!![0]
                    val cseqNum = cseqLine.split(" ")[0].toInt()
                    val newTo = resp.headers["to"]!![0]
                    val newFrom = resp.headers["from"]!![0]
                    val ackTarget = call.remoteTarget.ifEmpty { to }
                    val ackMsg =
                        SipRequest(
                            SipMethod.ACK,
                            ackTarget,
                            myHeaders - "content-type" + """
                                CSeq: $cseqNum ACK
                                To: $newTo
                                From: $newFrom
                                """.toSipHeadersMap()
                        )
                    synchronized(socket.gWriter()) { socket.gWriter().write(ackMsg.toByteArray()) }
                    call.started.set(true)
                    Rlog.d(TAG, "Invite got SUCCESS ($callId)")
                } else {
                    Rlog.d(TAG, "Invite got status ${resp.statusCode} = ${resp.statusString}")
                    if (resp.statusCode in listOf(180, 183)) {
                        onCallProgressing?.invoke(callId)
                    }
                    if (resp.statusCode >= 400) {
                        stopCallResources(call)
                        notifyCallTerminated(call, resp.statusCode, resp.statusString)
                        return@setResponseCallback true
                    }
                }

                if (resp.headers["rseq"]?.isNotEmpty() == true && !rseqHandled) {
                    prack(resp)
                    respInFlight = resp
                    return@setResponseCallback false
                }

                val isSdp = resp.headers["content-type"]?.get(0) == "application/sdp"
                val isPrecondition = resp.headers["require"]?.find { it.contains("precondition") } != null

                if (isSdp) {
                    val respSdp = resp.body.toString(Charsets.UTF_8).split("[\r\n]+".toRegex()).toList()
                    fun sdpElement(command: String): String? {
                        val v = respSdp.firstOrNull { it.startsWith("$command=") } ?: return null
                        return v.substring(2)
                    }
                    val remotePort = sdpElement("m")?.split(" ")?.getOrNull(1)?.toIntOrNull()
                    val remoteAddrStr = sdpElement("c")?.split(" ")?.getOrNull(2)
                    if (remotePort != null && remoteAddrStr != null) {
                        call.rtpRemotePort = remotePort
                        call.rtpRemoteAddr = InetAddress.getByName(remoteAddrStr)
                    }
                    call.sdp = resp.body

                    if (cseq.contains("UPDATE") && resp.statusCode == 200) {
                        return@setResponseCallback false
                    }

                    if (isPrecondition && resp.statusCode == 183) {
                        Rlog.d(TAG, "Handling precondition...")
                        val currLocal = respSdp.firstOrNull { it.startsWith("a=curr:qos local") } ?: ""
                        val localNone = currLocal.contains("none")
                        Rlog.d(TAG, "precondition: Curr is $currLocal $localNone")

                        if (localNone) {
                            if (call.mediaStarted.compareAndSet(false, true)) {
                                callDecodeThread(call)
                                callEncodeThread(call)
                            }

                            val newSdp = respSdp.map { line ->
                                if (line.startsWith("a=curr:qos local")) {
                                    "a=curr:qos local sendrecv"
                                } else if (line.startsWith("a=des:qos mandatory local")) {
                                    "a=des:qos mandatory local sendrecv"
                                } else {
                                    line
                                }
                            }.joinToString("\r\n").toByteArray()

                            val updateTarget = call.remoteTarget.ifEmpty { to }
                            val msg2 =
                                SipRequest(
                                    SipMethod.UPDATE,
                                    updateTarget,
                                    call.callHeaders + ("content-type" to listOf("application/sdp")),
                                    newSdp
                                )
                            Rlog.d(TAG, "Sending $msg2")
                            synchronized(socket.gWriter()) { socket.gWriter().write(msg2.toByteArray()) }
                        }
                        return@setResponseCallback false
                    }

                    if (resp.statusCode == 183 || resp.statusCode == 200) {
                        if (call.mediaStarted.compareAndSet(false, true)) {
                            callDecodeThread(call)
                            callEncodeThread(call)
                        }
                    }
                }

                if (cseq.contains("INVITE") && (resp.statusCode == 200 || resp.statusCode == 202)) {
                    if (call.connected.compareAndSet(false, true)) {
                        onCallConnected?.invoke(callId)
                    }
                }
                false
            }
            Rlog.d(TAG, "Sending $msg")
            synchronized(socket.gWriter()) { socket.gWriter().write(msg.toByteArray()) }
        }
        return callId
    }

    fun callDecodeThread(call: Call) {
        // Receiving thread
        val t = thread(start = false) {
            mediaThreads[Thread.currentThread()] = call.callId
            awaitPreviousMediaStopped(call.callId)
            val minBufferSize = AudioTrack.getMinBufferSize(8000, AudioFormat.CHANNEL_OUT_MONO, AudioFormat.ENCODING_PCM_16BIT)
            val audioTrack = AudioTrack(
                AudioManager.STREAM_VOICE_CALL,
                8000,
                AudioFormat.CHANNEL_OUT_MONO,
                AudioFormat.ENCODING_PCM_16BIT,
                maxOf(minBufferSize, 640),
                AudioTrack.MODE_STREAM
            )
            audioTrack.play()

            val decoder = MediaCodec.createDecoderByType("audio/3gpp")
            val mediaFormat = MediaFormat.createAudioFormat("audio/3gpp", 8000, 1)
            decoder.configure(mediaFormat, null, null, 0)
            decoder.start()

            try {
                try {
                    call.rtpSocket.soTimeout = 500
                } catch (_: Throwable) {}

                val outBufInfo = MediaCodec.BufferInfo()
                while (!call.stopped.get()) {
                    val dgramBuf = ByteArray(2048)
                    val dgram = DatagramPacket(dgramBuf, dgramBuf.size)
                    try {
                        call.rtpSocket.receive(dgram)
                    } catch (_: SocketTimeoutException) {
                        continue
                    } catch (e: SocketException) {
                        if (call.stopped.get()) break
                        throw e
                    }

                    if (dgram.length < 14) continue

                    // Check RTP payload type
                    val pt = dgramBuf[1].toUByte().toInt() and 0x7f
                    if (pt != call.amrTrack) continue

                    val ft = ((dgramBuf[13].toInt() and 0xff) ushr 7) or ((dgramBuf[12].toInt() and 0x7) shl 1)
                    val q = (dgramBuf[13].toInt() ushr 6) and 0x1
                    val bits = amrBitsForFt(ft) ?: continue
                    val speechBytes = (bits + 7) / 8
                    val expectedPayloadBytes = (10 + bits + 7) / 8
                    if (dgram.length < 12 + expectedPayloadBytes) continue

                    val baOs = ByteArrayOutputStream(1 + speechBytes)
                    baOs.write(((ft shl 3) or (q shl 2)) and 0xff)

                    for (j in 0 until speechBytes) {
                        val idx = 13 + j
                        val left = (dgramBuf[idx].toInt() and 0x3f) shl 2
                        val right = if (idx + 1 < dgram.length) {
                            (dgramBuf[idx + 1].toInt() and 0xff) ushr 6
                        } else {
                            0
                        }
                        baOs.write((left or right) and 0xff)
                    }

                    val inBufIndex = decoder.dequeueInputBuffer(20_000)
                    if (inBufIndex >= 0) {
                        val inBuf = decoder.getInputBuffer(inBufIndex)!!
                        val data = baOs.toByteArray()
                        inBuf.clear()
                        inBuf.put(data)
                        decoder.queueInputBuffer(inBufIndex, 0, data.size, 0, 0)
                    }

                    while (!call.stopped.get()) {
                        val outBufIndex = decoder.dequeueOutputBuffer(outBufInfo, 0)
                        if (outBufIndex < 0) break
                        if (outBufInfo.size > 0) {
                            val outBuf = decoder.getOutputBuffer(outBufIndex)!!
                            audioTrack.write(outBuf, outBufInfo.size, AudioTrack.WRITE_BLOCKING)
                        }
                        decoder.releaseOutputBuffer(outBufIndex, false)
                    }
                }
            } catch (t: Throwable) {
                if (!call.stopped.get()) {
                    Rlog.e(TAG, "callDecodeThread error", t)
                }
            } finally {
                try { audioTrack.stop() } catch (_: Throwable) {}
                try { audioTrack.release() } catch (_: Throwable) {}
                try { decoder.stop() } catch (_: Throwable) {}
                try { decoder.release() } catch (_: Throwable) {}
                mediaThreads.remove(Thread.currentThread())
            }
        }
        call.decodeThread = t
        t.start()
    }

    fun extractDestinationFromContact(contact: String, fallback: String = ""): String {
        val r = Regex(".*<((?:sip|tel):[^>]*)>.*")
        return r.find(contact)?.groups?.get(1)?.value ?: fallback
    }

    val prAckWaitLock = Object()
    var prAckWait = mutableSetOf<Int>()
    fun handleCall(request: SipRequest): Int {
        val contentType = request.headers["content-type"]?.get(0)
        if (contentType != "application/sdp") return 404

        val callId = request.headers["call-id"]!![0]
        val existing = activeCalls[callId]
        if (existing != null && !existing.stopped.get()) {
            Rlog.d(TAG, "Ignoring duplicate INVITE for active call $callId")
            return if (existing.started.get()) 0 else 100
        }
        val f = request.headers["from"]
        val r = Regex(".*(sip|tel):([^@]*).*")
        val m = r.find(f!![0]!!)!!.groups[2]!!.value
        Rlog.d(TAG, "Incoming call from $m ($callId)")

        val sdp = request.body.toString(Charsets.UTF_8).split("[\r\n]+".toRegex()).toList()
        Rlog.d(TAG, "Split SDP into $sdp")
        fun sdpElement(command: String): String? {
            val v = sdp.firstOrNull { it.startsWith("$command=") } ?: return null
            return v.substring(2)
        }
        val sdpConnectionData = sdpElement("c")
        val sdpTiming = sdpElement("t")
        val sdpMedia = sdpElement("m")

        Rlog.d(TAG, "Got sdpTiming $sdpTiming")

        if (sdpTiming != "0 0")
            Rlog.d(TAG, "Uh-oh, unknown timing mode")

        val rtpRemote = sdpConnectionData!!.split(" ")[2] //c=IN IP6 xxx
        val rtpRemoteAddr = InetAddress.getByName(rtpRemote)
        val rtpRemotePort = sdpMedia!!.split(" ")[1] //m=audio 30798 RTP/AVP 96 97 98 8 18 101 100 99

        val attributes = sdp.filter { it.startsWith("a=") }.map { it.substring(2) }

        fun lookTrackMatching(codec: String, additional: String = "", notAdditional: String = ""): Pair<Int, String>? {
            val maps = attributes.filter { it.startsWith("rtpmap") && it.contains(codec) }
            val matches = maps.map { map ->
                val track = map.split("[: ]+".toRegex())[1].toInt()
                val desc = map
                Pair(track, desc)
            }
            Rlog.d(TAG, "Matching $codec, got $matches")
            val matches2 = if (matches.size > 1) {
                matches.sortedBy { map ->
                    val fmtp = attributes.firstOrNull { it.startsWith("fmtp:${map.first}") } ?: ""
                    Rlog.d(TAG, "Matching $codec, for match $map got fmtp $fmtp")
                    if (fmtp.contains(additional))
                        0
                    else if (notAdditional.isNotEmpty() && !fmtp.contains(notAdditional))
                        1
                    else
                        2
                }
            } else {
                matches
            }
            Rlog.d(TAG, "Matching2 $codec, got $matches2")
            return matches2.firstOrNull()
        }

        val hasEarlyMedia = request.headers["p-early-media"]?.isNotEmpty() == true
        val peerPrecondition = (request.headers["supported"].orEmpty() + request.headers["require"].orEmpty())
            .any { it.contains("precondition", ignoreCase = true) }

        // Look for an AMR/8000 mode
        val (amrTrack, amrTrackDesc) = lookTrackMatching("AMR/8000", "octet-align=0", "octet-align=1")!!

        // Look for a DTMF track, use the 8000Hz-based one to match AMR timestamps
        val (dtmfTrack, dtmfTrackDesc) = lookTrackMatching("telephone-event/8000")!!

        val allTracks = listOf(amrTrack, dtmfTrack).sorted()
        // destination is sip:<owner>@realm, extract owner
        val owner = request.destination.substringAfter("sip:").substringBefore("@")

        val rtpSocket = DatagramSocket(0, localAddr)
        network.bindSocket(rtpSocket)
        rtpSocket.connect(rtpRemoteAddr, rtpRemotePort.toInt())

        val local =
            if (socket.gLocalAddr() is Inet6Address)
                "[${socket.gLocalAddr().hostAddress}]:${serverSocket.localPort}"
            else
                "${socket.gLocalAddr().hostAddress}:${serverSocket.localPort}"
        val sipInstance = "<urn:gsma:imei:${imei.substring(0, 8)}-${imei.substring(8, 14)}-0>"
        val transport = if (socket is SipConnectionTcp) "tcp" else "udp"
        val contactTel =
            """<sip:$myTel@$local;transport=$transport>;expires=600000;+sip.instance="$sipInstance";+g.3gpp.icsi-ref="urn%3Aurn-7%3A3gpp-service.ims.icsi.mmtel";+g.3gpp.smsip;audio"""
        val mySeqCounter = reliableSequenceCounter++
        val ipType = if (socket.gLocalAddr() is Inet6Address) "IP6" else "IP4"
        val mySdp = """
v=0
o=$owner 1 2 IN $ipType ${socket.gLocalAddr().hostAddress}
s=phh voice call
c=IN $ipType ${socket.gLocalAddr().hostAddress}
b=AS:38
b=RS:0
b=RR:0
t=0 0
m=audio ${rtpSocket.localPort} RTP/AVP ${allTracks.joinToString(" ")}
b=AS:38
b=RS:0
b=RR:0
a=$amrTrackDesc
a=ptime:20
a=maxptime:240
a=$dtmfTrackDesc
a=fmtp:$amrTrack mode-set=7;octet-align=0;max-red=0
a=fmtp:$dtmfTrack 0-15
a=curr:qos local none
a=curr:qos remote none
a=des:qos mandatory local sendrecv
a=des:qos mandatory remote sendrecv
a=conf:qos remote sendrecv
a=sendrecv
                   """.trim().toByteArray()

        val origTo = request.headers["to"]!![0]
        val taggedTo = if (origTo.contains(";tag=")) origTo else "$origTo;tag=${randomBytes(6).toHex()}"
        val requireLine = when {
            hasEarlyMedia && peerPrecondition -> "Require: 100rel, precondition\n"
            hasEarlyMedia -> "Require: 100rel\n"
            else -> ""
        }
        val myHeaders = commonHeaders +
            """
                    Contact: $contactTel
                    Allow: INVITE, ACK, CANCEL, BYE, UPDATE, REFER, NOTIFY, INFO, MESSAGE, PRACK, OPTIONS
                    Content-Type: application/sdp
                    ${requireLine}RSeq: $mySeqCounter
                    To: $taggedTo
                    P-Access-Network-Info: 3GPP-E-UTRAN-FDD;utran-cell-id-3gpp=20810b8c49752501
                    """.toSipHeadersMap() +
                        request.headers.filter { (k, _) -> k in listOf("cseq", "via", "from", "call-id") } -
            "route" - "security-verify"

        val remoteTarget = extractDestinationFromContact(
            request.headers["contact"]?.firstOrNull() ?: "",
            extractDestinationFromContact(request.headers["from"]!![0], "")
        )
        val call = Call(
            callId = callId,
            outgoing = false,
            amrTrack = amrTrack,
            amrTrackDesc = amrTrackDesc,
            dtmfTrack = dtmfTrack,
            dtmfTrackDesc = dtmfTrackDesc,
            callHeaders = myHeaders - "require" - "content-type" + "Supported: 100rel, replaces, timer".toSipHeadersMap(),
            remoteTarget = remoteTarget,
            inviteRequestUri = request.destination,
            rtpRemoteAddr = rtpRemoteAddr,
            rtpRemotePort = rtpRemotePort.toInt(),
            rtpSocket = rtpSocket,
            sdp = mySdp,
            hasEarlyMedia = hasEarlyMedia,
        )
        activeCalls[callId] = call
        currentCall = call

        onIncomingCall?.invoke(Object(), m, mapOf("call-id" to callId))

        thread {
            // Need to sleep a bit so that our 100 Trying is sent first. Kinda weird.
            Thread.sleep(500)
            if (call.stopped.get()) return@thread

            if (call.mediaStarted.compareAndSet(false, true)) {
                callDecodeThread(call)
                callEncodeThread(call)
            }

            synchronized(prAckWaitLock) {
                prAckWait += mySeqCounter
            }
            if (hasEarlyMedia) {
                val msg =
                    SipResponse(
                        statusCode = 183,
                        statusString = "Session Progress",
                        headersParam = myHeaders,
                        body = mySdp
                    )
                Rlog.d(TAG, "Sending $msg")
                synchronized(socket.gWriter()) { socket.gWriter().write(msg.toByteArray()) }
                waitPrack(mySeqCounter)
            }
            if (!hasEarlyMedia && !call.stopped.get()) {
                val myHeaders2 = myHeaders - "rseq" - "content-type" - "require" +
                    """
Supported: 100rel, replaces, timer
P-Access-Network-Info: 3GPP-E-UTRAN-FDD;utran-cell-id-3gpp=4500620f331a5e06

""".toSipHeadersMap()
                val msg2 =
                    SipResponse(
                        statusCode = 180,
                        statusString = "Ringing",
                        headersParam = myHeaders2
                    )
                Rlog.d(TAG, "Sending $msg2")
                synchronized(socket.gWriter()) { socket.gWriter().write(msg2.toByteArray()) }
            }
        }

        // Next step is 180 Ringing, handled in the thread
        if (!hasEarlyMedia)
            return 0
        return 100
    }

    fun handleSms(request: SipRequest): Int {
        val sms = request.body.SipSmsDecode()
        if (sms == null) {
            Rlog.w(TAG, "Could not decode sms pdu")
            return 500
        }
        Rlog.d(TAG, "Decoded SMS type ${sms.type}, ${sms.pdu?.toString()}")
        when (sms.type) {
            SmsType.RP_DATA_FROM_NETWORK -> {
                val receivedCb = onSmsReceived
                if (receivedCb == null) {
                    Rlog.d(TAG, "No onSmsReceived callback!")
                    return 500
                }

                val token = smsLock.withLock { smsToken++ }
                val dest =
                    request.headers["from"]!![0]
                        .getParams()
                        .component1()
                        .trimStart('<')
                        .trimEnd('>')
                val callId = request.headers["call-id"]!![0]
                val cseq = request.headers["cseq"]!![0]
                smsHeadersMap[token] = smsHeaders(dest, callId, cseq)
                try {
                    receivedCb(token, "3gpp", sms.pdu!!)
                } catch(t: Throwable) {
                    Rlog.d(TAG, "Failed sending SMS to framework", t);
                }
            }
            SmsType.RP_ACK_FROM_NETWORK -> {
                try {
                    onSmsStatusReportReceived?.invoke(sms.ref.toInt(), "3gpp", ByteArray(2))
                } catch(t: Throwable) {
                    Rlog.d(TAG, "Failed sending SMS ACK to framework", t)
                }
            }
            SmsType.RP_ERROR_FROM_NETWORK -> {
                Rlog.d(TAG, "SMS error from network")
            }
            else -> return 500
        }
        return 200
    }

    fun sendSms(
        smsSmsc: String?,
        pdu: ByteArray,
        ref: Int,
        successCb: (() -> Unit),
        failCb: (() -> Unit)
    ) {
        val decodableSmsc = try {
            PhoneNumberUtils.numberToCalledPartyBCD(smsSmsc, PhoneNumberUtils.BCD_EXTENDED_TYPE_CALLED_PARTY); true
        } catch (t:Throwable) { false }

        val smsManager =
            ctxt.getSystemService(SmsManager::class.java)!!.createForSubscriptionId(subId)
        val smscIdentity = try {
            val i = smsManager
                .javaClass.getMethod("getSmscIdentity")
                .invoke(smsManager) as Uri
            if (i.host == null) null else i
        } catch (t: Throwable) { null }
        Rlog.d(TAG, "Got smscIdentity $smscIdentity")
        // make ref up?
        val smsc =
            if (smsSmsc != null && decodableSmsc) smsSmsc
            else if (forceSmsc != null) forceSmsc
            else {
                try {
                    Rlog.d(TAG, "Got smsc $smscIdentity // host is ${smscIdentity?.host} // ${smscIdentity?.scheme} // ${smscIdentity?.path}")
                    smscIdentity!!.host!!
                } catch(t: Throwable) {
                    try {
                        Rlog.d(TAG, "getSmscIdentity failed", t)
                        val smscStr = smsManager.smscAddress
                        val smscMatchRegex = Regex("([0-9]+)")
                        Rlog.d(TAG, "Got smsc $smscStr, match ${smscMatchRegex.find(smscStr!!)}")
                        val match = smscMatchRegex.find(smscStr!!)!!
                        match.groupValues[1]
                    } catch(t: Throwable) {
                        Rlog.d(TAG, "smscAddress failed", t)
                        null
                    }
                }
            }

        // smsc
        val data = SipSmsEncodeSms(ref.toByte(), if(smsc == null) "" else "+$smsc", pdu)
        Rlog.d(TAG, "sending sms ${data.toHex()} to smsc $smsc")
        val dest =
            if(smscIdentity != null)
                "sip:$smscIdentity"
            else
                "sip:+$smsc@$realm"

        // "sip:ipsmgw.lte-lguplus.co.kr",
        val msg =
            SipRequest(
                SipMethod.MESSAGE,
                "sip:${smscIdentity ?: realm}",
                commonHeaders +
                    """
                    From: <$mySip>
                    To: <$dest>
                    P-Preferred-Identity: <$mySip>
                    P-Asserted-Identity: <$mySip>
                    Expires: 600000
                    Content-Type: application/vnd.3gpp.sms
                    Supported: sec-agree, path
                    Require: sec-agree
                    Proxy-Require: sec-agree
                    Allow: MESSAGE
                    Accept-Contact: *;+g.3gpp.smsip;require;explicit
                    Request-Disposition: no-fork
                    """.toSipHeadersMap(),
                data
            )
        setResponseCallback(
            msg.headers["call-id"]!![0],
            { resp: SipResponse ->
                if (resp.statusCode == 200 || resp.statusCode == 202) {
                    successCb()
                } else {
                    failCb()
                }
                true
            }
        )
        Rlog.d(TAG, "Sending $msg")
        synchronized(socket.gWriter()) { socket.gWriter().write(msg.toByteArray()) }
    }

    fun sendSmsAck(token: Int, ref: Int, error: Boolean): Unit {
        Rlog.d(TAG, "sending sms ack")
        val body = SipSmsEncodeAck(ref.toByte())
        val headers = smsHeadersMap.remove(token)
        if (headers == null) {
            // XXX return error?
            return
        }
        // do not send ack on error
        // Should we send an error report?
        if (error) {
            return
        }
        val msg =
            SipRequest(
                SipMethod.MESSAGE,
                headers.dest,
                commonHeaders +
                    """
                    Cseq: ${headers.cseq}
                    In-Reply-To: ${headers.callId}
                    Content-Type: application/vnd.3gpp.sms
                    Proxy-Require: sec-agree
                    Require: sec-agree
                    Allow: MESSAGE
                    Supported: path, gruu, sec-agree
                    Request-Disposition: no-fork
                    Accept-Contact: *;+g.3gpp.smsip
                    """.toSipHeadersMap(),
                body
            )
        // ignore response
        setResponseCallback(msg.headers["call-id"]!![0], { true })
        Rlog.d(TAG, "Sending $msg")
        synchronized(socket.gWriter()) { socket.gWriter().write(msg.toByteArray()) }
    }
}
