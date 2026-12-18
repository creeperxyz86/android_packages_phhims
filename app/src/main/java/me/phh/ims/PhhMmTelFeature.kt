//SPDX-License-Identifier: GPL-2.0
package me.phh.ims

import android.os.Bundle
import android.os.Message
import android.telephony.Rlog
import android.telephony.ims.ImsCallProfile
import android.telephony.ims.ImsCallSessionListener
import android.telephony.ims.ImsReasonInfo
import android.telephony.ims.ImsStreamMediaProfile
import android.telephony.ims.feature.ImsFeature
import android.telephony.ims.stub.ImsCallSessionImplBase
import android.telephony.ims.stub.ImsMultiEndpointImplBase
import android.telephony.ims.stub.ImsRegistrationImplBase.REGISTRATION_TECH_LTE
import android.telephony.ims.stub.ImsSmsImplBase
import android.telephony.ims.stub.ImsUtImplBase
import me.phh.sip.SipHandler
import me.phh.sip.randomBytes
import me.phh.sip.toHex
import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.atomic.AtomicBoolean

// frameworks/base/telephony/java/android/telephony/ims/feature/MmTelFeature.java
// We extend it through java once because kotlin cannot override
// changeEnabledCapabilities that has a protected (CapabilityCallbackProxy)
// argument. See this stackoverflow link for why we cannot do it directly:
// https://stackoverflow.com/questions/49284094/inheritance-from-java-class-with-a-public-method-accepting-a-protected-class-in/49287402#49287402
class PhhMmTelFeature(val slotId: Int) : PhhMmTelFeatureProtected(slotId) {
    companion object {
        private const val TAG = "PHH MmTelFeature"
    }

    val imsSms = PhhImsSms(slotId)
    lateinit var sipHandler: SipHandler
    private val callSessions = ConcurrentHashMap<String, ManagedCallSession>()

    private inner class ManagedCallSession(
        val isIncoming: Boolean,
        var profile: ImsCallProfile,
        var sipCallId: String = randomBytes(12).toHex(),
    ) : ImsCallSessionImplBase() {
        @Volatile var mState: Int = State.IDLE
        @Volatile var mListener: ImsCallSessionListener? = null
        private val terminated = AtomicBoolean(false)
        @Volatile private var pendingTermination: Pair<ImsReasonInfo, Boolean>? = null

        override fun getCallProfile(): ImsCallProfile = profile
        override fun getLocalCallProfile(): ImsCallProfile = profile
        override fun getRemoteCallProfile(): ImsCallProfile = profile
        override fun getCallId(): String = sipCallId
        override fun getState(): Int = mState
        override fun isInCall(): Boolean = mState == State.ESTABLISHED

        override fun getProperty(name: String): String {
            Rlog.d(TAG, "ImsCallSession.getProperty $name")
            return ""
        }

        override fun setListener(listener: ImsCallSessionListener) {
            Rlog.d(TAG, "Setting CallListener for $sipCallId to $listener")
            mListener = listener
            val pending = pendingTermination
            if (pending != null) {
                val (reason, startFailed) = pending
                if (startFailed) {
                    listener.callSessionInitiatingFailed(reason)
                } else {
                    listener.callSessionTerminated(reason)
                }
            }
        }

        override fun close() {
            Rlog.d(TAG, "Closing call $sipCallId")
            callSessions.remove(sipCallId, this)
        }

        override fun start(callee: String, profile: ImsCallProfile) {
            Rlog.d(TAG, "Starting call with $callee profile $profile")
            this.profile = profile
            mState = State.INITIATED
            sipCallId = sipHandler.call(callee)
            callSessions[sipCallId] = this
            mListener?.callSessionInitiating(profile)
        }

        override fun accept(callType: Int, profile: ImsStreamMediaProfile) {
            Rlog.d(TAG, "Accepting call $sipCallId with profile $profile")
            sipHandler.acceptCall(sipCallId)
            mState = State.ESTABLISHED
            mListener?.callSessionInitiated(this.profile)
        }

        override fun deflect(deflectNumber: String?) {
            Rlog.d(TAG, "Deflecting call $sipCallId to $deflectNumber")
        }

        override fun reject(reason: Int) {
            Rlog.d(TAG, "Rejecting call $sipCallId reason=$reason")
            callSessions.remove(sipCallId, this)
            sipHandler.rejectCall(sipCallId)
            notifyTerminated(ImsReasonInfo(ImsReasonInfo.CODE_USER_DECLINE, 0, "Rejected"))
        }

        override fun terminate(reason: Int) {
            Rlog.d(TAG, "Terminating call $sipCallId reason=$reason")
            callSessions.remove(sipCallId, this)
            sipHandler.terminateCall(sipCallId)
            notifyTerminated(ImsReasonInfo(ImsReasonInfo.CODE_USER_TERMINATED, 0, "Terminated"))
        }

        fun notifyProgressing() {
            if (mState < State.ESTABLISHED) {
                mState = State.NEGOTIATING
                mListener?.callSessionProgressing(profile.mediaProfile)
            }
        }

        fun notifyConnected() {
            if (mState != State.TERMINATED) {
                mState = State.ESTABLISHED
                mListener?.callSessionInitiated(profile)
            }
        }

        fun notifyTerminated(reason: ImsReasonInfo, startFailed: Boolean = false) {
            if (terminated.compareAndSet(false, true)) {
                val failInit = startFailed && !isIncoming && mState < State.ESTABLISHED
                mState = State.TERMINATED
                callSessions.remove(sipCallId, this)
                val listener = mListener
                if (listener != null) {
                    if (failInit) {
                        listener.callSessionInitiatingFailed(reason)
                    } else {
                        listener.callSessionTerminated(reason)
                    }
                } else {
                    pendingTermination = reason to failInit
                }
            }
        }
    }

    override fun createCallProfile(callSessionType: Int, callType: Int): ImsCallProfile {
        Rlog.d(TAG, "$slotId createCallProfile $callSessionType $callType")
        // check why not called
        // figure out RilHolder.INSTANCE.getRadios(mSlotId).setImsCfg ? Probably only required
        // if we leave ims to the radio...
        return ImsCallProfile(callSessionType, callType)
    }
    override fun createCallSession(profile: ImsCallProfile): ImsCallSessionImplBase {
        Rlog.d(TAG, "$slotId createCallSession")
        return ManagedCallSession(isIncoming = false, profile = profile)
    }

    fun getInstance(slotId: Int): PhhMmTelFeature {
        Rlog.d(TAG, "$slotId getInstance")
        return PhhMmTelFeature(slotId)
    }

    override fun getFeatureState(): Int {
        Rlog.d(TAG, "$slotId getFeatureState")
        // always ready for now... Also STATE_INITIALIZING, STATE_UNAVAILABLE
        return ImsFeature.STATE_READY
    }

    override fun getMultiEndpoint(): ImsMultiEndpointImplBase {
        Rlog.d(TAG, "$slotId getMultiEndpoint")
        return ImsMultiEndpointImplBase()
    }

    override fun getSmsImplementation(): ImsSmsImplBase {
        Rlog.d(TAG, "$slotId getSmsImplementation")
        return imsSms
    }

    override fun getUt(): ImsUtImplBase {
        Rlog.d(TAG, "$slotId getUt")
        return ImsUtImplBase()
    }

    override fun onFeatureReady() {
        Rlog.d(TAG, "$slotId onFeatureReady")
        if(this::sipHandler.isInitialized) return

        // call onRegistering first then
        // register SIP here and call onRegistered after .. register.
        val imsService = PhhImsService.Companion.instance!!
        sipHandler = SipHandler(imsService)
        sipHandler.imsFailureCallback = { imsService.getRegistration(slotId).onDeregistered(null) }
        sipHandler.imsReadyCallback = {
            imsService.getRegistration(slotId).onRegistered(REGISTRATION_TECH_LTE)
        }
        imsSms.sipHandler = sipHandler
        sipHandler.onSmsReceived = imsSms::onSmsReceived
        sipHandler.onSmsStatusReportReceived = imsSms::onSmsStatusReportReceived

        sipHandler.onIncomingCall = { _: Object, from: String, extras: Map<String, String> ->
            val callProfile = ImsCallProfile(
                ImsCallProfile.SERVICE_TYPE_NORMAL,
                ImsCallProfile.CALL_TYPE_VOICE,
                Bundle(),
                ImsStreamMediaProfile(
                    ImsStreamMediaProfile.AUDIO_QUALITY_EVS_FB,
                    ImsStreamMediaProfile.DIRECTION_SEND_RECEIVE,
                    ImsStreamMediaProfile.VIDEO_QUALITY_NONE,
                    ImsStreamMediaProfile.DIRECTION_INACTIVE,
                    ImsStreamMediaProfile.RTT_MODE_DISABLED,
                )
            )

            callProfile.setCallExtra(ImsCallProfile.EXTRA_OI, from)
            callProfile.setCallExtra(ImsCallProfile.EXTRA_DISPLAY_TEXT, from)
            val sipCallId = extras["call-id"]!!
            val session = ManagedCallSession(
                isIncoming = true,
                profile = callProfile,
                sipCallId = sipCallId,
            )
            callSessions[sipCallId] = session
            notifyIncomingCall(session, Bundle())
        }
        sipHandler.onCallProgressing = { callId: String ->
            callSessions[callId]?.notifyProgressing()
        }
        sipHandler.onCallConnected = { callId: String ->
            callSessions[callId]?.notifyConnected()
        }
        sipHandler.onCancelledCall = { _: Object, _: String, map: Map<String, String> ->
            val callId = map["call-id"]
            val statusCode = map["statusCode"]?.toIntOrNull() ?: -1
            Rlog.d(TAG, "Cancelling call callId=$callId statusCode=$statusCode")
            val session = if (callId != null) callSessions.remove(callId) else null
            val reason = if (statusCode >= 400) {
                val statusMessage = map["statusString"] ?: "Rejected"
                ImsReasonInfo(ImsReasonInfo.CODE_NETWORK_REJECT, statusCode, statusMessage)
            } else {
                ImsReasonInfo(ImsReasonInfo.CODE_USER_TERMINATED_BY_REMOTE, 0, "Remote terminated")
            }
            if (session != null) {
                session.notifyTerminated(reason, startFailed = statusCode >= 400)
            } else {
                // Fallback if no call-id matched
                for ((id, s) in callSessions.entries.toList()) {
                    callSessions.remove(id, s)
                    s.notifyTerminated(reason, startFailed = statusCode >= 400)
                }
            }
        }

        imsService.getRegistration(slotId).onRegistering(REGISTRATION_TECH_LTE)
        sipHandler.getVolteNetwork()
    }

    override fun onFeatureRemoved() {
        Rlog.d(TAG, "$slotId onFeatureRemoved")
    }

    // ints are @MmTelCapabilities.MmTelCapability and @ImsRegistrationImplBase.ImsRegistrationTech
    override fun queryCapabilityConfiguration(capability: Int, radioTech: Int): Boolean {
        Rlog.d(TAG, "$slotId queryCapabilityConfiguration $capability $radioTech")
        return capability == MmTelCapabilities.CAPABILITY_TYPE_SMS || capability == MmTelCapabilities.CAPABILITY_TYPE_VOICE
    }

    override fun setUiTtyMode(mode: Int, onCompleteMessage: Message?) {
        Rlog.d(TAG, "$slotId setUiTtyMode $onCompleteMessage")
    }

    override fun shouldProcessCall(numbers: Array<out String>): Int {
        Rlog.d(TAG, "Should process call? ${numbers.toList()}")
        return PROCESS_CALL_IMS
    }
}
