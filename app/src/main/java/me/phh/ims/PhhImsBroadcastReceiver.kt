//SPDX-License-Identifier: GPL-2.0
package me.phh.ims

import android.content.BroadcastReceiver
import android.content.Context
import android.content.Intent
import android.telephony.Rlog
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.launch

class PhhImsBroadcastReceiver : BroadcastReceiver() {
    companion object {
        private const val TAG = "PHH ImsBroadcastReceiver"
    }

    val ALARM_PERIODIC_REGISTER = "me.phh.ims.ALARM_PERIODIC_REGISTER"
    val ALARM_KEEPALIVE = "me.phh.ims.ALARM_KEEPALIVE"

    override fun onReceive(ctxt: Context, intent: Intent) {
        Rlog.d(TAG, "Alarm fired with ${intent.action}")
        val imsService = PhhImsService.Companion.instance ?: return
        if (intent.action == ALARM_PERIODIC_REGISTER) {
            // rearm alarm
            imsService.armPeriodicRegisterAlarm()
            val pendingResult = goAsync()
            CoroutineScope(Dispatchers.IO).launch {
                try {
                    imsService.mmTelFeature?.sipHandler?.reRegisterOrReconnect()
                } finally {
                    pendingResult.finish()
                }
            }
            return
        }
        if (intent.action == ALARM_KEEPALIVE) {
            imsService.armKeepAliveAlarm()
            val pendingResult = goAsync()
            CoroutineScope(Dispatchers.IO).launch {
                try {
                    imsService.mmTelFeature?.sipHandler?.sendKeepAliveOrReconnect()
                } finally {
                    pendingResult.finish()
                }
            }
            return
        }
    }
}
