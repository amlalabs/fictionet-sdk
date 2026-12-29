import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollNetTraceSettingCalls

/-! # What a step shows in which UDP alone took the interface's settings -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack
open UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The logs of the models say what the step showed. -/
theorem SettingsCopied.of_logged {stack : stackOn! p.link p.R p.MB} {before : p.State} {m next : PublicModel p} {seen : List (PublicObservation p)}
    {run : List RetainedUdpEvent} {log : PublicUdpLog} (follows : m.Follows seen next)
    (alone : PublicTransportsLogged m next [] [] run log)
    (shown : SlowSyncRun stack before.sockets.udp.udp.size4_max before.sockets.udp.udp.size6_max run)
    (silent : UdpSilentLog log) : SettingsCopied stack before m next seen := by
  have link := follows.linkLog
  have ip := follows.ipLog
  have udp := follows.udpRun
  have udpLog := follows.udpLog
  have tcpLog := follows.tcpLog
  have tcp := follows.tcpEvents
  rw [alone.link] at link; rw [alone.ip] at ip; rw [alone.udp] at udp; rw [alone.tcp] at tcp
  rw [alone.tcpLog] at tcpLog; rw [alone.udpLog] at udpLog
  obtain rfl := List.append_cancel_left udp
  obtain rfl := List.append_cancel_left udpLog
  exact ⟨alone.tcpLog.trans (List.append_nil _), List.self_eq_append_right.mp link, List.self_eq_append_right.mp ip,
    (List.append_cancel_left tcpLog).symm, (List.append_cancel_left tcp).symm, shown, silent⟩

#print axioms SettingsCopied.of_logged

end StackGlue.Poll
