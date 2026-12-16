import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressTurns
import StackProofs.Top.Glue.PollRankUdpFrame

/-! TCP egress steps leave the entire UDP socket wrapper unchanged, so their
indexed wildcard histories are identical at native return. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp : Bool} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- The actual TCP-step UDP frame preserves the tracker, the pending-refusal
stage and all three histories using an empty extension. -/
theorem coldWildcardMany_tcp_step_udp_frame
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {went : iface.Went} {history : ColdWildcardEgressHistory}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set =
      ok (went, s', dev', set'))
    (initial : history.At udp c₀ facts₀ n set) :
    history.Reaches udp c₀ facts₀ n set' := by
  have sameUdp := (tcp_step_keeps_udp isIp driver tcp udp step).1
  have actual : history.At udp c₀ facts₀ n set' := by
    unfold ColdWildcardEgressHistory.At at *
    rw [sameUdp]
    exact initial
  exact ColdWildcardEgressHistory.reaches_self actual

/-- The transport turn proof needs a correspondence law only for actual UDP
steps once the TCP frame is discharged. -/
theorem ColdWildcardEgressTransportLaws.ofUdpStep
    (udpStep : ∀ {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
      {went : iface.Went} {history : ColdWildcardEgressHistory},
      iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set =
        ok (went, s', dev', set') →
      history.At udp c₀ facts₀ n set →
      history.Reaches udp c₀ facts₀ n set') :
    ColdWildcardEgressTransportLaws (R := R) (MB := MB) driver now tcp udp isIp c₀ facts₀ n where
  tcpStep := by
    intro s s' dev dev' set set' went history step initial
    exact coldWildcardMany_tcp_step_udp_frame step initial
  udpStep := udpStep

#print axioms coldWildcardMany_tcp_step_udp_frame
#print axioms ColdWildcardEgressTransportLaws.ofUdpStep

end StackGlue.Poll
