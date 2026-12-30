import StackProofs.Top.Glue.InsideSockets
import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Top.Glue.PollUdpTurn

/-! # What a transport's turn keeps of the other transport

The other transport's table changes only by what the sockets hear of the packets that stay inside. -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
variable {driver : device.Device D} {isIp : Bool} {s s' : ifaceOn! lm im} {now : time.Instant} {dev dev' : D}
  {went : iface.Went} {changed changed' : Bool}

/-- What the sockets keep of UDP's table whatever they hear, a turn of TCP keeps. -/
theorem tcp_turn_keeps_udp {Kept : sockets.udp.UdpSockets UM UE U P Rows Addr → Prop}
    (hears : ∀ {tick a b}, ReceiveUpperRun (socketUpper tcp udp) tick a b → Kept a.udp → Kept b.udp) {udpMay : Bool}
    (turn : iface.egress.InterfaceOf.tcp_turn isIp lm.mem im.mem driver tcp udp s now dev ss udpMay changed =
      ok (went, s', dev', after, changed')) (held : Kept ss.udp) : Kept after.udp := by
  obtain ⟨_, _, _, run, -, rfl, -⟩ := tcp_turn_to_run turn
  clear turn
  generalize false = sent at run
  induction run with
  | stop _ step | sentIdle step | sentYieldWake step | sentYield step =>
    obtain ⟨_, heard⟩ := tcp_step_sockets step
    have kept := hears heard held
    exact kept
  | sentMoreWake step _ _ _ _ _ ih | sentMore step _ _ _ ih =>
    obtain ⟨_, heard⟩ := tcp_step_sockets step
    have kept := hears heard held
    exact ih kept

/-- What the sockets keep of TCP's table whatever they hear, a turn of UDP keeps. -/
theorem udp_turn_keeps_tcp {Kept : sockets.tcp.TcpSockets TM TE B G C O → Prop}
    (hears : ∀ {tick a b}, ReceiveUpperRun (socketUpper tcp udp) tick a b → Kept a.tcp → Kept b.tcp) {tcpDue : Bool}
    (turn : iface.egress.InterfaceOf.udp_turn isIp lm.mem im.mem driver tcp udp s now dev ss tcpDue changed =
      ok (went, s', dev', after, changed')) (held : Kept ss.tcp) : Kept after.tcp := by
  obtain ⟨_, run, -⟩ := udp_turn_to_run turn
  clear turn
  generalize false = sent at run
  induction run with
  | stop _ step | sentYield step =>
    obtain ⟨_, heard⟩ := udp_step_sockets step
    have kept := hears heard held
    exact kept
  | sentMore step _ _ ih =>
    obtain ⟨_, heard⟩ := udp_step_sockets step
    have kept := hears heard held
    exact ih kept

end StackGlue.Poll
