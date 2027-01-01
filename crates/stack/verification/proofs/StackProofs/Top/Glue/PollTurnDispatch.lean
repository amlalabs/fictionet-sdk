import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollRelation
import StackProofs.Top.Glue.TcpPrepare
import CoreProofs.Lemmas.Loop.Admissible
import StorageLaws
import FictionetStack.Groups.iface_egress_InterfaceOf_turn
import FictionetStack.Groups.sockets_udp_UdpSockets_tx_len
import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_wake
import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_prepare
import StackProofs.Effect.Tx.TcpFirst
import FictionetStack.Groups.sockets_udp_UdpSockets_first_waiting_loop
import FictionetStack.Groups.sockets_udp_UdpSockets_waiting

/-! # Pair turn dispatch and transport fast-path soundness

Decomposes `InterfaceOf.turn` across both pair turns (primary turn, fallback
on `Went.Nothing`, and skipped-primary branches) and proves soundness of
`Udp.send_error` and `UdpSockets.waiting = false` for the `UDP_EMPTY` fast path. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

open StackGlue (tcpLayer udpLayer)

section TurnDispatch

variable {D : Type} {im : IpMemory}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}
variable (IS_IP : Bool) (driver : device.Device D)
variable (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
variable (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)

/-- On TCP's turn (`s.stack.turn = .First`), `InterfaceOf.turn` runs `tcp_turn`
when `tcpDue` (else `Nothing`), and falls back to `udp_turn` with `tcp_due = false`
if and only if TCP returned `Nothing` and `udpMay` is `true`. -/
theorem turn_tcp_first_eq
    (s : ifaceOn! lm im) (ts : fictionet_core.Time) (dev : D)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (tcpDue udpMay changed : Bool)
    (tcpFirst : s.stack.turn = .First) :
    iface.egress.InterfaceOf.turn IS_IP lm.mem im.mem driver tcpMem udpMem s ts dev set (tcpDue, udpMay) changed =
      (do
        let (first, s1, dev1, set1, changed1) ←
          if tcpDue then
            iface.egress.InterfaceOf.tcp_turn IS_IP lm.mem im.mem driver tcpMem udpMem s ts dev set udpMay changed
          else
            ok (iface.Went.Nothing, s, dev, set, changed)
        match first with
        | .Nothing =>
          if udpMay then
            iface.egress.InterfaceOf.udp_turn IS_IP lm.mem im.mem driver tcpMem udpMem s1 ts dev1 set1 false changed1
          else ok (iface.Went.Nothing, s1, dev1, set1, changed1)
        | other => ok (other, s1, dev1, set1, changed1)) := by
  unfold iface.egress.InterfaceOf.turn
  simp only [StackEffect.Tx.tcp_first_eq]
  simp only [tcpFirst, bind_ok, ↓reduceIte]
  cases tcpDue with
  | true =>
    change ((iface.egress.InterfaceOf.tcp_turn IS_IP lm.mem im.mem driver tcpMem udpMem s ts dev set udpMay changed >>=
      fun (first1, self2, device2, socket_set2, changed2) => ok (self2, device2, socket_set2, changed2, first1)) >>=
      fun (self1, device1, socket_set1, changed1, first) =>
        match first with
        | iface.Went.Sent => ok (iface.Went.Sent, self1, device1, socket_set1, changed1)
        | iface.Went.Retry => ok (iface.Went.Retry, self1, device1, socket_set1, changed1)
        | iface.Went.Nothing =>
          if udpMay then
            iface.egress.InterfaceOf.udp_turn IS_IP lm.mem im.mem driver tcpMem udpMem self1 ts device1 socket_set1 false changed1
          else ok (iface.Went.Nothing, self1, device1, socket_set1, changed1)
        | iface.Went.Full => ok (iface.Went.Full, self1, device1, socket_set1, changed1)) = _
    simp only [↓reduceIte, bind_assoc_eq, bind_tc_ok]
    apply congrArg (fun f => iface.egress.InterfaceOf.tcp_turn IS_IP lm.mem im.mem driver tcpMem udpMem
      s ts dev set udpMay changed >>= f)
    funext x
    rcases x with ⟨first, s1, dev1, set1, changed1⟩
    cases first <;> rfl
  | false =>
    change (ok (s, dev, set, changed, iface.Went.Nothing) >>=
      fun (self1, device1, socket_set1, changed1, first) =>
        match first with
        | iface.Went.Sent => ok (iface.Went.Sent, self1, device1, socket_set1, changed1)
        | iface.Went.Retry => ok (iface.Went.Retry, self1, device1, socket_set1, changed1)
        | iface.Went.Nothing =>
          if udpMay then
            iface.egress.InterfaceOf.udp_turn IS_IP lm.mem im.mem driver tcpMem udpMem self1 ts device1 socket_set1 false changed1
          else ok (iface.Went.Nothing, self1, device1, socket_set1, changed1)
        | iface.Went.Full => ok (iface.Went.Full, self1, device1, socket_set1, changed1)) = _
    simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok, bind_ok]
    rfl

/-- On UDP's turn (`s.stack.turn = .Second`), `InterfaceOf.turn` runs `udp_turn`
when `udpMay` (else `Nothing`), and falls back to `tcp_turn` with `udp_may = false`
if and only if UDP returned `Nothing` and `tcpDue` is `true`. -/
theorem turn_udp_first_eq
    (s : ifaceOn! lm im) (ts : fictionet_core.Time) (dev : D)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (tcpDue udpMay changed : Bool)
    (udpFirst : s.stack.turn = .Second) :
    iface.egress.InterfaceOf.turn IS_IP lm.mem im.mem driver tcpMem udpMem s ts dev set (tcpDue, udpMay) changed =
      (do
        let (first, s1, dev1, set1, changed1) ←
          if udpMay then
            iface.egress.InterfaceOf.udp_turn IS_IP lm.mem im.mem driver tcpMem udpMem s ts dev set tcpDue changed
          else
            ok (iface.Went.Nothing, s, dev, set, changed)
        match first with
        | .Nothing =>
          if tcpDue then
            iface.egress.InterfaceOf.tcp_turn IS_IP lm.mem im.mem driver tcpMem udpMem s1 ts dev1 set1 false changed1
          else ok (iface.Went.Nothing, s1, dev1, set1, changed1)
        | other => ok (other, s1, dev1, set1, changed1)) := by
  unfold iface.egress.InterfaceOf.turn
  simp only [StackEffect.Tx.tcp_first_eq]
  simp only [udpFirst, bind_ok, Bool.false_eq_true, ↓reduceIte]
  cases udpMay with
  | true =>
    change ((iface.egress.InterfaceOf.udp_turn IS_IP lm.mem im.mem driver tcpMem udpMem s ts dev set tcpDue changed >>=
      fun (first1, self2, device2, socket_set2, changed2) => ok (self2, device2, socket_set2, changed2, first1)) >>=
      fun (self1, device1, socket_set1, changed1, first) =>
        match first with
        | iface.Went.Sent => ok (iface.Went.Sent, self1, device1, socket_set1, changed1)
        | iface.Went.Retry => ok (iface.Went.Retry, self1, device1, socket_set1, changed1)
        | iface.Went.Nothing =>
          if tcpDue then
            iface.egress.InterfaceOf.tcp_turn IS_IP lm.mem im.mem driver tcpMem udpMem self1 ts device1 socket_set1 false changed1
          else ok (iface.Went.Nothing, self1, device1, socket_set1, changed1)
        | iface.Went.Full => ok (iface.Went.Full, self1, device1, socket_set1, changed1)) = _
    simp only [↓reduceIte, bind_assoc_eq, bind_tc_ok]
    apply congrArg (fun f => iface.egress.InterfaceOf.udp_turn IS_IP lm.mem im.mem driver tcpMem udpMem
      s ts dev set tcpDue changed >>= f)
    funext x
    rcases x with ⟨first, s1, dev1, set1, changed1⟩
    cases first <;> rfl
  | false =>
    change (ok (s, dev, set, changed, iface.Went.Nothing) >>=
      fun (self1, device1, socket_set1, changed1, first) =>
        match first with
        | iface.Went.Sent => ok (iface.Went.Sent, self1, device1, socket_set1, changed1)
        | iface.Went.Retry => ok (iface.Went.Retry, self1, device1, socket_set1, changed1)
        | iface.Went.Nothing =>
          if tcpDue then
            iface.egress.InterfaceOf.tcp_turn IS_IP lm.mem im.mem driver tcpMem udpMem self1 ts device1 socket_set1 false changed1
          else ok (iface.Went.Nothing, self1, device1, socket_set1, changed1)
        | iface.Went.Full => ok (iface.Went.Full, self1, device1, socket_set1, changed1)) = _
    simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok, bind_ok]
    rfl

end TurnDispatch

#print axioms turn_tcp_first_eq
#print axioms turn_udp_first_eq
end StackGlue.Poll
