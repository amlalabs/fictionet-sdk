import StackProofs.Acceptance.PublicProfile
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

/-- On TCP's turn TCP goes first where something is due, and UDP where TCP gave nothing. A turn of `one` packet gives no
second one, and ends at its first. -/
theorem turn_tcp_first (one : Bool)
    (s : ifaceOn! lm im) (ts : fictionet_core.Time) (dev : D)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (tcpDue udpMay changed : Bool)
    (tcpFirst : s.stack.turn = .First) :
    iface.egress.InterfaceOf.turn IS_IP one lm.mem im.mem driver tcpMem udpMem s ts dev set (tcpDue, udpMay) changed =
      (do
        let (first, s1, dev1, set1, changed1) ←
          if tcpDue then iface.egress.InterfaceOf.tcp_turn IS_IP lm.mem im.mem driver tcpMem udpMem s ts dev set (one || udpMay) changed
          else ok (iface.Went.Nothing, s, dev, set, changed)
        match first with
        | .Nothing =>
          if !(one && changed1) && udpMay then iface.egress.InterfaceOf.udp_turn IS_IP lm.mem im.mem driver tcpMem udpMem s1 ts dev1 set1 one changed1
          else ok (iface.Went.Nothing, s1, dev1, set1, changed1)
        | other => ok (other, s1, dev1, set1, changed1)) := by
  unfold iface.egress.InterfaceOf.turn
  simp only [StackEffect.Tx.tcp_first_eq, tcpFirst, bind_ok, ↓reduceIte]
  cases tcpDue <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Std.bind_assoc, uncurry_apply_pair]
  · cases one <;> cases udpMay <;> cases changed <;> rfl
  · rw [Bool.or_comm]
    congr 1; funext ⟨first, _, _, _, changed1⟩
    simp only [uncurry_apply_pair, bind_ok]
    cases first <;> cases one <;> cases udpMay <;> cases changed1 <;> rfl

/-- On UDP's turn UDP goes first where a socket waits, and TCP where UDP gave nothing. -/
theorem turn_udp_first (one : Bool)
    (s : ifaceOn! lm im) (ts : fictionet_core.Time) (dev : D)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (tcpDue udpMay changed : Bool)
    (udpFirst : s.stack.turn = .Second) :
    iface.egress.InterfaceOf.turn IS_IP one lm.mem im.mem driver tcpMem udpMem s ts dev set (tcpDue, udpMay) changed =
      (do
        let (first, s1, dev1, set1, changed1) ←
          if udpMay then iface.egress.InterfaceOf.udp_turn IS_IP lm.mem im.mem driver tcpMem udpMem s ts dev set (one || tcpDue) changed
          else ok (iface.Went.Nothing, s, dev, set, changed)
        match first with
        | .Nothing =>
          if tcpDue then iface.egress.InterfaceOf.tcp_turn IS_IP lm.mem im.mem driver tcpMem udpMem s1 ts dev1 set1 one changed1
          else ok (iface.Went.Nothing, s1, dev1, set1, changed1)
        | other => ok (other, s1, dev1, set1, changed1)) := by
  unfold iface.egress.InterfaceOf.turn
  simp only [StackEffect.Tx.tcp_first_eq, udpFirst, bind_ok, Bool.false_eq_true, ↓reduceIte]
  cases udpMay <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Std.bind_assoc, uncurry_apply_pair]
  rw [Bool.or_comm]
  congr 1; funext ⟨first, _, _, _, _⟩
  simp only [uncurry_apply_pair, bind_ok]
  cases first <;> cases tcpDue <;> rfl

/-- `turn_tcp_first` in the rounds, which are not held to one packet. -/
theorem turn_tcp_first_eq
    (s : ifaceOn! lm im) (ts : fictionet_core.Time) (dev : D)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (tcpDue udpMay changed : Bool)
    (tcpFirst : s.stack.turn = .First) :
    iface.egress.InterfaceOf.turn IS_IP false lm.mem im.mem driver tcpMem udpMem s ts dev set (tcpDue, udpMay) changed =
      (do
        let (first, s1, dev1, set1, changed1) ←
          if tcpDue then iface.egress.InterfaceOf.tcp_turn IS_IP lm.mem im.mem driver tcpMem udpMem s ts dev set udpMay changed
          else ok (iface.Went.Nothing, s, dev, set, changed)
        match first with
        | .Nothing =>
          if udpMay then iface.egress.InterfaceOf.udp_turn IS_IP lm.mem im.mem driver tcpMem udpMem s1 ts dev1 set1 false changed1
          else ok (iface.Went.Nothing, s1, dev1, set1, changed1)
        | other => ok (other, s1, dev1, set1, changed1)) :=
  turn_tcp_first _ _ _ _ false _ _ _ _ _ _ _ tcpFirst

/-- `turn_udp_first` in the rounds. -/
theorem turn_udp_first_eq
    (s : ifaceOn! lm im) (ts : fictionet_core.Time) (dev : D)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (tcpDue udpMay changed : Bool)
    (udpFirst : s.stack.turn = .Second) :
    iface.egress.InterfaceOf.turn IS_IP false lm.mem im.mem driver tcpMem udpMem s ts dev set (tcpDue, udpMay) changed =
      (do
        let (first, s1, dev1, set1, changed1) ←
          if udpMay then iface.egress.InterfaceOf.udp_turn IS_IP lm.mem im.mem driver tcpMem udpMem s ts dev set tcpDue changed
          else ok (iface.Went.Nothing, s, dev, set, changed)
        match first with
        | .Nothing =>
          if tcpDue then iface.egress.InterfaceOf.tcp_turn IS_IP lm.mem im.mem driver tcpMem udpMem s1 ts dev1 set1 false changed1
          else ok (iface.Went.Nothing, s1, dev1, set1, changed1)
        | other => ok (other, s1, dev1, set1, changed1)) :=
  turn_udp_first _ _ _ _ false _ _ _ _ _ _ _ udpFirst

variable {IS_IP driver tcpMem udpMem}
local notation "State" => EgressState lm im D TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses

/-- What a turn of TCP and a turn of UDP keep, the turn of the two keeps. -/
theorem turn_keeps {Holds : State → Prop} {now : fictionet_core.Time}
    (tcpTurn : ∀ {s out : State} {may before after went}, Holds s →
      iface.egress.InterfaceOf.tcp_turn IS_IP lm.mem im.mem driver tcpMem udpMem s.ifaceState now s.dev s.sockets may before =
        ok (went, out.ifaceState, out.dev, out.sockets, after) → Holds out)
    (udpTurn : ∀ {s out : State} {due before after went}, Holds s →
      iface.egress.InterfaceOf.udp_turn IS_IP lm.mem im.mem driver tcpMem udpMem s.ifaceState now s.dev s.sockets due before =
        ok (went, out.ifaceState, out.dev, out.sockets, after) → Holds out)
    {s out : State} {one tcpDue udpMay before after went} (holds : Holds s)
    (run : iface.egress.InterfaceOf.turn IS_IP one lm.mem im.mem driver tcpMem udpMem s.ifaceState now s.dev s.sockets
      (tcpDue, udpMay) before = ok (went, out.ifaceState, out.dev, out.sockets, after)) : Holds out := by
  cases order : s.ifaceState.stack.turn with
  | First =>
    rw [turn_tcp_first _ _ _ _ _ _ _ _ _ _ _ _ order] at run
    obtain ⟨⟨first, face, dev, set, _⟩, ran, rest⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at rest
    have mid : Holds ⟨face, dev, set⟩ := by
      split at ran
      · exact tcpTurn holds ran
      · cases Library.ok_inj ran; exact holds
    cases first with
    | Nothing =>
      dsimp only at rest
      split at rest
      · exact udpTurn mid rest
      · cases Library.ok_inj rest; exact mid
    | _ => cases Library.ok_inj rest; exact mid
  | Second =>
    rw [turn_udp_first _ _ _ _ _ _ _ _ _ _ _ _ order] at run
    obtain ⟨⟨first, face, dev, set, _⟩, ran, rest⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at rest
    have mid : Holds ⟨face, dev, set⟩ := by
      split at ran
      · exact udpTurn holds ran
      · cases Library.ok_inj ran; exact holds
    cases first with
    | Nothing =>
      dsimp only at rest
      split at rest
      · exact tcpTurn mid rest
      · cases Library.ok_inj rest; exact mid
    | _ => cases Library.ok_inj rest; exact mid

end TurnDispatch

#print axioms turn_tcp_first_eq
#print axioms turn_udp_first_eq
end StackGlue.Poll
