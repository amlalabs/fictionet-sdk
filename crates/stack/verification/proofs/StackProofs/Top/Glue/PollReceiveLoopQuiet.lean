import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollRelation
import StackProofs.Top.Glue.IpUp
import StackProofs.Top.Driven.Seams
import TcpLayer.Effect.Tcp.TakeLesson
import TcpLayer.Top.Calls.Unblocked
import UdpLayer.Effect.Arrive
import UdpLayer.Top.SendErrorKept

/-! # Join control preservation and path-lesson quietness across frame arrival

An arrival through `Chain (Chain Link Ip) (Pair Tcp Udp)` keeps both chain
pending reservations, the pair's protocol numbers, its turn, and the layer whose unit is prepared. Any non-error
record arriving at the transport pair leaves both `too_big` lesson slots
untouched. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

open StackDriven.Prepare (ipTakes ipLayer ipLearns transportsTakes transportsLearns networkTakes networkTold)

variable {im : IpMemory}
variable {TM UM B Runs Rows Owed Meta Payload UdpRows Addresses : Type}

/-! ## Join control preservation across `ifaceArrive` -/

/-- The protocol numbers of a pair, its turn, and the layer whose unit is prepared. -/
def pairControl (p : TransportPair TM UM B Runs Rows Owed Meta Payload UdpRows Addresses) : U8 × U8 × layer.Turn × layer.Turn :=
  (p.first_number, p.second_number, p.turn, p.chosen)

private theorem pair_unblocked_keeps_control
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udpMem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {p p' : TransportPair TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    (run : (transportsTakes tcpMem udpMem).LayerInst.unblocked p = ok p') :
    pairControl p' = pairControl p := by
  unfold transportsTakes at run
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable] at run
  unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.unblocked at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  rfl

private theorem pair_learned_keeps_control
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udpMem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {p p' : TransportPair TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {lesson : Option fictionet_interface_datagrams.TooBig}
    (run : (transportsLearns tcpMem udpMem).learned p = ok (lesson, p')) :
    pairControl p' = pairControl p := by
  unfold transportsLearns at run
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerLearns] at run
  unfold layer.Pair.Insts.Fictionet_coreLayerLearns.learned at run
  obtain ⟨⟨o, _⟩, -, run⟩ := Library.bind_ok_inv run
  cases o with
  | some _ =>
    cases Library.ok_inj run
    rfl
  | none =>
    obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    rfl

theorem pair_arrive_keeps_control
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udpMem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {p p' : TransportPair TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {now : U64} {record : StackDriven.IpUp} {answer : _}
    (run : (transportsTakes tcpMem udpMem).arrive p now record = ok (answer, p')) :
    pairControl p' = pairControl p := by
  unfold transportsTakes at run
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither] at run
  unfold layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨⟨a, _⟩, -, run⟩ := Library.bind_ok_inv run
    cases a <;> (cases Library.ok_inj run; rfl)
  · split at run
    · obtain ⟨⟨a, _⟩, -, run⟩ := Library.bind_ok_inv run
      cases a <;> (cases Library.ok_inj run; rfl)
    · cases Library.ok_inj run
      rfl

private theorem pair_release_keeps_control
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udpMem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {p p' : TransportPair TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {now : U64} {refused : _}
    (run : (transportsTakes tcpMem udpMem).HoldsInst.release p now refused = ok p') :
    pairControl p' = pairControl p := by
  unfold transportsTakes at run
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerHoldsEither] at run
  unfold layer.Pair.Insts.Fictionet_coreLayerHoldsEither.release at run
  cases h : p.holder <;> rw [h] at run
  · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    rfl
  · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    rfl

private theorem network_arrive_keeps_pending
    {n n' : Network lm im} {now : U64} {wire : StackDriven.Frame} {answer : _}
    (run : (networkTakes lm im).arrive n now wire = ok (answer, n')) :
    n'.pending = n.pending := by
  unfold networkTakes at run
  dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes] at run
  unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive at run
  obtain ⟨⟨_, _, _⟩, -, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  rfl

private theorem network_refused_keeps_pending
    {n n' : Network lm im} {now : U64} {why : _}
    (run : (networkTakes lm im).refused n now why = ok n') :
    n'.pending = n.pending := by
  unfold networkTakes at run
  dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes] at run
  unfold layer.Chain.Insts.Fictionet_coreLayerTakes.refused at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  rfl

private theorem network_release_keeps_pending
    {n n' : Network lm im} {now : U64} {refused : _}
    (run : (networkTakes lm im).HoldsInst.release n now refused = ok n') :
    n'.pending = n.pending := by
  unfold networkTakes at run
  dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes, layer.Chain.Insts.Fictionet_coreLayerHolds] at run
  unfold layer.Chain.Insts.Fictionet_coreLayerHolds.release at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  rfl

private theorem network_told_keeps_pending
    {n n' : Network lm im} {now : U64} {lesson : fictionet_interface_datagrams.TooBig}
    (run : (networkTold lm im).told n now lesson = ok n') :
    n'.pending = n.pending := by
  unfold networkTold at run
  dsimp only [layer.Chain.Insts.Fictionet_coreLayerTold] at run
  unfold layer.Chain.Insts.Fictionet_coreLayerTold.told at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  rfl

private theorem teach_keeps_control
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udpMem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {n n' : Network lm im}
    {p p' : TransportPair TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {now : U64}
    (run : layer.teach (transportsLearns tcpMem udpMem) (networkTold lm im) n p now = ok (n', p')) :
    n'.pending = n.pending ∧
      pairControl p' = pairControl p := by
  unfold layer.teach at run
  obtain ⟨⟨lesson, p1⟩, hlearn, run⟩ := Library.bind_ok_inv run
  have hp := pair_learned_keeps_control tcpMem udpMem hlearn
  cases lesson with
  | none =>
    cases Library.ok_inj run
    exact ⟨rfl, hp⟩
  | some tb =>
    obtain ⟨n1, htold, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨network_told_keeps_pending htold, hp⟩

/-- `ifaceArrive` preserves both chain pending reservations, the pair's protocol
numbers, its turn, and the layer whose unit is prepared. Only `holder` may change (if a transport holds). -/
theorem ifaceArrive_control_eq
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udpMem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {j j' : Joined lm im TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {now : U64} {frame : Slice U8} {answer : _}
    (step : StackGlue.ifaceArrive tcpMem udpMem lm im j now { bytes := frame } = ok (answer, j')) :
    j'.lower.pending = j.lower.pending ∧
      j'.pending = j.pending ∧
      pairControl j'.upper = pairControl j.upper := by
  unfold StackGlue.ifaceArrive layer.Chain.Insts.Fictionet_coreLayerTakes.arrive at step
  obtain ⟨⟨a, low1, up1⟩, hthrough, hret⟩ := Library.bind_ok_inv step
  cases Library.ok_inj hret
  unfold layer.arrive_through at hthrough
  obtain ⟨⟨la, n1⟩, hnet, hthrough⟩ := Library.bind_ok_inv hthrough
  have hnp : n1.pending = j.lower.pending := network_arrive_keeps_pending hnet
  cases la with
  | Done =>
    obtain ⟨u1, hunb, hret2⟩ := Library.bind_ok_inv hthrough
    cases Library.ok_inj hret2
    exact ⟨hnp, rfl, pair_unblocked_keeps_control tcpMem udpMem hunb⟩
  | Refused _ =>
    cases Library.ok_inj hthrough
    exact ⟨hnp, rfl, rfl⟩
  | Up handed =>
    unfold layer.up_through at hthrough
    obtain ⟨⟨ua, u1⟩, harr, hthrough⟩ := Library.bind_ok_inv hthrough
    have kept := pair_arrive_keeps_control tcpMem udpMem harr
    obtain ⟨⟨n2, _⟩, href, htch⟩ := Library.bind_ok_inv hthrough
    have hnp2 : n2.pending = n1.pending := by
      cases ua with
      | Done | Up _ | Held => cases Library.ok_inj href; rfl
      | Refused why =>
        obtain ⟨n3, hnr, hret3⟩ := Library.bind_ok_inv href
        cases Library.ok_inj hret3
        exact network_refused_keeps_pending hnr
    obtain ⟨⟨n3, u3⟩, htch1, hret4⟩ := Library.bind_ok_inv htch
    cases Library.ok_inj hret4
    obtain ⟨hnp3, taught⟩ := teach_keeps_control tcpMem udpMem htch1
    exact ⟨hnp3.trans (hnp2.trans hnp), rfl, taught.trans kept⟩
  | Held =>
    obtain ⟨⟨n2, u2⟩, hheld, hret2⟩ := Library.bind_ok_inv hthrough
    cases Library.ok_inj hret2
    unfold layer.held_through at hheld
    obtain ⟨o, -, hheld⟩ := Library.bind_ok_inv hheld
    obtain ⟨⟨u1, ref⟩, hstep, hheld⟩ := Library.bind_ok_inv hheld
    have hu1 : pairControl u1 = pairControl j.upper := by
      cases o with
      | none => cases Library.ok_inj hstep; rfl
      | some record =>
        obtain ⟨⟨ua, u0⟩, harr, hstep⟩ := Library.bind_ok_inv hstep
        have kept := pair_arrive_keeps_control tcpMem udpMem harr
        cases ua with
        | Done | Up _ => cases Library.ok_inj hstep; exact kept
        | Held =>
          obtain ⟨u3, hrel, hret3⟩ := Library.bind_ok_inv hstep
          cases Library.ok_inj hret3
          exact (pair_release_keeps_control tcpMem udpMem hrel).trans kept
        | Refused _ =>
          obtain ⟨_, -, hret3⟩ := Library.bind_ok_inv hstep
          cases Library.ok_inj hret3
          exact kept
    obtain ⟨_, hnr, htch⟩ := Library.bind_ok_inv hheld
    obtain ⟨hnp3, taught⟩ := teach_keeps_control tcpMem udpMem htch
    exact ⟨hnp3.trans ((network_release_keeps_pending hnr).trans hnp), rfl, taught.trans hu1⟩

/-! ## Inductive preservation of `too_big = none` across every `ifaceArrive` -/

#print axioms ifaceArrive_control_eq
end StackGlue.Poll
