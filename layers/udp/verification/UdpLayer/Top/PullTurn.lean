import UdpLayer.Step.Pull

/-! # A quiet pull keeps the turn

A UDP pull that hands nothing up leaves the turn where it was. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerRfc

set_option autoImplicit false

namespace UdpLayerTop

variable {X U P D A : Type}

variable (mem : memory.Memory X U P D A)

private theorem quiet_unsendable_turn {c : Cfg} {n i : Usize} {q : Udp.Host.Run} {ups : List Up'} {now : U64}
    {u chosen next : Udp X U P D A} (sel : SelectSenderOut mem c u q ups n now chosen (some i)) {p : layer.Pulled Ab}
    (run : UnsendableRun mem chosen i p next) (silent : p = .Nothing) : next.turn = u.turn := by
  cases run with
  | empty _ => exact sel.turn
  | checked _ drop _ =>
    cases drop with
    | kept => exact sel.turn
    | dropped =>
      simp only [answerOf, Bool.false_eq_true, ↓reduceIte] at silent
      split at silent <;> cases silent

/-- The extra turn check in the multiple-row loop succeeds at the first
quiet pull on a state in the UDP simulation. -/
theorem quiet_pull_turn
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {q : Udp.Host.Run} {ups : List Up'} {now : U64}
    {u next : Udp X U P D A} (sim : Sim mem c u q ups n)
    (read : (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem).pull u now = ok (.Nothing, next)) : next.turn = u.turn := by
  obtain ⟨chosen, index, sel⟩ := select_sender_spec mem rows sim now
  have picked {turn : Option Usize} {s1 : Udp X U P D A} (next : NextTurn mem u now turn s1) :
      s1 = chosen ∧ turn = index := Library.ok_pair_inj ((next.select mem).symm.trans sel.sel)
  cases pulls_of_pull mem read with
  | idle _ turn => obtain ⟨rfl, _⟩ := picked turn; exact sel.turn
  | empty _ turn => obtain ⟨rfl, _⟩ := picked turn; exact sel.turn
  | ready _ turn => obtain ⟨rfl, _⟩ := picked turn; exact sel.turn
  | judged _ turn _ _ verdict =>
    obtain ⟨rfl, rfl⟩ := picked turn
    exact quiet_unsendable_turn mem sel verdict rfl

#print axioms quiet_pull_turn

end UdpLayerTop
