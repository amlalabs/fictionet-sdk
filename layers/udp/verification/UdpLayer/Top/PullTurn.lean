import UdpLayer.Effect.Deferred
import UdpLayer.Step.Pull

/-! # A quiet pull keeps the turn

A UDP pull that hands nothing up, and either keeps rows and clock or clears deferrals, leaves the
turn where it was. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerRfc

set_option autoImplicit false

namespace UdpLayerTop

variable {X U P D A : Type}

variable (mem : memory.Memory X U P D A)

/-- A fresh row marked deferred now cannot be the writeback of a quiet
pull. Such a pull either keeps the rows and clock or clears deferrals. -/
private theorem quiet_defer_turn
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n i : Usize} {q : Udp.Host.Run} {ups : List Up'} {now : U64}
    {u chosen next : Udp X U P D A}
    (sel : SelectSenderOut mem c u q ups n now chosen (some i))
    (kept : SelectKept mem u next n now)
    (defer : Udp.deferred_chosen mem { chosen with chosen := i } now = ok next) :
    next.turn = u.turn := by
  obtain ⟨_, sock, read, _⟩ := sel.found
  rcases UdpEffect.deferred_chosen_run mem defer with ⟨slot, put, _, beforeMax, taken, whole⟩ | rfl
  · obtain ⟨o, back, access⟩ := rows.law.agree chosen.rows i
    obtain ⟨here, puts⟩ := Library.ok_pair_inj (access.row_mut.symm.trans taken)
    subst here puts
    have value := access.row
    rw [read, Result.ok.injEq] at value
    subst o
    have mark := (rows.law.write chosen.rows i sock back access.row_mut
      { sock with deferred := true }).rows i
    rw [ite_eq_left rfl] at mark
    have whenSet : next.deferred_at = now := by rw [whole]
    have written : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row next.rows i =
        ok (some { sock with deferred := true }) := by rw [whole]; exact mark
    rcases kept with ⟨keptRows, stamp⟩ | ⟨_, _, cleared, _⟩
    · have current := whenSet.symm.trans stamp
      rcases sel.kept with ⟨sameRows, sameTime⟩ | ⟨_, old, _⟩
      · rw [keptRows, ← sameRows, read, Result.ok.injEq, Option.some.injEq] at written
        have deferred : sock.deferred = true := congrArg Socket.deferred written
        have none := sel.fresh i rfl sock read deferred
        exact (beforeMax (current.trans (sameTime.symm.trans none))).elim
      · exact (old current).elim
    · exact (beforeMax (whenSet.symm.trans cleared)).elim
  · exact sel.turn

private theorem quiet_unsendable_turn
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n i : Usize} {q : Udp.Host.Run} {ups : List Up'} {now : U64}
    {u chosen next : Udp X U P D A}
    (sel : SelectSenderOut mem c u q ups n now chosen (some i))
    (kept : SelectKept mem u next n now) {p : layer.Pulled Ab}
    (run : UnsendableRun mem chosen i now p next) (silent : p = .Nothing) :
    next.turn = u.turn := by
  cases run with
  | empty _ => exact sel.turn
  | deferred _ defer => exact quiet_defer_turn mem rows sel kept defer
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
    (kept : SelectKept mem u next n now)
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
    exact quiet_unsendable_turn mem rows sel kept verdict rfl

#print axioms quiet_pull_turn

end UdpLayerTop
