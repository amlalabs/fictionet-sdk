import CoreProofs.Lemmas.RowsAgree
import TcpLayer.Effect.Seq.ClockAt
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Top.Calls.SingleRowIdleWake

/-! # `Layer::prepare` before the quick wake

The stack skips TCP's turn while the time and the host's clock are before a quick wake that is not 0. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Storage (RowsAgree)
open TcpLayerTopInv TcpLayerTopJoin TcpLayerStepClock

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type}

private theorem clockAt_le (now : U64) : clockAt now ≤ now := by
  unfold clockAt
  split
  · exact le_rfl
  · scalar_tac

/-- Before a quick wake that is not 0, `prepare` has nothing to send. It leaves a row table that reads the
same, and the host is else as it was. -/
theorem single_row_idle_wake_prepare_none (mem : memory.Memory M Bf Rn Rw Ow)
    (rowsLaw : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (t : Tcp M Bf Rn Rw Ow) (now wake : U64) (fast : Tcp.single_row_idle_wake mem t = ok wake)
    (nz : wake ≠ 0#u64) (before : now < wake) (clockBefore : t.clock < wake) :
    ∃ rows',
      (tcpTakes mem).LayerInst.prepare t now = ok (none, { t with rows := rows', prepared := .Nothing }) ∧
      RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst t.rows rows' := by
  obtain ⟨owed, mask, -, ⟨count, counted, one⟩, row, present, quiet, rfl⟩ := single_row_idle_wake_timer fast nz
  have some_place : count ≠ 0#usize := by
    intro empty
    have := rowsLaw.2.2.1 t.rows count 0#usize counted (by rw [empty])
    rw [present] at this
    cases Library.ok_inj this
  obtain rfl : count = 1#usize := by scalar_tac
  obtain ⟨_, back, read, mut_⟩ := rowsLaw.1 t.rows 0#usize
  obtain rfl := Library.ok_inj (present.symm.trans read)
  obtain ⟨sameCount, sameRows⟩ := rowsLaw.2.1 t.rows 0#usize row back mut_ row
  have early : clockAt now < row.incarnation.timers.wake := lt_of_le_of_lt (clockAt_le now) before
  have offered : Tcp.offer mem t 0#usize (clockAt now) = ok (none, { t with rows := back (some row) }) := by
    rw [TcpEffect.Tcp.offer_eq]
    simp only [mut_, bind_ok, uncurry_apply_pair, quiet, Bool.false_eq_true, ↓reduceIte]
    split
    · split <;> simp only [bind_ok, not_le.mpr clockBefore, not_le.mpr early, ↓reduceIte]
    · rfl
  have start : (if t.turn < 1#usize then ok t.turn else ok 0#usize : Result Usize) = ok 0#usize := by
    split
    · exact congrArg ok (by scalar_tac)
    · rfl
  obtain ⟨next, added, nextVal⟩ := Library.ok_of_spec
    (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  obtain rfl : next = 1#usize := by scalar_tac
  have chosen : Tcp.choose_len mem t now =
      ok (none, { t with rows := back (some row), prepared := .Nothing }) := by
    rw [TcpEffect.Tcp.choose_len_eq]
    simp only [clock_at_eq, bind_ok, owed, mask, counted, start, gt_iff_lt, lt_self_iff_false, decide_false,
      bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, show 0#usize < 1#usize by scalar_tac]
    rw [TcpEffect.Tcp.choose_len_loop1_eq mem _ t 1#usize 0#usize 0#usize (by scalar_tac) (by scalar_tac)]
    simp only [offered, added, bind_ok, uncurry_apply_pair, ↓reduceIte, owed, mask]
  refine ⟨back (some row), ?_, ⟨sameCount.symm, fun i => ?_⟩⟩
  · exact (TcpEffect.Tcp.prepare_effect mem t now none _).2 (.quiet chosen)
  · rw [sameRows i]
    split
    · next at_ => rw [at_, present]
    · rfl

end TcpTop

#print axioms TcpTop.single_row_idle_wake_prepare_none
