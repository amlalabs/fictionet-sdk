import CoreProofs.Lemmas.RowsAgree
import TcpLayer.Effect.Alive.EndHalfOpen
import TcpLayer.Effect.Tcp.MaybeClearDeferred
import TcpLayer.Effect.Tcp.RunTimers
import TcpLayer.Effect.Tcp.StepClock

/-! # `run_timers` where no row is due

It steps the clock, may clear the deferrals, and leaves the rows as they read. A half-open connection whose SYN,ACK is
not acknowledged may end at its user timeout before its row is due. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Storage (RowsAgree RowsLawful)

set_option autoImplicit false

namespace TcpTop

variable {M B G C O : Type} {tcp : memory.Memory M B G C O}

local notation "Host" => Tcp M B G C O
local notation "rowOps" => tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

theorem run_timers_none_due (law : RowsLawful rowOps) {host after : Host} {now : U64}
    (run : Tcp.run_timers tcp host now = ok after) :
    ∃ tick ready, tick.val = max host.clock.val (Machines.callTime now) ∧
      (ready = { host with clock := tick } ∨ Tcp.clear_deferred tcp { host with clock := tick } = ok ready) ∧
      ((∀ count (i : Usize) row, (rowOps).count ready.rows = ok count → i < count →
          (rowOps).row ready.rows i = ok (some row) → tick < row.incarnation.timers.wake ∧
            (row.incarnation.state = .SynReceived → ¬ row.incarnation.send.una < row.incarnation.send.max)) →
        after = { ready with rows := after.rows } ∧ RowsAgree rowOps ready.rows after.rows) := by
  obtain ⟨tick, clocked, ready, count, clock, clear, counted, walk⟩ := TcpEffect.run_timers_ran tcp run
  obtain ⟨_, stepped, time, _⟩ := TcpLayerStepClock.step_clock_spec tcp host now
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (clock.symm.trans stepped)
  refine ⟨tick, ready, time, ?_, fun later =>
    walk (fun s => s = { ready with rows := s.rows } ∧ RowsAgree rowOps ready.rows s.rows) ⟨rfl, .refl _ _⟩ ?_⟩
  · rw [TcpEffect.Tcp.maybe_clear_deferred_eq] at clear
    split at clear
    · split at clear
      · exact .inr clear
      · exact .inl (Library.ok_inj clear).symm
    · exact .inl (Library.ok_inj clear).symm
  · rintro at_ current next inside step ⟨same, agree⟩
    unfold TcpEffect.timersAt at step
    obtain ⟨_, borrowed, step⟩ := Library.bind_ok_inv step
    obtain ⟨slot, back, read, again⟩ := law.1 current.rows at_
    obtain rfl := Library.ok_inj (again.symm.trans borrowed)
    simp only [uncurry_apply_pair] at step
    cases slot with
    | none =>
      cases Library.ok_inj step
      rw [law.2.2.2 _ _ _ borrowed]
      exact ⟨same, agree⟩
    | some row =>
      obtain ⟨early, acked⟩ := later count at_ row counted inside ((agree.row at_).trans read)
      have notDue : ¬ row.incarnation.timers.wake ≤ tick := by
        rw [UScalar.lt_equiv] at early
        rw [UScalar.le_equiv]
        omega
      have stays : TcpEffect.halfOpenOver row tick = false := Bool.eq_false_iff.mpr fun over =>
        have ⟨halfOpen, _, _, outstanding, _⟩ := (TcpEffect.halfOpenOver_iff row tick).mp over
        acked ((TcpEffect.halfOpenPassive_iff row).mp halfOpen).1 outstanding
      simp only [TcpEffect.rowTimers, notDue, ↓reduceIte, TcpEffect.end_half_open_eq, stays,
        Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, Bool.or_false] at step
      cases Library.ok_inj step
      obtain ⟨sameCount, rows⟩ := law.2.1 current.rows at_ row back borrowed row
      refine ⟨by rw [same], agree.trans ⟨sameCount.symm, fun i => ?_⟩⟩
      rw [rows i]
      split
      · rename_i here; rw [here]; exact read
      · rfl

end TcpTop
