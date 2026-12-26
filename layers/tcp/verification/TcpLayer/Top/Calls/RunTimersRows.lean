import TcpLayer.Effect.Tcp.RunTimers
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Top.Calls.ClearDeferredRows

/-! # `run_timers` reads a table only through its rows -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Storage (RowsAgree RowsLawful)

set_option autoImplicit false

namespace TcpTop

variable {M B G C O : Type} {tcp : memory.Memory M B G C O}

local notation "Host" => Tcp M B G C O
local notation "rowOps" => tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

variable (tcp) in
/-- Two hosts that differ in how they keep the same rows. -/
private def SameButTable (one other : Host) : Prop :=
  ∃ rows, other = { one with rows } ∧ RowsAgree rowOps one.rows rows

private theorem timers_at_rows (law : RowsLawful rowOps) {now : U64} {at_ : Usize}
    {host other next : Host} (run : TcpEffect.timersAt tcp host at_ now = ok next)
    (same : SameButTable tcp host other) :
    ∃ otherNext, TcpEffect.timersAt tcp other at_ now = ok otherNext ∧ SameButTable tcp next otherNext := by
  obtain ⟨rows, rfl, agree⟩ := same
  obtain ⟨value, put, putOther, read, readOther, back⟩ := agree.borrow law at_
  unfold TcpEffect.timersAt at run ⊢
  simp only [read, readOther, Std.bind_ok, uncurry_apply_pair] at run ⊢
  cases value with
  | none =>
    cases Library.ok_inj run
    exact ⟨_, rfl, _, rfl, back⟩
  | some row =>
    dsimp only at run ⊢
    obtain ⟨⟨⟨_, _⟩, left⟩, step, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨_, by rw [step, Std.bind_ok]; rfl, _, rfl, back left⟩

/-- The timers do the same to two tables that hold the same rows. -/
theorem run_timers_rows (law : RowsLawful rowOps) {host next : Host} {other : C}
    (same : RowsAgree rowOps host.rows other) {now : U64} (run : Tcp.run_timers tcp host now = ok next) :
    ∃ written, Tcp.run_timers tcp { host with rows := other } now = ok { next with rows := written } ∧
      RowsAgree rowOps next.rows written := by
  refine (TcpEffect.run_timers_beside tcp (SameButTable tcp) (other := { host with rows := other }) run ?_
    fun _ _ _ _ _ step related => timers_at_rows law step related).elim ?_
  · intro tick clocked ready count clock clear counted
    rw [TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq] at clock
    cases Library.ok_inj clock
    have ticked : Tcp.step_clock tcp ({ host with rows := other } : Host) now =
        ok (TcpLayerStepClock.effNow host now,
          { host with rows := other, clock := TcpLayerStepClock.effNow host now }) := by
      rw [TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq]
      rfl
    refine ⟨{ host with rows := other, clock := TcpLayerStepClock.effNow host now }, ?_⟩
    dsimp only at clear ⊢
    by_cases mask : (host.deferred_mask != 0#u8) = true
    · rw [ite_eq_left mask] at clear
      obtain ⟨written, again, agree⟩ := maybe_clear_deferred_rows law
        (host := { host with clock := TcpLayerStepClock.effNow host now }) same clear
      exact ⟨{ ready with rows := written }, ticked, by rw [ite_eq_left mask]; exact again,
        agree.count.symm.trans counted, written, rfl, agree⟩
    · rw [ite_eq_right mask] at clear
      cases Library.ok_inj clear
      exact ⟨_, ticked, by rw [ite_eq_right mask], same.count.symm.trans counted, other, rfl, same⟩
  · rintro _ ⟨ran, written, rfl, agree⟩
    exact ⟨written, ran, agree⟩

end TcpTop
