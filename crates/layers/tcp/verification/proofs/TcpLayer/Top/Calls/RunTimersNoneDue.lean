import CoreProofs.Lemmas.RowsAgree
import TcpLayer.Effect.Alive.EndHalfOpen
import TcpLayer.Effect.Tcp.PutOffFirsts
import TcpLayer.Effect.Tcp.RunTimers
import TcpLayer.Effect.Tcp.StepClock

/-! # `run_timers` where TCP has nothing to send and no row is due

It tells TCP to go on, steps the clock, and leaves the rows as they read. A half-open connection may end at its
user timeout before its row is due, so none is past it (`TcpEffect.halfOpenOver`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Storage (RowsAgree RowsLawful)
open Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal (prepare unblocked)

set_option autoImplicit false

namespace TcpTop

variable {M B G C O : Type} {tcp : memory.Memory M B G C O}

local notation "Host" => Tcp M B G C O
local notation "rowOps" => tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- `Quiet` says that TCP has nothing to send. -/
theorem run_timers_none_due (law : RowsLawful rowOps) {Quiet : Host → Prop} {host after : Host} {now : U64}
    (run : Tcp.run_timers tcp host now = ok after) (start : Quiet host)
    (offers : ∀ {a b header}, Quiet a → prepare tcp a now = ok (header, b) → header = none ∧ Quiet b)
    (turned : ∀ {a} turn, Quiet a → Quiet { a with turn := turn })
    (told : ∀ {a b}, Quiet a → unblocked tcp a = ok b → Quiet b) :
    ∃ tick ready, tick.val = max ready.clock.val (Machines.callTime now) ∧ Quiet ready ∧
      ((∀ count (i : Usize) row, (rowOps).count ready.rows = ok count → i < count →
          (rowOps).row ready.rows i = ok (some row) → tick < row.incarnation.timers.wake ∧
            TcpEffect.halfOpenOver row tick = false) →
        after = { ready with clock := tick, rows := after.rows } ∧ RowsAgree rowOps ready.rows after.rows) := by
  obtain ⟨_, _, ready, tick, clocked, count, free, putOff, goesOn, clock, counted, walk⟩ :=
    TcpEffect.run_timers_ran tcp run
  have drained := TcpEffect.put_off_firsts_ran tcp putOff (told start free) (fun _ => turned _)
    (fun held offered _ => nomatch (offers held offered).1)
    fun held offered => (offers held offered).2
  obtain ⟨_, stepped, time, _⟩ := TcpLayerStepClock.step_clock_spec tcp ready now
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (clock.symm.trans stepped)
  refine ⟨tick, ready, time, told drained goesOn, fun later =>
    walk (fun s => s = { ready with clock := tick, rows := s.rows } ∧ RowsAgree rowOps ready.rows s.rows)
      ⟨rfl, .refl _ _⟩ ?_⟩
  rintro at_ current next inside step ⟨same, agree⟩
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
    obtain ⟨early, stays⟩ := later count at_ row counted inside ((agree.row at_).trans read)
    have notDue : ¬ row.incarnation.timers.wake ≤ tick := by
      rw [UScalar.lt_equiv] at early
      rw [UScalar.le_equiv]
      omega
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
