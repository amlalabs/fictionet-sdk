import CoreProofs.Lemmas.CountedBound

/-! # The work of the runs that end in one way

A bound of `ending p t` says how much work a run of `t` is whose result is one of `p`. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Counted

variable {α β : Type _} {p : α → Prop}

open Classical in
/-- `t`, with no result where the result is not one of `p`. -/
noncomputable def ending (p : α → Prop) (t : C α) : C α := C.bind t fun r => if p r then C.pure r else Counted.lift (.fail .panic)

theorem ending_run {t : C α} {r : α} {c : Nat} : (ending p t).run = ok (r, c) ↔ t.run = ok (r, c) ∧ p r := by
  refine ⟨fun ran => ?_, fun ⟨run, holds⟩ => ?_⟩
  · obtain ⟨r', c₁, c₂, run, rest, rfl⟩ := run_bind_inv_explicit ran
    split at rest
    · obtain ⟨rfl, rfl⟩ := run_pure_value_ok rest
      exact ⟨run, ‹_›⟩
    · have := run_lift_ok rest
      simp at this
  · simp only [C.run] at run
    simp [ending, C.run, C.bind, run, holds, C.pure]

theorem ending_bind (m : C β) (k : β → C α) : ending p (C.bind m k) = C.bind m fun x => ending p (k x) := c_bind_assoc ..

theorem ending_ite (c : Prop) [Decidable c] (a b : C α) : ending p (if c then a else b) = if c then ending p a else ending p b := c_bind_ite ..

theorem Bounded.ending_pure (a : α) (K : Nat) : Bounded (Counted.ending p (C.pure a)) K := by
  simp only [Bounded, ending_run]
  exact fun r c ⟨run, _⟩ => (run_pure_value_ok run).2 ▸ Nat.zero_le K

theorem Bounded.ending {t : C α} {K : Nat} (bound : Bounded t K) : Bounded (Counted.ending p t) K := by
  simp only [Bounded, ending_run] at *
  exact fun r c run => bound r c run.1

theorem Bounded.never {t : C α} (K : Nat) (never : ∀ r c, t.run = ok (r, c) → False) : Bounded t K := by
  rw [Bounded]
  exact fun r c run => (never r c run).elim

/-- One step of `ending_walk`. -/
macro "ending_step" : tactic => `(tactic| first | bound_ite | rw [ending_bind] | rw [ending_ite] | exact Bounded.ending_pure _ _ | bound_step)

/-- `bound_walk` for a bound of `ending p t`. -/
macro "ending_walk" : tactic => `(tactic| bound_walk_by ending_step)

/-- `bound_done` for a bound of `ending p t`. -/
macro "ending_done" : tactic => `(tactic| (ending_walk; all_goals bound_prep; all_goals scalar_tac))

end Counted
