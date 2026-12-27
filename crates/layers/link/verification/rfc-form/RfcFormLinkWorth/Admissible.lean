import RfcFormLinkCalls
import RfcFormLinkWorth.Runs

/-! # Refuting `Rfc.Worth` for a deferral at 1000: the events the law allows

For the deferral at 1000 and recovery from 1001, `Rfc.Worth` lets the log
without the deferral hold own events that are untimed, own outputs at 1000
that wait on the deferral, and own events from 1001 on (`Admissible`). An
invariant every admissible step keeps and no finished state has shows that
no such log is finished (`not_recoverable_of`). -/

set_option autoImplicit false

open Machines

namespace Link
namespace Calls
namespace Logs

/-- What `Rfc.Worth` lets `es` hold for the deferral at 1000, and what an own
extension from 1001 holds. -/
def Admissible (c : Config) (e : Ev) : Prop :=
  (rfc c).Own e ∧ ((rfc c).time e = none ∨
    (∃ T, (rfc c).time e = some T ∧ 1001 ≤ T) ∨
    ((rfc c).time e = some 1000 ∧ (rfc c).Waits (.deferred 1000) e))

variable {c : Config} {I : State → Prop}

/-- Admissible steps keep an invariant they each keep. -/
theorem runs_inv (hstep : ∀ q q' e, I q → Admissible c e → Step c q e q' → I q')
    {q q' : State} {xs : List Ev} (hq : I q) (hadm : ∀ e ∈ xs, Admissible c e)
    (hr : Rfc.Runs (fun x => x = q) (Step c) xs q') : I q' := by
  induction hr with
  | nil h => subst h; exact hq
  | snoc r s ih =>
    exact hstep _ _ _ (ih fun e he => hadm e (List.mem_append_left _ he))
      (hadm _ (List.mem_append_right _ (List.mem_singleton_self _))) s

/-- Without the deferral, no log `l ++ es` the law offers can be finished
from 1001, when every run of `l` ends in a state of an invariant that
admissible steps keep and no finished state has. -/
theorem not_recoverable_of (hstep : ∀ q q' e, I q → Admissible c e → Step c q e q' → I q')
    (hnd : ∀ q, I q → ¬ Done c q) {l : List Ev}
    (hl : ∀ q, Rfc.Runs (fun q => q = State.initial c) (Step c) l q → I q) (es : List Ev)
    (hes : ∀ e ∈ es, (rfc c).Own e ∧
      (((rfc c).time e = some 1000 ∧ (rfc c).Waits (.deferred 1000) e) ∨
        ((rfc c).time e = none ∧ (rfc c).up e = [] ∧ (rfc c).down e = []))) :
    ¬ (rfc c).Recoverable (l ++ es) 1001 := by
  rintro ⟨ext, hown, hfrom, q', hrun, hdone⟩
  rw [List.append_assoc] at hrun
  obtain ⟨q, hlq, hrest⟩ := runs_split hrun
  refine hnd _ (runs_inv hstep (hl q hlq) ?_ hrest) hdone
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨ho, h⟩ := hes e he
    rcases h with ⟨h1, h2⟩ | ⟨h1, -, -⟩
    · exact ⟨ho, Or.inr (Or.inr ⟨h1, h2⟩)⟩
    · exact ⟨ho, Or.inl h1⟩
  · refine ⟨hown e he, ?_⟩
    cases h : (rfc c).time e with
    | none => exact Or.inl rfl
    | some T => exact Or.inr (Or.inl ⟨T, rfl, hfrom e he T h⟩)

theorem missedAt_false {n : NdState} {T : Nat} (hmd : n.missedDeadline = false)
    (h : ¬ n.Overdue c T) : missedAt c n T false := by
  simp [missedAt, hmd, h]

theorem missed_false {n : NdState} {t : Nat} {m : Bool} (hm : missedAt c n t m)
    (hmd : n.missedDeadline = false) (h : ¬ n.Overdue c t) : m = false := by
  cases m
  · rfl
  · exact absurd (hm.mp rfl) (by simp [hmd, h])

theorem latched {n : NdState} {t : Nat} {m : Bool} (hm : missedAt c n t m)
    (h : n.missedDeadline = true ∨ n.Overdue c t) : m = true := hm.mpr h

end Logs
end Calls
end Link
