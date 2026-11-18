module

@[expose] public section

/-!
# Admission

An input is admitted only when its whole successor fits: every retained
consequence of the input is computed first, and either all of it is kept or
none of it is. A refused input leaves the state exactly as it was, so the
input stays with its caller or lower layer, which still owns it.

What "fits" means, what a refusal reports, and which inputs may be refused
at all are each protocol's own rule. Nothing here makes an input wait or an
output drop.
-/

namespace Admission

/-- Keep the complete successor `next` when it fits; otherwise keep `s`. -/
def admit {σ : Type} (fits : Bool) (next s : σ) : σ := if fits then next else s

section

variable {σ : Type} {fits : Bool} {next s : σ}

@[simp] theorem admit_true : admit true next s = next := rfl

@[simp] theorem admit_false : admit false next s = s := rfl

theorem admit_of_fits (h : fits = true) : admit fits next s = next := by
  subst h; rfl

/-- A refused input changes nothing. -/
theorem admit_refused (h : fits = false) : admit fits next s = s := by
  subst h; rfl

/-- An admitted step keeps all of its successor; a refused one none of it. -/
theorem admit_cases (fits : Bool) (next s : σ) :
    (fits = true ∧ admit fits next s = next) ∨ (fits = false ∧ admit fits next s = s) := by
  cases fits <;> simp

/-- An invariant the state has, and that every fitting successor has, holds
after admission. -/
theorem admit_preserves (P : σ → Prop) (before : P s) (fitting : fits = true → P next) :
    P (admit fits next s) := by
  cases fits
  · exact before
  · exact fitting rfl

end

end Admission
