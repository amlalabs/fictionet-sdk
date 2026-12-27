import CoreProofs.Lemmas.CountedBound

/-! # A counted run of an `if`

The run of an `if` (`run_ite_inv`) or a dependent `if` (`run_dite_inv`) is
the run of the branch its condition picks. The walks that take runs apart
(`TcpWork.RunTree`, `TcpWork.Explore`) both read it. -/

open Aeneas Aeneas.Std Result

namespace Counted

universe u

theorem run_ite_inv {α : Type u} {p : Prop} [Decidable p] {a b : C α} {r : Result (α × Nat)}
    (h : (if p then a else b).run = r) : (p ∧ a.run = r) ∨ (¬p ∧ b.run = r) := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h
    exact Or.inl ⟨hp, h⟩
  · simp only [hp, ↓reduceIte] at h
    exact Or.inr ⟨hp, h⟩

theorem run_dite_inv {α : Type u} {p : Prop} [Decidable p] {a : p → C α} {b : ¬p → C α}
    {r : Result (α × Nat)} (h : (if hp : p then a hp else b hp).run = r) :
    (∃ hp : p, (a hp).run = r) ∨ (∃ hp : ¬p, (b hp).run = r) := by
  by_cases hp : p
  · simp only [hp, ↓reduceDIte] at h
    exact Or.inl ⟨hp, h⟩
  · simp only [hp, ↓reduceDIte] at h
    exact Or.inr ⟨hp, h⟩

end Counted
