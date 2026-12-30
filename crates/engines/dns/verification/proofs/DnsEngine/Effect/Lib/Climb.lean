import FictionetEngineDns

/-! # Induction for a loop that counts up -/

open Aeneas Aeneas.Std

namespace DnsEffect.Lib

/-- What holds from the bound `n` on, and at an index below `n` if it holds at the next one, holds at every index. -/
theorem climb {n : Nat} (counted : n ≤ Usize.max) {motive : Usize → Prop} (past : ∀ i : Usize, n ≤ i.val → motive i)
    (step : ∀ i next : Usize, i.val < n → next.val = i.val + 1 → motive next → motive i) (i : Usize) : motive i := by
  by_cases lt : i.val < n
  · obtain ⟨next, isNext⟩ : ∃ next : Usize, next.val = i.val + 1 := ⟨UScalar.ofNatCore (i.val + 1) (by scalar_tac), UScalar.ofNatCore_val_eq _⟩
    exact step i next lt isNext (climb counted past step next)
  · exact past i (by omega)
termination_by n - i.val
decreasing_by omega

end DnsEffect.Lib
