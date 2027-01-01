import CoreProofs.Lemmas.CountedBound

/-! # The work of a scan over a table

A loop that looks at each place of a table once, at `c` steps a place. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Counted

/-- A walk over the places below `n`. `Inside` holds at each turn, and `left` is what is left to do. -/
theorem Bounded.walk {α β : Type _} {turns : β → Usize → C α} {n : Usize} (Inside : β → Usize → Prop) (left : β → Usize → Nat)
    (turn : ∀ found i, Inside found i → (i < n → ∀ found next, next.val = i.val + 1 → Inside found next →
      Bounded (turns found next) (left found next)) → Bounded (turns found i) (left found i)) {found : β} {i : Usize} (inside : Inside found i) :
    Bounded (turns found i) (left found i) := by
  generalize places : n.val - i.val = k
  induction k generalizing found i with
  | zero => exact turn found i inside (by scalar_tac)
  | succ k ih => exact turn found i inside fun _ found next is inside => ih inside (by omega)

/-- A scan takes no more than `c` steps a place. With a place left, `c` steps are left for it, and the next turn has the rest. -/
theorem Bounded.scan {α β : Type _} {turns : β → Usize → C α} {n : Usize} {c : Nat}
    (turn : ∀ found i left, (i < n → c ≤ left) → (i < n → ∀ found next, next.val = i.val + 1 → Bounded (turns found next) (left - c)) →
      Bounded (turns found i) left) (found : β) (i : Usize) :
    Bounded (turns found i) ((n.val - i.val) * c) := by
  refine Bounded.walk (n := n) (fun _ _ => True) (fun _ i => (n.val - i.val) * c) (fun found i _ go => turn found i _ (fun lt => ?_)
    fun lt found next is => ?_) trivial
  · exact Nat.le_mul_of_pos_left c (by scalar_tac)
  · rw [show n.val - i.val = n.val - next.val + 1 by scalar_tac, Nat.succ_mul, Nat.add_sub_cancel]
    exact go lt found next is trivial

end Counted
