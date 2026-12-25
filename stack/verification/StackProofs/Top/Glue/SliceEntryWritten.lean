import FictionetStack.Types

/-! # One place of a slice changed, read back -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace StackGlue

/-- `items` with the one at `row` changed by `f`, read at `slot`. -/
theorem slice_set_opt_map {α : Type} (items : Slice α) (row slot : Usize) (f : α → α) :
    (items.set_opt row (items[row]?.map f)).val[slot.val]? =
      items.val[slot.val]?.map fun item => if row = slot then f item else item := by
  have list : ∀ (l : List α) (r s : Nat), (l.set_opt r (l[r]?.map f))[s]? =
      l[s]?.map fun item => if r = s then f item else item := by
    intro l
    induction l with
    | nil => intro r s; simp [List.set_opt]
    | cons head rest ih => intro r s; cases r <;> cases s <;> simp [List.set_opt, ih]
  have place : (row = slot) = (row.val = slot.val) := propext ⟨congrArg _, UScalar.eq_of_val_eq⟩
  rw [Slice.set_opt_val_eq]
  simp only [place]
  exact list items.val row.val slot.val

end StackGlue
