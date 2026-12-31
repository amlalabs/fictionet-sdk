import Aeneas

/-! A slice read by a `Usize`, and read again after one place of it was written. -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace StackGlue.Poll

/-- Slice `Usize` lookup equals underlying list lookup at `i.val`. -/
theorem slice_getElem?_eq_val {α : Type} (s : Slice α) (i : Usize) :
    s[i]? = s.val[i.val]? := rfl

/-- `List.set_opt` with `some x` equals `List.set`. -/
theorem list_set_opt_some {α : Type} (l : List α) (i : Nat) (x : α) :
    l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp [List.set_opt]
  | cons hd tl ih => cases i <;> simp [List.set_opt, ih]

theorem list_set_opt_none {α : Type} (l : List α) (k : Nat) :
    l.set_opt k none = l := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons hd tl ih => cases k <;> simp [List.set_opt, ih]

/-- What was read, written back in its place. -/
theorem slice_set_opt_same {α : Type} (s : Slice α) (i : Usize) : s.set_opt i s[i]? = s := by
  apply Slice.ext
  rw [Slice.set_opt_val_eq, slice_getElem?_eq_val]
  cases was : s.val[i.val]? with
  | none => exact list_set_opt_none _ _
  | some e => rw [list_set_opt_some, ← (List.getElem?_eq_some_iff.mp was).2, List.set_getElem_self]

theorem slice_set_opt_none_getElem? {α : Type} (s : Slice α) (slot i : Usize) :
    (s.set_opt slot none)[i]? = s[i]? := by
  rw [slice_getElem?_eq_val, slice_getElem?_eq_val, Slice.set_opt_val_eq, list_set_opt_none]

/-- Lookup at the written index of `Slice.set_opt s i (some x)`. -/
theorem slice_set_opt_some_getElem?_self {α : Type} (s : Slice α) (i : Usize) (x : α)
    (hi : i.val < s.val.length) : (s.set_opt i (some x))[i]? = some x := by
  rw [slice_getElem?_eq_val, Slice.set_opt_val_eq, list_set_opt_some]
  exact List.getElem?_set_self hi

/-- Lookup at any distinct index of `Slice.set_opt s i (some x)`. -/
theorem slice_set_opt_some_getElem?_ne {α : Type} (s : Slice α) (i j : Usize) (x : α)
    (hne : i ≠ j) : (s.set_opt i (some x))[j]? = s[j]? := by
  rw [slice_getElem?_eq_val, slice_getElem?_eq_val, Slice.set_opt_val_eq, list_set_opt_some]
  exact List.getElem?_set_ne (fun h => hne (UScalar.eq_of_val_eq h))

end StackGlue.Poll
