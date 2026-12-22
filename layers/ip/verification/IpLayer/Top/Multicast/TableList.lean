import Library

/-! A table of groups read as a list: its first entries, and one more at the end. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace IpLayerMulticast

/-- An array written back from its own slice is the array. -/
theorem array_from_own_slice {α : Type} {N : Usize} (a : Std.Array α N) :
    Array.from_slice a a.to_slice = a := by
  apply Std.Array.ext
  exact (Array.from_slice_val a a.to_slice (by simp)).trans (Array.val_to_slice a)

theorem mem_bv {ty : UScalarTy} (l : List (UScalar ty)) (x : UScalar ty) :
    x.bv ∈ l.map UScalar.bv ↔ x ∈ l := by
  constructor
  · intro h
    obtain ⟨y, hy, e⟩ := List.mem_map.mp h
    rwa [← UScalar.eq_of_val_eq (show y.val = x.val by unfold UScalar.val; rw [e])]
  · exact fun h => List.mem_map.mpr ⟨x, h, rfl⟩

/-- The entry written at the end of the groups joined is the new last one. -/
theorem take_set_next {α : Type} (l : List α) (n : Nat) (x : α) (h : n < l.length) :
    (l.set n x).take (n + 1) = l.take n ++ [x] := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < n
  · rw [List.getElem?_take_of_lt (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hk]
  · by_cases e : k = n
    · subst e
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_set_self h,
        List.getElem?_append_right (by simp)]
      simp [Nat.min_eq_left (Nat.le_of_lt h)]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

end IpLayerMulticast
