import StackProofs.Top.Glue.PollPublicMulticastApplicationState

/-! The two changes of a group table, as lists. -/

open Aeneas Aeneas.Std Result
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- An array written back from its own slice is the array. -/
theorem Array.from_own_slice {α : Type} {N : Usize} (a : Std.Array α N) :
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

/-- Moving the last of `n + 1` groups into place `i` and clearing its old place. -/
theorem take_move_last {α : Type} (l : List α) (n i : Nat) (last empty : α) (h : n < l.length) :
    ((l.set i last).set n empty).take n = ((l.take (n + 1)).set i last).dropLast := by
  rw [List.dropLast_eq_take, List.length_set, List.length_take, Nat.min_eq_left (by omega),
    Nat.add_sub_cancel]
  apply List.ext_getElem?
  intro k
  by_cases hk : k < n
  · rw [List.getElem?_take_of_lt hk, List.getElem?_set_ne (by omega), List.getElem?_take_of_lt hk]
    by_cases e : i = k
    · subst e; rw [List.getElem?_set_self (by omega), List.getElem?_set_self (by simp; omega)]
    · rw [List.getElem?_set_ne e, List.getElem?_set_ne e, List.getElem?_take_of_lt (by omega)]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- The `GroupLeave` of a table whose place `i` is the first one holding `group`. -/
theorem _root_.IpLayerTop.GroupLeave.of_place {α : Type} {reportable : Prop} {group : α} (l : List α) (n i : Nat)
    (last empty : α) (yes : reportable) (h : n < l.length) (hi : i ≤ n)
    (place : l[i]? = some group) (first : group ∉ l.take i) (at' : l[n]? = some last) :
    GroupLeave reportable group (l.take (n + 1)) true (((l.set i last).set n empty).take n) := by
  rw [take_move_last l n i last empty h]
  have il : i < l.length := by omega
  have here : l[i] = group := by rw [List.getElem?_eq_getElem il] at place; exact Option.some.inj place
  have split : l.take (n + 1) = l.take i ++ group :: (l.take (n + 1)).drop (i + 1) := by
    have : l.take i = (l.take (n + 1)).take i := by rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [this, ← here]
    have e : l[i] = (l.take (n + 1))[i]'(by simp; omega) := by rw [List.getElem_take]
    rw [e, List.getElem_cons_drop, List.take_append_drop]
  have len : (l.take i).length = i := by simp; omega
  have made := GroupLeave.removed (reportable := reportable) (old := l.take (n + 1)) yes (l.take i)
    ((l.take (n + 1)).drop (i + 1)) last first split (by
      rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left (by omega), Nat.add_sub_cancel,
        List.getElem?_take_of_lt (by omega), at'])
  rwa [len] at made

end StackGlue.Poll
