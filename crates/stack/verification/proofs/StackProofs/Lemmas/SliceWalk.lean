import Aeneas
import Library

/-! # A loop that reads a slice from the first place to the last

One turn, by what is left of the slice at its index. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace SliceWalk

variable {X : Type} {s : Slice X} {i : Usize}

/-- With nothing left the index is past the end. -/
theorem at_end (left : s.val.drop i.val = []) : ¬ i < Slice.len s := by
  simpa using left

/-- Otherwise the first of what is left is read, and the rest is left at the next index. -/
theorem at_next {x : X} {rest : List X} (left : s.val.drop i.val = x :: rest) :
    i < Slice.len s ∧ Slice.index_usize s i = ok x ∧ ∃ next, i + 1#usize = ok next ∧ s.val.drop next.val = rest := by
  have inside : i.val < s.val.length := by
    by_contra past
    simp [List.drop_eq_nil_of_le (Nat.not_lt.mp past)] at left
  obtain ⟨rfl, rfl⟩ := List.cons.inj ((List.drop_eq_getElem_cons inside).symm.trans left)
  obtain ⟨next, step, is⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  exact ⟨by simpa using inside, by simp [Slice.index_usize, Slice.getElem?_Usize_eq, inside], next, step, by rw [is]; rfl⟩

end SliceWalk
