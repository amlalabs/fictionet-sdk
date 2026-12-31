import StackProofs.Lemmas.SliceWritten

/-! # The members of a slice, by the index the native code counts with -/

open Aeneas Aeneas.Std
open StackGlue.Poll (slice_getElem?_eq_val)

set_option autoImplicit false

namespace NetAccept

variable {α : Type}

theorem index_of {s : Slice α} {i : Nat} {e : α} (here : s.val[i]? = some e) : ∃ j : Usize, j.val = i := by
  have inside := (List.getElem?_eq_some_iff.mp here).1
  have most := s.property
  exact ⟨Usize.ofNatCore i (by scalar_tac), UScalar.ofNatCore_val_eq _⟩

/-- A slice as long as another has a member at each of its places. -/
theorem beside {one two : Slice α} {i : Usize} {e : α} (length : two.length = one.length) (here : one[i]? = some e) :
    ∃ e', two[i]? = some e' := by
  have inside := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val _ _).symm.trans here)).1
  exact ⟨_, (slice_getElem?_eq_val _ _).trans (List.getElem?_eq_getElem (inside.trans_eq length.symm))⟩

end NetAccept
