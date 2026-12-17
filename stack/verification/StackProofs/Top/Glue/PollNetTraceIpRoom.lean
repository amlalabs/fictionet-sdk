import StackProofs.Top.Glue.PollNativeLowerFrame

/-! # The same octets of a room, opened in two ways

TCP writes in the first octets of the room it is lent, and UDP in the room itself. What IP is
given to wrap are the same octets. -/

open Aeneas Aeneas.Std Result
open Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

local notation "openRange" => core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
local notation "openTo" => core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)

/-- What opening the first `size` octets gives. -/
theorem open_to_read {out part : Slice U8} {size : Usize} {back : Slice U8 → Slice U8}
    (run : openTo out { «end» := size } = ok (part, back)) :
    size.val ≤ out.length ∧ part.val = out.val.take size.val ∧
      ∀ w : Slice U8, (back w).val = out.val.setSlice! 0 w.val := by
  by_cases fits : size.val ≤ out.length
  · obtain ⟨sub, put, again, value, write⟩ := index_to_mut out size fits
    rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, again] at run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨fits, by rw [value, List.slice]; simp, write⟩
  · rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst] at run
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index_mut at run
    split at run
    · exact absurd (by scalar_tac) fits
    · simp at run

/-- Opening `0` to `size` is opening the first `size`. -/
theorem open_range_of_to {out part : Slice U8} {size : Usize} {back : Slice U8 → Slice U8}
    (run : openTo out { «end» := size } = ok (part, back)) :
    ∃ put, openRange out { start := 0#usize, «end» := size } = ok (part, put) := by
  obtain ⟨fits, value, _⟩ := open_to_read run
  obtain ⟨sub, put, again, same, _⟩ := index_range_mut out 0#usize size ⟨Nat.zero_le _, fits⟩
  refine ⟨put, ?_⟩
  rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst, again]
  obtain rfl : sub = part := Slice.ext _ _ (by rw [same, value, List.slice]; simp)
  rfl

/-- The length of the room stays when a part of it is written back. -/
theorem open_range_back_length {out part : Slice U8} {start stop : Usize} {back : Slice U8 → Slice U8}
    (run : openRange out { start, «end» := stop } = ok (part, back)) (w : Slice U8) :
    (back w).length = out.length := by
  rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst] at run
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut at run
  split at run
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    simp
  · simp at run

/-- What was written in the first `size` octets is there when they are opened again. -/
theorem open_to_again {out part w again : Slice U8} {size : Usize} {back put : Slice U8 → Slice U8}
    (first : openTo out { «end» := size } = ok (part, back)) (length : w.length = part.length)
    (run : openTo (back w) { «end» := size } = ok (again, put)) : again = w := by
  obtain ⟨fits, value, write⟩ := open_to_read first
  obtain ⟨_, same, _⟩ := open_to_read run
  have long : w.val.length = size.val := by
    change w.val.length = part.val.length at length
    rw [length, value, List.length_take]
    exact Nat.min_eq_left fits
  apply Slice.ext
  rw [same, write, setSlice_eq (by rw [long]; simpa using fits), ← long]
  simp

end StackGlue.Poll
