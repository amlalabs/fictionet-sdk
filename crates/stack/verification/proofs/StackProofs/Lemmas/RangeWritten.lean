import CoreProofs.Lemmas.CountedLength
import Library

/-! # A range of a slice that was written holds what was written -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace StackGlue.Poll

variable {α : Type}

private theorem list_slice_written {l new : List α} {i j : Nat} (order : i ≤ j) (room : j ≤ l.length)
    (long : new.length = j - i) : (l.setSlice! i new).slice i j = new := by
  have whole : min new.length (l.length - i) = new.length := by omega
  unfold List.setSlice! List.slice
  simp only [whole, List.append_assoc]
  rw [List.drop_left' (by simp; omega), List.take_length, List.take_left' long]

private theorem opened_range {s part : Slice α} {r : core.ops.range.Range Usize} {back : Slice α → Slice α}
    (opened : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice α) s r = ok (part, back)) :
    r.start.val ≤ r.«end».val ∧ r.«end».val ≤ s.val.length ∧ ∀ new, (back new).val = s.val.setSlice! r.start.val new.val := by
  change core.slice.index.SliceIndexRangeUsizeSlice.index_mut _ s = _ at opened
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut at opened
  split at opened
  swap
  · simp at opened
  rename_i fits
  cases Library.ok_inj opened
  exact ⟨fits.1, fits.2, fun _ => Slice.from_val _ _⟩

variable {s part new : Slice α} {back : Slice α → Slice α}

/-- What was written into a range, as many values as it has, is read from it again. -/
theorem slice_range_written {r : core.ops.range.Range Usize}
    (opened : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice α) s r = ok (part, back))
    (long : new.length = part.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice α) (back new) r = ok new := by
  obtain ⟨order, room, written⟩ := opened_range opened
  have ⟨reach, _, kept⟩ := Counted.len_index_mut_range opened
  change core.slice.index.SliceIndexRangeUsizeSlice.index r _ = _
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index
  rw [ite_eq_left ⟨order, (kept new).symm ▸ room⟩]
  congr 1
  apply Slice.ext
  rw [Slice.from_val, written]
  exact list_slice_written order room (by change new.length = _; omega)

/-- What stands before the range stays. -/
theorem slice_range_before {r : core.ops.range.Range Usize}
    (opened : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice α) s r = ok (part, back))
    {p : Nat} (before : p < r.start.val) : (back new).val[p]? = s.val[p]? := by
  obtain ⟨order, room, written⟩ := opened_range opened
  rw [written, List.setSlice!, List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt before]

/-- What was written into a range that ends the slice, as many values as it has, is all that stands from its start on. -/
theorem slice_range_behind {start stop : Usize}
    (opened : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice α) s { start, «end» := stop } =
      ok (part, back)) (last : stop.val = s.length) (long : new.length = part.length) :
    (back new).val.drop start.val = new.val := by
  obtain ⟨order, room, written⟩ := opened_range opened
  have size : new.length + start.val = stop.val := long ▸ (Counted.len_index_mut_range opened).1
  have whole := list_slice_written (new := new.val) order room (by change new.length = stop.val - start.val; omega)
  rw [written]
  rwa [List.slice, List.take_of_length_le (by simp; scalar_tac)] at whole

/-- A range is as long as it reaches. -/
theorem slice_range_length {start stop size : Usize}
    (opened : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice α) s { start, «end» := stop } =
      ok (part, back)) (reach : start + size = ok stop) : part.length = size.val := by
  have long := (Counted.len_index_mut_range opened).1
  have sum := UScalar.add_equiv start size
  rw [reach] at sum
  have := sum.2.1
  dsimp only at long
  omega

end StackGlue.Poll
