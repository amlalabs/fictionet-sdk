import LayerJoin.ChainIngress

/-! # Replacing bytes inside the frame prefix -/

open Aeneas Aeneas.Std Result
open Machines.Calls (index_from index_range_mut index_to_mut setSlice_eq)

set_option autoImplicit false

namespace StackGlue

/-- Writing the IP slice inside the frame prefix preserves the padding
suffix. Cutting the prefix after that write gives the same prefix and
backward update as cutting it before the write. -/
theorem edit_inside_prefix (out : Slice U8) (start stop : Usize)
    (ordered : start.val ≤ stop.val) (room : stop.val ≤ out.length) :
    ∃ (head inner : Slice U8) (putPrefix putInner putRange : Slice U8 → Slice U8),
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        out { «end» := stop } = ok (head, putPrefix) ∧
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        head { start } = ok (inner, putInner) ∧
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
        out { start, «end» := stop } = ok (inner, putRange) ∧
      ∀ bytes : Slice U8, bytes.length = inner.length →
        ∃ putEdited : Slice U8 → Slice U8,
          core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
            (putRange bytes) { «end» := stop } = ok (putInner bytes, putEdited) ∧
          ∀ replacement : Slice U8, replacement.length = stop.val →
            putEdited replacement = putPrefix replacement := by
  obtain ⟨head, putPrefix, prefixRun, prefixVal, prefixBack⟩ := index_to_mut out stop room
  have outLen : stop.val ≤ out.val.length := room
  have startFits : start.val ≤ out.val.length := Nat.le_trans ordered outLen
  have prefixTake : head.val = out.val.take stop.val := by simpa [List.slice] using prefixVal
  have prefixLen : head.length = stop.val := by
    rw [Slice.length, prefixTake, List.length_take, Nat.min_eq_left room]
  obtain ⟨putInner, tailRun, tailBack⟩ := index_from head start (by rwa [prefixLen])
  obtain ⟨range, putRange, rangeRun, rangeVal, rangeBack⟩ :=
    index_range_mut out start stop ⟨ordered, room⟩
  have same : range = head.drop start := by
    apply Slice.ext
    have dropped : (head.drop start).val = head.val.drop start.val := by simp [Slice.drop]
    rw [rangeVal, dropped, prefixTake, List.drop_take]
    rfl
  subst range
  refine ⟨head, head.drop start, putPrefix, putInner, putRange, prefixRun, tailRun, rangeRun, ?_⟩
  intro bytes written
  have rangeLength : start.val + bytes.val.length = stop.val := by
    have innerLen : (head.drop start).length = stop.val - start.val := by
      simp [Slice.length, Slice.drop, prefixTake, List.length_take, Nat.min_eq_left room]
    rw [innerLen] at written
    change bytes.val.length = _ at written
    omega
  have outVal : (putRange bytes).val = out.val.take start.val ++ bytes.val ++ out.val.drop stop.val := by
    rw [rangeBack, setSlice_eq (show start.val + bytes.val.length ≤ out.val.length by rw [rangeLength]; exact outLen), rangeLength]
  have inVal : (putInner bytes).val = out.val.take start.val ++ bytes.val := by
    rw [tailBack, setSlice_eq (show start.val + bytes.val.length ≤ head.val.length by rw [rangeLength]; exact Nat.le_of_eq prefixLen.symm),
      rangeLength, prefixTake, List.take_take, Nat.min_eq_left ordered]
    simp
  have writtenLen : (putInner bytes).val.length = stop.val := by
    rw [inVal, List.length_append, List.length_take, Nat.min_eq_left startFits, rangeLength]
  have newRoom : stop.val ≤ (putRange bytes).length := by
    change _ ≤ (putRange bytes).val.length
    rw [outVal, ← inVal, List.length_append, writtenLen]
    omega
  obtain ⟨pre, back, run, preVal, backVal⟩ := index_to_mut (putRange bytes) stop newRoom
  have samePre : pre = putInner bytes := by
    apply Slice.ext
    rw [preVal, outVal, ← inVal]
    simp only [List.slice, List.drop_zero, Nat.sub_zero]
    rw [← writtenLen, List.take_append_of_le_length (le_refl _), List.take_length]
  refine ⟨back, ?_, ?_⟩
  · rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, run, samePre]
  · intro replacement replacementLen
    apply Slice.ext
    rw [backVal, prefixBack]
    change replacement.val.length = stop.val at replacementLen
    rw [setSlice_eq (by simpa [replacementLen] using newRoom :
      0 + replacement.val.length ≤ (putRange bytes).val.length),
      setSlice_eq (by simpa [replacementLen] using room : 0 + replacement.val.length ≤ out.val.length)]
    simp only [List.take_zero, List.nil_append, Nat.zero_add, replacementLen]
    rw [outVal, ← inVal, ← writtenLen, List.drop_append_of_le_length (le_refl _)]
    simp [writtenLen]

end StackGlue
