import LayerJoin.Contract
import Library

/-! # Splitting bytes and updating named parts of a slice -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace StackGlue.SliceParts

/-- Four ordered offsets split a byte list into five parts. -/
theorem split_at {a : List U8} {i j k l : Nat} (h₁ : i ≤ j) (h₂ : j ≤ k) (h₃ : k ≤ l)
    (h₄ : l ≤ a.length) : ∃ p q r z t : List U8, a = p ++ q ++ r ++ z ++ t ∧ p.length = i ∧
      q.length = j - i ∧ r.length = k - j ∧ z.length = l - k := by
  refine ⟨a.take i, (a.take j).drop i, (a.take k).drop j, (a.take l).drop k, a.drop l, ?_, ?_, ?_, ?_, ?_⟩
  · have glue {m n : Nat} (le : m ≤ n) : a.take m ++ (a.take n).drop m = a.take n := by
      have : a.take m = (a.take n).take m := by rw [List.take_take, Nat.min_eq_left le]
      rw [this, List.take_append_drop]
    rw [glue h₁, glue h₂, glue h₃, List.take_append_drop]
  all_goals simp only [List.length_take, List.length_drop]; omega

/-- Opening the middle `m` of `p ++ m ++ t`, and writing `v` of its length back. -/
theorem open_range {out : Slice U8} {p m t : List U8} {start stop : Usize}
    (parts : out.val = p ++ m ++ t) (head : p.length = start.val) (len : p.length + m.length = stop.val) :
    ∃ (sub : Slice U8) (back : Slice U8 → Slice U8),
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) out
        { start, «end» := stop } = ok (sub, back) ∧ sub.val = m ∧
      ∀ v : Slice U8, v.length = m.length → (back v).val = p ++ v.val ++ t := by
  have total : out.length = p.length + m.length + t.length := by
    rw [Slice.length, parts, List.length_append, List.length_append]
  obtain ⟨sub, back, run, read, write⟩ := Machines.Calls.index_range_mut out start stop ⟨by omega, by omega⟩
  refine ⟨sub, back, by rwa [Slice.index_mut_SliceIndexRangeUsizeSliceInst], ?_, fun v same => ?_⟩
  · rw [read, parts, List.slice, List.append_assoc, List.drop_left' head]
    exact List.take_left' (by omega)
  · change v.val.length = _ at same
    change out.val.length = _ at total
    rw [write, Machines.Calls.setSlice_eq (by omega), parts]
    congr 1
    · rw [List.append_assoc, List.take_left' head]
    · exact List.drop_left' (by rw [List.length_append]; omega)

/-- Copying `v` over the middle `m` of `p ++ m ++ t`. -/
theorem copy_range {out v : Slice U8} {p m t : List U8} {start stop : Usize}
    (parts : out.val = p ++ m ++ t) (head : p.length = start.val) (len : p.length + m.length = stop.val)
    (same : v.length = m.length) :
    ∃ sub back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) out
        { start, «end» := stop } = ok (sub, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 sub v = ok v ∧ (back v).val = p ++ v.val ++ t := by
  obtain ⟨sub, back, opened, read, write⟩ := open_range parts head len
  obtain ⟨_, copied, whole⟩ := Library.ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 sub v (by rw [same, Slice.length, read]))
  exact ⟨sub, back, opened, whole ▸ copied, write v same⟩

/-- Opening a prefix and writing back a replacement of the same length preserves the suffix. -/
theorem open_prefix {out : Slice U8} {m t : List U8} {stop : Usize}
    (parts : out.val = m ++ t) (len : m.length = stop.val) :
    ∃ (sub : Slice U8) (back : Slice U8 → Slice U8),
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) out
        { «end» := stop } = ok (sub, back) ∧ sub.val = m ∧
      ∀ v : Slice U8, v.length = m.length → (back v).val = v.val ++ t := by
  have total : out.length = m.length + t.length := by
    rw [Slice.length, parts, List.length_append]
  obtain ⟨sub, back, run, read, write⟩ := Machines.Calls.index_to_mut out stop (by omega)
  refine ⟨sub, back, by rwa [Slice.index_mut_SliceIndexRangeToUsizeSliceInst], ?_, fun v same => ?_⟩
  · rw [read, parts, List.slice, List.drop_zero]
    exact List.take_left' (by omega)
  · change v.val.length = _ at same
    change out.val.length = _ at total
    rw [write, Machines.Calls.setSlice_eq (by omega), parts, List.take_zero, List.nil_append]
    congr 1
    exact List.drop_left' (by omega)

end StackGlue.SliceParts
