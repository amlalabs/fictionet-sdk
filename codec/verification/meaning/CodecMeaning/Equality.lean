import FictionetCodec
import Library

open Aeneas Aeneas.Std Result
open fictionet_codec

namespace CodecMeaning

theorem bool_eq (a b : Bool) :
    core.cmp.impls.PartialEqBool.eq a b = ok (decide (a = b)) := rfl

theorem span_eq (a b : parse.Span) :
    ∃ same, parse.Span.Insts.CoreCmpPartialEqSpan.eq a b = ok same ∧
      (same = true ↔ a = b) := by
  cases a
  cases b
  unfold parse.Span.Insts.CoreCmpPartialEqSpan.eq
  split <;> exact ⟨_, rfl, by simp_all⟩

theorem byte_array_eq {n : Usize} (a b : Array U8 n) :
    ∃ same, core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok same ∧
      (same = true ↔ a = b) := by
  obtain ⟨v, hv, he⟩ := Library.ok_of_spec
    (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a.to_slice b.to_slice
      (by intro u v; simp [WP.spec_ok]))
  have arrays : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a.to_slice b.to_slice := by
    simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq, Array.to_slice]
  refine ⟨v, arrays.trans hv, ?_⟩
  rw [he]
  constructor
  · intro h
    apply Aeneas.Std.Array.ext a b
    simpa [Array.to_slice] using congrArg Slice.val h
  · intro h
    rw [h]

#print axioms bool_eq
#print axioms span_eq
#print axioms byte_array_eq

theorem byte_array_eq_value {n : Usize} (a b : Array U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (a.val == b.val) := by
  obtain ⟨same, call, meaning⟩ := byte_array_eq a b
  have arrays : a.val = b.val ↔ a = b :=
    ⟨fun h => Aeneas.Std.Array.ext a b h, fun h => congrArg Aeneas.Std.Array.val h⟩
  have value : same = (a.val == b.val) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [beq_iff_eq, arrays] using meaning
  exact value ▸ call

#print axioms byte_array_eq_value

theorem byte_array_ne_value {n : Usize} (a b : Array U8 n) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = ok (a.val != b.val) := by
  simp [core.array.equality.PartialEqArray.ne, byte_array_eq_value, bne]

#print axioms byte_array_ne_value

end CodecMeaning
