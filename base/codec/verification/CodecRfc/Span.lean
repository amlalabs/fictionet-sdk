module

public import CodecMeaning.Span
import all FictionetCodec.Groups.parse_Span_of

@[expose] public section

/-! # Spans against the wire prelude

`parse::Span` holds positions counted from a value's first byte. Each
theorem states a translated span operation against the prelude's
`Wire.Span`. -/

open Aeneas Aeneas.Std Result
open fictionet_codec

namespace CodecRfc.Span

/-- `Span::of` gives the bytes the span covers (`Wire.Span.of`) exactly
when the span lies inside the input, and nothing otherwise. -/
theorem span_of_rfc (s : parse.Span) (bytes : Slice U8) :
    parse.Span.of s bytes ⦃ o =>
      (o.isSome ↔ s.start.val ≤ s.end.val ∧ s.end.val ≤ bytes.val.length) ∧
      ∀ v, o = some v → v.val = (Wire.Span.mk s.start.val s.end.val).of bytes.val ⦄ := by
  unfold parse.Span.of
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
  by_cases h : s.start ≤ s.end ∧ s.end ≤ Slice.length bytes
  · simp only [h, and_self, ↓reduceIte, WP.spec_ok]
    have h' : s.start.val ≤ s.end.val ∧ s.end.val ≤ bytes.val.length := by scalar_tac
    refine ⟨by simp [h'], fun v hv => ?_⟩
    simp only [Option.some.injEq] at hv
    subst hv
    simp [List.slice, Wire.Span.of, Wire.Span.len]
  · simp only [h, ↓reduceIte, WP.spec_ok]
    have h' : ¬ (s.start.val ≤ s.end.val ∧ s.end.val ≤ bytes.val.length) := by
      intro hc; apply h; constructor <;> scalar_tac
    simp [h']

/-- `Span::shifted` moves both ends `by` bytes on (`Wire.Span.shift`) when
both still fit a `usize`, and gives nothing otherwise. -/
theorem span_shifted_rfc (s : parse.Span) (b : Usize) :
    parse.Span.shifted s b ⦃ o =>
      (o.isSome ↔ s.start.val + b.val ≤ Usize.max ∧ s.end.val + b.val ≤ Usize.max) ∧
      ∀ t, o = some t →
        Wire.Span.mk t.start.val t.end.val = (Wire.Span.mk s.start.val s.end.val).shift b.val ⦄ := by
  rw [CodecMeaning.span_shifted_eq, WP.spec_ok]
  unfold CodecMeaning.spanShift
  by_cases h : s.start.val + b.val ≤ Usize.max ∧ s.end.val + b.val ≤ Usize.max
  · simp only [h, and_self, ↓reduceDIte]
    refine ⟨by simp, fun t ht => ?_⟩
    simp only [Option.some.injEq] at ht
    subst ht
    simp [Wire.Span.shift]
  · simp only [h, ↓reduceDIte]
    simp

end CodecRfc.Span
