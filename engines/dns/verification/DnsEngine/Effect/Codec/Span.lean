import FictionetEngineDns

/-! # `fictionet_codec::parse::Span::len` and `Span::EMPTY`, the one place proofs read them

A span is a range of octets in a message. `len` is its length: its end less
its start, or zero when the end is before the start (a saturating
subtraction). Its value is `spanLen`. `Span::EMPTY` is the empty span at
offset 0. `span_len_eq` is the only proof that unfolds `parse.Span.len`. -/

open Aeneas Aeneas.Std Result fictionet_codec

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Codec

/-- The length of a span: its end less its start, at least zero. -/
def spanLen (s : parse.Span) : Usize := core.num.Usize.saturating_sub s.end s.start

/-- The effect lemma of `Span::len`. -/
theorem span_len_eq (s : parse.Span) : parse.Span.len s = ok (spanLen s) := by
  unfold parse.Span.len spanLen; rfl

theorem spanLen_val (s : parse.Span) : (spanLen s).val = s.end.val - s.start.val := by
  have hx := s.end.hBounds
  unfold spanLen
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat] at hx ⊢
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem span_empty_start : parse.Span.EMPTY.start = 0#usize := by
  unfold parse.Span.EMPTY; rfl

theorem span_empty_end : parse.Span.EMPTY.end = 0#usize := by
  unfold parse.Span.EMPTY; rfl

theorem spanLen_empty : spanLen parse.Span.EMPTY = 0#usize := by
  apply UScalar.eq_of_val_eq
  rw [spanLen_val, span_empty_start, span_empty_end]; rfl

end DnsEffect.Codec
