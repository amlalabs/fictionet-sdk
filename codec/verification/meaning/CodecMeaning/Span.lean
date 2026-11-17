module

public import CodecMeaning

@[expose] public section

/-! # Spans as values

Parsers that keep no bytes give a span of the input as their value. A
verdict names that value as the prelude's `Wire.Span`, held in the
translation's `parse.Span`. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Wire

namespace CodecMeaning

theorem lt_pow_of_le_max {n : Nat} (h : n ≤ Usize.max) : n < 2 ^ UScalarTy.Usize.numBits := by
  have : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by
    simp [Usize.max, Usize.numBits, UScalarTy.numBits]
  have := Nat.two_pow_pos UScalarTy.Usize.numBits
  omega

/-- The translation's span holding the prelude span `w`, whose ends fit a
`usize`. -/
def spanOf (w : Wire.Span) (h : w.start ≤ Usize.max ∧ w.stop ≤ Usize.max) : parse.Span :=
  { start := Usize.ofNatCore w.start (lt_pow_of_le_max h.1),
    «end» := Usize.ofNatCore w.stop (lt_pow_of_le_max h.2) }

@[simp] theorem spanOf_start (w : Wire.Span) (h) : (spanOf w h).start.val = w.start :=
  UScalar.ofNatCore_val_eq _

@[simp] theorem spanOf_end (w : Wire.Span) (h) : (spanOf w h).end.val = w.stop :=
  UScalar.ofNatCore_val_eq _

/-- A translated span is `spanOf w` when its ends are `w`'s. -/
theorem eq_spanOf (s : parse.Span) (w : Wire.Span) (h) (hs : s.start.val = w.start)
    (he : s.end.val = w.stop) : s = spanOf w h := by
  have h1 := spanOf_start w h
  have h2 := spanOf_end w h
  generalize spanOf w h = t at h1 h2 ⊢
  cases s
  cases t
  simp only at hs he h1 h2
  congr 1 <;> apply UScalar.eq_of_val_eq <;> omega

/-- A parser open after the bytes `a`, which one more byte fills: given
`a`, that byte and more, it stops after that byte. -/
theorem feed_stop_after {P : Type} (full : P → Bool) (byte : P → U8 → P) (s t : P)
    (a rest : List U8) (b : U8) (ha : feed full byte s a = (t, []))
    (ht : full t = false) (hb : full (byte t b) = true) :
    feed full byte s (a ++ b :: rest) = (byte t b, rest) := by
  rw [feed_append full byte s t a _ ha]
  simp [feed, ht, feed_full full byte _ rest hb]

/-- `usize` addition of one fails at the maximum. -/
theorem usize_add_one_max (n : Usize) (h : n.val = Usize.max) :
    Usize.checked_add n 1#usize = none := by
  have hs := Usize.checked_add_bv_spec n 1#usize
  cases he : Usize.checked_add n 1#usize with
  | none => rfl
  | some m =>
    rw [he] at hs
    have hm : m.val = n.val + 1 := by simpa using hs.2.1
    scalar_tac


/-- A span moved `n` bytes on, when both its ends still fit a `usize`. -/
def spanShift (s : parse.Span) (n : Nat) : Option parse.Span :=
  if h : s.start.val + n ≤ Usize.max ∧ s.end.val + n ≤ Usize.max then
    some (spanOf ⟨s.start.val + n, s.end.val + n⟩ h)
  else none

/-- `shifted_span`, every span layout's `shifted`, moves the span on, and
refuses `Long` when an end does not fit a `usize`. -/
theorem shifted_span_eq (s : parse.Span) (b : Usize) :
    layout.shifted_span s b =
      ok (match spanShift s b.val with | some w => .Ok w | none => .Err .Long) := by
  have h1 := Usize.checked_add_bv_spec s.start b
  have h2 := Usize.checked_add_bv_spec s.end b
  unfold layout.shifted_span parse.Span.shifted spanShift
  cases hs : Usize.checked_add s.start b with
  | none =>
    rw [hs] at h1
    have : ¬ (s.start.val + b.val ≤ Usize.max ∧ s.end.val + b.val ≤ Usize.max) := by
      intro h; omega
    simp [lift, this, core.option.Option.ok_or]
  | some x =>
    rw [hs] at h1
    cases he : Usize.checked_add s.end b with
    | none =>
      rw [he] at h2
      have : ¬ (s.start.val + b.val ≤ Usize.max ∧ s.end.val + b.val ≤ Usize.max) := by
        intro h; omega
      simp [lift, this, core.option.Option.ok_or]
    | some y =>
      rw [he] at h2
      have hc : s.start.val + b.val ≤ Usize.max ∧ s.end.val + b.val ≤ Usize.max := by
        constructor <;> scalar_tac
      simp only [lift, bind_ok, hc, and_self, ↓reduceDIte, core.option.Option.ok_or]
      congr 2
      exact eq_spanOf _ _ _ (by simp only; scalar_tac) (by simp only; scalar_tac)

end CodecMeaning
