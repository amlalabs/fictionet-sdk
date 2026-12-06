module

public import FictionetCodec.Groups.checksum_with_carry

/-! # `checksum::with_carry`, the one place proofs read it

`with_carry` adds one to a 64-bit sum when `carry` is set and leaves it
unchanged otherwise.

`with_carry_effect` states both outcomes as `WithCarryRun`, carrying the one
step the call takes. This is the only file that unfolds `checksum.with_carry`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- What a run of `checksum::with_carry` answers and the step it takes. -/
inductive WithCarryRun (sum : U64) (carry : Bool) : U64 → Nat → Prop
  | carryTrue (isSet : carry = true) :
      WithCarryRun sum carry (core.num.U64.wrapping_add sum 1#u64) 1
  | carryFalse (isClear : carry = false) :
      WithCarryRun sum carry (core.num.U64.wrapping_add sum 0#u64) 1

/-- Every run of `checksum::with_carry` produces the same value and step count. -/
theorem WithCarryRun.det {sum out1 out2 : U64} {carry : Bool} {s1 s2 : Nat}
    (r1 : WithCarryRun sum carry out1 s1) (r2 : WithCarryRun sum carry out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .carryTrue (isSet := _), .carryTrue (isSet := _) => exact ⟨rfl, rfl⟩
  | .carryTrue (isSet := hc1), .carryFalse (isClear := hc2) =>
    rw [hc1] at hc2; exact absurd hc2 (by decide)
  | .carryFalse (isClear := hc1), .carryTrue (isSet := hc2) =>
    rw [hc1] at hc2; exact absurd hc2 (by decide)
  | .carryFalse (isClear := _), .carryFalse (isClear := _) => exact ⟨rfl, rfl⟩

theorem with_carry_to_run {sum : U64} {carry : Bool} {out : U64}
    (h : checksum.with_carry sum carry = ok out) :
    WithCarryRun sum carry out 1 := by
  unfold checksum.with_carry at h
  cases carry with
  | true =>
    simp only [↓reduceIte, bind_ok] at h
    have hout := Result.ok.injEq.mp h
    subst hout
    exact .carryTrue rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at h
    have hout := Result.ok.injEq.mp h
    subst hout
    exact .carryFalse rfl

theorem with_carry_of_run {sum : U64} {carry : Bool} {out : U64} {steps : Nat}
    (run : WithCarryRun sum carry out steps) : checksum.with_carry sum carry = ok out := by
  unfold checksum.with_carry
  match run with
  | .carryTrue (isSet := hc) => simp only [hc, ↓reduceIte, bind_ok]
  | .carryFalse (isClear := hc) => simp only [hc, Bool.false_eq_true, ↓reduceIte, bind_ok]

/-- `checksum::with_carry` returns `out` if and only if a `WithCarryRun` yields `out`. -/
theorem with_carry_effect (sum : U64) (carry : Bool) (out : U64) :
    checksum.with_carry sum carry = ok out ↔ WithCarryRun sum carry out 1 :=
  ⟨with_carry_to_run, with_carry_of_run⟩

end CodecEffect
