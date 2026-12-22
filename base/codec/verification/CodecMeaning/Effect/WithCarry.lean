module

public import FictionetCodec.Groups.checksum_with_carry
import all FictionetCodec.Groups.checksum_with_carry

/-! # `checksum::with_carry`, the one place proofs read it

`with_carry` adds one to a 64-bit sum when `carry` is set and leaves it
unchanged otherwise.

`with_carry_effect` states both outcomes as `WithCarryRun`. This is the only
file that unfolds `checksum.with_carry`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- What a run of `checksum::with_carry` answers. -/
inductive WithCarryRun (sum : U64) (carry : Bool) : U64 → Prop
  | carryTrue (isSet : carry = true) :
      WithCarryRun sum carry (core.num.U64.wrapping_add sum 1#u64)
  | carryFalse (isClear : carry = false) :
      WithCarryRun sum carry (core.num.U64.wrapping_add sum 0#u64)

theorem with_carry_to_run {sum : U64} {carry : Bool} {out : U64}
    (h : checksum.with_carry sum carry = ok out) :
    WithCarryRun sum carry out := by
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

theorem with_carry_of_run {sum : U64} {carry : Bool} {out : U64}
    (run : WithCarryRun sum carry out) : checksum.with_carry sum carry = ok out := by
  unfold checksum.with_carry
  match run with
  | .carryTrue (isSet := hc) => simp only [hc, ↓reduceIte, bind_ok]
  | .carryFalse (isClear := hc) => simp only [hc, Bool.false_eq_true, ↓reduceIte, bind_ok]

/-- `checksum::with_carry` returns `out` if and only if a `WithCarryRun` yields `out`. -/
theorem with_carry_effect (sum : U64) (carry : Bool) (out : U64) :
    checksum.with_carry sum carry = ok out ↔ WithCarryRun sum carry out :=
  ⟨with_carry_to_run, with_carry_of_run⟩

end CodecEffect
