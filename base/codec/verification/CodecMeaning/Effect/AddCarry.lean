module

public import FictionetCodec.Groups.checksum_add_carry
import all FictionetCodec.Groups.checksum_add_carry

/-! # `checksum::add_carry`, the one place proofs read it

`add_carry` adds a 64-bit word and an incoming carry bit to a running 64-bit
sum, returning the wrapped sum and the combined carry out.

`add_carry_effect` states both carry-in branches as `AddCarryRun`. This is the
only file that unfolds `checksum.add_carry`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- What a run of `checksum::add_carry` answers. -/
inductive AddCarryRun (sum word : U64) (carry : Bool) : (U64 × Bool) → Prop
  | carryTrue {first total : U64} {over again : Bool}
      (isSet : carry = true)
      (firstAdd : core.num.U64.overflowing_add sum word = (first, over))
      (carryAdd : core.num.U64.overflowing_add first 1#u64 = (total, again)) :
      AddCarryRun sum word carry (total, over || again)
  | carryFalse {first total : U64} {over again : Bool}
      (isClear : carry = false)
      (firstAdd : core.num.U64.overflowing_add sum word = (first, over))
      (carryAdd : core.num.U64.overflowing_add first 0#u64 = (total, again)) :
      AddCarryRun sum word carry (total, over || again)

theorem add_carry_to_run {sum word : U64} {carry : Bool} {out : U64 × Bool}
    (h : checksum.add_carry sum word carry = ok out) :
    AddCarryRun sum word carry out := by
  unfold checksum.add_carry at h
  cases hfirst : core.num.U64.overflowing_add sum word with
  | mk first over =>
    cases carry with
    | true =>
      simp only [hfirst, lift, bind_ok, uncurry_apply_pair, ↓reduceIte] at h
      cases htotal : core.num.U64.overflowing_add first 1#u64 with
      | mk total again =>
        simp only [htotal, uncurry_apply_pair] at h
        have hout := Result.ok.injEq.mp h
        subst hout
        exact .carryTrue rfl hfirst htotal
    | false =>
      simp only [hfirst, lift, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
      cases htotal : core.num.U64.overflowing_add first 0#u64 with
      | mk total again =>
        simp only [htotal, uncurry_apply_pair] at h
        have hout := Result.ok.injEq.mp h
        subst hout
        exact .carryFalse rfl hfirst htotal

theorem add_carry_of_run {sum word : U64} {carry : Bool} {out : U64 × Bool}
    (run : AddCarryRun sum word carry out) :
    checksum.add_carry sum word carry = ok out := by
  unfold checksum.add_carry
  match run with
  | .carryTrue (isSet := hc) (firstAdd := hfirst) (carryAdd := htotal) =>
    simp only [hc, hfirst, lift, bind_ok, uncurry_apply_pair, ↓reduceIte, htotal]
  | .carryFalse (isClear := hc) (firstAdd := hfirst) (carryAdd := htotal) =>
    simp only [hc, hfirst, lift, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, htotal]

/-- `checksum::add_carry` returns `out` if and only if an `AddCarryRun` yields `out`. -/
theorem add_carry_effect (sum word : U64) (carry : Bool) (out : U64 × Bool) :
    checksum.add_carry sum word carry = ok out ↔ AddCarryRun sum word carry out :=
  ⟨add_carry_to_run, add_carry_of_run⟩

end CodecEffect
