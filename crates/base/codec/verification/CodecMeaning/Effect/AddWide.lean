module

public import FictionetCodec.Groups.checksum_add_wide
import all FictionetCodec.Groups.checksum_add_wide

/-! # `checksum::add_wide`, the one place proofs read it

`add_wide` adds two 64-bit words and folds a carry out of bit 63 back into the
sum.

`add_wide_effect` states both outcomes as `AddWideRun`. This is the only file
that unfolds `checksum.add_wide`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- What a run of `checksum::add_wide` answers. -/
inductive AddWideRun (sum word : U64) : U64 → Prop
  | carry {total out : U64}
      (overflow : core.num.U64.overflowing_add sum word = (total, true))
      (inc : total + 1#u64 = ok out) :
      AddWideRun sum word out
  | noCarry {total : U64}
      (overflow : core.num.U64.overflowing_add sum word = (total, false)) :
      AddWideRun sum word total

theorem add_wide_to_run {sum word out : U64} (h : checksum.add_wide sum word = ok out) :
    AddWideRun sum word out := by
  unfold checksum.add_wide at h
  cases hadd : core.num.U64.overflowing_add sum word with
  | mk total flag =>
    simp only [hadd, lift, bind_ok, uncurry_apply_pair] at h
    cases flag with
    | true =>
      simp only [↓reduceIte] at h
      exact .carry hadd h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hout := Result.ok.injEq.mp h
      subst hout
      exact .noCarry hadd

theorem add_wide_of_run {sum word out : U64}
    (run : AddWideRun sum word out) : checksum.add_wide sum word = ok out := by
  unfold checksum.add_wide
  match run with
  | .carry (overflow := hadd) (inc := hinc) =>
    simp only [hadd, lift, bind_ok, uncurry_apply_pair, ↓reduceIte]
    exact hinc
  | .noCarry (overflow := hadd) =>
    simp only [hadd, lift, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

/-- `checksum::add_wide` returns `out` if and only if an `AddWideRun` yields `out`. -/
theorem add_wide_effect (sum word out : U64) :
    checksum.add_wide sum word = ok out ↔ AddWideRun sum word out :=
  ⟨add_wide_to_run, add_wide_of_run⟩

end CodecEffect
