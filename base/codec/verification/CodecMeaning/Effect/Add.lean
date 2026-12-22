module

public import FictionetCodec.Groups.checksum_add
import all FictionetCodec.Groups.checksum_add

/-! # `checksum::add`, the one place proofs read it

`add` adds two 16-bit words and folds a carry out of bit 15 back into the sum.

`add_effect` states both outcomes as `AddRun`. This is the only file that
unfolds `checksum.add`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- What a run of `checksum::add` answers. -/
inductive AddRun (sum word : U16) : U16 → Prop
  | carry {total out : U16}
      (overflow : core.num.U16.overflowing_add sum word = (total, true))
      (inc : total + 1#u16 = ok out) :
      AddRun sum word out
  | noCarry {total : U16}
      (overflow : core.num.U16.overflowing_add sum word = (total, false)) :
      AddRun sum word total

theorem add_to_run {sum word out : U16} (h : checksum.add sum word = ok out) :
    AddRun sum word out := by
  unfold checksum.add at h
  cases hadd : core.num.U16.overflowing_add sum word with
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

theorem add_of_run {sum word out : U16}
    (run : AddRun sum word out) : checksum.add sum word = ok out := by
  unfold checksum.add
  match run with
  | .carry (overflow := hadd) (inc := hinc) =>
    simp only [hadd, lift, bind_ok, uncurry_apply_pair, ↓reduceIte]
    exact hinc
  | .noCarry (overflow := hadd) =>
    simp only [hadd, lift, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

/-- `checksum::add` returns `out` if and only if an `AddRun` yields `out`. -/
theorem add_effect (sum word out : U16) :
    checksum.add sum word = ok out ↔ AddRun sum word out :=
  ⟨add_to_run, add_of_run⟩

end CodecEffect
