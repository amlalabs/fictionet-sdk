module

public import FictionetCodec.Groups.checksum_add_wide

/-! # `checksum::add_wide`, the one place proofs read it

`add_wide` adds two 64-bit words and folds a carry out of bit 63 back into the
sum.

`add_wide_effect` states both outcomes as `AddWideRun`, carrying the one step
the call takes. This is the only file that unfolds `checksum.add_wide`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- What a run of `checksum::add_wide` answers and the step it takes. -/
inductive AddWideRun (sum word : U64) : U64 → Nat → Prop
  | carry {total out : U64}
      (overflow : core.num.U64.overflowing_add sum word = (total, true))
      (inc : total + 1#u64 = ok out) :
      AddWideRun sum word out 1
  | noCarry {total : U64}
      (overflow : core.num.U64.overflowing_add sum word = (total, false)) :
      AddWideRun sum word total 1

/-- Every run of `checksum::add_wide` produces the same value and step count. -/
theorem AddWideRun.det {sum word out1 out2 : U64} {s1 s2 : Nat}
    (r1 : AddWideRun sum word out1 s1) (r2 : AddWideRun sum word out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .carry (overflow := hadd1) (inc := hinc1), .carry (overflow := hadd2) (inc := hinc2) =>
    rw [hadd1, Prod.mk.injEq] at hadd2
    obtain ⟨rfl, _⟩ := hadd2
    rw [hinc1, Result.ok.injEq] at hinc2
    exact ⟨hinc2, rfl⟩
  | .carry (overflow := hadd1) .., .noCarry (overflow := hadd2) =>
    rw [hadd1, Prod.mk.injEq] at hadd2
    exact absurd hadd2.2 (by decide)
  | .noCarry (overflow := hadd1), .carry (overflow := hadd2) .. =>
    rw [hadd1, Prod.mk.injEq] at hadd2
    exact absurd hadd2.2 (by decide)
  | .noCarry (overflow := hadd1), .noCarry (overflow := hadd2) =>
    rw [hadd1, Prod.mk.injEq] at hadd2
    exact ⟨hadd2.1, rfl⟩

theorem add_wide_to_run {sum word out : U64} (h : checksum.add_wide sum word = ok out) :
    AddWideRun sum word out 1 := by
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

theorem add_wide_of_run {sum word out : U64} {steps : Nat}
    (run : AddWideRun sum word out steps) : checksum.add_wide sum word = ok out := by
  unfold checksum.add_wide
  match run with
  | .carry (overflow := hadd) (inc := hinc) =>
    simp only [hadd, lift, bind_ok, uncurry_apply_pair, ↓reduceIte]
    exact hinc
  | .noCarry (overflow := hadd) =>
    simp only [hadd, lift, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

/-- `checksum::add_wide` returns `out` if and only if an `AddWideRun` yields `out`. -/
theorem add_wide_effect (sum word out : U64) :
    checksum.add_wide sum word = ok out ↔ AddWideRun sum word out 1 :=
  ⟨add_wide_to_run, add_wide_of_run⟩

end CodecEffect
