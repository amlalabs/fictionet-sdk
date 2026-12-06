module

public import FictionetCodec.Groups.checksum_add_carry

/-! # `checksum::add_carry`, the one place proofs read it

`add_carry` adds a 64-bit word and an incoming carry bit to a running 64-bit
sum, returning the wrapped sum and the combined carry out.

`add_carry_effect` states both carry-in branches as `AddCarryRun`, carrying the
one step the call takes. This is the only file that unfolds
`checksum.add_carry`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- What a run of `checksum::add_carry` answers and the step it takes. -/
inductive AddCarryRun (sum word : U64) (carry : Bool) : (U64 × Bool) → Nat → Prop
  | carryTrue {first total : U64} {over again : Bool}
      (isSet : carry = true)
      (firstAdd : core.num.U64.overflowing_add sum word = (first, over))
      (carryAdd : core.num.U64.overflowing_add first 1#u64 = (total, again)) :
      AddCarryRun sum word carry (total, over || again) 1
  | carryFalse {first total : U64} {over again : Bool}
      (isClear : carry = false)
      (firstAdd : core.num.U64.overflowing_add sum word = (first, over))
      (carryAdd : core.num.U64.overflowing_add first 0#u64 = (total, again)) :
      AddCarryRun sum word carry (total, over || again) 1

/-- Every run of `checksum::add_carry` produces the same pair and step count. -/
theorem AddCarryRun.det {sum word : U64} {carry : Bool} {out1 out2 : U64 × Bool} {s1 s2 : Nat}
    (r1 : AddCarryRun sum word carry out1 s1) (r2 : AddCarryRun sum word carry out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .carryTrue (firstAdd := hf1) (carryAdd := ht1) ..,
    .carryTrue (firstAdd := hf2) (carryAdd := ht2) .. =>
    rw [hf1, Prod.mk.injEq] at hf2
    obtain ⟨rfl, rfl⟩ := hf2
    rw [ht1, Prod.mk.injEq] at ht2
    obtain ⟨rfl, rfl⟩ := ht2
    exact ⟨rfl, rfl⟩
  | .carryTrue (isSet := hc1) .., .carryFalse (isClear := hc2) .. =>
    rw [hc1] at hc2
    exact absurd hc2 (by decide)
  | .carryFalse (isClear := hc1) .., .carryTrue (isSet := hc2) .. =>
    rw [hc1] at hc2
    exact absurd hc2 (by decide)
  | .carryFalse (firstAdd := hf1) (carryAdd := ht1) ..,
    .carryFalse (firstAdd := hf2) (carryAdd := ht2) .. =>
    rw [hf1, Prod.mk.injEq] at hf2
    obtain ⟨rfl, rfl⟩ := hf2
    rw [ht1, Prod.mk.injEq] at ht2
    obtain ⟨rfl, rfl⟩ := ht2
    exact ⟨rfl, rfl⟩

theorem add_carry_to_run {sum word : U64} {carry : Bool} {out : U64 × Bool}
    (h : checksum.add_carry sum word carry = ok out) :
    AddCarryRun sum word carry out 1 := by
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

theorem add_carry_of_run {sum word : U64} {carry : Bool} {out : U64 × Bool} {steps : Nat}
    (run : AddCarryRun sum word carry out steps) :
    checksum.add_carry sum word carry = ok out := by
  unfold checksum.add_carry
  match run with
  | .carryTrue (isSet := hc) (firstAdd := hfirst) (carryAdd := htotal) =>
    simp only [hc, hfirst, lift, bind_ok, uncurry_apply_pair, ↓reduceIte, htotal]
  | .carryFalse (isClear := hc) (firstAdd := hfirst) (carryAdd := htotal) =>
    simp only [hc, hfirst, lift, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, htotal]

/-- `checksum::add_carry` returns `out` if and only if an `AddCarryRun` yields `out`. -/
theorem add_carry_effect (sum word : U64) (carry : Bool) (out : U64 × Bool) :
    checksum.add_carry sum word carry = ok out ↔ AddCarryRun sum word carry out 1 :=
  ⟨add_carry_to_run, add_carry_of_run⟩

end CodecEffect
