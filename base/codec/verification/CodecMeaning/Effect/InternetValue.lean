module

public import FictionetCodec.Groups.checksum_Internet
public import CodecMeaning.Effect.Add
import Library

/-! # `checksum::Internet::value`, the one place proofs read it

`value` returns the bitwise complement of `self.sum` when no odd byte is
pending, or adds the pending high byte shifted left by eight with `add` and
returns the complement of that sum.

`internet_value_effect` states both outcomes as `InternetValueRun`, summing the
call step with `add` when it runs. This is the only file that unfolds
`checksum.Internet.value`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- What a run of `checksum::Internet::value` answers and the steps it takes. -/
inductive InternetValueRun (self : checksum.Internet) : U16 → Nat → Prop
  | even (noOdd : self.odd = none) :
      InternetValueRun self (~~~ self.sum) 1
  | odd {high : U8} {shifted sum1 : U16} {wa : Nat}
      (hasOdd : self.odd = some high)
      (shift : core.convert.num.FromU16U8.from high <<< 8#i32 = ok shifted)
      (add : AddRun self.sum shifted sum1 wa) :
      InternetValueRun self (~~~ sum1) (1 + wa)

/-- Every run of `checksum::Internet::value` produces the same value and step count. -/
theorem InternetValueRun.det {self : checksum.Internet} {out1 out2 : U16} {s1 s2 : Nat}
    (r1 : InternetValueRun self out1 s1) (r2 : InternetValueRun self out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .even (noOdd := _), .even (noOdd := _) => exact ⟨rfl, rfl⟩
  | .even (noOdd := ho1), .odd (hasOdd := ho2) .. => rw [ho1] at ho2; cases ho2
  | .odd (hasOdd := ho1) .., .even (noOdd := ho2) => rw [ho1] at ho2; cases ho2
  | .odd (hasOdd := ho1) (shift := hshl1) (add := hadd1),
    .odd (hasOdd := ho2) (shift := hshl2) (add := hadd2) =>
    rw [ho1, Option.some.injEq] at ho2
    subst ho2
    rw [hshl1, Result.ok.injEq] at hshl2
    subst hshl2
    obtain ⟨rfl, rfl⟩ := AddRun.det hadd1 hadd2
    exact ⟨rfl, rfl⟩

/-- Exact step count of `checksum::Internet::value` from its input. -/
noncomputable def internetValueSteps (self : checksum.Internet) : Nat :=
  open Classical in
  if h : ∃ out w, InternetValueRun self out w then
    h.choose_spec.choose
  else 0

theorem internet_value_to_run {self : checksum.Internet} {out : U16}
    (h : checksum.Internet.value self = ok out) :
    InternetValueRun self out (internetValueSteps self) := by
  have hrun : ∃ w, InternetValueRun self out w := by
    unfold checksum.Internet.value at h
    cases hodd : self.odd with
    | none =>
      rw [hodd] at h
      have hout := Result.ok.injEq.mp h
      subst hout
      exact ⟨_, .even hodd⟩
    | some high =>
      rw [hodd] at h
      simp only [lift, bind_ok] at h
      obtain ⟨shifted, hshl, hrest⟩ := Library.bind_ok_inv h
      obtain ⟨sum1, hadd, hret⟩ := Library.bind_ok_inv hrest
      have hradd := add_to_run hadd
      have hout := Result.ok.injEq.mp hret
      subst hout
      exact ⟨_, .odd hodd hshl hradd⟩
  obtain ⟨w, run⟩ := hrun
  have hst : internetValueSteps self = w := by
    unfold internetValueSteps
    have hex : ∃ o s, InternetValueRun self o s := ⟨out, w, run⟩
    simp only [hex, ↓reduceDIte]
    exact (InternetValueRun.det hex.choose_spec.choose_spec run).2
  rwa [hst]

theorem internet_value_of_run {self : checksum.Internet} {out : U16} {steps : Nat}
    (run : InternetValueRun self out steps) : checksum.Internet.value self = ok out := by
  unfold checksum.Internet.value
  match run with
  | .even (noOdd := hodd) => rw [hodd]
  | .odd (hasOdd := hodd) (shift := hshl) (add := hadd) =>
    rw [hodd]
    simp only [lift, bind_ok]
    rw [hshl, bind_ok, add_of_run hadd, bind_ok]

/-- `checksum::Internet::value` returns `out` if and only if an
`InternetValueRun` yields `out`. -/
theorem internet_value_effect (self : checksum.Internet) (out : U16) :
    checksum.Internet.value self = ok out ↔
      InternetValueRun self out (internetValueSteps self) :=
  ⟨internet_value_to_run, internet_value_of_run⟩

end CodecEffect
