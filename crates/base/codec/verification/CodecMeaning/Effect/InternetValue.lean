module

public import FictionetCodec.Groups.checksum_Internet
public import CodecMeaning.Effect.Add
import Library
public import FictionetCodec.Groups.checksum_Internet_Insts_Fictionet_codecParseBytewise_run
public import FictionetCodec.Groups.checksum_Internet_value
import all FictionetCodec.Groups.checksum_Internet_value

/-! # `checksum::Internet::value`, the one place proofs read it

`value` returns the bitwise complement of `self.sum` when no odd byte is
pending, or adds the pending high byte shifted left by eight with `add` and
returns the complement of that sum.

`internet_value_effect` states both outcomes as `InternetValueRun`. This is the
only file that unfolds `checksum.Internet.value`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- What a run of `checksum::Internet::value` answers. -/
inductive InternetValueRun (self : checksum.Internet) : U16 → Prop
  | even (noOdd : self.odd = none) :
      InternetValueRun self (~~~ self.sum)
  | odd {high : U8} {shifted sum1 : U16}
      (hasOdd : self.odd = some high)
      (shift : core.convert.num.FromU16U8.from high <<< 8#i32 = ok shifted)
      (add : AddRun self.sum shifted sum1) :
      InternetValueRun self (~~~ sum1)

theorem internet_value_to_run {self : checksum.Internet} {out : U16}
    (h : checksum.Internet.value self = ok out) :
    InternetValueRun self out := by
  unfold checksum.Internet.value at h
  cases hodd : self.odd with
  | none =>
    rw [hodd] at h
    have hout := Result.ok.injEq.mp h
    subst hout
    exact .even hodd
  | some high =>
    rw [hodd] at h
    simp only [lift, bind_ok] at h
    obtain ⟨shifted, hshl, hrest⟩ := Library.bind_ok_inv h
    obtain ⟨sum1, hadd, hret⟩ := Library.bind_ok_inv hrest
    have hradd := add_to_run hadd
    have hout := Result.ok.injEq.mp hret
    subst hout
    exact .odd hodd hshl hradd

theorem internet_value_of_run {self : checksum.Internet} {out : U16}
    (run : InternetValueRun self out) : checksum.Internet.value self = ok out := by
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
      InternetValueRun self out :=
  ⟨internet_value_to_run, internet_value_of_run⟩

end CodecEffect
