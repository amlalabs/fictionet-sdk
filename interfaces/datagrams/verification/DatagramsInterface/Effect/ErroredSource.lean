import FictionetInterfaceDatagrams.Groups.ErroredSharedASliceU8_header_at
import DatagramsInterface.Effect.ErroredHeaderAt
import DatagramsInterface.Effect.ErroredIpv6
import DatagramsInterface.Effect.Four
import DatagramsInterface.Effect.Sixteen
import Library

/-! # `Errored.source`, the one place proofs read it

`ErroredSharedASliceU8.source self` finds the IP header offset (`header_at`)
and IP version (`ipv6`), then reads the source address via `sixteen` at
`at + 8` for IPv6 or `four` at `at + 12` for IPv4.

`errored_source_effect` states its run as `ErroredSourceRun`, summing the call
step with `header_at` (`1`), `ipv6` (`3`), and `sixteen` or `four`. This is the
only file that unfolds `ErroredSharedASliceU8.source`. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- What a run of `Errored.source` answers and the steps it takes. -/
inductive ErroredSourceRun (self : Errored (Slice U8)) :
    fictionet_core.addresses.Address → Nat → Prop
  /-- IPv6 header: reads 16-byte source address at `at + 8`. -/
  | v6 {at_ off : Usize} {a : Std.Array U8 16#usize} {w_six : Nat}
      (hdr_at : ErroredSharedASliceU8.header_at self = ok at_)
      (ipv6 : ErroredSharedASliceU8.ipv6 self = ok true)
      (add8 : at_ + 8#usize = ok off)
      (six_run : SixteenRun self.packet off a w_six) :
      ErroredSourceRun self (.V6 a) (1 + 1 + 3 + w_six)
  /-- IPv4 header: reads 4-byte source address at `at + 12`. -/
  | v4 {at_ off : Usize} {a : Std.Array U8 4#usize} {w_four : Nat}
      (hdr_at : ErroredSharedASliceU8.header_at self = ok at_)
      (ipv4 : ErroredSharedASliceU8.ipv6 self = ok false)
      (add12 : at_ + 12#usize = ok off)
      (four_run : FourRun self.packet off a w_four) :
      ErroredSourceRun self (.V4 a) (1 + 1 + 3 + w_four)

/-- Every run of `Errored.source` produces the same address and step count. -/
theorem ErroredSourceRun.det {self : Errored (Slice U8)}
    {o1 o2 : fictionet_core.addresses.Address} {s1 s2 : Nat}
    (r1 : ErroredSourceRun self o1 s1) (r2 : ErroredSourceRun self o2 s2) :
    o1 = o2 ∧ s1 = s2 := by
  match r1, r2 with
  | .v6 (hdr_at := ha1) (add8 := ho1) (six_run := hs1) ..,
    .v6 (hdr_at := ha2) (add8 := ho2) (six_run := hs2) .. =>
    cases Library.ok_inj (ha1.symm.trans ha2)
    cases Library.ok_inj (ho1.symm.trans ho2)
    obtain ⟨rfl, rfl⟩ := SixteenRun.det hs1 hs2
    exact ⟨rfl, rfl⟩
  | .v6 (ipv6 := hv1) .., .v4 (ipv4 := hv2) .. =>
    cases Library.ok_inj (hv1.symm.trans hv2)
  | .v4 (ipv4 := hv1) .., .v6 (ipv6 := hv2) .. =>
    cases Library.ok_inj (hv1.symm.trans hv2)
  | .v4 (hdr_at := ha1) (add12 := ho1) (four_run := hf1) ..,
    .v4 (hdr_at := ha2) (add12 := ho2) (four_run := hf2) .. =>
    cases Library.ok_inj (ha1.symm.trans ha2)
    cases Library.ok_inj (ho1.symm.trans ho2)
    obtain ⟨rfl, rfl⟩ := FourRun.det hf1 hf2
    exact ⟨rfl, rfl⟩

/-- Exact step count of `Errored.source` from its input. -/
noncomputable def erroredSourceSteps (self : Errored (Slice U8)) : Nat :=
  if erroredIsIpv6 self then
    1 + 1 + 3 + sixteenSteps self.packet (if self.start = 0#u32 then 16#usize else 8#usize)
  else
    1 + 1 + 3 + 1

theorem errored_source_to_run {self : Errored (Slice U8)}
    {out : fictionet_core.addresses.Address}
    (h : ErroredSharedASliceU8.source self = ok out) :
    ErroredSourceRun self out (erroredSourceSteps self) := by
  unfold ErroredSharedASliceU8.source at h
  obtain ⟨at_, hat, h1⟩ := Library.bind_ok_inv h
  obtain ⟨b, hv, h2⟩ := Library.bind_ok_inv h1
  have hateq : at_ = erroredHeaderAt self :=
    Library.ok_inj (hat.symm.trans (errored_header_at_eq self))
  have hbeq : b = erroredIsIpv6 self :=
    Library.ok_inj (hv.symm.trans (errored_ipv6_eq self))
  subst hbeq
  cases hflag : erroredIsIpv6 self with
  | true =>
    rw [hflag] at hv h2
    simp only [↓reduceIte] at h2
    obtain ⟨off, hoff, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨a, hsix, hret⟩ := Library.bind_ok_inv h3
    cases Library.ok_inj hret
    have hoff_eq : off = (if self.start = 0#u32 then 16#usize else 8#usize) := by
      have hv_off := Library.add_val hoff
      apply UScalar.eq_of_val_eq
      rw [hv_off, hateq]
      unfold erroredHeaderAt
      by_cases hs : self.start = 0#u32 <;> simp [hs]
    simp only [erroredSourceSteps, hflag, ↓reduceIte, ← hoff_eq]
    exact .v6 hat hv hoff (sixteen_to_run hsix)
  | false =>
    rw [hflag] at hv h2
    simp only [Bool.false_eq_true, ↓reduceIte] at h2
    obtain ⟨off, hoff, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨a, hfour, hret⟩ := Library.bind_ok_inv h3
    cases Library.ok_inj hret
    simp only [erroredSourceSteps, hflag, Bool.false_eq_true, ↓reduceIte]
    exact .v4 hat hv hoff (four_to_run hfour)

theorem errored_source_of_run {self : Errored (Slice U8)}
    {out : fictionet_core.addresses.Address} {steps : Nat}
    (run : ErroredSourceRun self out steps) :
    ErroredSharedASliceU8.source self = ok out := by
  unfold ErroredSharedASliceU8.source
  match run with
  | .v6 (hdr_at := hat) (ipv6 := hv) (add8 := hoff) (six_run := hsix) =>
    rw [hat, bind_ok, hv, bind_ok]
    simp only [↓reduceIte]
    rw [hoff, bind_ok, sixteen_of_run hsix, bind_ok]
  | .v4 (hdr_at := hat) (ipv4 := hv) (add12 := hoff) (four_run := hfour) =>
    rw [hat, bind_ok, hv, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hoff, bind_ok, four_of_run hfour, bind_ok]

/-- `Errored.source` returns `out` if and only if an `ErroredSourceRun` yields `out`. -/
theorem errored_source_effect (self : Errored (Slice U8))
    (out : fictionet_core.addresses.Address) :
    ErroredSharedASliceU8.source self = ok out ↔
      ErroredSourceRun self out (erroredSourceSteps self) :=
  ⟨errored_source_to_run, errored_source_of_run⟩

end DatagramsEffect
