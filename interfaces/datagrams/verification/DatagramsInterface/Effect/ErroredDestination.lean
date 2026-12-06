import FictionetInterfaceDatagrams.Groups.ErroredSharedASliceU8_header_at
import DatagramsInterface.Effect.ErroredSource
import Library

/-! # `Errored.destination`, the one place proofs read it

`ErroredSharedASliceU8.destination self` delegates to `Errored.source` when
`self.start = 0`; otherwise it checks `ipv6` and reads the destination address
via `sixteen` at offset 24 (IPv6) or `four` at offset 16 (IPv4).

`errored_destination_effect` states its run as `ErroredDestinationRun`, summing
the call step with `source`, or with `ipv6` (`3`) and `sixteen`/`four`. This is
the only file that unfolds `ErroredSharedASliceU8.destination`. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- What a run of `Errored.destination` answers and the steps it takes. -/
inductive ErroredDestinationRun (self : Errored (Slice U8)) :
    fictionet_core.addresses.Address → Nat → Prop
  /-- `self.start = 0`: delegates to `Errored.source`. -/
  | same_as_source {out : fictionet_core.addresses.Address} {w_src : Nat}
      (start_zero : self.start = 0#u32)
      (src_run : ErroredSourceRun self out w_src) :
      ErroredDestinationRun self out (1 + w_src)
  /-- `self.start ≠ 0` and IPv6: reads 16-byte destination at offset 24. -/
  | v6 {a : Std.Array U8 16#usize} {w_six : Nat}
      (start_nz : self.start ≠ 0#u32)
      (ipv6 : ErroredSharedASliceU8.ipv6 self = ok true)
      (six_run : SixteenRun self.packet 24#usize a w_six) :
      ErroredDestinationRun self (.V6 a) (1 + 3 + w_six)
  /-- `self.start ≠ 0` and IPv4: reads 4-byte destination at offset 16. -/
  | v4 {a : Std.Array U8 4#usize} {w_four : Nat}
      (start_nz : self.start ≠ 0#u32)
      (ipv4 : ErroredSharedASliceU8.ipv6 self = ok false)
      (four_run : FourRun self.packet 16#usize a w_four) :
      ErroredDestinationRun self (.V4 a) (1 + 3 + w_four)

/-- Every run of `Errored.destination` produces the same address and step count. -/
theorem ErroredDestinationRun.det {self : Errored (Slice U8)}
    {o1 o2 : fictionet_core.addresses.Address} {s1 s2 : Nat}
    (r1 : ErroredDestinationRun self o1 s1) (r2 : ErroredDestinationRun self o2 s2) :
    o1 = o2 ∧ s1 = s2 := by
  match r1, r2 with
  | .same_as_source (src_run := hs1) .., .same_as_source (src_run := hs2) .. =>
    obtain ⟨rfl, rfl⟩ := ErroredSourceRun.det hs1 hs2
    exact ⟨rfl, rfl⟩
  | .same_as_source (start_zero := hz1) .., .v6 (start_nz := hnz2) .. =>
    exact absurd hz1 hnz2
  | .same_as_source (start_zero := hz1) .., .v4 (start_nz := hnz2) .. =>
    exact absurd hz1 hnz2
  | .v6 (start_nz := hnz1) .., .same_as_source (start_zero := hz2) .. =>
    exact absurd hz2 hnz1
  | .v6 (six_run := hs1) .., .v6 (six_run := hs2) .. =>
    obtain ⟨rfl, rfl⟩ := SixteenRun.det hs1 hs2
    exact ⟨rfl, rfl⟩
  | .v6 (ipv6 := hv1) .., .v4 (ipv4 := hv2) .. =>
    cases Library.ok_inj (hv1.symm.trans hv2)
  | .v4 (start_nz := hnz1) .., .same_as_source (start_zero := hz2) .. =>
    exact absurd hz2 hnz1
  | .v4 (ipv4 := hv1) .., .v6 (ipv6 := hv2) .. =>
    cases Library.ok_inj (hv1.symm.trans hv2)
  | .v4 (four_run := hf1) .., .v4 (four_run := hf2) .. =>
    obtain ⟨rfl, rfl⟩ := FourRun.det hf1 hf2
    exact ⟨rfl, rfl⟩

/-- Exact step count of `Errored.destination` from its input. -/
noncomputable def erroredDestinationSteps (self : Errored (Slice U8)) : Nat :=
  if self.start = 0#u32 then
    1 + erroredSourceSteps self
  else if erroredIsIpv6 self then
    1 + 3 + sixteenSteps self.packet 24#usize
  else
    1 + 3 + 1

theorem errored_destination_to_run {self : Errored (Slice U8)}
    {out : fictionet_core.addresses.Address}
    (h : ErroredSharedASliceU8.destination self = ok out) :
    ErroredDestinationRun self out (erroredDestinationSteps self) := by
  unfold ErroredSharedASliceU8.destination at h
  by_cases hz : self.start = 0#u32
  · simp only [hz, ↓reduceIte, erroredDestinationSteps] at h ⊢
    exact .same_as_source hz (errored_source_to_run h)
  · simp only [hz, ↓reduceIte, erroredDestinationSteps] at h ⊢
    obtain ⟨b, hv, h1⟩ := Library.bind_ok_inv h
    have hbeq : b = erroredIsIpv6 self :=
      Library.ok_inj (hv.symm.trans (errored_ipv6_eq self))
    subst hbeq
    cases hflag : erroredIsIpv6 self with
    | true =>
      rw [hflag] at hv h1
      simp only [↓reduceIte] at h1 ⊢
      obtain ⟨a, hsix, hret⟩ := Library.bind_ok_inv h1
      cases Library.ok_inj hret
      exact .v6 hz hv (sixteen_to_run hsix)
    | false =>
      rw [hflag] at hv h1
      simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      obtain ⟨a, hfour, hret⟩ := Library.bind_ok_inv h1
      cases Library.ok_inj hret
      exact .v4 hz hv (four_to_run hfour)

theorem errored_destination_of_run {self : Errored (Slice U8)}
    {out : fictionet_core.addresses.Address} {steps : Nat}
    (run : ErroredDestinationRun self out steps) :
    ErroredSharedASliceU8.destination self = ok out := by
  unfold ErroredSharedASliceU8.destination
  match run with
  | .same_as_source (start_zero := hz) (src_run := hsrc) =>
    simp only [hz, ↓reduceIte]
    exact errored_source_of_run hsrc
  | .v6 (start_nz := hnz) (ipv6 := hv) (six_run := hsix) =>
    simp only [hnz, ↓reduceIte]
    rw [hv, bind_ok]
    simp only [↓reduceIte]
    rw [sixteen_of_run hsix, bind_ok]
  | .v4 (start_nz := hnz) (ipv4 := hv) (four_run := hfour) =>
    simp only [hnz, ↓reduceIte]
    rw [hv, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [four_of_run hfour, bind_ok]

/-- `Errored.destination` returns `out` if and only if an `ErroredDestinationRun` yields `out`. -/
theorem errored_destination_effect (self : Errored (Slice U8))
    (out : fictionet_core.addresses.Address) :
    ErroredSharedASliceU8.destination self = ok out ↔
      ErroredDestinationRun self out (erroredDestinationSteps self) :=
  ⟨errored_destination_to_run, errored_destination_of_run⟩

end DatagramsEffect
