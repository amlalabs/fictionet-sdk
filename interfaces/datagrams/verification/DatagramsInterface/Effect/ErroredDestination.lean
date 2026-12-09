import FictionetInterfaceDatagrams.Groups.ErroredSharedASliceU8_header_at
import DatagramsInterface.Effect.ErroredSource
import Library

/-! # `Errored.destination`, the one place proofs read it

`ErroredSharedASliceU8.destination self` delegates to `Errored.source` when
`self.start = 0`; otherwise it checks `ipv6` and reads the destination address
via `sixteen` at offset 24 (IPv6) or `four` at offset 16 (IPv4).

`errored_destination_effect` states its run as `ErroredDestinationRun`. This is
the only file that unfolds `ErroredSharedASliceU8.destination`. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- What a run of `Errored.destination` answers. -/
inductive ErroredDestinationRun (self : Errored (Slice U8)) :
    fictionet_core.addresses.Address → Prop
  /-- `self.start = 0`: delegates to `Errored.source`. -/
  | same_as_source {out : fictionet_core.addresses.Address}
      (start_zero : self.start = 0#u32)
      (src_run : ErroredSourceRun self out) :
      ErroredDestinationRun self out
  /-- `self.start ≠ 0` and IPv6: reads 16-byte destination at offset 24. -/
  | v6 {a : Std.Array U8 16#usize}
      (start_nz : self.start ≠ 0#u32)
      (ipv6 : ErroredSharedASliceU8.ipv6 self = ok true)
      (six_run : SixteenRun self.packet 24#usize a) :
      ErroredDestinationRun self (.V6 a)
  /-- `self.start ≠ 0` and IPv4: reads 4-byte destination at offset 16. -/
  | v4 {a : Std.Array U8 4#usize}
      (start_nz : self.start ≠ 0#u32)
      (ipv4 : ErroredSharedASliceU8.ipv6 self = ok false)
      (four_run : FourRun self.packet 16#usize a) :
      ErroredDestinationRun self (.V4 a)

theorem errored_destination_to_run {self : Errored (Slice U8)}
    {out : fictionet_core.addresses.Address}
    (h : ErroredSharedASliceU8.destination self = ok out) :
    ErroredDestinationRun self out := by
  unfold ErroredSharedASliceU8.destination at h
  by_cases hz : self.start = 0#u32
  · simp only [hz, ↓reduceIte] at h ⊢
    exact .same_as_source hz (errored_source_to_run h)
  · simp only [hz, ↓reduceIte] at h ⊢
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
    {out : fictionet_core.addresses.Address}
    (run : ErroredDestinationRun self out) :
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
      ErroredDestinationRun self out :=
  ⟨errored_destination_to_run, errored_destination_of_run⟩

end DatagramsEffect
