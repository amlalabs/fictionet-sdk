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

`errored_source_effect` states its run as `ErroredSourceRun`. This is the only
file that unfolds `ErroredSharedASliceU8.source`. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- What a run of `Errored.source` answers. -/
inductive ErroredSourceRun (self : Errored (Slice U8)) :
    fictionet_core.addresses.Address → Prop
  /-- IPv6 header: reads 16-byte source address at `at + 8`. -/
  | v6 {at_ off : Usize} {a : Std.Array U8 16#usize}
      (hdr_at : ErroredSharedASliceU8.header_at self = ok at_)
      (ipv6 : ErroredSharedASliceU8.ipv6 self = ok true)
      (add8 : at_ + 8#usize = ok off)
      (six_run : SixteenRun self.packet off a) :
      ErroredSourceRun self (.V6 a)
  /-- IPv4 header: reads 4-byte source address at `at + 12`. -/
  | v4 {at_ off : Usize} {a : Std.Array U8 4#usize}
      (hdr_at : ErroredSharedASliceU8.header_at self = ok at_)
      (ipv4 : ErroredSharedASliceU8.ipv6 self = ok false)
      (add12 : at_ + 12#usize = ok off)
      (four_run : FourRun self.packet off a) :
      ErroredSourceRun self (.V4 a)

theorem errored_source_to_run {self : Errored (Slice U8)}
    {out : fictionet_core.addresses.Address}
    (h : ErroredSharedASliceU8.source self = ok out) :
    ErroredSourceRun self out := by
  unfold ErroredSharedASliceU8.source at h
  obtain ⟨at_, hat, h1⟩ := Library.bind_ok_inv h
  obtain ⟨b, hv, h2⟩ := Library.bind_ok_inv h1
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
    exact .v6 hat hv hoff (sixteen_to_run hsix)
  | false =>
    rw [hflag] at hv h2
    simp only [Bool.false_eq_true, ↓reduceIte] at h2
    obtain ⟨off, hoff, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨a, hfour, hret⟩ := Library.bind_ok_inv h3
    cases Library.ok_inj hret
    exact .v4 hat hv hoff (four_to_run hfour)

theorem errored_source_of_run {self : Errored (Slice U8)}
    {out : fictionet_core.addresses.Address}
    (run : ErroredSourceRun self out) :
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
      ErroredSourceRun self out :=
  ⟨errored_source_to_run, errored_source_of_run⟩

end DatagramsEffect
