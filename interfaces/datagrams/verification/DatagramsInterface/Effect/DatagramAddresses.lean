import FictionetInterfaceDatagrams.Groups.DatagramSharedASliceU8_addresses
import DatagramsInterface.Effect.DatagramHasIpv6Header
import DatagramsInterface.Effect.Four
import DatagramsInterface.Effect.Sixteen
import Library

/-! # `Datagram.addresses`, the one place proofs read it

`DatagramSharedASliceU8.addresses self` checks `has_ipv6_header`: for IPv6 it
reads source and destination via `sixteen` at offsets 8 and 24; for IPv4 it
reads them via `four` at offsets 12 and 16.

`datagram_addresses_effect` states its run as `DatagramAddressesRun`, summing
the call step with `has_ipv6_header` (`2` steps) and the two address reads.
This is the only file that unfolds `DatagramSharedASliceU8.addresses`. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- What a run of `Datagram.addresses` answers and the steps it takes. -/
inductive DatagramAddressesRun (self : Datagram (Slice U8)) :
    (fictionet_core.addresses.Address × fictionet_core.addresses.Address) → Nat → Prop
  /-- IPv6 header: reads 16-byte source at offset 8 and destination at offset 24. -/
  | v6 {src dst : Std.Array U8 16#usize} {w1 w2 : Nat}
      (ipv6 : DatagramSharedASliceU8.has_ipv6_header self = ok true)
      (src_run : SixteenRun self.packet 8#usize src w1)
      (dst_run : SixteenRun self.packet 24#usize dst w2) :
      DatagramAddressesRun self (.V6 src, .V6 dst) (1 + 2 + w1 + w2)
  /-- IPv4 header: reads 4-byte source at offset 12 and destination at offset 16. -/
  | v4 {src dst : Std.Array U8 4#usize} {w1 w2 : Nat}
      (ipv4 : DatagramSharedASliceU8.has_ipv6_header self = ok false)
      (src_run : FourRun self.packet 12#usize src w1)
      (dst_run : FourRun self.packet 16#usize dst w2) :
      DatagramAddressesRun self (.V4 src, .V4 dst) (1 + 2 + w1 + w2)

/-- Every run of `Datagram.addresses` produces the same address pair and step count. -/
theorem DatagramAddressesRun.det {self : Datagram (Slice U8)}
    {o1 o2 : fictionet_core.addresses.Address × fictionet_core.addresses.Address}
    {s1 s2 : Nat}
    (r1 : DatagramAddressesRun self o1 s1) (r2 : DatagramAddressesRun self o2 s2) :
    o1 = o2 ∧ s1 = s2 := by
  match r1, r2 with
  | .v6 (src_run := hs1) (dst_run := hd1) .., .v6 (src_run := hs2) (dst_run := hd2) .. =>
    obtain ⟨rfl, rfl⟩ := SixteenRun.det hs1 hs2
    obtain ⟨rfl, rfl⟩ := SixteenRun.det hd1 hd2
    exact ⟨rfl, rfl⟩
  | .v6 (ipv6 := hv1) .., .v4 (ipv4 := hv2) .. =>
    cases Library.ok_inj (hv1.symm.trans hv2)
  | .v4 (ipv4 := hv1) .., .v6 (ipv6 := hv2) .. =>
    cases Library.ok_inj (hv1.symm.trans hv2)
  | .v4 (src_run := hs1) (dst_run := hd1) .., .v4 (src_run := hs2) (dst_run := hd2) .. =>
    obtain ⟨rfl, rfl⟩ := FourRun.det hs1 hs2
    obtain ⟨rfl, rfl⟩ := FourRun.det hd1 hd2
    exact ⟨rfl, rfl⟩

/-- Exact step count of `Datagram.addresses` from its input. -/
noncomputable def datagramAddressesSteps (self : Datagram (Slice U8)) : Nat :=
  if datagramIsIpv6 self then
    1 + 2 + sixteenSteps self.packet 8#usize + sixteenSteps self.packet 24#usize
  else
    1 + 2 + 1 + 1

theorem datagram_addresses_to_run {self : Datagram (Slice U8)}
    {out : fictionet_core.addresses.Address × fictionet_core.addresses.Address}
    (h : DatagramSharedASliceU8.addresses self = ok out) :
    DatagramAddressesRun self out (datagramAddressesSteps self) := by
  unfold DatagramSharedASliceU8.addresses at h
  obtain ⟨b, hv, h1⟩ := Library.bind_ok_inv h
  have hbeq : b = datagramIsIpv6 self := Library.ok_inj (hv.symm.trans (datagram_has_ipv6_header_eq self))
  subst hbeq
  cases hflag : datagramIsIpv6 self with
  | true =>
    rw [hflag] at hv h1
    simp only [↓reduceIte] at h1
    obtain ⟨src, hsrc, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨dst, hdst, hret⟩ := Library.bind_ok_inv h2
    cases Library.ok_inj hret
    simp only [datagramAddressesSteps, hflag, ↓reduceIte]
    exact .v6 hv (sixteen_to_run hsrc) (sixteen_to_run hdst)
  | false =>
    rw [hflag] at hv h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨src, hsrc, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨dst, hdst, hret⟩ := Library.bind_ok_inv h2
    cases Library.ok_inj hret
    simp only [datagramAddressesSteps, hflag, Bool.false_eq_true, ↓reduceIte]
    exact .v4 hv (four_to_run hsrc) (four_to_run hdst)

theorem datagram_addresses_of_run {self : Datagram (Slice U8)}
    {out : fictionet_core.addresses.Address × fictionet_core.addresses.Address} {steps : Nat}
    (run : DatagramAddressesRun self out steps) :
    DatagramSharedASliceU8.addresses self = ok out := by
  unfold DatagramSharedASliceU8.addresses
  match run with
  | .v6 (ipv6 := hv) (src_run := hsrc) (dst_run := hdst) =>
    rw [hv, bind_ok]
    simp only [↓reduceIte]
    rw [sixteen_of_run hsrc, bind_ok, sixteen_of_run hdst, bind_ok]
  | .v4 (ipv4 := hv) (src_run := hsrc) (dst_run := hdst) =>
    rw [hv, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [four_of_run hsrc, bind_ok, four_of_run hdst, bind_ok]

/-- `Datagram.addresses` returns `out` if and only if a `DatagramAddressesRun` yields `out`. -/
theorem datagram_addresses_effect (self : Datagram (Slice U8))
    (out : fictionet_core.addresses.Address × fictionet_core.addresses.Address) :
    DatagramSharedASliceU8.addresses self = ok out ↔
      DatagramAddressesRun self out (datagramAddressesSteps self) :=
  ⟨datagram_addresses_to_run, datagram_addresses_of_run⟩

end DatagramsEffect
