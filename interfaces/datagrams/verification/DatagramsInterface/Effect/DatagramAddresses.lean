import FictionetInterfaceDatagrams.Groups.DatagramSharedASliceU8_addresses
import DatagramsInterface.Effect.DatagramHasIpv6Header
import DatagramsInterface.Effect.Four
import DatagramsInterface.Effect.Sixteen
import Library

/-! # `Datagram.addresses`, the one place proofs read it

`DatagramSharedASliceU8.addresses self` checks `has_ipv6_header`: for IPv6 it
reads source and destination via `sixteen` at offsets 8 and 24; for IPv4 it
reads them via `four` at offsets 12 and 16.

`datagram_addresses_effect` states its run as `DatagramAddressesRun`. This is
the only file that unfolds `DatagramSharedASliceU8.addresses`. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- What a run of `Datagram.addresses` answers. -/
inductive DatagramAddressesRun (self : Datagram (Slice U8)) :
    (fictionet_core.addresses.Address × fictionet_core.addresses.Address) → Prop
  /-- IPv6 header: reads 16-byte source at offset 8 and destination at offset 24. -/
  | v6 {src dst : Std.Array U8 16#usize}
      (ipv6 : DatagramSharedASliceU8.has_ipv6_header self = ok true)
      (src_run : SixteenRun self.packet 8#usize src)
      (dst_run : SixteenRun self.packet 24#usize dst) :
      DatagramAddressesRun self (.V6 src, .V6 dst)
  /-- IPv4 header: reads 4-byte source at offset 12 and destination at offset 16. -/
  | v4 {src dst : Std.Array U8 4#usize}
      (ipv4 : DatagramSharedASliceU8.has_ipv6_header self = ok false)
      (src_run : FourRun self.packet 12#usize src)
      (dst_run : FourRun self.packet 16#usize dst) :
      DatagramAddressesRun self (.V4 src, .V4 dst)

theorem datagram_addresses_to_run {self : Datagram (Slice U8)}
    {out : fictionet_core.addresses.Address × fictionet_core.addresses.Address}
    (h : DatagramSharedASliceU8.addresses self = ok out) :
    DatagramAddressesRun self out := by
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
    exact .v6 hv (sixteen_to_run hsrc) (sixteen_to_run hdst)
  | false =>
    rw [hflag] at hv h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨src, hsrc, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨dst, hdst, hret⟩ := Library.bind_ok_inv h2
    cases Library.ok_inj hret
    exact .v4 hv (four_to_run hsrc) (four_to_run hdst)

theorem datagram_addresses_of_run {self : Datagram (Slice U8)}
    {out : fictionet_core.addresses.Address × fictionet_core.addresses.Address}
    (run : DatagramAddressesRun self out) :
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
      DatagramAddressesRun self out :=
  ⟨datagram_addresses_to_run, datagram_addresses_of_run⟩

end DatagramsEffect
