import FictionetInterfaceDatagrams.Groups.DatagramSharedASliceU8_addresses
import Library

/-! # The logical source and destination of a datagram

`datagram_addresses_effect` describes the address pair produced from the
typed endpoints and converted to network-order bytes. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- An address pair with the datagram's recorded family and endpoint values. -/
inductive DatagramAddressesRun (self : Datagram (Slice U8)) :
    (fictionet_core.addresses.Address × fictionet_core.addresses.Address) → Prop
  | v6 {src dst : U128}
      (endpoints : self.endpoints = .V6 src dst) :
      DatagramAddressesRun self
        (.V6 (core.num.U128.to_be_bytes src), .V6 (core.num.U128.to_be_bytes dst))
  | v4 {src dst : U32}
      (endpoints : self.endpoints = .V4 src dst) :
      DatagramAddressesRun self
        (.V4 (core.num.U32.to_be_bytes src), .V4 (core.num.U32.to_be_bytes dst))

theorem datagram_addresses_to_run {self : Datagram (Slice U8)}
    {out : fictionet_core.addresses.Address × fictionet_core.addresses.Address}
    (h : DatagramSharedASliceU8.addresses self = ok out) :
    DatagramAddressesRun self out := by
  cases hends : self.endpoints with
  | V4 src dst =>
    simp only [DatagramSharedASliceU8.addresses, hends, DatagramEndpoints.addresses,
      fictionet_core.addresses.Address.v4, lift, bind_ok] at h
    cases Library.ok_inj h
    exact .v4 hends
  | V6 src dst =>
    simp only [DatagramSharedASliceU8.addresses, hends, DatagramEndpoints.addresses,
      fictionet_core.addresses.Address.v6, lift, bind_ok] at h
    cases Library.ok_inj h
    exact .v6 hends

theorem datagram_addresses_of_run {self : Datagram (Slice U8)}
    {out : fictionet_core.addresses.Address × fictionet_core.addresses.Address}
    (run : DatagramAddressesRun self out) :
    DatagramSharedASliceU8.addresses self = ok out := by
  cases run with
  | v4 hends =>
    simp only [DatagramSharedASliceU8.addresses, hends, DatagramEndpoints.addresses,
      fictionet_core.addresses.Address.v4, lift, bind_ok]
  | v6 hends =>
    simp only [DatagramSharedASliceU8.addresses, hends, DatagramEndpoints.addresses,
      fictionet_core.addresses.Address.v6, lift, bind_ok]

/-- `Datagram.addresses` returns `out` if and only if a `DatagramAddressesRun` yields `out`. -/
theorem datagram_addresses_effect (self : Datagram (Slice U8))
    (out : fictionet_core.addresses.Address × fictionet_core.addresses.Address) :
    DatagramSharedASliceU8.addresses self = ok out ↔
      DatagramAddressesRun self out :=
  ⟨datagram_addresses_to_run, datagram_addresses_of_run⟩

end DatagramsEffect
