import FictionetLayerTcp.Groups.transport_network
import FictionetLayerTcp.Groups.network_of
import FictionetInterfaceDatagrams.Groups.DatagramSharedASliceU8_addresses
import CodecMeaning.Checksum.Folding

/-! # The network a typed datagram names

A carrier hands TCP the datagram's logical endpoints (`Datagram.endpoints`).
`transport_network` reads them as the segment's network, the one TCP looks
the connection up with and checksums under. The address pair the datagram
reports (`addresses`) names the same network through `network_of`:
`typed_network` says so for every datagram, so a proof that holds the
address pair and its `network_of` also holds `transport_network`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem u32_from_to_be (x : U32) :
    core.num.U32.from_be_bytes (core.num.U32.to_be_bytes x) = x := by
  apply UScalar.eq_of_val_eq
  rw [CodecMeaning.u32_from_be_bytes, CodecMeaning.u32_to_be_bytes, Wire.beNat_beBytes]
  exact Nat.mod_eq_of_lt (by have := x.hBounds; scalar_tac)

theorem u128_from_to_be (x : U128) :
    core.num.U128.from_be_bytes (core.num.U128.to_be_bytes x) = x := by
  apply UScalar.eq_of_val_eq
  rw [CodecMeaning.u128_from_be_bytes, CodecMeaning.u128_to_be_bytes, Wire.beNat_beBytes]
  exact Nat.mod_eq_of_lt (by have := x.hBounds; scalar_tac)

/-- The segment network of a typed datagram. -/
def endpointsNetwork : fictionet_interface_datagrams.DatagramEndpoints →
    fictionet_proto_tcp.segment.Network
  | .V4 source destination => .V4 source destination
  | .V6 source destination => .V6 source destination

theorem transport_network_eq (e : fictionet_interface_datagrams.DatagramEndpoints) :
    transport_network e = ok (endpointsNetwork e) := by
  cases e <;> rfl

/-- The reported address pair of a datagram names, through `network_of`,
the network `transport_network` reads from its endpoints. -/
theorem typed_network (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ source destination,
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses d = ok (source, destination) ∧
      network_of source destination = ok (some (endpointsNetwork d.endpoints)) ∧
      transport_network d.endpoints = ok (endpointsNetwork d.endpoints) := by
  cases h : d.endpoints with
  | V4 s t =>
    refine ⟨.V4 (core.num.U32.to_be_bytes s), .V4 (core.num.U32.to_be_bytes t), ?_, ?_,
      transport_network_eq _⟩
    · simp only [fictionet_interface_datagrams.DatagramSharedASliceU8.addresses,
        fictionet_interface_datagrams.DatagramEndpoints.addresses, h,
        fictionet_core.addresses.Address.v4, lift, bind_ok]
    · simp only [network_of, lift, bind_ok, u32_from_to_be, endpointsNetwork]
  | V6 s t =>
    refine ⟨.V6 (core.num.U128.to_be_bytes s), .V6 (core.num.U128.to_be_bytes t), ?_, ?_,
      transport_network_eq _⟩
    · simp only [fictionet_interface_datagrams.DatagramSharedASliceU8.addresses,
        fictionet_interface_datagrams.DatagramEndpoints.addresses, h,
        fictionet_core.addresses.Address.v6, lift, bind_ok]
    · simp only [network_of, lift, bind_ok, u128_from_to_be, endpointsNetwork]

/-- Any address pair the datagram reports gives the network of its endpoints. -/
theorem network_of_addresses (d : fictionet_interface_datagrams.Datagram (Slice U8))
    {source destination : fictionet_core.addresses.Address}
    {n : fictionet_proto_tcp.segment.Network}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses d =
      ok (source, destination))
    (network : network_of source destination = ok (some n)) :
    transport_network d.endpoints = ok n := by
  obtain ⟨s', t', a', n', -⟩ := typed_network d
  rw [addresses, Result.ok.injEq, Prod.mk.injEq] at a'
  obtain ⟨rfl, rfl⟩ := a'
  rw [n', Result.ok.injEq, Option.some.injEq] at network
  subst network
  exact transport_network_eq _

end TcpEffect
