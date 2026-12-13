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

/-- The ECN Congestion Experienced codepoint (`0b11`, RFC 3168 section 5) in
the traffic class the carrier hands up with the datagram. -/
def dgCe (d : fictionet_interface_datagrams.Datagram (Slice U8)) : Bool :=
  decide (d.traffic_class.val % 4 = 3)

/-- TCP's test of the traffic class's low two bits is `dgCe`. -/
theorem traffic_ce (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    decide (d.traffic_class &&& 3#u8 = 3#u8) = dgCe d := by
  unfold dgCe
  have h : (d.traffic_class &&& 3#u8).val = d.traffic_class.val % 4 := by
    rw [UScalar.val_and]; simp [Nat.and_two_pow_sub_one_eq_mod _ 2]
  by_cases c : d.traffic_class.val % 4 = 3
  · simp only [c, decide_true, decide_eq_true_eq]
    exact UScalar.eq_of_val_eq (by rw [h, c]; rfl)
  · simp only [c, decide_false, decide_eq_false_iff_not]
    intro e
    exact c (by rw [← h, e]; rfl)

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
