import FictionetLayerIp.Groups.v6_transport
import IpLayer.Lemmas.V4.Base.Acquired4

/-! # Traffic class in delivered IP datagrams -/

open Aeneas Aeneas.Std Result fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayer

/-- IPv4 publishes the TOS octet of its decoded header. -/
theorem datagram4_traffic_class {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : fictionet_proto_ip.ipv4.Header) (cast : v4.Cast4)
    (link : fictionet_interface_packets.LinkCast) (packet : Slice U8)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (delivered : v4.datagram mem host h cast link packet = ok dg) :
    dg.packet = packet ∧ dg.traffic_class = h.tos := by
  unfold v4.datagram at delivered
  obtain ⟨_, _, delivered⟩ := Library.bind_ok_inv delivered
  obtain ⟨_, _, delivered⟩ := Library.bind_ok_inv delivered
  obtain ⟨⟨_, _⟩, _, delivered⟩ := Library.bind_ok_inv delivered
  obtain ⟨_, _, delivered⟩ := Library.bind_ok_inv delivered
  obtain ⟨_, _, delivered⟩ := Library.bind_ok_inv delivered
  obtain ⟨_, _, delivered⟩ := Library.bind_ok_inv delivered
  obtain ⟨_, _, delivered⟩ := Library.bind_ok_inv delivered
  obtain ⟨_, _, delivered⟩ := Library.bind_ok_inv delivered
  obtain ⟨_, _, delivered⟩ := Library.bind_ok_inv delivered
  obtain ⟨_, _, delivered⟩ := Library.bind_ok_inv delivered
  have equal := Library.ok_inj delivered
  exact ⟨(congrArg (fun d => d.packet) equal).symm,
    (congrArg (fun d => d.traffic_class) equal).symm⟩

/-- The typed traffic class agrees with the RFC's bytes for a delivered
IPv4 packet after successful ingress decoding and trimming to the accepted packet length. -/
theorem datagram4_traffic_class_wire {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : fictionet_proto_ip.ipv4.Header) (cast : v4.Cast4)
    (link : fictionet_interface_packets.LinkCast) (input packet : Slice U8)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (decoded : v4.taken_ingress input = ok (some h))
    (packetWire : wire packet.val = datagram4 (wire input.val))
    (delivered : v4.datagram mem host h cast link packet = ok dg) :
    dg.traffic_class.val = v4Tos (wire dg.packet.val) := by
  have read := IpLayerV4.taken_ingress_spec input
  rw [decoded, WP.spec_ok] at read
  obtain ⟨fields, _⟩ := read
  obtain ⟨samePacket, sameTraffic⟩ := datagram4_traffic_class mem host h cast link packet dg delivered
  have trimmed := (IpLayerV4.datagram4_readback_fields (wire input.val) fields.well_formed h
    fields.header_len_eq fields.total_len_eq).tos
  rw [samePacket, sameTraffic, packetWire, fields.tos_eq, trimmed]

private theorem byteAt_wire_index {p : Slice U8} {i : Usize} {byte : U8}
    (read : p.index_usize i = ok byte) : byteAt (wire p.val) i.val = byte.val := by
  unfold Slice.index_usize at read
  cases found : p.val[i.val]? with
  | none => simp [found] at read
  | some value =>
    have equal : value = byte := by simpa [found] using read
    simp only [byteAt, wire, List.getElem?_map, found, Option.map_some, Option.getD_some, UInt8.toNat_ofBitVec]
    rw [equal]
    rfl

private theorem traffic6_val (a b : BitVec 8) :
    (((a &&& 15) <<< 4) ||| (b >>> 4)).toNat = a.toNat % 16 * 16 + b.toNat / 16 := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ushiftRight]
  change ((a.toNat &&& 15) <<< 4) % 256 ||| (b.toNat >>> 4) = a.toNat % 16 * 16 + b.toNat / 16
  have mask : a.toNat &&& 15 = a.toNat % 16 := Nat.and_two_pow_sub_one_eq_mod _ 4
  have highFits : ((a.toNat % 16) <<< 4) < 256 := by
    rw [Nat.shiftLeft_eq]
    omega
  have lowFits : b.toNat / 16 < 2 ^ 4 := by
    have := b.isLt
    omega
  rw [mask, Nat.shiftRight_eq_div_pow]
  change (((a.toNat % 16) <<< 4) % 256) ||| (b.toNat / 16) = a.toNat % 16 * 16 + b.toNat / 16
  calc
    _ = ((a.toNat % 16) <<< 4) ||| (b.toNat / 16) :=
      congrArg (fun high => high ||| (b.toNat / 16)) (Nat.mod_eq_of_lt highFits)
    _ = ((a.toNat % 16) <<< 4) + b.toNat / 16 :=
      (Nat.shiftLeft_add_eq_or_of_lt lowFits (a.toNat % 16)).symm
    _ = _ := by rw [Nat.shiftLeft_eq]

/-- IPv6 publishes the traffic class encoded across the first two octets,
using the exact packet carried by the transport datagram. -/
theorem datagram6_traffic_class_wire (h : fictionet_proto_ip.ipv6.Packet) (protocol : U8)
    (offset : Usize) (link : fictionet_interface_packets.LinkCast) (packet : Slice U8)
    (p : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (delivered : v6.transport h protocol offset link packet = ok (.Upward (.Transport p dg))) :
    dg.traffic_class.val = trafficClass6 (wire dg.packet.val) := by
  unfold v6.transport at delivered
  obtain ⟨_, _, delivered⟩ := Library.bind_ok_inv delivered
  obtain ⟨_, _, delivered⟩ := Library.bind_ok_inv delivered
  obtain ⟨header, _, delivered⟩ := Library.bind_ok_inv delivered
  obtain ⟨first, firstOk, delivered⟩ := Library.bind_ok_inv delivered
  obtain ⟨masked, maskOk, delivered⟩ := Library.bind_ok_inv delivered
  obtain ⟨high, highOk, delivered⟩ := Library.bind_ok_inv delivered
  obtain ⟨second, secondOk, delivered⟩ := Library.bind_ok_inv delivered
  obtain ⟨low, lowOk, delivered⟩ := Library.bind_ok_inv delivered
  obtain ⟨traffic, joinOk, delivered⟩ := Library.bind_ok_inv delivered
  obtain ⟨_, _, delivered⟩ := Library.bind_ok_inv delivered
  obtain ⟨_, _, delivered⟩ := Library.bind_ok_inv delivered
  obtain ⟨_, _, delivered⟩ := Library.bind_ok_inv delivered
  obtain ⟨_, _, delivered⟩ := Library.bind_ok_inv delivered
  simp only [Result.ok.injEq, fictionet_interface_datagrams.Up.Upward.injEq,
    fictionet_interface_datagrams.Upward.Transport.injEq] at delivered
  rcases delivered with ⟨_, rfl⟩
  obtain ⟨m, hm, _, mbv⟩ := Library.ok_of_spec (UScalar.and_spec first 15#u8)
  obtain ⟨a, ha, _, abv⟩ := Library.ok_of_spec (U8.ShiftLeft_IScalar_spec masked 4#i32 (by decide) (by decide))
  obtain ⟨b, hb, _, bbv⟩ := Library.ok_of_spec (U8.ShiftRight_IScalar_spec second 4#i32 (by decide) (by decide))
  obtain ⟨r, hr, _, rbv⟩ := Library.ok_of_spec (UScalar.or_spec high low)
  have maskEq := Library.ok_inj (hm.symm.trans maskOk)
  have highEq := Library.ok_inj (ha.symm.trans highOk)
  have lowEq := Library.ok_inj (hb.symm.trans lowOk)
  have joinEq := Library.ok_inj (hr.symm.trans joinOk)
  subst m
  subst a
  subst b
  subst r
  change traffic.val = trafficClass6 (wire header.val)
  unfold trafficClass6
  have f : byteAt (wire header.val) 0 = first.val := byteAt_wire_index firstOk
  have s : byteAt (wire header.val) 1 = second.val := byteAt_wire_index secondOk
  rw [f, s]
  change traffic.bv.toNat = first.bv.toNat % 16 * 16 + second.bv.toNat / 16
  rw [rbv, abv, bbv]
  have maskedBits : U8.bv masked = (first.bv : BitVec 8) &&& 15 := mbv
  rw [maskedBits]
  exact traffic6_val first.bv second.bv

end IpLayer

#print axioms IpLayer.datagram4_traffic_class
#print axioms IpLayer.datagram4_traffic_class_wire
#print axioms IpLayer.datagram6_traffic_class_wire
