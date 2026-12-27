import IpLayer.Lemmas.Wire

/-! # Named views of the IPv6 codec's read specs

What `Ipv6Write.ipv6_fixed_read` says of a fixed header it read, and what
`Ipv6Write.ipv6_header_write` gives when it writes a header, by name, in their order and with
their text (the octets `w` are `wire p.val` there). -/

open Aeneas Aeneas.Std Result
open FictionetSpec.Ip
set_option autoImplicit false

namespace IpLayerWire

/-- The fixed IPv6 header `f` read from the octets `w` (`Ipv6Write.ipv6_fixed_read`, `some f`),
by name. -/
structure Ipv6FixedFields (w : List UInt8) (f : fictionet_proto_ip.ipv6.Fixed) : Prop where
  len_ge_40 : 40 ≤ w.length
  version_6 : v6Version w = 6
  payload_length_eq : f.payload_length.val = v6PayloadLength w
  next_header_eq : f.next_header.val = v6NextHeader w
  hop_limit_eq : f.hop_limit.val = v6HopLimit w
  source_eq : f.source.val = v6Src w
  destination_eq : f.destination.val = v6Dst w

theorem Ipv6FixedFields.of {w : List UInt8} {f : fictionet_proto_ip.ipv6.Fixed}
    (h : 40 ≤ w.length ∧ v6Version w = 6 ∧
        f.payload_length.val = v6PayloadLength w ∧
        f.next_header.val = v6NextHeader w ∧
        f.hop_limit.val = v6HopLimit w ∧
        f.source.val = v6Src w ∧ f.destination.val = v6Dst w) :
    Ipv6FixedFields w f := by
  obtain ⟨x_len_ge_40, x_version_6, x_payload_length_eq, x_next_header_eq, x_hop_limit_eq,
    x_source_eq, x_destination_eq⟩ := h
  exact { len_ge_40 := x_len_ge_40, version_6 := x_version_6, payload_length_eq := x_payload_length_eq,
          next_header_eq := x_next_header_eq, hop_limit_eq := x_hop_limit_eq, source_eq := x_source_eq,
          destination_eq := x_destination_eq }

/-- The IPv6 packet `p` that `out'` encodes after `ipv6.write out h` (`Ipv6Write.ipv6_header_write`), by name. -/
structure Ipv6HeaderEncoded (cfg : Ipv6Config) (out : Slice U8) (h : fictionet_proto_ip.ipv6.Outgoing) (out' : Slice U8) (p : Ipv6Packet) : Prop where
  encodes : Ipv6Encodes cfg p (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) out'.val)
  traffic_class_eq : p.header.trafficClass.toNat = h.traffic_class.val
  flow_label_eq : p.header.flowLabel.toNat = h.flow_label.val
  payload_length_eq : p.header.payloadLength.toNat = out.length - 40
  next_header_eq : p.header.nextHeader.toNat = h.next_header.val
  hop_limit_eq : p.header.hopLimit.toNat = h.hop_limit.val
  src_eq : p.header.src.toNat = h.source.val
  dst_eq : p.header.dst.toNat = h.destination.val
  exts_eq : p.exts = []
  tail_eq : p.tail = .upper h.next_header.val 40
  body_eq : p.body = (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) out.val).drop 40

/-- What `ipv6.write out h` gives when it writes the header into `out'` (`Ipv6Write.ipv6_header_write`, `true`), by name. -/
structure Ipv6HeaderWritten (cfg : Ipv6Config) (out : Slice U8) (h : fictionet_proto_ip.ipv6.Outgoing) (out' : Slice U8) : Prop where
  len_ge_40 : 40 ≤ out.length
  len_le : out.length - 40 ≤ 65535
  flow_label_lt : h.flow_label.val < 2 ^ 20
  out_length : out'.length = out.length
  tail_eq : (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) out'.val).drop 40 = (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) out.val).drop 40
  version_6 : v6Version (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) out'.val) = 6
  traffic_class_eq : v6TrafficClass (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) out'.val) = h.traffic_class.val
  flow_label_eq : v6FlowLabel (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) out'.val) = h.flow_label.val
  payload_length_eq : v6PayloadLength (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) out'.val) = out.length - 40
  next_header_eq : v6NextHeader (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) out'.val) = h.next_header.val
  hop_limit_eq : v6HopLimit (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) out'.val) = h.hop_limit.val
  src_eq : v6Src (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) out'.val) = h.source.val
  dst_eq : v6Dst (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) out'.val) = h.destination.val
  encoded : ((h.next_header.val = nhIcmpv6 ∨ cfg.recognizesUpper h.next_header.val = true) →
      h.next_header.val ≠ nhHopByHop → h.next_header.val ≠ nhRouting →
      h.next_header.val ≠ nhFragment → h.next_header.val ≠ 46 →
      h.next_header.val ≠ 50 → h.next_header.val ≠ nhAuth →
      h.next_header.val ≠ nhNoNext → h.next_header.val ≠ nhDestination →
      ∃ p, Ipv6HeaderEncoded cfg out h out' p)

theorem Ipv6HeaderWritten.of {cfg : Ipv6Config} {out : Slice U8} {h : fictionet_proto_ip.ipv6.Outgoing} {out' : Slice U8}
    (hw : 40 ≤ out.length ∧
        out.length - 40 ≤ 65535 ∧
        h.flow_label.val < 2 ^ 20 ∧
        out'.length = out.length ∧
        (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) out'.val).drop 40 = (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) out.val).drop 40 ∧
        v6Version (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) out'.val) = 6 ∧
        v6TrafficClass (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) out'.val) = h.traffic_class.val ∧
        v6FlowLabel (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) out'.val) = h.flow_label.val ∧
        v6PayloadLength (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) out'.val) = out.length - 40 ∧
        v6NextHeader (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) out'.val) = h.next_header.val ∧
        v6HopLimit (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) out'.val) = h.hop_limit.val ∧
        v6Src (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) out'.val) = h.source.val ∧
        v6Dst (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) out'.val) = h.destination.val ∧
        ((h.next_header.val = nhIcmpv6 ∨ cfg.recognizesUpper h.next_header.val = true) →
      h.next_header.val ≠ nhHopByHop → h.next_header.val ≠ nhRouting →
      h.next_header.val ≠ nhFragment → h.next_header.val ≠ 46 →
      h.next_header.val ≠ 50 → h.next_header.val ≠ nhAuth →
      h.next_header.val ≠ nhNoNext → h.next_header.val ≠ nhDestination →
      ∃ p, Ipv6Encodes cfg p (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) out'.val) ∧
          p.header.trafficClass.toNat = h.traffic_class.val ∧
          p.header.flowLabel.toNat = h.flow_label.val ∧
          p.header.payloadLength.toNat = out.length - 40 ∧
          p.header.nextHeader.toNat = h.next_header.val ∧
          p.header.hopLimit.toNat = h.hop_limit.val ∧
          p.header.src.toNat = h.source.val ∧
          p.header.dst.toNat = h.destination.val ∧
          p.exts = [] ∧
          p.tail = .upper h.next_header.val 40 ∧
          p.body = (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) out.val).drop 40)) :
    Ipv6HeaderWritten cfg out h out' := by
  obtain ⟨x_len_ge_40, x_len_le, x_flow_label_lt, x_out_length, x_tail_eq, x_version_6, x_traffic_class_eq, x_flow_label_eq, x_payload_length_eq, x_next_header_eq, x_hop_limit_eq, x_src_eq, x_dst_eq, x_encoded⟩ := hw
  exact { len_ge_40 := x_len_ge_40,
            len_le := x_len_le,
            flow_label_lt := x_flow_label_lt,
            out_length := x_out_length,
            tail_eq := x_tail_eq,
            version_6 := x_version_6,
            traffic_class_eq := x_traffic_class_eq,
            flow_label_eq := x_flow_label_eq,
            payload_length_eq := x_payload_length_eq,
            next_header_eq := x_next_header_eq,
            hop_limit_eq := x_hop_limit_eq,
            src_eq := x_src_eq,
            dst_eq := x_dst_eq,
          encoded := fun a b c d e f g i j => by
            obtain ⟨p, x_encodes, x_traffic_class_eq, x_flow_label_eq, x_payload_length_eq, x_next_header_eq, x_hop_limit_eq, x_src_eq, x_dst_eq, x_exts_eq, x_tail_eq, x_body_eq⟩ := x_encoded a b c d e f g i j
            exact ⟨p, { encodes := x_encodes,
                        traffic_class_eq := x_traffic_class_eq,
                        flow_label_eq := x_flow_label_eq,
                        payload_length_eq := x_payload_length_eq,
                        next_header_eq := x_next_header_eq,
                        hop_limit_eq := x_hop_limit_eq,
                        src_eq := x_src_eq,
                        dst_eq := x_dst_eq,
                        exts_eq := x_exts_eq,
                        tail_eq := x_tail_eq,
                        body_eq := x_body_eq }⟩ }

end IpLayerWire
