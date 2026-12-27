import IpLayer.Lemmas.SpecFields.Ipv4Codec
import IpLayer.Top.Multicast.WriteIgmpPacket
import Ip.Spec.RouterAlert

/-! # An IGMPv2 packet in the words of RFC 791 and RFC 2236

`igmpPacket` is a valid IPv4 datagram with the Router Alert option whose payload is the message, and
one a host that reads it back takes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerTop
set_option autoImplicit false

namespace IpLayerMulticast

/-- `b` is one IGMPv2 message of `kind` in IPv4, read by the RFC's decoders. -/
structure IgmpPacketRead (kind : Igmp2Kind) (src dst group : U32) (b : List UInt8)
    (d : Ipv4Datagram) : Prop where
  encodes : Ipv4Encodes d b
  source : d.header.src = src.bv
  destination : d.header.dst = dst.bv
  options : d.header.options = [.routerAlert 0#16]
  ttl : d.header.ttl.toNat = 1
  protocol : d.header.protocol.toNat = igmpProtocol
  atomic : Ipv4Atomic d
  message : Igmp2Encodes { kind := kind, maxRespTime := 0#8, group := group.bv } d.payload

theorem IgmpPacketRead.alert {kind : Igmp2Kind} {src dst group : U32} {b : List UInt8}
    {d : Ipv4Datagram} (read : IgmpPacketRead kind src dst group b d) : Igmp2RouterAlert d := by
  unfold Igmp2RouterAlert
  rw [read.options]
  exact List.mem_singleton.mpr rfl

private theorem alert_framed : frameIpv4Options 20 (wire [0x94#u8, 4#u8, 0#u8, 0#u8]) =
    { items := [(20, .tlv 148 4 [0, 0])], padStart := 24, padding := [], error := none } := by
  have octets : wire [0x94#u8, 4#u8, 0#u8, 0#u8] = [0x94, 4, 0, 0] := rfl
  rw [octets]
  simp [frameIpv4Options]

/-- The packet of a message that is not a query is the datagram of that message. -/
theorem igmpPacket_read (kind : igmp.Kind) (notQuery : kind ≠ .Query) (src dst group : U32) :
    ∃ d, IgmpPacketRead (igmpKindOf kind) src dst group
      (igmpPacket (igmpKindOf kind) src dst group) d := by
  obtain ⟨m, -, lm, encodes, octets⟩ := igmp_message_written kind notQuery group
    (Array.to_slice (Array.repeat 8#usize 0#u8)) (to_slice_len _)
  obtain ⟨c0, c1, hc, ec⟩ : ∃ a b : U8, Wire.beBytes 2 (Wire.internetChecksum
      (igmpHdr [0#u8, 0#u8] src dst)) = [a, b] ∧ a.val * 256 + b.val =
        Wire.internetChecksum (igmpHdr [0#u8, 0#u8] src dst) := by
    have small : Wire.internetChecksum (igmpHdr [0#u8, 0#u8] src dst) ≤ 65535 := by
      unfold Wire.internetChecksum; omega
    generalize Wire.internetChecksum (igmpHdr [0#u8, 0#u8] src dst) = n at small
    exact ⟨Wire.byte (n / 256), Wire.byte n, by simp [Wire.beBytes], by
      simp only [Wire.byte_val]; omega⟩
  have hdr : ∀ a b : U8, igmpHdr [a, b] src dst =
      Ipv4Encode.hdrList 0x46#u8 0#u8 0#u8 32#u8 0#u8 0#u8 0x40#u8 0#u8 1#u8 2#u8 a b
        (Wire.beBytes 4 src.val) (Wire.beBytes 4 dst.val) [0x94#u8, 4#u8, 0#u8, 0#u8] := by
    intro a b
    have total : Wire.beBytes 2 32 = [0#u8, 32#u8] := by decide
    unfold igmpHdr Ipv4Encode.hdrList; rw [total]; simp
  obtain ⟨d, f⟩ := Ipv4Encode.encodes_of_fields 0x46#u8 0#u8 0#u8 32#u8 0#u8 0#u8 0x40#u8 0#u8 1#u8
    2#u8 c0 c1 (Wire.beBytes 4 src.val) (Wire.beBytes 4 dst.val) [0x94#u8, 4#u8, 0#u8, 0#u8]
    (wire m.val) true false 0 (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp [wire, lm]) (by simp) (by omega) (by simp) (by rw [ec, hdr])
    (congrArg (·.error) alert_framed) (by
      intro k hk
      have none_ : (frameIpv4Options 20 (wire [0x94#u8, 4#u8, 0#u8, 0#u8])).padding = [] := by
        rw [alert_framed]
      exact absurd hk (by erw [none_]; simp))
    (by have items : (frameIpv4Options 20 (wire [0x94#u8, 4#u8, 0#u8, 0#u8])).items =
          [(20, .tlv 148 4 [0, 0])] := by rw [alert_framed]
        erw [items]; rfl)
  refine ⟨d, { encodes := ?_, source := ?_, destination := ?_, options := ?_, ttl := f.ttl_eq
               protocol := f.protocol_eq, atomic := ⟨f.df_eq, f.mf_eq, f.offset_eq⟩,
               message := by rw [f.payload_eq]; exact encodes }⟩
  · rw [igmpPacket_eq, ← octets]
    unfold igmpHeader
    rw [hc, hdr]
    exact f.encodes
  · apply BitVec.eq_of_toNat_eq
    rw [f.src_eq]
    exact Ipv6Write.beNat_wire_beBytes 4 src.val (by scalar_tac)
  · apply BitVec.eq_of_toNat_eq
    rw [f.dst_eq]
    exact Ipv6Write.beNat_wire_beBytes 4 dst.val (by scalar_tac)
  · have read := f.options_eq
    have items : (frameIpv4Options 20 (wire [0x94#u8, 4#u8, 0#u8, 0#u8])).items =
        [(20, .tlv 148 4 [0, 0])] := by rw [alert_framed]
    erw [items] at read
    have one : (interpretAll [(20, .tlv 148 4 [0, 0])] true).map (List.map Prod.snd) =
        .ok [Ipv4Option.routerAlert 0#16] := by rfl
    rw [one] at read
    exact (Except.ok.inj read).symm

/-- The packet is one the host takes when it reads it back. -/
theorem igmpPacket_clean (kind : Igmp2Kind) (src dst group : U32) :
    Clean4 (igmpPacket kind src dst group) := by
  have area : (header4 (igmpPacket kind src dst group)).drop 20 =
      wire [0x94#u8, 4#u8, 0#u8, 0#u8] := by
    have ihl : v4Ihl (igmpPacket kind src dst group) = 6 := by
      rw [igmpPacket_eq]
      simp [v4Ihl, byteAt, igmpHeader, igmpHdr]
      decide
    rw [header4, ihl, igmpPacket_eq, List.take_left' (by simp [igmpHeader_length])]
    rfl
  constructor
  · unfold optionsFault4 optionFault
    rw [area, alert_framed]
    decide
  · unfold routeOpen4
    rw [area, alert_framed]
    decide

end IpLayerMulticast
