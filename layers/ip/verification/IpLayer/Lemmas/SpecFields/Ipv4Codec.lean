import Ipv4Rejoin

/-! # Named views of the IPv4 codec lemmas

Views of `Ipv4Decode.Fields` and of the results of `Ipv4Encode.encodes_of` and
`Ipv4Rejoin.split12`. Each view is a structure with one named field per
conjunct of the spec's definition, in the spec's order and with the spec's
text, and the two theorems between them; proofs read the facts by name. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip FictionetSpec.Ip.Witness

namespace Ipv4Decode

/-- The facts of `Ipv4Decode.Fields`: each field of the decoded header `h` is the one the octets `B` carry, by name. -/
structure HeaderFields (B : Bytes) (h : ipv4.Header) : Prop where
  tos_eq : h.tos.val = v4Tos B
  identification_eq : h.identification.val = v4Identification B
  reserved_eq : h.reserved = v4ReservedFlag B
  dont_fragment_eq : h.dont_fragment = v4DF B
  more_fragments_eq : h.more_fragments = v4MF B
  fragment_offset_eq : h.fragment_offset.val = v4FragmentOffset B
  ttl_eq : h.ttl.val = v4Ttl B
  protocol_eq : h.protocol.val = v4Protocol B
  checksum_eq : h.checksum.val = v4Checksum B
  source_eq : h.source.val = v4Src B
  destination_eq : h.destination.val = v4Dst B

/-- `Fields`, read by name. -/
theorem Fields.fields {B : Bytes} {h : ipv4.Header}
    (hview : Fields B h) :
    HeaderFields B h := by
  obtain ⟨x_tos_eq, x_identification_eq, x_reserved_eq, x_dont_fragment_eq, x_more_fragments_eq,
      x_fragment_offset_eq, x_ttl_eq, x_protocol_eq, x_checksum_eq, x_source_eq,
      x_destination_eq⟩ := hview
  exact ⟨x_tos_eq, x_identification_eq, x_reserved_eq, x_dont_fragment_eq, x_more_fragments_eq,
      x_fragment_offset_eq, x_ttl_eq, x_protocol_eq, x_checksum_eq, x_source_eq, x_destination_eq⟩

/-- `Fields`, from its named facts. -/
theorem HeaderFields.spec {B : Bytes} {h : ipv4.Header}
    (hview : HeaderFields B h) :
    Fields B h := by
  obtain ⟨x_tos_eq, x_identification_eq, x_reserved_eq, x_dont_fragment_eq, x_more_fragments_eq,
      x_fragment_offset_eq, x_ttl_eq, x_protocol_eq, x_checksum_eq, x_source_eq,
      x_destination_eq⟩ := hview
  exact ⟨x_tos_eq, x_identification_eq, x_reserved_eq, x_dont_fragment_eq, x_more_fragments_eq,
      x_fragment_offset_eq, x_ttl_eq, x_protocol_eq, x_checksum_eq, x_source_eq, x_destination_eq⟩

end Ipv4Decode

namespace Ipv4Encode

local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-- The facts `encodes_of` gives of the header octets it writes, by name. -/
structure EncodesOfFields (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 c0 c1 : U8) (s dd O : List U8)
    (payload : Bytes) (df mf : Bool) (frag : Nat) (d : Ipv4Datagram) : Prop where
  encodes : Ipv4Encodes d ((wire (hdrList z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 c0 c1 s dd O)) ++ payload)
  tos_eq : d.header.tos.toNat = z1.val
  identification_eq : d.header.identification.toNat = z4.val * 256 + z5.val
  reserved_clear : d.header.reservedFlag = false
  df_eq : d.header.df = df
  mf_eq : d.header.mf = mf
  offset_eq : d.header.fragmentOffset.toNat = frag
  ttl_eq : d.header.ttl.toNat = z8.val
  protocol_eq : d.header.protocol.toNat = z9.val
  src_eq : d.header.src.toNat = beNat (wire s) 0 4
  dst_eq : d.header.dst.toNat = beNat (wire dd) 0 4
  payload_eq : d.payload = payload
  ihl_eq : d.header.ihl.toNat * 4 = 20 + O.length
  total_length_eq : d.header.totalLength.toNat = 20 + O.length + payload.length
  options_eq : (interpretAll (frameIpv4Options 20 (wire O)).items true).map (List.map Prod.snd) =
                 .ok d.header.options

/-- `encodes_of`, read by name. -/
theorem encodes_of_fields (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 c0 c1 : U8) (s dd O : List U8)
    (payload : Bytes) (df mf : Bool) (frag : Nat)
    (hs : s.length = 4) (hd : dd.length = 4) (hO : O.length ≤ 40) (hO4 : O.length % 4 = 0)
    (h0 : z0.val = 64 + (20 + O.length) / 4)
    (h2 : z2.val * 256 + z3.val = 20 + O.length + payload.length)
    (h6 : z6.val * 256 + z7.val = (if df then 16384 else 0) + (if mf then 8192 else 0) + frag)
    (hfrag : frag ≤ 8191)
    (hmf : mf = true → payload.length % 8 = 0)
    (hc : c0.val * 256 + c1.val =
      Wire.internetChecksum (hdrList z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 0#u8 0#u8 s dd O))
    (fe : (frameIpv4Options 20 (wire O)).error = none)
    (fp : ∀ k, k < (frameIpv4Options 20 (wire O)).padding.length →
      byteAt (frameIpv4Options 20 (wire O)).padding k = 0)
    (hw : Ipv4Options.walkOk true false 0 (frameIpv4Options 20 (wire O)).items = true) :
    ∃ (d : Ipv4Datagram),
        EncodesOfFields z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 c0 c1 s dd O payload df mf frag d := by
  obtain ⟨x_d, x_encodes, x_tos_eq, x_identification_eq, x_reserved_clear, x_df_eq, x_mf_eq,
      x_offset_eq, x_ttl_eq, x_protocol_eq, x_src_eq, x_dst_eq, x_payload_eq, x_ihl_eq,
      x_total_length_eq,
      x_options_eq⟩ := encodes_of z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 c0 c1 s dd O payload df mf frag hs hd hO hO4 h0 h2 h6 hfrag hmf hc fe fp hw
  exact ⟨x_d, x_encodes, x_tos_eq, x_identification_eq, x_reserved_clear, x_df_eq, x_mf_eq,
      x_offset_eq, x_ttl_eq, x_protocol_eq, x_src_eq, x_dst_eq, x_payload_eq, x_ihl_eq,
      x_total_length_eq, x_options_eq⟩

end Ipv4Encode

namespace Ipv4Rejoin

/-- The first twelve octets of `l` and the rest, as `split12` gives them, by name. -/
structure Split12Fields (l : List U8) : Type where
  a0 : U8
  a1 : U8
  a2 : U8
  a3 : U8
  a4 : U8
  a5 : U8
  a6 : U8
  a7 : U8
  a8 : U8
  a9 : U8
  a10 : U8
  a11 : U8
  rest : List U8
  split : l = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] ++ rest

/-- `split12`, read by name. -/
theorem split12_fields (l : List U8) (h : 12 ≤ l.length) :
    Nonempty (Split12Fields l) := by
  obtain ⟨x_a0, x_a1, x_a2, x_a3, x_a4, x_a5, x_a6, x_a7, x_a8, x_a9, x_a10, x_a11, x_rest,
      x_split⟩ := split12 l h
  exact ⟨{
    a0 := x_a0
    a1 := x_a1
    a2 := x_a2
    a3 := x_a3
    a4 := x_a4
    a5 := x_a5
    a6 := x_a6
    a7 := x_a7
    a8 := x_a8
    a9 := x_a9
    a10 := x_a10
    a11 := x_a11
    rest := x_rest
    split := x_split }⟩

end Ipv4Rejoin
