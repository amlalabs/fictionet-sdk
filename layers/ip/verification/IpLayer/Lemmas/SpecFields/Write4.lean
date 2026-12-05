import IcmpWrite
import IpLayer.Lemmas.Wire

/-! # Named views of IPv4 and ICMPv4 writer lemmas

Views of the results of `Ipv4Write.ipv4_header_write` (when it writes),
`IcmpChecksum.icmp4_seal` and `IcmpWrite.write_ok_cases` (when it writes).
Each view is a structure with one named field per conjunct of the lemma's
post, in its order and with its text, and a theorem from the lemma's
hypotheses (or its post) to it; proofs read the facts by name. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open fictionet_proto_ip fictionet_codec CodecMeaning FictionetSpec.Ip

namespace Ipv4Write

local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-- What `ipv4.write out o` writes when it accepts: the written slice `out'`
and the datagram `d` it encodes, by name. -/
structure HeaderWritten (out : Slice U8) (o : ipv4.Outgoing) (out' : Slice U8)
    (d : Ipv4Datagram) : Prop where
  len_ge_20 : 20 ≤ out.length
  len_le_max : out.length ≤ 65535
  length_eq : out'.length = out.length
  drop_eq : (wire out'.val).drop 20 = (wire out.val).drop 20
  encodes : Ipv4Encodes d (wire out'.val)
  ihl_eq : d.header.ihl.toNat = 5
  total_length_eq : d.header.totalLength.toNat = out.length
  tos_eq : d.header.tos.toNat = o.tos.val
  identification_eq : d.header.identification.toNat = o.identification.val
  reserved_clear : d.header.reservedFlag = false
  df_eq : d.header.df = o.dont_fragment
  mf_clear : d.header.mf = false
  offset_zero : d.header.fragmentOffset.toNat = 0
  ttl_eq : d.header.ttl.toNat = o.ttl.val
  protocol_eq : d.header.protocol.toNat = o.protocol.val
  src_eq : d.header.src.toNat = o.source.val
  dst_eq : d.header.dst.toNat = o.destination.val
  options_nil : d.header.options = []
  payload_eq : d.payload = (wire out.val).drop 20

/-- `ipv4_header_write` when the buffer fits, read by name. -/
theorem header_written (out : Slice U8) (o : ipv4.Outgoing) (h20 : 20 ≤ out.length)
    (hmax : out.length ≤ 65535) :
    ∃ out' d, ipv4.write out o = ok (true, out') ∧ HeaderWritten out o out' d := by
  obtain ⟨⟨flag, out'⟩, run, post⟩ := IpLayerWire.ok_of_spec (ipv4_header_write out o)
  cases flag with
  | false => exact absurd ⟨h20, hmax⟩ post.2
  | true =>
    obtain ⟨x_len_ge_20, x_len_le_max, x_length_eq, x_drop_eq, d, x_encodes, x_ihl_eq,
        x_total_length_eq, x_tos_eq, x_identification_eq, x_reserved_clear, x_df_eq, x_mf_clear,
        x_offset_zero, x_ttl_eq, x_protocol_eq, x_src_eq, x_dst_eq, x_options_nil,
        x_payload_eq⟩ := post
    exact ⟨out', d, run, x_len_ge_20, x_len_le_max, x_length_eq, x_drop_eq, x_encodes, x_ihl_eq,
        x_total_length_eq, x_tos_eq, x_identification_eq, x_reserved_clear, x_df_eq, x_mf_clear,
        x_offset_zero, x_ttl_eq, x_protocol_eq, x_src_eq, x_dst_eq, x_options_nil,
        x_payload_eq⟩

/-- `ipv4_header_write`'s post when it writes, read by name. -/
theorem HeaderWritten.of {out : Slice U8} {o : ipv4.Outgoing} {out' : Slice U8}
    (hw : 20 ≤ out.length ∧
        out.length ≤ 65535 ∧
        out'.length = out.length ∧
        (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) out'.val).drop 20 = (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) out.val).drop 20 ∧
        ∃ d, Ipv4Encodes d (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) out'.val) ∧
          d.header.ihl.toNat = 5 ∧
          d.header.totalLength.toNat = out.length ∧
          d.header.tos.toNat = o.tos.val ∧
          d.header.identification.toNat = o.identification.val ∧
          d.header.reservedFlag = false ∧
          d.header.df = o.dont_fragment ∧
          d.header.mf = false ∧
          d.header.fragmentOffset.toNat = 0 ∧
          d.header.ttl.toNat = o.ttl.val ∧
          d.header.protocol.toNat = o.protocol.val ∧
          d.header.src.toNat = o.source.val ∧
          d.header.dst.toNat = o.destination.val ∧
          d.header.options = [] ∧
          d.payload = (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) out.val).drop 20) :
    ∃ d, HeaderWritten out o out' d := by
  obtain ⟨x_len_ge_20, x_len_le_max, x_length_eq, x_drop_eq, d, x_encodes, x_ihl_eq,
      x_total_length_eq, x_tos_eq, x_identification_eq, x_reserved_clear, x_df_eq, x_mf_clear,
      x_offset_zero, x_ttl_eq, x_protocol_eq, x_src_eq, x_dst_eq, x_options_nil, x_payload_eq⟩ := hw
  exact ⟨d, x_len_ge_20, x_len_le_max, x_length_eq, x_drop_eq, x_encodes, x_ihl_eq,
      x_total_length_eq, x_tos_eq, x_identification_eq, x_reserved_clear, x_df_eq, x_mf_clear,
      x_offset_zero, x_ttl_eq, x_protocol_eq, x_src_eq, x_dst_eq, x_options_nil, x_payload_eq⟩

end Ipv4Write

namespace IcmpChecksum

local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-- What `icmp.seal4 m` returns: the flag `sealed` and the sealed message `m'`, by name. -/
structure Sealed4 (m : Slice U8) (sealed : Bool) (m' : Slice U8) : Prop where
  length_eq : m'.length = m.length
  short : (m.length < 4 → sealed = false ∧ m' = m)
  long : (4 ≤ m.length → sealed = true ∧ (wire m'.val) = withChecksum (wire m'.val) 2 ∧
           ∀ i, i ≠ 2 → i ≠ 3 → byteAt (wire m'.val) i = byteAt (wire m.val) i)

/-- `icmp4_seal`, read by name. -/
theorem sealed4 (m : Slice U8) :
    ∃ sealed m', icmp.seal4 m = ok (sealed, m') ∧ Sealed4 m sealed m' := by
  obtain ⟨⟨sealed, m'⟩, run, x_length_eq, x_short, x_long⟩ := IpLayerWire.ok_of_spec (icmp4_seal m)
  exact ⟨sealed, m', run, x_length_eq, x_short, x_long⟩

end IcmpChecksum

namespace IcmpWrite

/-- What `icmp.write hd out` checked and wrote when it returns `Ok n` with `out'`, by name. -/
structure Written (hd : icmp.Header) (out : Slice U8) (n : Usize) (out' : Slice U8)
    (fam : icmp.Family) (k c : U8) : Prop where
  kind_and_code : icmp.kind_and_code hd.message = ok (fam, k, c)
  sent_code_ok : icmp.check_sent_code fam k c = ok (.Ok ())
  next_hop_mtu_ok : icmp.check_next_hop_mtu hd.message = ok (.Ok ())
  sent_length : icmp.sent_length hd.message = ok (.Ok n)
  length_eq_fields : n.val = 4 + (fieldsOf hd.message).length
  fits : n.val ≤ out.length
  length_eq : out'.length = out.length
  bytes_eq : out'.val = [k, c] ++ Wire.beBytes 2 hd.checksum.val ++ fieldsOf hd.message ++ out.val.drop n.val

/-- `write_ok_cases` when it writes, read by name. -/
theorem written (hd : icmp.Header) (out : Slice U8) {n : Usize} {out' : Slice U8}
    (run : icmp.write hd out = ok (.Ok n, out')) :
    ∃ fam k c, Written hd out n out' fam k c := by
  have hs := write_ok_cases hd out
  rw [run, WP.spec_ok] at hs
  obtain ⟨fam, k, c, x_kind_and_code, x_sent_code_ok, x_next_hop_mtu_ok, x_sent_length,
      x_length_eq_fields, x_fits, x_length_eq, x_bytes_eq⟩ := hs
  exact ⟨fam, k, c, x_kind_and_code, x_sent_code_ok, x_next_hop_mtu_ok, x_sent_length,
      x_length_eq_fields, x_fits, x_length_eq, x_bytes_eq⟩

end IcmpWrite
