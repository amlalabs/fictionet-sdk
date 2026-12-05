import Ipv4Decode
import IpLayer.Lemmas.Wire

/-! # Named views of IPv4 decoder lemmas

Views of the results of `Ipv4Decode.fields_spec` and of
`Ipv4Decode.ipv4_header_decode` when it accepts. Each view is a structure with
one named field per conjunct of the lemma's post, in its order and with its
text, and a theorem from the lemma's hypotheses to it; proofs read the facts by
name. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip FictionetSpec.Ip.Witness

namespace Ipv4Decode

local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-- The header `ipv4.fields p hl tl` reads, by name. -/
structure FieldsRead (p : Slice U8) (hl tl : Usize) (h : ipv4.Header) : Prop where
  header_len_eq : h.header_len = hl
  total_len_eq : h.total_len = tl
  fields : Fields (wire p.val) h

/-- `fields_spec`, read by name. -/
theorem fields_read (p : Slice U8) (hl tl : Usize) (h20 : 20 ≤ p.length) :
    ∃ h, ipv4.fields p hl tl = ok h ∧ FieldsRead p hl tl h := by
  obtain ⟨h, run, hl_eq, tl_eq, fields⟩ := IpLayerWire.ok_of_spec (fields_spec p hl tl h20)
  exact ⟨h, run, ⟨hl_eq, tl_eq, fields⟩⟩

/-- The facts `ipv4.decode p .Receive` gives when it accepts `p` with header `h`, by name. -/
structure HeaderDecodeOk (p : Slice U8) (h : ipv4.Header) : Prop where
  errors_optional : (∀ e, Ipv4HasError (wire p.val) e → e.mandatory = false)
  trusted : V4HeaderTrusted (wire p.val)
  header_le_total : v4HeaderLen (wire p.val) ≤ v4TotalLength (wire p.val)
  total_le_len : v4TotalLength (wire p.val) ≤ (wire p.val).length
  meaning : (∃ d, ipv4Meaning (wire p.val) = some d ∧
              d.payload = slice (wire p.val) h.header_len.val (h.total_len.val - h.header_len.val))
  header_len_eq : h.header_len.val = v4HeaderLen (wire p.val)
  total_len_eq : h.total_len.val = v4TotalLength (wire p.val)
  tos_eq : h.tos.val = v4Tos (wire p.val)
  identification_eq : h.identification.val = v4Identification (wire p.val)
  reserved_eq : h.reserved = v4ReservedFlag (wire p.val)
  dont_fragment_eq : h.dont_fragment = v4DF (wire p.val)
  more_fragments_eq : h.more_fragments = v4MF (wire p.val)
  fragment_offset_eq : h.fragment_offset.val = v4FragmentOffset (wire p.val)
  ttl_eq : h.ttl.val = v4Ttl (wire p.val)
  protocol_eq : h.protocol.val = v4Protocol (wire p.val)
  checksum_eq : h.checksum.val = v4Checksum (wire p.val)
  source_eq : h.source.val = v4Src (wire p.val)
  destination_eq : h.destination.val = v4Dst (wire p.val)

/-- `ipv4_header_decode` when it accepts, read by name. -/
theorem header_decode_ok {p : Slice U8} {h : ipv4.Header}
    (hr : ipv4.decode p .Receive = ok (.Ok h)) : HeaderDecodeOk p h := by
  have hs := ipv4_header_decode p
  rw [hr, WP.spec_ok] at hs
  obtain ⟨x_errors_optional, x_trusted, x_header_le_total, x_total_le_len, x_meaning,
      x_header_len_eq, x_total_len_eq, x_tos_eq, x_identification_eq, x_reserved_eq,
      x_dont_fragment_eq, x_more_fragments_eq, x_fragment_offset_eq, x_ttl_eq, x_protocol_eq,
      x_checksum_eq, x_source_eq, x_destination_eq⟩ := hs
  exact ⟨x_errors_optional, x_trusted, x_header_le_total, x_total_le_len, x_meaning,
      x_header_len_eq, x_total_len_eq, x_tos_eq, x_identification_eq, x_reserved_eq,
      x_dont_fragment_eq, x_more_fragments_eq, x_fragment_offset_eq, x_ttl_eq, x_protocol_eq,
      x_checksum_eq, x_source_eq, x_destination_eq⟩

end Ipv4Decode
