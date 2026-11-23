import Ipv4SendWalk

/-! # The IPv4 header emitter refuses no encoding (RFC 791 3.1)

`Ipv4Encode.ipv4_header_encode` says what `ip::PutIpv4::new` builds: an
encoding (`Ipv4Encodes`). This file says when it builds one: for every
header whose options, fragment fields and data length are those of an
encoding (`ipv4_header_encode_complete`). The emitter takes the options as
octets in a backing slice, so the theorem names the octets of the encoding's
options area. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

namespace Ipv4EncodeComplete

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

theorem byteAt_lt (b : Bytes) (i : Nat) : byteAt b i < 256 := Witness.byteAt_lt b i

/-- What the emitter needs, from an encoding whose options area its span
holds and whose data length and fragment fields it was given. -/
theorem accepts_of_encodes (h : ip.Ipv4) (backing : Slice U8) {d : Ipv4Datagram} {b : Bytes}
    (enc : Ipv4Encodes d b)
    (hs : h.options.start.val ≤ h.options.end.val)
    (he : h.options.end.val ≤ backing.val.length)
    (ho : (wire ((Wire.Span.mk h.options.start.val h.options.end.val).of backing.val)) =
      slice b 20 (v4HeaderLen b - 20))
    (hp : h.payload_length.val = v4TotalLength b - v4HeaderLen b)
    (hm : h.more_fragments = v4MF b)
    (hf : h.fragment_offset.val = v4FragmentOffset b) :
    Ipv4Encode.Accepts h backing := by
  have walk := Ipv4SendWalk.walk_of_encodes enc
  obtain ⟨valid, -, -, -, hmn⟩ := enc
  obtain ⟨l20, ihl5, hlt, tll, fe, -⟩ := Witness.meaning_parts hmn
  have trusted := Witness.valid_trusted valid
  have zero := Witness.padding_zero valid
  have hlen : ((Wire.Span.mk h.options.start.val h.options.end.val).of backing.val).length =
      v4HeaderLen b - 20 := by
    have := congrArg List.length ho
    rw [List.length_map] at this
    rw [this]
    simp only [slice, List.length_take, List.length_drop]
    omega
  have ihl16 : v4Ihl b < 16 := by unfold v4Ihl; omega
  have tl16 : v4TotalLength b < 65536 := by
    unfold v4TotalLength
    exact Witness.be16_lt b 2
  refine ⟨hs, he, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlen]; unfold v4HeaderLen; omega
  · rw [hlen]; unfold v4HeaderLen; omega
  · rw [hf]; unfold v4FragmentOffset; omega
  · intro mf
    rw [hp]
    apply Classical.byContradiction
    intro ne
    rw [hm] at mf
    exact valid .fragmentMisaligned ⟨trusted, hlt, mf, ne⟩
  · rw [hlen, hp]; unfold v4HeaderLen at *; omega
  · rw [ho]; exact fe
  · rw [ho]; exact zero
  · rw [ho]; exact walk

/-- RFC 791 3.1 and 3.2, RFC 1122 3.2.1.8, sending a header: `PutIpv4::new`
builds a header for every encoding (`Ipv4Encodes`) whose options area is the
octets its span holds, whose data is as long as the length it was given, and
whose More Fragments flag and Fragment Offset are the ones it was given. With
`Ipv4Encode.ipv4_header_encode`, the emitter builds exactly the encodings. -/
theorem ipv4_header_encode_complete (h : ip.Ipv4) (backing : Slice U8) :
    ip.PutIpv4.new h backing ⦃ r => ∀ (d : Ipv4Datagram) (b : Bytes), Ipv4Encodes d b →
      h.options.start.val ≤ h.options.end.val → h.options.end.val ≤ backing.val.length →
      (wire ((Wire.Span.mk h.options.start.val h.options.end.val).of backing.val)) =
        slice b 20 (v4HeaderLen b - 20) →
      h.payload_length.val = v4TotalLength b - v4HeaderLen b →
      h.more_fragments = v4MF b → h.fragment_offset.val = v4FragmentOffset b →
      ∃ put, r = .Ok put ⦄ := by
  apply WP.spec_mono (Ipv4Encode.new_spec h backing)
  intro r hr d b enc hs he ho hp hm hf
  exact hr.2 (accepts_of_encodes h backing enc hs he ho hp hm hf)

#print axioms ipv4_header_encode_complete

end Ipv4EncodeComplete
