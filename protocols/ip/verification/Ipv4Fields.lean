import Ipv4Decode
import Ip.Facts.EncodeUnique

/-! # The fields of an accepted IPv4 header, in the meaning's terms

`ipv4::decode` gives the fields of every header it accepts as the spec reads
the octets (`Ipv4Decode.ipv4_header_decode`); the datagram `ipv4Meaning`
gives holds the same fields as bit vectors. `decode_meaning` states the
fields of that datagram by the decoder's own: the rules the spec writes over
a datagram's header (`Ipv4Whole`, `Ipv4Atomic`, `SameIpv4Datagram`, ...) are
then decided on what the decoder hands its caller. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip FictionetSpec.Ip.Witness

set_option autoImplicit false

namespace Ipv4Fields

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-- The header fields of the datagram `ipv4Meaning` gives, read back from
the octets. -/
theorem meaning_fields {B : Bytes} {d : Ipv4Datagram} (h : ipv4Meaning B = some d) :
    d.header.df = v4DF B ∧ d.header.mf = v4MF B ∧
    d.header.fragmentOffset.toNat = v4FragmentOffset B ∧
    d.header.identification.toNat = v4Identification B ∧
    d.header.protocol.toNat = v4Protocol B ∧
    d.header.src.toNat = v4Src B ∧ d.header.dst.toNat = v4Dst B := by
  unfold ipv4Meaning at h
  dsimp only at h
  split at h
  · split at h
    · cases h
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [BitVec.toNat_ofNat]
      · exact Nat.mod_eq_of_lt (by unfold v4FragmentOffset; omega)
      · exact Nat.mod_eq_of_lt (by unfold v4Identification; exact Witness.be16_lt _ _)
      · exact Nat.mod_eq_of_lt (by unfold v4Protocol; exact Witness.byteAt_lt _ _)
      · exact Nat.mod_eq_of_lt (by unfold v4Src; exact Witness.be32_lt _ _)
      · exact Nat.mod_eq_of_lt (by unfold v4Dst; exact Witness.be32_lt _ _)
    · cases h
  · cases h

/-- RFC 791 3.1, the header fields of a received datagram: every header
`ipv4::decode` accepts is the header of the datagram `ipv4Meaning` reads
from the octets, field for field (the flags, Fragment Offset,
Identification, Protocol and both addresses). -/
theorem decode_meaning (p : Slice U8) :
    ipv4.decode p .Receive ⦃ r => ∀ h, r = .Ok h →
      ∃ d, ipv4Meaning (wire p.val) = some d ∧
        d.header.df = h.dont_fragment ∧ d.header.mf = h.more_fragments ∧
        d.header.fragmentOffset.toNat = h.fragment_offset.val ∧
        d.header.identification.toNat = h.identification.val ∧
        d.header.protocol.toNat = h.protocol.val ∧
        d.header.src.toNat = h.source.val ∧ d.header.dst.toNat = h.destination.val ⦄ := by
  apply WP.spec_mono (Ipv4Decode.ipv4_header_decode p)
  intro r hr h e
  subst e
  obtain ⟨-, -, -, -, ⟨d, hd, -⟩, -, -, -, fid, -, fdf, fmf, foff, -, fpr, -, fsrc, fdst⟩ := hr
  obtain ⟨mdf, mmf, moff, mid, mpr, msrc, mdst⟩ := meaning_fields hd
  exact ⟨d, hd, by rw [mdf, fdf], by rw [mmf, fmf], by rw [moff, foff], by rw [mid, fid],
    by rw [mpr, fpr], by rw [msrc, fsrc], by rw [mdst, fdst]⟩

end Ipv4Fields
