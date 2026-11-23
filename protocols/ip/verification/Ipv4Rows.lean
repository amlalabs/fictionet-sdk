import Ipv4Fields

/-! # The IPv4 whole, atomic and reassembly-key rules, on what the decoder hands its caller

`ipv4::decode` gives the fields of every header it accepts (`Ipv4Fields.decode_meaning`),
and the datagram `ipv4Meaning` gives holds the same fields. The rules the spec writes over
a datagram's header are decided here on the fields the decoder returns: whether a datagram
is a whole datagram, whether it is atomic, and whether two datagrams share the reassembly
key. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip FictionetSpec.Ip.Witness

set_option autoImplicit false

namespace Ipv4Rows

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-- RFC 791 3.2, a whole datagram: "If this is a whole datagram (that is both the fragment
offset and the more fragments fields are zero), then any reassembly resources associated
with this buffer identifier are released and the datagram is forwarded". Every header
`ipv4::decode` accepts is a whole datagram exactly when its Fragment Offset and More
Fragments fields are zero. -/
theorem ipv4_whole (p : Slice U8) :
    ipv4.decode p .Receive ⦃ r => ∀ h, r = .Ok h →
      ∃ d, ipv4Meaning (wire p.val) = some d ∧
        (Ipv4Whole d ↔ h.fragment_offset.val = 0 ∧ h.more_fragments = false) ⦄ := by
  apply WP.spec_mono (Ipv4Fields.decode_meaning p)
  intro _ hr h e
  obtain ⟨d, hd, -, fmf, foff, -, -, -, -⟩ := hr h e
  refine ⟨d, hd, ?_⟩
  unfold Ipv4Whole
  rw [foff, fmf]

/-- RFC 6864 4.1, an atomic datagram: the Don't Fragment flag is set, the More Fragments
flag is clear and the Fragment Offset is zero. Every header `ipv4::decode` accepts is an
atomic datagram exactly when those three fields say so. -/
theorem ipv4_atomic (p : Slice U8) :
    ipv4.decode p .Receive ⦃ r => ∀ h, r = .Ok h →
      ∃ d, ipv4Meaning (wire p.val) = some d ∧
        (Ipv4Atomic d ↔ h.dont_fragment = true ∧ h.more_fragments = false ∧
          h.fragment_offset.val = 0) ⦄ := by
  apply WP.spec_mono (Ipv4Fields.decode_meaning p)
  intro _ hr h e
  obtain ⟨d, hd, fdf, fmf, foff, -, -, -, -⟩ := hr h e
  refine ⟨d, hd, ?_⟩
  unfold Ipv4Atomic
  rw [fdf, fmf, foff]

/-- RFC 791 3.2, the buffer identifier: "For each datagram the buffer identifier is computed
as the concatenation of the source, destination, protocol, and identification fields".
Two datagrams `ipv4::decode` accepts have the same buffer identifier exactly when their
source, destination, protocol and identification fields are equal. -/
theorem same_ipv4_datagram (p q : Slice U8) :
    ipv4.decode p .Receive ⦃ r => ipv4.decode q .Receive ⦃ r' => ∀ h h', r = .Ok h → r' = .Ok h' →
      ∃ d d', ipv4Meaning (wire p.val) = some d ∧ ipv4Meaning (wire q.val) = some d' ∧
        (SameIpv4Datagram d d' ↔ h.source = h'.source ∧ h.destination = h'.destination ∧
          h.protocol = h'.protocol ∧ h.identification = h'.identification) ⦄ ⦄ := by
  apply WP.spec_mono (Ipv4Fields.decode_meaning p)
  intro _ hr
  apply WP.spec_mono (Ipv4Fields.decode_meaning q)
  intro _ hr' h h' e e'
  obtain ⟨d, hd, -, -, -, fid, fpr, fsrc, fdst⟩ := hr h e
  obtain ⟨d', hd', -, -, -, fid', fpr', fsrc', fdst'⟩ := hr' h' e'
  refine ⟨d, d', hd, hd', ?_⟩
  have src : d.header.src = d'.header.src ↔ h.source = h'.source := by
    constructor
    · intro x
      apply UScalar.eq_of_val_eq
      rw [← fsrc, ← fsrc', x]
    · intro x
      apply BitVec.eq_of_toNat_eq
      rw [fsrc, fsrc', x]
  have dst : d.header.dst = d'.header.dst ↔ h.destination = h'.destination := by
    constructor
    · intro x
      apply UScalar.eq_of_val_eq
      rw [← fdst, ← fdst', x]
    · intro x
      apply BitVec.eq_of_toNat_eq
      rw [fdst, fdst', x]
  have prot : d.header.protocol = d'.header.protocol ↔ h.protocol = h'.protocol := by
    constructor
    · intro x
      apply UScalar.eq_of_val_eq
      rw [← fpr, ← fpr', x]
    · intro x
      apply BitVec.eq_of_toNat_eq
      rw [fpr, fpr', x]
  have ident : d.header.identification = d'.header.identification ↔
      h.identification = h'.identification := by
    constructor
    · intro x
      apply UScalar.eq_of_val_eq
      rw [← fid, ← fid', x]
    · intro x
      apply BitVec.eq_of_toNat_eq
      rw [fid, fid', x]
  unfold SameIpv4Datagram
  exact and_congr src (and_congr dst (and_congr prot ident))

end Ipv4Rows
