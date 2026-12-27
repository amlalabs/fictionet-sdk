import Ip.Facts.EncodeUnique
import IpLayer.Lemmas.SpecFields.WireFacts

/-! What an IPv4 datagram read from octets says of its header, field by field. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- What a datagram read from octets says of its addresses and its data. -/
theorem meaning4_reads {b : List UInt8} {sending stamps : Bool} {d : Ipv4Datagram}
    (h : ipv4Meaning b sending stamps = some d) :
    20 ≤ b.length ∧ source4 b = natBytes 4 d.header.src.toNat ∧ destination4 b = natBytes 4 d.header.dst.toNat ∧
    d.header.mf = v4MF b ∧ d.header.fragmentOffset.toNat = v4FragmentOffset b ∧
    d.payload = payload4 b := by
  unfold ipv4Meaning at h
  dsimp only at h
  split at h
  · rename_i shape
    split at h
    · cases h
      have src : v4Src b < 2 ^ 32 := IpLayerWire.beNat_lt b 12 4
      have dst : v4Dst b < 2 ^ 32 := IpLayerWire.beNat_lt b 16 4
      have part : v4FragmentOffset b < 2 ^ 13 := Nat.mod_lt _ (by decide)
      refine ⟨shape.1, ?_, ?_, rfl, ?_, rfl⟩
      · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt src]
        exact IpLayerWireFacts.slice_natBytes b 12 4 (by omega)
      · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt dst]
        exact IpLayerWireFacts.slice_natBytes b 16 4 (by omega)
      · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt part]
    · cases h
  · cases h

/-- What such a datagram says of its protocol, its destination and its flag DF. -/
theorem meaning4_kind {b : List UInt8} {sending stamps : Bool} {d : Ipv4Datagram}
    (h : ipv4Meaning b sending stamps = some d) :
    d.header.protocol.toNat = v4Protocol b ∧ d.header.dst = BitVec.ofNat 32 (v4Dst b) ∧ d.header.df = v4DF b := by
  unfold ipv4Meaning at h
  dsimp only at h
  split at h
  · split at h
    · cases h
      have protocol : v4Protocol b < 2 ^ 8 := Witness.byteAt_lt b 9
      exact ⟨by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt protocol], rfl, rfl⟩
    · cases h
  · cases h

end IpLayerTop
