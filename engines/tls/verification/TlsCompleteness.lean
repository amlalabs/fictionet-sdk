import TlsRecordCodec

/-! # The record and alert decoders accept every well-formed input

Spec done check: parser completeness, for the two decoders the engine
specification defines itself. `decodeRecord_sound` (TlsRecordCodec) says a
successful decode is exactly the protocol grammar; the theorems here say the
converse: every record the grammar admits, up to the 16640-octet ciphertext
ceiling of RFC 8446 section 5.2, decodes to itself, and every two-octet
alert decodes to its level and description.

The handshake decoder is a supplied codec (`Codec.decode`), constrained by
`CodecFraming` for soundness only; its completeness is a separate obligation
not stated here. -/

namespace TlsEngine

theorem be2_spec (n : Nat) (small : n < 65536) :
    ∃ a b : UInt8, Tls.be 2 n = [a, b] ∧ a.toNat * 256 + b.toNat = n := by
  have hi : (UInt8.ofNat (n / 256)).toNat = n / 256 :=
    UInt8.toNat_ofNat_of_lt' (by unfold UInt8.size; omega)
  have lo : (UInt8.ofNat (n % 256)).toNat = n % 256 :=
    UInt8.toNat_ofNat_of_lt' (by unfold UInt8.size; omega)
  have sum : (UInt8.ofNat (n / 256)).toNat * 256 + (UInt8.ofNat (n % 256)).toNat = n := by
    rw [hi, lo]; omega
  refine ⟨UInt8.ofNat (n / 256), UInt8.ofNat (n % 256), ?_, sum⟩
  have bytes := word_bytes (UInt8.ofNat (n / 256)) (UInt8.ofNat (n % 256))
  rw [sum] at bytes
  exact bytes

/-- RFC 8446 section 5.1: every record of the protocol grammar whose fragment
fits the section 5.2 ceiling is accepted, as itself. -/
theorem decodeRecord_complete (r : Tls.TLSPlaintext) (short : r.fragment.length ≤ 16640) :
    decodeRecord (Tls.tlsPlaintextG.enc r) = .ok r := by
  obtain ⟨kind, version, fragment⟩ := r
  simp only at short
  obtain ⟨a, b, hab, sumab⟩ := be2_spec fragment.length (by omega)
  obtain ⟨v1, v2, hv, sumv⟩ := be2_spec version.toNat version.toNat_lt
  simp only [Tls.tlsPlaintextG, Tls.u8, Tls.u16, hab, hv,
    List.cons_append, List.nil_append]
  unfold decodeRecord

  simp [sumab, sumv, short]

/-- RFC 8446 section 6: every two-octet alert is accepted, as itself. -/
theorem decodeAlert_complete (a : Tls.AlertMsg) :
    decodeAlert (Tls.alertG.enc a) = some a := rfl

#print axioms decodeRecord_complete
#print axioms decodeAlert_complete

end TlsEngine
