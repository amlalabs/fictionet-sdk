import Tls.Facts.ProtoSpec
import Tls.Spec.KeySchedule

section

/-!
# The bound crypto functions have the lengths RFC 8446 states

`HashFns.Valid` binds the hash functions an endpoint uses to SHA-256 and
SHA-384, HMAC and HKDF-Expand-Label of the shared crypto specification
(`HashAlg.fns`). These theorems show the binding gives the output lengths
RFC 8446 states (4.2.11.2, 4.4.1, 4.4.4: Hash.length; 7.1, RFC 5869 2.3:
the requested length), so the length requirements the spec stated before
the binding are kept, and that the bound functions exist (`fns_valid`).
`suiteAead_decrypt_encrypt`: a record sealed with a suite's AEAD
(`suiteAead`) opens to its plaintext (RFC 5116 2.2), the property record
protection (RFC 8446 5.2) relies on.
-/

namespace Tls
namespace CryptoLengths

theorem length_ofWire (b : Wire.Bytes) : (ofWire b).length = b.length := by
  simp [ofWire]

theorem reference_valid (h : HashAlg) : h.reference.Valid := by
  cases h
  · exact CryptoSpec.sha256_valid
  · exact CryptoSpec.sha384_valid

theorem reference_outLen (h : HashAlg) : h.reference.outLen = h.length := by
  cases h <;> rfl

/-- The functions an endpoint uses can be the bound ones. -/
theorem fns_valid (h : HashAlg) : h.fns.Valid h := rfl

/-- §4.4.1: Transcript-Hash outputs have Hash.length octets. -/
theorem length_hash {f : HashFns} {h : HashAlg} (hv : f.Valid h) (m : Bytes) :
    (f.hash m).length = h.length := by
  subst hv
  simp only [HashAlg.fns, length_ofWire]
  rw [(reference_valid h).length_digest, reference_outLen]

/-- §4.4.4: HMAC outputs (verify_data, binders) have Hash.length octets. -/
theorem length_hmac {f : HashFns} {h : HashAlg} (hv : f.Valid h) (key m : Bytes) :
    (f.hmac key m).length = h.length := by
  subst hv
  simp only [HashAlg.fns, length_ofWire]
  rw [CryptoSpec.length_hmac (reference_valid h), reference_outLen]

/-- §7.1, RFC 5869 2.3: HKDF-Expand-Label gives the requested length. -/
theorem length_expandLabel {f : HashFns} {h : HashAlg} (hv : f.Valid h)
    (secret label context : Bytes) (n : Nat) :
    (f.expandLabel secret label context n).length = n := by
  subst hv
  simp only [HashAlg.fns, length_ofWire]
  exact CryptoSpec.length_expandLabel (reference_valid h) _ _ _ _

theorem ofWire_toWire (b : Bytes) : ofWire (X509Spec.Algorithms.toWire b) = b := by
  simp only [ofWire, X509Spec.Algorithms.toWire, List.map_map]
  conv => rhs; rw [← List.map_id b]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply, Wire.byte_val, id]
  rw [Nat.mod_eq_of_lt x.toNat_lt]
  exact UInt8.ofNat_toNat

theorem toWire_ofWire (b : Wire.Bytes) : X509Spec.Algorithms.toWire (ofWire b) = b := by
  simp only [ofWire, X509Spec.Algorithms.toWire, List.map_map]
  conv => rhs; rw [← List.map_id b]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply, id]
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Wire.val_lt x)]
  exact Wire.byte_val_self x

/-- RFC 5116 2.2 through `suiteAead`: a record sealed with a TLS 1.3 suite's
AEAD opens to its plaintext, for every input the algorithm admits. -/
theorem suiteAead_decrypt_encrypt {s : UInt16} {alg : CryptoSpec.AeadAlg}
    (hs : suiteAeadAlg s = some alg) (key nonce aad input : Bytes)
    (adm : alg.reference.Admits (X509Spec.Algorithms.toWire key) (X509Spec.Algorithms.toWire nonce)
      (X509Spec.Algorithms.toWire input) (X509Spec.Algorithms.toWire aad)) :
    (suiteAead s).decrypt key nonce aad ((suiteAead s).encrypt key nonce aad input) = some input := by
  have hv := (CryptoSpec.AeadAlg.reference_meets alg).1
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hv.encrypt_accepts _ _ _ _ adm)
  simp only [suiteAead, hs, hc, Option.getD_some, toWire_ofWire, hv.decrypt_encrypt _ _ _ _ _ hc,
    Option.map_some, ofWire_toWire]

end CryptoLengths
end Tls

end
