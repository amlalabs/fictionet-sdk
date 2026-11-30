import CryptoSpec.Ecdsa
import CryptoSpec.Ed25519
import CryptoSpec.Ed448
import X509.Facts.ProtoSpec
import X509.Spec.Algorithms

section

namespace X509Spec.Algorithms
open Classical
theorem bitsOctet_bits : ∀ x : UInt8, bitsOctet (Asn1Spec.octetBits x) = x := by
  decide +kernel

theorem length_octetBits : ∀ o : Bytes, (octetBits o).length = 8 * o.length
  | [] => rfl
  | _ :: rest => by
    have := length_octetBits rest
    simp only [octetBits, List.flatMap_cons, List.length_append, List.length_cons] at this ⊢
    rw [this]
    simp only [Asn1Spec.octetBits, List.length_map, List.length_cons, List.length_nil]
    omega

/-- A bit string holds at most one octet string (RFC 4055 3.2). -/
theorem octetBits_injective : ∀ {a b : Bytes}, octetBits a = octetBits b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by
    have := congrArg List.length h
    rw [length_octetBits, length_octetBits] at this
    simp at this
  | _ :: _, [], h => by
    have := congrArg List.length h
    rw [length_octetBits, length_octetBits] at this
    simp at this
  | x :: xs, y :: ys, h => by
    simp only [octetBits, List.flatMap_cons] at h
    obtain ⟨first, rest⟩ := List.append_inj h (by simp [Asn1Spec.octetBits])
    rw [← bitsOctet_bits x, ← bitsOctet_bits y, first, octetBits_injective rest]

/-- The Ed25519 identifier names one signature algorithm. -/
theorem SignatureAlgorithm.of_ed25519 {a : AlgorithmIdentifier} {s : SignatureAlgorithm}
    (h : SignatureAlgorithm.Of a s) (same : a = ⟨oidEd25519, none⟩) : s = .ed25519 := by
  cases h with
  | ed25519 => rfl
  | pkcs1Legacy d _ => simp at same
  | pkcs1Sha2 d _ _ _ => cases d <;> simp [DigestAlgorithm.rsaOid, oidEd25519] at same
  | pss _ _ _ => simp [oidRsassaPss, oidEd25519] at same
  | dsa d oid named =>
    obtain ⟨rfl, -⟩ := AlgorithmIdentifier.mk.inj same
    cases d <;> simp [DigestAlgorithm.dsaOid, oidEd25519] at named
  | ecdsa d oid named =>
    obtain ⟨rfl, -⟩ := AlgorithmIdentifier.mk.inj same
    cases d <;> simp [DigestAlgorithm.ecdsaOid, oidEd25519] at named
  | ed448 => simp [oidEd448, oidEd25519] at same

/-- An id-Ed25519 SubjectPublicKeyInfo carries one key. -/
theorem PublicKey.of_ed25519 {spki : SubjectPublicKeyInfo} {k : PublicKey} {key : Bytes}
    (h : PublicKey.Of spki k) (same : spki = ⟨⟨oidEd25519, none⟩, octetBits key⟩) :
    k = .ed25519 key := by
  cases h with
  | ed25519 key' =>
    simp only [SubjectPublicKeyInfo.mk.injEq, true_and] at same
    rw [octetBits_injective same]
  | rsa _ _ _ => simp [oidRsaEncryption, oidEd25519] at same
  | rsaPss _ _ _ _ _ _ => simp [oidRsassaPss, oidEd25519] at same
  | dsa _ _ _ => simp [oidDsa, oidEd25519] at same
  | ec _ _ _ _ => simp [oidEcPublicKey, oidEd25519] at same
  | ed448 _ => simp [oidEd448, oidEd25519] at same

end X509Spec.Algorithms

end
