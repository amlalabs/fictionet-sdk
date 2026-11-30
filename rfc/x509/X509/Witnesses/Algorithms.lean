import Asn1.Witnesses.Fixtures
import X509.Witnesses.Fixtures

section

namespace X509Spec.Path.Examples
/-- RFC 8032 5.1.7 through RFC 5280 6.1.3(a)(1): the leaf with the server
leaf's signature does not verify, whatever the configuration's own
signature relation says. -/
theorem leaf_other_signature_rejected (verifier : Algorithms.VerifierChoices) :
    ¬ Algorithms.SignatureVerifies verifier leaf.cert.signatureAlgorithm issuerKey
      leaf.tbs.der.encode (Algorithms.octetBits serverLeafSignature) := by
  intro verifies
  obtain ⟨s, k, named, carried, _, reference⟩ :=
    verifies (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  obtain rfl := Algorithms.SignatureAlgorithm.of_ed25519 named rfl
  obtain rfl := Algorithms.PublicKey.of_ed25519 carried rfl
  obtain ⟨octets, same, accepts⟩ := reference trivial
  obtain rfl := Algorithms.octetBits_injective same.symm
  change CryptoSpec.ed25519Verify verifier.ed25519Cofactored (Algorithms.toWire issuerPublicKey)
    (Algorithms.toWire leaf.tbs.der.encode) (Algorithms.toWire serverLeafSignature) = true at accepts
  have refused : ∀ c, CryptoSpec.ed25519Verify c (Algorithms.toWire issuerPublicKey)
      (Algorithms.toWire leaf.tbs.der.encode) (Algorithms.toWire serverLeafSignature) = false := by
    intro c
    cases c <;> decide +kernel
  rw [refused] at accepts
  cases accepts

end X509Spec.Path.Examples

end
