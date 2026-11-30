import DomainNames.Facts.Part
import X509.Facts.Internationalized
import X509.Facts.PathProofs
import X509.Spec.TlsCertificate

section

namespace X509Spec.Path.TlsCertificate
theorem selectedPath_target_bytes {store entries anchor path}
    (selected : SelectedPath store entries anchor path) :
    entries.head? = some path.target.encode := by
  obtain ⟨_, rest, rfl, _, _⟩ := selected
  rfl

/-- TLS consumes the exact leaf and subject key established by path
validation. Parameter inheritance is carried by the effective key. -/
theorem authenticated_leaf_key {U cfg store time peer entries result}
    (accepted : Authenticated U cfg store time peer entries result) :
    ∃ leaf, entries.head? = some leaf.encode ∧ leaf.Valid cfg.recognition ∧
      result.publicKey.subjectPublicKey = leaf.tbs.subjectPublicKeyInfo.subjectPublicKey ∧
      result.publicKey.algorithm.algorithm = leaf.tbs.subjectPublicKeyInfo.algorithm.algorithm ∧
      peer.matches U leaf ∧ signingAllowed peer leaf := by
  obtain ⟨_, path, selected, ⟨_, processed⟩, identity, usage⟩ := accepted
  have key := processed_target_key processed
  exact ⟨path.target, selectedPath_target_bytes selected, processed_target_decoded processed,
    key.1, key.2, identity, usage⟩

end X509Spec.Path.TlsCertificate

end
