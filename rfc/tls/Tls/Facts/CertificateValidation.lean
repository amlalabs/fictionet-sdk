import Tls.Facts.ProtoSpec
import Tls.Spec.CertificateValidation
import X509.Facts.TlsCertificate

section

namespace Tls
open X509Spec X509Spec.Path X509Spec.Path.TlsCertificate
theorem chainResultOk_exists (v : CertificateValidation) (peer : Peer) (entries : List Bytes) :
    ∃ r, ChainResultOk v peer entries r := by
  by_cases hK : ∃ path, AuthenticatedPath v peer entries path ∧
      ¬ NeedsHash v.config md5Oid path ∧ ¬ NeedsHash v.config sha1Oid path ∧
      KeySizesOk v path
  · exact ⟨.acceptable, hK⟩
  by_cases hA : ∃ path, AuthenticatedPath v peer entries path ∧
      ¬ NeedsHash v.config md5Oid path ∧ ¬ NeedsHash v.config sha1Oid path
  · exact ⟨.keySizeOutOfRange, hK, hA⟩
  by_cases hB : ∃ path, AuthenticatedPath v peer entries path ∧ ¬ NeedsHash v.config md5Oid path
  · exact ⟨.needsSha1, hA, hB⟩
  by_cases hM : ∃ anchor path, SelectedPath v.store entries anchor path ∧
      NeedsHash v.config md5Oid path
  · exact ⟨.needsMd5, hB, hM⟩
  · exact ⟨.unacceptable, hB, hM⟩

/- No RFC rule: a received list has only one chain result -/
theorem chainResultOk_unique {v : CertificateValidation} {peer : Peer} {entries : List Bytes}
    {r r' : ChainResult} (h : ChainResultOk v peer entries r)
    (h' : ChainResultOk v peer entries r') : r = r' := by
  cases r <;> cases r' <;> simp only [ChainResultOk] at h h'
  case keySizeOutOfRange.unacceptable | keySizeOutOfRange.needsMd5 =>
    obtain ⟨p, a, m, _⟩ := h.2
    exact absurd ⟨p, a, m⟩ h'.1
  case unacceptable.keySizeOutOfRange | needsMd5.keySizeOutOfRange =>
    obtain ⟨p, a, m, _⟩ := h'.2
    exact absurd ⟨p, a, m⟩ h.1
  all_goals first
    | rfl
    | (exfalso; aesop)

/- No RFC rule: an acceptable result means the X.509 contract for TLS holds -/
theorem authenticated_of_acceptable {v : CertificateValidation} {peer : Peer}
    {entries : List Bytes} (h : ChainResultOk v peer entries .acceptable) :
    ∃ result, Authenticated v.ucd v.config v.store v.time peer entries result := by
  obtain ⟨path, ⟨anchor, result, selected, validates, identity, signing⟩, _⟩ := h
  exact ⟨result, anchor, path, selected, validates, identity, signing⟩

end Tls

end
