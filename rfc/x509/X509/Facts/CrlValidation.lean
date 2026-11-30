import X509.Facts.Algorithms
import X509.Spec.CrlValidation

section

set_option autoImplicit false
namespace X509Spec.Crl
open X509Spec.Path
open Classical
noncomputable section
theorem CertStatus.toStatus_good_iff (s : CertStatus) : s.toStatus = .good ↔ s = .unrevoked := by
  cases s <;> simp [CertStatus.toStatus]

theorem CertStatus.toStatus_revoked_iff (s : CertStatus) :
    s.toStatus = .revoked ↔ ∃ r, s = .reason r := by
  cases s <;> simp [CertStatus.toStatus]

/-- With a CRL status source, step 6.1.3(a)(3) passes exactly when section
6.3 returns UNREVOKED for the certificate, under the path's trust anchor,
time, working issuer name and working public key. -/
theorem revocationOk_iff_unrevoked {cfg : Config} {src : CrlRevocation} {status : StatusSource}
    {time : DateTime} {state : State} {cert : Parsed}
    (profile : cfg.revocation = .requireGood status) (bound : CrlStatusSource src status) :
    revocationOk cfg.revocation time state cert ↔
      crlStatus (src.environment status state.anchor time state.issuer state.publicKey)
        ⟨cert, src.useDeltas⟩ = .unrevoked := by
  rw [profile]
  simp only [revocationOk, bound.2, CertStatus.toStatus_good_iff]

/-- With a CRL status source, a certificate fails 6.1.3(a)(3) with `revoked`
exactly when section 6.3 returns a revocation reason. -/
theorem revocationFailure_revoked_iff {cfg : Config} {src : CrlRevocation} {status : StatusSource}
    {time : DateTime} {state : State} {cert : Parsed}
    (profile : cfg.revocation = .requireGood status) (bound : CrlStatusSource src status) :
    revocationFailure cfg.revocation time state cert = .revoked ↔
      ∃ r, crlStatus (src.environment status state.anchor time state.issuer state.publicKey)
        ⟨cert, src.useDeltas⟩ = .reason r := by
  rw [profile]
  simp only [revocationFailure, bound.2]
  rw [← CertStatus.toStatus_revoked_iff]
  split <;> simp_all

end
end X509Spec.Crl

end
