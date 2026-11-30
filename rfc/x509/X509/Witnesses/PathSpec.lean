import Asn1.Witnesses.Fixtures
import X509.Witnesses.Fixtures

section

namespace X509Spec.Path.Examples
theorem revoked_certificate_rejected :
    let revoked := { config with revocation := .requireGood (fun _ _ _ _ _ => .revoked) }
    checkCertificate revoked (day 2) (initialState config anchor candidate) leaf true [] =
      .error .revoked := by
  let revoked := { config with revocation := .requireGood (fun _ _ _ _ _ => .revoked) }
  change checkCertificate revoked (day 2) (initialState config anchor candidate) leaf true [] =
    .error .revoked
  have syntactic : certificateOk revoked leaf := leafBasic.1
  have issuer : issuedBy revoked (initialState config anchor candidate) leaf := leafBasic.2.1
  have signed : signatureValid revoked (initialState config anchor candidate) leaf := leafBasic.2.2.1
  simp [checkCertificate, syntactic, issuer, signed, leafBasic.2.2.2.1, revocationOk,
    revocationFailure, revoked]

/-- Section 6.1.3(a)(3): a certificate whose status is unknown fails with
`revocation`, not `revoked`. -/
theorem unknown_status_rejected :
    let unknown := { config with revocation := .requireGood (fun _ _ _ _ _ => .unknown) }
    checkCertificate unknown (day 2) (initialState config anchor candidate) leaf true [] =
      .error .revocation := by
  let unknown := { config with revocation := .requireGood (fun _ _ _ _ _ => .unknown) }
  change checkCertificate unknown (day 2) (initialState config anchor candidate) leaf true [] =
    .error .revocation
  have syntactic : certificateOk unknown leaf := leafBasic.1
  have issuer : issuedBy unknown (initialState config anchor candidate) leaf := leafBasic.2.1
  have signed : signatureValid unknown (initialState config anchor candidate) leaf := leafBasic.2.2.1
  simp [checkCertificate, syntactic, issuer, signed, leafBasic.2.2.2.1, revocationOk,
    revocationFailure, unknown]

/-- Review finding S9 on the revoked fixture: a service meeting `ServiceOk`
never reports `pathInput` (unknown_ca in TLS) for the leaf alone. A path
can be selected, so "no trusted chain" does not apply, and every selectable
path passes the input checks, so no path fails with `pathInput`. -/
theorem revoked_fixture_not_pathInput
    (check : DateTime → TlsCertificate.Peer → List Bytes → Except Failure Result)
    (U : Charsets.Idna.Ucd) (ok : TlsCertificate.ServiceOk U revokedConfig ⟨[anchor], []⟩ check)
    (peer : TlsCertificate.Peer) :
    check (day 2) peer [leaf.encode] ≠ .error .pathInput := by
  intro reported
  rcases ok.failure _ _ _ _ reported with ⟨_, none⟩ | ⟨a, path, selected, failed⟩ | ⟨bad, _⟩
  · obtain ⟨path, selected, _⟩ := revoked_path_rejected
    exact none ⟨anchor, path, selected⟩
  · obtain ⟨_, inter, _, inputs⟩ := leaf_selected selected
    unfold validate at failed
    rw [ite_eq_left inputs] at failed
    obtain ⟨intermediates, target⟩ := path
    simp only at inter
    subst inter
    exact walk_target_not_pathInput _ _ _ _ failed
  · cases bad

/-- The only other failure TLS reports as unknown_ca is `issuer`. On the
fixture a conforming service reports it only for a selectable path whose
target has the leaf's exact encoding but is not the leaf: the leaf itself
fails with `revoked`. -/
theorem revoked_fixture_issuer
    (check : DateTime → TlsCertificate.Peer → List Bytes → Except Failure Result)
    (U : Charsets.Idna.Ucd) (ok : TlsCertificate.ServiceOk U revokedConfig ⟨[anchor], []⟩ check)
    (peer : TlsCertificate.Peer)
    (reported : check (day 2) peer [leaf.encode] = .error .issuer) :
    ∃ path, TlsCertificate.SelectedPath ⟨[anchor], []⟩ [leaf.encode] anchor path ∧
      path.target.encode = leaf.encode ∧ path.target ≠ leaf ∧
      validate revokedConfig anchor (day 2) path = .error .issuer := by
  rcases ok.failure _ _ _ _ reported with ⟨bad, _⟩ | ⟨a, path, selected, failed⟩ | ⟨bad, _⟩
  · cases bad
  · obtain ⟨isAnchor, inter, enc, _⟩ := leaf_selected selected
    subst isAnchor
    refine ⟨path, selected, enc, fun same => ?_, failed⟩
    obtain ⟨intermediates, target⟩ := path
    simp only at inter same
    subst inter same
    rw [candidate_leaf_revoked] at failed
    cases failed
  · cases bad

end X509Spec.Path.Examples

end
