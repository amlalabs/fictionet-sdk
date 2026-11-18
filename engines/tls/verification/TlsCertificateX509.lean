import TlsEngineSpec
import X509PathExamples

/-! # X.509 certificate authentication (RFC 8446 section 4.4.2.4)

A peer's X.509 certificate (type 0) is accepted only through the X.509 path
specification: `certificateFailure` reports no failure for it exactly when
the `x509` service returns a validated path, and the key the peer's
CertificateVerify is then checked with is that path's effective subject key.
The one exception is a client certificate a server is configured to accept
unauthenticated (`allowUnauthenticatedClient`). A concrete server accepts a
real validated client path, so the hypotheses are met. -/

namespace TlsEngine

open X509Spec.Path in
/-- An accepted peer X.509 certificate was authenticated by path validation
at the configured UTC time, against the configured trust store and the
peer's reference identity, and its CertificateVerify key is the effective
key that validation returned. -/
theorem certificateFailure_x509_sound {k : Crypto} {cfg : Config} {c : State} {sender : Side}
    {cert : Certificate} (services : CertificateServicesOk k cfg) (peer : sender ≠ cfg.side)
    (typed : certificateType cfg c sender = 0) (nonempty : cert.certificateList ≠ [])
    (strict : ¬ (sender = .client ∧ cfg.allowUnauthenticatedClient = true))
    (accepted : certificateFailure k cfg c sender cert = none) :
    ∃ result, TlsCertificate.Authenticated cfg.x509 cfg.trustStore (cfg.utc c.nowMs)
        (x509Peer cfg sender) (cert.certificateList.map Tls.CertificateEntry.certData) result ∧
      peerKeyOf k cfg c sender cert = some result.publicKey.der.encode := by
  have notEmpty : ¬ (sender = .client ∧ cert.certificateList = []) := fun h => nonempty h.2
  unfold certificateFailure at accepted
  rw [ite_eq_right (by simp [peer, notEmpty]), ite_eq_left typed] at accepted
  cases validated : x509Validation k cfg c sender cert with
  | error failure =>
    rw [validated] at accepted
    simp only at accepted
    rw [ite_eq_right strict] at accepted
    cases accepted
  | ok result =>
    refine ⟨result, services.2.2.2.1.sound _ _ _ _ validated, ?_⟩
    unfold peerKeyOf
    cases list : cert.certificateList with
    | nil => exact absurd list nonempty
    | cons leaf rest =>
      simp only
      rw [ite_eq_left typed, validated]

open X509Spec.Path in
/-- RFC 8446 section 6.2 and RFC 5280 section 6.1.3(a)(3): the engine
refuses a peer's X.509 certificate with certificate_revoked (44) only when
path validation of a path the service could have selected fails with
`revoked`. -/
theorem certificateFailure_revoked_sound {k : Crypto} {cfg : Config} {c : State} {sender : Side}
    {cert : Certificate} (services : CertificateServicesOk k cfg)
    (typed : certificateType cfg c sender = 0)
    (refused : certificateFailure k cfg c sender cert = some 44) :
    ∃ anchor path, TlsCertificate.SelectedPath cfg.trustStore
        (cert.certificateList.map Tls.CertificateEntry.certData) anchor path ∧
      validate cfg.x509 anchor (cfg.utc c.nowMs) path = .error .revoked := by
  unfold certificateFailure at refused
  have notMine : ¬ (sender = cfg.side ∨ (sender = .client ∧ cert.certificateList = [])) := by
    intro h
    rw [ite_eq_left h] at refused
    cases refused
  rw [ite_eq_right notMine, ite_eq_left typed] at refused
  cases validated : x509Validation k cfg c sender cert with
  | ok result => rw [validated] at refused; cases refused
  | error failure =>
    rw [validated] at refused
    simp only at refused
    split at refused
    · cases refused
    have alert : x509Alert failure = 44 := by simpa using refused
    have revoked : failure = .revoked := by cases failure <;> first | rfl | (simp [x509Alert] at alert)
    subst revoked
    rcases services.2.2.2.1.failure _ _ _ _ validated with h | found
    · cases h
    · exact found

open X509Spec.Path in
/-- A server whose X.509 service validates a client's path accepts that
client Certificate, with the validated key for the CertificateVerify. -/
theorem certificateFailure_x509_complete {k : Crypto} {cfg : Config} {c : State}
    {cert : Certificate} {result : Result} (services : CertificateServicesOk k cfg)
    (server : cfg.side = .server) (typed : certificateType cfg c .client = 0)
    (authenticated : TlsCertificate.Authenticated cfg.x509 cfg.trustStore (cfg.utc c.nowMs)
      .client (cert.certificateList.map Tls.CertificateEntry.certData) result) :
    certificateFailure k cfg c .client cert = none ∧
      ∃ result : Result, peerKeyOf k cfg c .client cert = some result.publicKey.der.encode := by
  obtain ⟨found, ok⟩ := services.2.2.2.1.complete _ _ _ ⟨result, authenticated⟩
  have validated : x509Validation k cfg c .client cert = .ok found := by
    unfold x509Validation x509Peer
    rw [ite_eq_right (by decide)]
    exact ok
  have nonempty : cert.certificateList ≠ [] := by
    obtain ⟨_, _, ⟨_, rest, same, _⟩, _⟩ := authenticated
    intro empty
    simp [empty] at same
  refine ⟨?_, found, ?_⟩
  · unfold certificateFailure
    rw [ite_eq_right (by simp [server, nonempty]), ite_eq_left typed, validated]
  · unfold peerKeyOf
    cases list : cert.certificateList with
    | nil =>
      obtain ⟨_, _, ⟨_, rest, same, _⟩, _⟩ := authenticated
      simp [list] at same
    | cons leaf rest =>
      simp only
      rw [ite_eq_left typed, validated]

open X509Spec.Path in
/-- The hypotheses are met: a server configured with the X.509 policy and
store of `X509Spec.Path.Examples.tls_client_leaf_authenticated` accepts that
client's certificate, which is a real path the X.509 specification
validates. -/
theorem x509_client_certificate_accepted :
    ∃ (k : Crypto) (cfg : Config) (c : State) (cert : Certificate),
      CertificateServicesOk k cfg ∧ cfg.side = .server ∧ certificateType cfg c .client = 0 ∧
      cert.certificateList ≠ [] ∧ cfg.allowUnauthenticatedClient = false ∧
      certificateFailure k cfg c .client cert = none := by
  obtain ⟨result, authenticated⟩ := Examples.tls_client_leaf_authenticated
  let policy := Examples.config
  let store : X509Spec.Path.TlsCertificate.TrustStore := ⟨[Examples.anchor], []⟩
  let time := Examples.day 2
  let entries := [Examples.leaf.encode]
  let k : Crypto := { HandshakeExample.crypto with
    x509 := HandshakeExample.x509Service policy store }
  let cfg : Config := { HandshakeExample.config with
    side := .server, allowUnauthenticatedClient := false, x509 := policy, trustStore := store,
    utc := fun _ => time }
  let cert : Certificate := ⟨[], entries.map fun data => ⟨data, []⟩⟩
  have base := HandshakeExample.supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have services : CertificateServicesOk k cfg :=
    ⟨base.1, base.2.1, base.2.2.1, HandshakeExample.x509Service_ok policy store,
      fun _ _ _ _ accepted => by rw [Examples.config_signature_oid accepted]; decide⟩
  have entriesOf : cert.certificateList.map Tls.CertificateEntry.certData = entries := by
    simp [cert, Function.comp_def]
  have accepted := certificateFailure_x509_complete (c := ({} : State)) (cert := cert)
    services rfl rfl (by rw [entriesOf]; exact authenticated)
  refine ⟨k, cfg, {}, cert, services, rfl, rfl, ?_, rfl, accepted.1⟩
  simp [cert, entries]

open Classical in
/-- A path validation service that reports the path algorithm's own failure.
It returns a validated path's result when one authenticates the peer. When
none does, it reports `revoked` if some selectable path fails with it (RFC
8446 section 6.2 names certificate_revoked for that case), else the failure
of some selectable path, and `pathInput` when no path can be selected. It
meets `ServiceOk` for any policy and trust store. -/
noncomputable def x509ReportingService (policy : X509Spec.Path.Config)
    (store : X509Spec.Path.TlsCertificate.TrustStore) (time : X509Spec.DateTime)
    (peer : X509Spec.Path.TlsCertificate.Peer) (entries : List Bytes) :
    Except X509Spec.Path.Failure X509Spec.Path.Result :=
  if found : ∃ result, X509Spec.Path.TlsCertificate.Authenticated policy store time peer entries result
  then .ok found.choose
  else if ∃ anchor path, X509Spec.Path.TlsCertificate.SelectedPath store entries anchor path ∧
      X509Spec.Path.validate policy anchor time path = .error .revoked
  then .error .revoked
  else if failed : ∃ failure anchor path, X509Spec.Path.TlsCertificate.SelectedPath store entries
      anchor path ∧ X509Spec.Path.validate policy anchor time path = .error failure
  then .error failed.choose
  else .error .pathInput

theorem x509ReportingService_ok (policy : X509Spec.Path.Config)
    (store : X509Spec.Path.TlsCertificate.TrustStore) :
    X509Spec.Path.TlsCertificate.ServiceOk policy store (x509ReportingService policy store) where
  sound time peer entries result checked := by
    unfold x509ReportingService at checked
    split at checked
    · rename_i found
      cases checked
      exact found.choose_spec
    · split at checked
      · cases checked
      · split at checked <;> cases checked
  complete time peer entries found := by
    unfold x509ReportingService
    rw [dite_eq_left found]
    exact ⟨_, rfl⟩
  failure time peer entries f checked := by
    unfold x509ReportingService at checked
    split at checked
    · cases checked
    · split at checked
      · rename_i revoked
        cases checked
        exact Or.inr revoked
      · split at checked
        · rename_i failed
          cases checked
          exact Or.inr failed.choose_spec
        · cases checked
          exact Or.inl rfl

open X509Spec.Path in
/-- The hypotheses of `certificateFailure_revoked_sound` are met: a server
with the example X.509 store, a status source that reports the example leaf
revoked (`Examples.revokedConfig`), and a service that reports the path
algorithm's failure refuses the client's leaf with certificate_revoked (44),
and the selectable path that fails with `revoked` exists. -/
theorem x509_revoked_client_certificate_refused :
    ∃ (k : Crypto) (cfg : Config) (c : State) (cert : Certificate),
      CertificateServicesOk k cfg ∧ cfg.side = .server ∧ certificateType cfg c .client = 0 ∧
      certificateFailure k cfg c .client cert = some 44 ∧
      ∃ anchor path, TlsCertificate.SelectedPath cfg.trustStore
          (cert.certificateList.map Tls.CertificateEntry.certData) anchor path ∧
        validate cfg.x509 anchor (cfg.utc c.nowMs) path = .error .revoked := by
  let policy := Examples.revokedConfig
  let store : X509Spec.Path.TlsCertificate.TrustStore := ⟨[Examples.anchor], []⟩
  let time := Examples.day 2
  let entries := [Examples.leaf.encode]
  let k : Crypto := { HandshakeExample.crypto with x509 := x509ReportingService policy store }
  let cfg : Config := { HandshakeExample.config with
    side := .server, allowUnauthenticatedClient := false, x509 := policy, trustStore := store,
    utc := fun _ => time }
  let cert : Certificate := ⟨[], entries.map fun data => ⟨data, []⟩⟩
  have base := HandshakeExample.supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have signatures : policy.signature = Examples.config.signature := rfl
  have services : CertificateServicesOk k cfg :=
    ⟨base.1, base.2.1, base.2.2.1, x509ReportingService_ok policy store,
      fun _ _ _ _ accepted => by
        rw [signatures] at accepted
        rw [Examples.config_signature_oid accepted]; decide⟩
  have entriesOf : cert.certificateList.map Tls.CertificateEntry.certData = entries := by
    simp [cert, Function.comp_def]
  obtain ⟨path, selected, revoked⟩ := Examples.revoked_path_rejected
  have validated : x509Validation k cfg ({} : State) .client cert = .error .revoked := by
    unfold x509Validation
    rw [entriesOf]
    change x509ReportingService policy store time (x509Peer cfg .client) entries = _
    unfold x509ReportingService
    rw [dite_eq_right (Examples.revoked_leaf_unauthenticated time _),
      ite_eq_left ⟨Examples.anchor, path, selected, revoked⟩]
  have refused : certificateFailure k cfg ({} : State) .client cert = some 44 := by
    unfold certificateFailure
    rw [ite_eq_right (by simp [cfg, cert, entries]),
      ite_eq_left (show certificateType cfg ({} : State) .client = 0 from rfl), validated]
    simp [cfg, x509Alert]
  exact ⟨k, cfg, {}, cert, services, rfl, rfl, refused,
    certificateFailure_revoked_sound services rfl refused⟩

#print axioms certificateFailure_x509_sound
#print axioms certificateFailure_x509_complete
#print axioms x509_client_certificate_accepted
#print axioms certificateFailure_revoked_sound
#print axioms x509ReportingService_ok
#print axioms x509_revoked_client_certificate_refused

end TlsEngine
