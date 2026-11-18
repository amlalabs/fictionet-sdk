import TlsServerCertificateExample
import TlsCertificateEvent

/-! # The server's Certificate on a real run

`certRun`'s step 4 sends the server's Certificate (the X.509 example leaf).
`certEnvironment_certificates` meets `CertificateEnvironment` in
`certEnvironment`, and `certRun_serverCertificateEventOk` gives the
conclusion of `LabeledRun.serverCertificateEventOk` for the logged
Certificate.
-/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

/-- Every contract of `CertificateEnvironment` holds in `certEnvironment`:
the credential's leaf is the server's own certificate, its chain is the
available one, and the example certificate service reads no scheme, no
signer parameters and no SHA-1 signature. -/
theorem certEnvironment_certificates : CertificateEnvironment crypto certConfig certEnvironment where
  owns cred mem leaf rest chain := by
    simp only [certConfig, serverConfig, List.mem_singleton] at mem
    subst mem
    simp only [certCredential, List.cons.injEq] at chain
    rw [← chain.1]
    simp [certEnvironment, engineEnvironment]
  available cred mem _ := by
    simp only [certConfig, serverConfig, List.mem_singleton] at mem
    subst mem
    simp [certEnvironment, engineEnvironment, certFacts, certCredential]
  validChain _ _ _ := by simp [certEnvironment, engineEnvironment, certFacts, crypto]
  signerKeyParameters _ := by simp [certEnvironment, engineEnvironment, certFacts, exampleFacts, crypto]
  usesSha1 _ := by simp [certEnvironment, engineEnvironment, certFacts, exampleFacts, crypto]
  signingAllowed _ _ _ := by simp [certEnvironment, engineEnvironment, certFacts, exampleFacts]
  oidRecognized _ h := by simp [certEnvironment, engineEnvironment, certFacts, exampleFacts] at h
  matchesFilter _ _ h := by simp [crypto] at h

theorem _root_.TlsEngine.StepL.certificate_events {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {cert : Certificate} {effects : List Effect} {obs : List Obs}
    (step : StepL w k cfg c (.send (.certificate cert)) d effects obs) :
    obsEvents obs = [messageEvent cfg.side (.certificate cert)] := by
  cases step with
  | send => exact committed_events _ _ _ _ _

/-- The hypotheses of `LabeledRun.serverCertificateEventOk` are met on
`certRun`, and its conclusion holds in `certEnvironment`: the log after
step 4 holds the server's Certificate, the log before it holds the
EncryptedExtensions, and the Certificate meets `Tls.ServerCertificateOk`
with the leaf as the server's own certificate. -/
theorem certRun_serverCertificateEventOk :
    ∃ r : LabeledRun retryCodec crypto certConfig, r.toRun = certRun ∧
      ∃ i : Nat, (hist (r.trace 5))[i]? =
          some (⟨true, .certificate certCertificate⟩ : Tls.HandshakeEvent) ∧
        ∃ own certificateType ee,
          (certCertificate.certificateList = [] ∨ own ∈ certEnvironment.ownCertificates true) ∧
          (⟨true, .encryptedExtensions ee⟩ : Tls.HandshakeEvent) ∈ (hist (r.trace 5)).take i ∧
          Tls.NegotiatedCertificateType ee true certificateType ∧
          ∃ ch advertised,
            (Tls.historyClientHellos ((hist (r.trace 5)).take i)).getLast? = some ch ∧
            Tls.ServerCertificateOk ch certEnvironment.facts own advertised certCertificate
              certificateType := by
  obtain ⟨r, hr⟩ := certRun.labeled
  have input : r.inputs 4 = .send (.certificate certCertificate) :=
    congrArg (fun x => x.inputs 4) hr
  have step := r.labeled 4
  rw [input] at step
  have events := step.certificate_events
  have succ : hist (r.trace 5) = hist (r.trace 4) ++ obsEvents (r.labels 4) := by
    rw [r.trace_succ, hist_pushAll]
  have at_ : (hist (r.trace 5))[(hist (r.trace 4)).length]? =
      some ⟨true, .certificate certCertificate⟩ := by
    rw [succ, events, List.getElem?_append_right (Nat.le_refl _)]
    simp [messageEvent, certConfig, serverConfig]
  obtain ⟨m, _, _, _, all⟩ := r.serverCertificateEventOk (by simp [certConfig, serverConfig]) at_
  exact ⟨r, hr, _, at_, all certEnvironment certEnvironment_signing certEnvironment_certificates⟩

#print axioms certEnvironment_certificates
#print axioms certRun_serverCertificateEventOk

end

end HandshakeExample

end TlsEngine
