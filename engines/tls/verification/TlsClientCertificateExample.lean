import TlsClientVerifyExample
import TlsClientCertificateEvent

/-! # The client's Certificate on real runs

Two runs answer the post-handshake CertificateRequest `postRequest` at step
9. `cvRun` sends the credential's chain (the X.509 example leaf), `postRun`
an empty Certificate. `cvEnvironment_certificates` meets
`CertificateEnvironment` for their configuration, and the two theorems give
the conclusion of `LabeledRun.clientCertificateEventOk` for each logged
Certificate.
-/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

/-- Every contract of `CertificateEnvironment` holds in `cvEnvironment`: the
credential's leaf is the client's own certificate, its chain is the
available one, and the example certificate service reads no scheme, no
signer parameters, no SHA-1 signature and no recognized OID. -/
theorem cvEnvironment_certificates : CertificateEnvironment crypto postConfig cvEnvironment where
  owns cred mem leaf rest chain := by
    simp only [postConfig, List.mem_singleton] at mem
    subst mem
    simp only [certCredential, List.cons.injEq] at chain
    rw [← chain.1]
    simp [cvEnvironment, engineEnvironment]
  available cred mem _ := by
    simp only [postConfig, List.mem_singleton] at mem
    subst mem
    simp [cvEnvironment, engineEnvironment, certFacts, certCredential]
  validChain _ _ _ := by simp [cvEnvironment, engineEnvironment, certFacts, crypto]
  signerKeyParameters _ := by simp [cvEnvironment, engineEnvironment, certFacts, exampleFacts, crypto]
  usesSha1 _ := by simp [cvEnvironment, engineEnvironment, certFacts, exampleFacts, crypto]
  signingAllowed _ _ _ := by simp [cvEnvironment, engineEnvironment, certFacts, exampleFacts]
  oidRecognized _ h := by simp [cvEnvironment, engineEnvironment, certFacts, exampleFacts] at h
  matchesFilter _ _ h := by simp [crypto] at h

/-- The conclusion of `LabeledRun.clientCertificateEventOk` for `cvRun`'s
client Certificate (the credential's chain, step 9), in `cvEnvironment`:
the request it answers is outstanding, and it meets
`Tls.ClientCertificateOk` with the leaf as the client's own certificate. -/
theorem cvRun_clientCertificateEventOk :
    ∃ r : LabeledRun postCodec crypto postConfig, r.toRun = cvRun ∧
      ∃ i : Nat, (hist (r.trace 10))[i]? =
          some (⟨false, .certificate clientCertificate⟩ : Tls.HandshakeEvent) ∧
        (hist (r.trace 9)).length ≤ i ∧ i < (hist (r.trace 10)).length ∧
        ∃ own certificateType ee,
          (clientCertificate.certificateList = [] ∨ own ∈ cvEnvironment.ownCertificates false) ∧
          (⟨true, .encryptedExtensions ee⟩ : Tls.HandshakeEvent) ∈ (hist (r.trace 10)).take i ∧
          Tls.NegotiatedCertificateType ee false certificateType ∧
          ∃ cr ∈ Tls.outstandingRequests ((hist (r.trace 10)).take i),
            cr.context = clientCertificate.context ∧
            Tls.ClientCertificateOk cr cvEnvironment.facts own clientCertificate certificateType := by
  obtain ⟨r, hr⟩ := cvRun.labeled
  have input : r.inputs 9 = .sendFlight [.certificate clientCertificate,
      .certificateVerify certVerify, .finished finishedBytes] :=
    congrArg (fun x => x.inputs 9) hr
  have step := r.labeled 9
  rw [input] at step
  have events := step.flight_events (fun _ h => by simp at h)
  have succ : hist (r.trace 10) = hist (r.trace 9) ++ obsEvents (r.labels 9) := by
    rw [r.trace_succ, hist_pushAll]
  have at_ : (hist (r.trace 10))[(hist (r.trace 9)).length]? =
      some ⟨false, .certificate clientCertificate⟩ := by
    rw [succ, events, List.getElem?_append_right (by omega)]
    simp [messageEvent, postConfig, config]
  have last : (hist (r.trace 9)).length < (hist (r.trace 10)).length := by
    rw [succ, events]
    simp
  obtain ⟨m, _, le, lt, all⟩ := r.clientCertificateEventOk rfl at_
  exact ⟨r, hr, _, at_, le_refl _, last,
    all cvEnvironment cvEnvironment_signing cvEnvironment_certificates⟩

/-- The conclusion of `LabeledRun.clientCertificateEventOk` for `postRun`'s
empty client Certificate (step 9), in `cvEnvironment`: the request it
answers is outstanding and it meets `Tls.ClientCertificateOk` (RFC 8446
section 4.4.2: "the client MUST send a Certificate message containing no
certificates"). -/
theorem postRun_clientCertificateEventOk :
    ∃ r : LabeledRun postCodec crypto postConfig, r.toRun = postRun ∧
      ∃ i : Nat, (hist (r.trace 10))[i]? =
          some (⟨false, .certificate emptyCertificate⟩ : Tls.HandshakeEvent) ∧
        (hist (r.trace 9)).length ≤ i ∧ i < (hist (r.trace 10)).length ∧
        ∃ own certificateType ee,
          (emptyCertificate.certificateList = [] ∨ own ∈ cvEnvironment.ownCertificates false) ∧
          (⟨true, .encryptedExtensions ee⟩ : Tls.HandshakeEvent) ∈ (hist (r.trace 10)).take i ∧
          Tls.NegotiatedCertificateType ee false certificateType ∧
          ∃ cr ∈ Tls.outstandingRequests ((hist (r.trace 10)).take i),
            cr.context = emptyCertificate.context ∧
            Tls.ClientCertificateOk cr cvEnvironment.facts own emptyCertificate certificateType := by
  obtain ⟨r, hr⟩ := postRun.labeled
  have input : r.inputs 9 = .sendFlight [.certificate emptyCertificate, .finished finishedBytes] :=
    congrArg (fun x => x.inputs 9) hr
  have step := r.labeled 9
  rw [input] at step
  have events := step.flight_events (fun _ h => by simp at h)
  have succ : hist (r.trace 10) = hist (r.trace 9) ++ obsEvents (r.labels 9) := by
    rw [r.trace_succ, hist_pushAll]
  have at_ : (hist (r.trace 10))[(hist (r.trace 9)).length]? =
      some ⟨false, .certificate emptyCertificate⟩ := by
    rw [succ, events, List.getElem?_append_right (by omega)]
    simp [messageEvent, postConfig, config]
  have last : (hist (r.trace 9)).length < (hist (r.trace 10)).length := by
    rw [succ, events]
    simp
  obtain ⟨m, _, le, lt, all⟩ := r.clientCertificateEventOk rfl at_
  exact ⟨r, hr, _, at_, le_refl _, last,
    all cvEnvironment cvEnvironment_signing cvEnvironment_certificates⟩

#print axioms cvEnvironment_certificates
#print axioms cvRun_clientCertificateEventOk
#print axioms postRun_clientCertificateEventOk

end

end HandshakeExample

end TlsEngine
