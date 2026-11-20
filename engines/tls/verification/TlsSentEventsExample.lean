import TlsSentEventsRun
import TlsClientCertificateExample
import TlsCertificateEventExample
import TlsFinishedExample

/-! # `LabeledRun.sentEventsOk` on real runs

Each witness below exhibits one environment that meets every hypothesis of
`LabeledRun.sentEventsOk` (`EngineEnvironment`, `SigningEnvironment`,
`CertificateEnvironment` and `KeysAgree`) on a run that sends handshake
messages, so the theorem holds at every own index of its log:

* `cvRun` (client): ClientHello, the main Finished, and the post-handshake
  Certificate, CertificateVerify and Finished. Both `KeysAgree` clauses
  are met with real keys.
* `retryRun` (client): the first ClientHello and, after a
  HelloRetryRequest, the second.
* `ticketRun` (server, PSK): ServerHello, EncryptedExtensions, Finished
  and NewSessionTicket. The `handshake` clause is met with a real key.
* `certRun` (server, certificate): ServerHello, EncryptedExtensions,
  Certificate and CertificateVerify.
-/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

/-- With no credential and the example facts, every contract of
`SigningEnvironment` holds for the example crypto. -/
theorem exampleFacts_signing {cfg : Config} (none_ : cfg.credentials = [])
    {env : Tls.HandshakeEnvironment} (facts : env.facts = exampleFacts) :
    SigningEnvironment crypto cfg env where
  signs cred mem := by rw [none_] at mem; cases mem
  keyCompatible _ _ compatible := by simpa [facts, exampleFacts, crypto] using compatible
  chains chain mem := by simp [facts, exampleFacts] at mem
  sigScheme _ := by simp [facts, exampleFacts, crypto]
  beginsPath _ := by simp [facts, exampleFacts, crypto]

/-- With no credential and the example facts, every contract of
`CertificateEnvironment` holds for the example crypto. -/
theorem exampleFacts_certificates {cfg : Config} (none_ : cfg.credentials = [])
    {env : Tls.HandshakeEnvironment} (facts : env.facts = exampleFacts) :
    CertificateEnvironment crypto cfg env where
  owns cred mem := by rw [none_] at mem; cases mem
  available cred mem := by rw [none_] at mem; cases mem
  validChain cred mem := by rw [none_] at mem; cases mem
  signerKeyParameters _ := by simp [facts, exampleFacts, crypto]
  usesSha1 _ := by simp [facts, exampleFacts, crypto]
  signingAllowed _ _ _ := by simp [facts, exampleFacts]
  oidRecognized _ h := by simp [facts, exampleFacts] at h
  matchesFilter _ _ h := by simp [crypto] at h

/-! ## A client: `cvRun` -/

/-- `cvEnvironment` with `cvRun`'s keys: the client handshake traffic
secret it held before its main Finished, and the client application traffic
secret it holds after the handshake (RFC 8446 section 7.1 derives them; the
protocol takes them as inputs). -/
def cvKeysEnvironment : Tls.HandshakeEnvironment :=
  { cvEnvironment with keys := ⟨pAfterFinished.clientHandshakeSecret, pAfterVerify.serverHandshakeSecret,
      fun _ => finishedBytes⟩ }

/-- `LabeledRun.sentEventsOk` on `cvRun`: in `cvKeysEnvironment`, which
meets every hypothesis, every message the client logged by step 10 (its
ClientHello, its main Finished, and its post-handshake Certificate,
CertificateVerify and Finished) meets `Tls.SentHandshakeEventOk`. -/
theorem cvRun_sentEventsOk :
    ∃ r : LabeledRun postCodec crypto postConfig, r.toRun = cvRun ∧
      KeysAgree postCodec crypto postConfig cvKeysEnvironment r 10 ∧
      (⟨false, .certificateVerify certVerify⟩ : Tls.HandshakeEvent) ∈ hist (r.trace 10) ∧
      ∀ i e, (hist (r.trace 10))[i]? = some e → e.fromServer = fromServerOf postConfig →
        Tls.SentHandshakeEventOk cvKeysEnvironment r.clientPolicy r.serverFor r.ages
          ((hist (r.trace 10)).take i) e := by
  obtain ⟨r, hr⟩ := cvRun.labeled
  have limits : PskLimits postConfig := fun p m => by simp [postConfig, config] at m
  have input : ∀ m, r.inputs m = cvInputs m := fun m => congrArg (fun x => x.inputs m) hr
  have states : ∀ m, r.states m = postStates m := fun m => congrArg (fun x => x.states m) hr
  have side : postConfig.side = .client := rfl
  have keys : KeysAgree postCodec crypto postConfig cvKeysEnvironment r 10 := by
    constructor
    · intro m i v lt le lt' at_ open_
      obtain ⟨sends, take⟩ := r.finishedStep lt le lt' at_
      rw [input] at sends
      rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m
      all_goals try (simp [SendsFinished, cvInputs, postInputs] at sends; done)
      · -- step 7, the main Finished
        rw [states]
        simp [baseHandshakeKey, handshakeSecretOf, side, cvKeysEnvironment, postStates]
      · -- step 9 is after the main handshake
        exfalso
        apply open_
        rw [take]
        apply mainComplete_append
        have hh := r.historyProgress 9 (by rw [states]; rfl)
        exact hh.mainComplete_iff.mpr ((stageOf_connected _).mpr (by rw [states]; rfl))
    · intro m i v lt le lt' at_ _
      have sends := (r.finishedStep lt le lt' at_).1
      rw [input] at sends
      rw [states]
      rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m
      all_goals try (simp [SendsFinished, cvInputs, postInputs] at sends; done)
      all_goals rfl
    · -- the server's Finished, received at step 6
      intro m i v lt le lt' at_ _
      have running : ∀ j, (r.states j).failed = false := fun j => by
        rw [states]; unfold postStates; split <;> rfl
      obtain ⟨before, after⟩ :=
        r.serverFinishedStep (v := v) lt le lt' at_ (running m) (running (m + 1))
      simp only [states] at before after ⊢
      rcases m with _ | _ | _ | _ | _ | _ | _ | m
      all_goals try (exact absurd after (by decide))
      · simp [baseHandshakeKey, handshakeSecretOf, side, cvKeysEnvironment, postStates, Side.peer]
      · exfalso
        rcases m with _ | _ | _ | m
        all_goals first | exact absurd before (by decide) | omega
    · exact r.clientPeerApplication side _ 10
  have step := r.labeled 9
  rw [input] at step
  have events := step.flight_events (fun _ h => by simp at h)
  have mem : (⟨false, .certificateVerify certVerify⟩ : Tls.HandshakeEvent) ∈ hist (r.trace 10) := by
    rw [r.trace_succ, hist_pushAll, events]
    simp [messageEvent, side]
  have agrees := cvEnvironment_agrees.withKeys
    ⟨pAfterFinished.clientHandshakeSecret, pAfterVerify.serverHandshakeSecret,
      fun _ => finishedBytes⟩
  have signing := cvEnvironment_signing.withKeys
    ⟨pAfterFinished.clientHandshakeSecret, pAfterVerify.serverHandshakeSecret,
      fun _ => finishedBytes⟩
  have certs := cvEnvironment_certificates.withKeys
    ⟨pAfterFinished.clientHandshakeSecret, pAfterVerify.serverHandshakeSecret,
      fun _ => finishedBytes⟩
  exact ⟨r, hr, keys, mem, fun i e at_ own =>
    r.sentEventsOk limits cvKeysEnvironment agrees signing certs keys at_ own⟩

#print axioms cvRun_sentEventsOk

/-! ## A client with a second ClientHello: `retryRun` -/

/-- The environment of `retryRun`: the engine's hash functions and PSK
knowledge over the example base. -/
def retryEnvironment : Tls.HandshakeEnvironment :=
  engineEnvironment retryCodec crypto config retrySupported.records exampleBase

/-- `LabeledRun.sentEventsOk` on `retryRun`: both ClientHellos the client
logged by step 4, the first and the one after the HelloRetryRequest, meet
`Tls.SentHandshakeEventOk`. -/
theorem retryRun_sentEventsOk :
    ∃ r : LabeledRun retryCodec crypto config, r.toRun = retryRun ∧
      KeysAgree retryCodec crypto config retryEnvironment r 4 ∧
      (⟨false, .clientHello secondHello⟩ : Tls.HandshakeEvent) ∈ hist (r.trace 4) ∧
      ∀ i e, (hist (r.trace 4))[i]? = some e → e.fromServer = fromServerOf config →
        Tls.SentHandshakeEventOk retryEnvironment r.clientPolicy r.serverFor r.ages
          ((hist (r.trace 4)).take i) e := by
  obtain ⟨r, hr⟩ := retryRun.labeled
  have limits : PskLimits config := fun p m => by simp [config] at m
  have input : ∀ m, r.inputs m = retryInputs m := fun m => congrArg (fun x => x.inputs m) hr
  have states : ∀ m, r.states m = retryStates m := fun m => congrArg (fun x => x.states m) hr
  have keys : KeysAgree retryCodec crypto config retryEnvironment r 4 :=
    r.keysAgree_of_noFinished _ _ (fun m v lt h => by
      rw [input] at h
      rcases m with _ | _ | _ | _ | m <;> simp [SendsFinished, retryInputs] at h)
      fun _ _ at_ => r.noServerFinished (by rw [states]; rfl) (by rw [states]; decide) at_
  have step := r.labeled 3
  rw [input] at step
  have mem : (⟨false, .clientHello secondHello⟩ : Tls.HandshakeEvent) ∈ hist (r.trace 4) := by
    rw [r.trace_succ, hist_pushAll, step.sent_events (fun _ h => by cases h)]
    simp [messageEvent, config]
  have signing := exampleFacts_signing (cfg := config) rfl (env := retryEnvironment) rfl
  have certs := exampleFacts_certificates (cfg := config) rfl (env := retryEnvironment) rfl
  exact ⟨r, hr, keys, mem, fun i e at_ own =>
    r.sentEventsOk limits retryEnvironment (engineEnvironment_agrees _ _ _ _ _) signing certs
      keys at_ own⟩

#print axioms retryRun_sentEventsOk

/-! ## A PSK server: `ticketRun` -/

/-- `LabeledRun.sentEventsOk` on `ticketRun`: in `finishedEnvironment`,
whose server handshake traffic secret is the one the server held before its
Finished, every message the server logged by step 5 (ServerHello,
EncryptedExtensions, Finished and NewSessionTicket) meets
`Tls.SentHandshakeEventOk`. -/
theorem ticketRun_sentEventsOk :
    ∃ r : LabeledRun ticketCodec crypto pskConfig, r.toRun = ticketRun ∧
      KeysAgree ticketCodec crypto pskConfig finishedEnvironment r 5 ∧
      (⟨true, .finished finishedBytes⟩ : Tls.HandshakeEvent) ∈ hist (r.trace 5) ∧
      ∀ i e, (hist (r.trace 5))[i]? = some e → e.fromServer = fromServerOf pskConfig →
        Tls.SentHandshakeEventOk finishedEnvironment r.clientPolicy r.serverFor r.ages
          ((hist (r.trace 5)).take i) e := by
  obtain ⟨r, hr⟩ := ticketRun.labeled
  have limits : PskLimits pskConfig := fun p m h => by
    simp [pskConfig, serverConfig, config] at m
    subst m
    simp [externalPsk] at h
  have input : ∀ m, r.inputs m = ticketInputs m := fun m => congrArg (fun x => x.inputs m) hr
  have states : ∀ m, r.states m = ticketStates m := fun m => congrArg (fun x => x.states m) hr
  have server : pskConfig.side = .server := rfl
  have keys : KeysAgree ticketCodec crypto pskConfig finishedEnvironment r 5 := by
    constructor
    · intro m i v lt le lt' at_ _
      have sends := (r.finishedStep lt le lt' at_).1
      rw [input] at sends
      rcases m with _ | _ | _ | _ | _ | m
      all_goals try (simp [SendsFinished, ticketInputs] at sends; done)
      · rw [states]
        simp [baseHandshakeKey, handshakeSecretOf, finishedEnvironment, server, ticketStates]
    · exact r.serverApplication server _ 5
    all_goals
      intro _ _ _ _ _ _ at_ _
      have running : (r.states 5).failed = false := by
        rw [states]; simp only [ticketStates, pskTicketed, commit_failed, bumpWrite]
        split <;> exact pskFinishedIs.1
      exact (r.noClientFinished running (by rw [states]; decide) at_).elim
  have step := r.labeled 3
  rw [input] at step
  have mem : (⟨true, .finished finishedBytes⟩ : Tls.HandshakeEvent) ∈ hist (r.trace 5) := by
    have pre := r.hist_prefix (m := 4) (n := 5) (by omega)
    apply pre.subset
    rw [r.trace_succ, hist_pushAll, step.finished_events]
    simp [messageEvent, server]
  have signing := exampleFacts_signing (cfg := pskConfig) rfl (env := finishedEnvironment) rfl
  have certs := exampleFacts_certificates (cfg := pskConfig) rfl (env := finishedEnvironment) rfl
  exact ⟨r, hr, keys, mem, fun i e at_ own =>
    r.sentEventsOk limits finishedEnvironment finishedEnvironment_agrees signing certs keys at_ own⟩

#print axioms ticketRun_sentEventsOk

/-! ## A certificate server: `certRun` -/

/-- `LabeledRun.sentEventsOk` on `certRun`: in `certEnvironment`, every
message the server logged by step 6 (ServerHello, EncryptedExtensions,
Certificate and CertificateVerify) meets `Tls.SentHandshakeEventOk`. -/
theorem certRun_sentEventsOk :
    ∃ r : LabeledRun retryCodec crypto certConfig, r.toRun = certRun ∧
      KeysAgree retryCodec crypto certConfig certEnvironment r 6 ∧
      (⟨true, .certificateVerify certVerify⟩ : Tls.HandshakeEvent) ∈ hist (r.trace 6) ∧
      ∀ i e, (hist (r.trace 6))[i]? = some e → e.fromServer = fromServerOf certConfig →
        Tls.SentHandshakeEventOk certEnvironment r.clientPolicy r.serverFor r.ages
          ((hist (r.trace 6)).take i) e := by
  obtain ⟨r, hr⟩ := certRun.labeled
  have limits : PskLimits certConfig := fun p m => by
    simp [certConfig, serverConfig, config] at m
  have input : ∀ m, r.inputs m = certInputs m := fun m => congrArg (fun x => x.inputs m) hr
  have states : ∀ m, r.states m = certStates m := fun m => congrArg (fun x => x.states m) hr
  have keys : KeysAgree retryCodec crypto certConfig certEnvironment r 6 :=
    r.keysAgree_of_noFinished _ _ (fun m v lt h => by
      rw [input] at h
      rcases m with _ | _ | _ | _ | _ | _ | m <;> simp [SendsFinished, certInputs] at h)
      fun _ _ at_ => r.noClientFinished (by
        rw [states]; simp only [certStates, certVerified, commit_failed, bumpWrite]
        split <;> exact certCertifiedIs.1) (by rw [states]; decide) at_
  have step := r.labeled 5
  rw [input] at step
  have mem : (⟨true, .certificateVerify certVerify⟩ : Tls.HandshakeEvent) ∈ hist (r.trace 6) := by
    rw [r.trace_succ, hist_pushAll, step.verify_events]
    simp [messageEvent, certConfig, serverConfig]
  exact ⟨r, hr, keys, mem, fun i e at_ own =>
    r.sentEventsOk limits certEnvironment certEnvironment_agrees certEnvironment_signing
      certEnvironment_certificates keys at_ own⟩

#print axioms certRun_sentEventsOk

end

end HandshakeExample

end TlsEngine
