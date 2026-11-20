import TlsPostAuthExample

/-! # A client answers a post-handshake CertificateRequest with a certificate

The client of `postRun` (the example handshake with post_handshake_auth,
configured with the X.509 credential `certCredential`) receives the same
post-handshake CertificateRequest. This time it answers with the flight
[Certificate, CertificateVerify, Finished] in one record under its
application key (RFC 8446 section 4.6.2): its credential's chain under the
request's context, an ed25519 signature (the scheme the request's
"signature_algorithms" offers) over the main transcript, the request and
the Certificate (section 4.4.1), then its Finished.

`cvRun_clientVerifyEventOk` meets every hypothesis of
`LabeledRun.clientVerifyEventOk` with this run, in an environment whose
certificate facts hold the credential's chain as the one available chain.
-/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

/-- RFC 8446 sections 4.4.2 and 4.6.2: the client's credential chain under
the request's context. -/
def clientCertificate : Certificate := ⟨[1], [⟨certLeaf, []⟩]⟩

/-- The answer's record: Certificate, CertificateVerify and Finished share one
record. -/
def cvAnswerWire : Bytes :=
  recordBytes ⟨23, 0x0303,
    inner 22 (encode (.certificate clientCertificate) ++ encode (.certificateVerify certVerify) ++
      encode (.finished finishedBytes)) 0⟩

def cvInputs : Nat → Input
  | 9 => .sendFlight [.certificate clientCertificate, .certificateVerify certVerify,
      .finished finishedBytes]
  | n => postInputs n

def cvEffects : Nat → List Effect
  | 9 => [.wire cvAnswerWire]
  | n => postEffects n

attribute [local simp] postConfig config postStates pConnected pRequested pAnswered
  pAfterFinished pAfterVerify pAfterCertificate pAfterExtensions pAfterServerHello pAfterHello
  shared start
  readTraffic writeTraffic recordTraffic trafficSuite helloOf
attribute [local simp]
  zeros finished finishedBase authenticationTranscript authenticationCertificate
  certificateType certificateExtensions certificateFailure requestFor
  authenticationKey certificateKey peerKeyOf
attribute [local simp]
  postCodec postExtension crypto info finishedBytes postRequest clientCertificate certVerify
  certCredential
attribute [local simp] findExt Has ExtIs extension sigs certSigs encode_eq
attribute [local simp] Tls.HashAlg.length Tls.suiteHash
attribute [local simp] goodNil goodCons handshakeChecks messageChecks quicChecks Tls.QuicExt certificateChecks cvChecks
attribute [local simp] extChecks extTypes placements interpreted
attribute [local simp]
  nextPhase SenderChecks SentCertificate SentVerify ChainFits legacySignature
  unallocatedSignature sha1 boundaryMessage messageEffects

/-- The client after its Certificate: a response over the initial
handshake, the request and the Certificate, awaiting the CertificateVerify
(section 4.6.2). -/
def cResponse : AuthResponse :=
  ⟨postRequest,
    pConnected.initialTranscript ++ encode (.certificateRequest postRequest) ++
      encode (.certificate clientCertificate),
    some clientCertificate, some (crypto.certKey certLeaf), true, false⟩

def pCertified : State :=
  commitMessage postCodec crypto postConfig pRequested .client (.certificate clientCertificate)
    .connected

theorem pCertifiedIs : pCertified =
    { pRequested with requests := [], response := some cResponse } := by
  simp [pCertified, cResponse, commitMessage, applyMessage, startResponse]

/-- After the CertificateVerify the response awaits only the Finished. -/
def pVerified : State :=
  commitMessage postCodec crypto postConfig pCertified .client (.certificateVerify certVerify)
    .connected

theorem pVerifiedIs : pVerified =
    { pRequested with requests := [], response := some { cResponse with
        transcript := cResponse.transcript ++ encode (.certificateVerify certVerify),
        awaitingVerify := false, awaitingFinished := true } } := by
  rw [pVerified, pCertifiedIs]
  simp [commitMessage, applyMessage]

/-- The request offers ed25519 in "signature_algorithms". -/
theorem requestSigs : sigs postCodec postRequest.extensions [0x0807] :=
  ⟨[0, 2, 8, 7], rfl, rfl⟩

/-- RFC 8446 sections 4.2.3 and 4.4.2.2: the credential's leaf fits the
request: ed25519 is offered and listed, and the leaf begins its own path. -/
theorem requestFits : ChainFits postCodec crypto postRequest.extensions certCredential :=
  ⟨⟨certLeaf, [], rfl, [0x0807], 0x0807, requestSigs, List.mem_singleton_self _,
    List.mem_singleton_self _, rfl⟩, fun _ x _ bp => by simp at bp⟩

theorem certificateChecked :
    Good (handshakeChecks postCodec crypto postConfig pRequested postConfig.side
      (.certificate clientCertificate)) := by
  simp [Responses]
  exact certLeaf_x509v3

theorem certificateSent :
    SenderChecks postCodec crypto postConfig pRequested.nowMs pRequested postConfig.side
      (.certificate clientCertificate) := by
  have es : certificateExtensions pRequested postConfig.side clientCertificate =
      postRequest.extensions := by
    simp
  refine Or.inr ⟨certCredential, List.mem_singleton_self _, rfl, ?_, ?_, ?_, ?_⟩
  · simp [pAfterFinished, pAfterVerify, pAfterCertificate, pAfterExtensions,
      pAfterServerHello, pAfterHello, shared, start]
  · intro _ i a b _ hb
    cases i <;> simp at hb
  · dsimp only
    rw [es]
    refine ⟨fun _ => requestFits, fun h => by simp at h, fun _ => requestFits,
      fun _ x _ bp => by simp at bp, fun _ x _ bp => by simp at bp, fun h => by simp at h,
      fun h => by simp at h, fun entry mem e emem => ?_⟩
    simp only [clientCertificate, List.mem_singleton] at mem
    subst mem
    cases emem
  · intro leaf rest _
    refine ⟨fun _ => rfl, fun _ _ names has => ?_, fun _ fs has => ?_⟩
    · rw [es] at has
      simp at has
    · rw [es] at has
      obtain ⟨d, found, _⟩ := has
      simp [Tls.findExt, Tls.ExtType.oidFilters] at found

theorem verifyChecked :
    Good (handshakeChecks postCodec crypto postConfig pCertified postConfig.side
      (.certificateVerify certVerify)) := by
  rw [pCertifiedIs]
  intro p hp
  simp only [handshakeChecks, messageChecks, cvChecks, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · simp [cResponse]
  · decide
  · exact ⟨clientCertificate, ⟨certLeaf, []⟩, [], by simp [cResponse], rfl, rfl⟩
  · exact fun _ => ⟨postRequest, [0x0807], by simp [cResponse], requestSigs,
      List.mem_singleton_self _⟩
  · exact ⟨certLeaf, by simp [cResponse], rfl⟩

theorem verifySent :
    SenderChecks postCodec crypto postConfig pCertified.nowMs pCertified postConfig.side
      (.certificateVerify certVerify) := by
  rw [pCertifiedIs]
  exact ⟨certCredential, List.mem_singleton_self _, clientCertificate, by simp [cResponse],
    rfl, List.mem_singleton_self _, rfl, fun h => by simp at h⟩

/-- RFC 8446 sections 4.4.2, 4.4.3, 4.4.4 and 4.6.2: the answer, the
credential's Certificate, its CertificateVerify and a Finished, keyed by the
client's application traffic secret. -/
theorem cvAnswerStep :
    Step postCodec crypto postConfig pRequested (cvInputs 9) pAnswered (cvEffects 9) := by
  have flight : LocalFlight postCodec crypto postConfig pRequested
      [.certificate clientCertificate, .certificateVerify certVerify, .finished finishedBytes]
      (commitMessage postCodec crypto postConfig pVerified .client (.finished finishedBytes)
        .connected) [] := by
    have last : LocalFlight postCodec crypto postConfig pVerified [.finished finishedBytes]
        (commitMessage postCodec crypto postConfig pVerified .client (.finished finishedBytes)
          .connected)
        (messageEffects postCodec crypto postConfig pVerified .client
          (.finished finishedBytes)) :=
      LocalFlight.last pVerified (.finished finishedBytes) .connected
        (by rw [pVerifiedIs]; simp)
        (by rw [pVerifiedIs]; simp [pAfterFinished, pAfterVerify, pAfterCertificate,
          pAfterExtensions, pAfterServerHello, pAfterHello, shared, start])
        (by rw [pVerifiedIs]; simp)
        (by change True ∧ finishedBytes.length < 2 ^ 24; decide)
    have verify := LocalFlight.more (w := postCodec) (k := crypto) (cfg := postConfig) pCertified _
      (.certificateVerify certVerify) [.finished finishedBytes] .connected _ (by rfl)
      (by rw [pCertifiedIs]; simp [cResponse]) verifyChecked verifySent
      (by simp +decide [Codec.encodable, Tls.Body.syn, Tls.certificateVerifyG, certVerify,
        Tls.Bound.Holds])
      last
    have more := LocalFlight.more (w := postCodec) (k := crypto) (cfg := postConfig) pRequested _
      (.certificate clientCertificate) [.certificateVerify certVerify, .finished finishedBytes]
      .connected _ (by rfl) (by simp) certificateChecked certificateSent
      (by
        refine ⟨?_, by decide +kernel⟩
        simp [Tls.Body.syn, Tls.certificateG, Tls.listVec, Tls.certificateEntryG,
          Tls.Bound.Holds, Tls.vec, Tls.extsG, Tls.be, Tls.lenWidth, leaf_length])
      verify
    convert more using 1
    simp [messageEffects, pVerifiedIs]
  let bumped := bumpWrite postConfig pRequested 22
  have record : SendRecord postCodec crypto postConfig pRequested 22
      (encode (.certificate clientCertificate) ++ encode (.certificateVerify certVerify) ++
        encode (.finished finishedBytes)) bumped cvAnswerWire := by
    apply SendRecord.encrypted (padding := 0) (info := info)
    all_goals (try simp +decide [SendContentOk])
    all_goals decide +kernel
  have chunk : SendChunks postCodec crypto postConfig pRequested
      ([Tls.Body.certificate clientCertificate, .certificateVerify certVerify,
        .finished finishedBytes].flatMap postCodec.encode)
      bumped [.wire cvAnswerWire] := by
    simpa only [List.append_nil, List.flatMap_cons, List.flatMap_nil, encode_eq,
      List.append_assoc] using
      SendChunks.more pRequested bumped bumped
        (encode (.certificate clientCertificate) ++ encode (.certificateVerify certVerify) ++
          encode (.finished finishedBytes)) []
        cvAnswerWire [] (by decide +kernel) record (SendChunks.done bumped)
  have step := Step.sendFlight pRequested _ bumped _ [.wire cvAnswerWire] [] (by rfl) (by rfl)
    (by rfl) flight chunk (chunk.one_record_of rfl) (by rfl) _ _ (Emit.all _ _)
  convert step using 1
  · rfl
  · rw [pVerifiedIs]
    simp [sentFlight, commitMessage, applyMessage, bumped, bumpWrite, bump]
  · simp [cvEffects, compatibilityEffects]

/-- The handshake of `postRun`, then a post-handshake CertificateRequest
answered with the credential's Certificate, a CertificateVerify and a
Finished, then idle clock inputs. -/
def cvRun : Run postCodec crypto postConfig where
  states := postStates
  inputs := cvInputs
  effects := cvEffects
  supported := postSupported
  initial := rfl
  step n := by
    match n with
    | 0 => exact postRun.step 0
    | 1 => exact postRun.step 1
    | 2 => exact postRun.step 2
    | 3 => exact postRun.step 3
    | 4 => exact postRun.step 4
    | 5 => exact postRun.step 5
    | 6 => exact postRun.step 6
    | 7 => exact postRun.step 7
    | 8 => exact postRun.step 8
    | 9 => exact cvAnswerStep
    | n + 10 => exact postRun.step (n + 10)

#print axioms cvRun

/-- The protocol environment of `cvRun`: the example base with `certFacts`
(the credential's chain as the one available chain), the credential's leaf
as the endpoint's own certificate, and the engine's hash functions and PSK
knowledge. -/
def cvEnvironment : Tls.HandshakeEnvironment :=
  engineEnvironment postCodec crypto postConfig postSupported.records
    { exampleBase with facts := certFacts, ownCertificates := fun _ => [certLeaf] }

theorem cvEnvironment_agrees : EngineEnvironment postCodec crypto postConfig cvEnvironment :=
  engineEnvironment_agrees _ _ _ _ _

/-- Every contract of `SigningEnvironment` holds in `cvEnvironment`, as in
`certEnvironment_signing`. -/
theorem cvEnvironment_signing : SigningEnvironment crypto postConfig cvEnvironment where
  signs cred mem leaf rest chain s sm _ _ _ content := by
    simp only [postConfig, List.mem_singleton] at mem
    subst mem
    simp only [certCredential, List.mem_singleton] at sm
    subst sm
    have ed : Tls.signatureParameters 0x0807 = some .ed25519 := by rfl
    simp [Tls.TlsSignatureVerifies, ed, cvEnvironment, engineEnvironment, exampleBase,
      exampleSignatures]
  keyCompatible _ _ compatible := by
    simpa [cvEnvironment, engineEnvironment, certFacts, exampleFacts, crypto] using compatible
  chains chain mem := by
    simp only [cvEnvironment, engineEnvironment, certFacts, List.mem_singleton] at mem
    subst mem
    exact ⟨certCredential, by simp, rfl, rfl⟩
  sigScheme _ := by simp [cvEnvironment, engineEnvironment, certFacts, exampleFacts]
  beginsPath _ := by simp [cvEnvironment, engineEnvironment, certFacts, exampleFacts]

/-- The hypotheses of `LabeledRun.clientVerifyEventOk` are met, and its
conclusion holds in `cvEnvironment`: in a labeling of `cvRun`, the log
after step 9 holds the client's post-handshake CertificateVerify, which
step 9 logged. -/
theorem cvRun_clientVerifyEventOk :
    ∃ r : LabeledRun postCodec crypto postConfig, r.toRun = cvRun ∧
      ∃ i : Nat, (hist (r.trace 10))[i]? =
          some (⟨false, .certificateVerify certVerify⟩ : Tls.HandshakeEvent) ∧
        Tls.MainComplete ((hist (r.trace 10)).take i) ∧
        (hist (r.trace 9)).length ≤ i ∧ i < (hist (r.trace 10)).length ∧
        ∃ ctx fallback extensions,
          (Tls.HandshakeReceiver.certificateVerify ctx).Bound cvEnvironment
            ((hist (r.trace 10)).take i) false ∧
          Tls.HistorySignatureSource false ((hist (r.trace 10)).take i) extensions ∧
          Tls.CertificateVerifyOk false ctx.offered fallback ctx.keyCompatible ctx.sigVerify
            ctx.hash ctx.context certVerify cvEnvironment.facts extensions := by
  obtain ⟨r, hr⟩ := cvRun.labeled
  have input : r.inputs 9 = .sendFlight [.certificate clientCertificate,
      .certificateVerify certVerify, .finished finishedBytes] :=
    congrArg (fun x => x.inputs 9) hr
  have states9 : r.states 9 = pRequested := congrArg (fun x => x.states 9) hr
  have step := r.labeled 9
  rw [input] at step
  have events := step.flight_events (fun _ h => by simp at h)
  have succ : hist (r.trace 10) = hist (r.trace 9) ++ obsEvents (r.labels 9) := by
    rw [r.trace_succ, hist_pushAll]
  have at_ : (hist (r.trace 10))[(hist (r.trace 9)).length + 1]? =
      some ⟨false, .certificateVerify certVerify⟩ := by
    rw [succ, events, List.getElem?_append_right (by omega)]
    simp [messageEvent]
  have take9 : (hist (r.trace 10)).take ((hist (r.trace 9)).length + 1) =
      hist (r.trace 9) ++ [messageEvent .client (.certificate clientCertificate)] := by
    rw [succ, events, List.take_append]
    simp
  have main : Tls.MainComplete ((hist (r.trace 10)).take ((hist (r.trace 9)).length + 1)) := by
    rw [take9]
    apply mainComplete_append
    have hh := r.historyProgress 9 (by rw [states9]; rfl)
    exact hh.mainComplete_iff.mpr ((stageOf_connected _).mpr (by rw [states9]; rfl))
  have last : (hist (r.trace 9)).length + 1 < (hist (r.trace 10)).length := by
    rw [succ, events]
    simp
  obtain ⟨m, _, le, lt, all⟩ := r.clientVerifyEventOk rfl at_
  obtain ⟨ctx, fallback, extensions, bound, source, ok⟩ :=
    all cvEnvironment cvEnvironment_agrees cvEnvironment_signing
  exact ⟨r, hr, _, at_, main, by omega, last, ctx, fallback, extensions, bound, source, ok⟩

#print axioms cvRun_clientVerifyEventOk

end

end HandshakeExample

end TlsEngine
