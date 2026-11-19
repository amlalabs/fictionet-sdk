import TlsSentEventsExample

/-! # A client Certificate in the main handshake

`mainAuthRun` is `postRun`'s handshake with a CertificateRequest in the
server's flight (RFC 8446 section 4.3.2, empty context): the client
receives EncryptedExtensions, the request, the server's Certificate,
CertificateVerify and Finished, and answers with an empty Certificate and
its Finished in one flight (section 4.4.2: "the client MUST send a
Certificate message containing no certificates"). The client Certificate
is a main-handshake one, which `LabeledRun.clientCertificateEventOk`
covers on this run (`mainAuthRun_clientCertificateEventOk`).
-/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

/-- RFC 8446 section 4.4.2: the main-handshake answer to `mainRequest`,
with its empty context and no certificate. -/
def mainCertificate : Certificate := ⟨[], []⟩

/-- The state after the client accepts the server's message `m` in a
protected record, as `postReceiveStep` gives it. -/
def mRecv (c : State) (m : Body) (phase : Phase) : State :=
  { commitMessage postCodec crypto postConfig (bumpRead postConfig { c with earlySkipEnded := true })
      .server m phase with incomingFragment := [] }

def mRecvEffects (c : State) (m : Body) : List Effect :=
  messageEffects postCodec crypto postConfig (bumpRead postConfig { c with earlySkipEnded := true })
    .server m

def mRequested : State := mRecv pAfterExtensions (.certificateRequest mainRequest) .serverCertificate
def mCertified : State := mRecv mRequested (.certificate certificate) .serverVerify
def mVerified : State := mRecv mCertified (.certificateVerify verify) .serverFinished
def mFinished : State := mRecv mVerified (.finished finishedBytes) .clientStart

/-- The client after its empty Certificate, waiting to send Finished. -/
def mResponding : State :=
  commitMessage postCodec crypto postConfig mFinished .client (.certificate mainCertificate)
    .clientFinished

def mPlanned : State :=
  commitMessage postCodec crypto postConfig mResponding .client (.finished finishedBytes) .connected

/-- The answer's record: Certificate and Finished share one record under the
client handshake key. -/
def mAnswerWire : Bytes :=
  recordBytes ⟨23, 0x0303,
    inner 22 (encode (.certificate mainCertificate) ++ encode (.finished finishedBytes)) 0⟩

def mAnswered : State := sentFlight mFinished mPlanned (bumpWrite postConfig mFinished 22)

def mainStates : Nat → State
  | 0 => start | 1 => shared | 2 => pAfterHello | 3 => pAfterServerHello
  | 4 => pAfterExtensions | 5 => mRequested | 6 => mCertified | 7 => mVerified
  | 8 => mFinished | _ => mAnswered

def mainInputs : Nat → Input
  | 4 => .record (recordBytes (peerRecord (.certificateRequest mainRequest)))
  | 5 => .record (recordBytes (peerRecord (.certificate certificate)))
  | 6 => .record (recordBytes (peerRecord (.certificateVerify verify)))
  | 7 => .record (recordBytes (peerRecord (.finished finishedBytes)))
  | 8 => .sendFlight [.certificate mainCertificate, .finished finishedBytes]
  | 0 => postInputs 0 | 1 => postInputs 1 | 2 => postInputs 2 | 3 => postInputs 3
  | _ => .tick 0

def mainEffects : Nat → List Effect
  | 4 => mRecvEffects pAfterExtensions (.certificateRequest mainRequest)
  | 5 => mRecvEffects mRequested (.certificate certificate)
  | 6 => mRecvEffects mCertified (.certificateVerify verify)
  | 7 => mRecvEffects mVerified (.finished finishedBytes)
  | 8 => [.wire mAnswerWire] ++
      compatibilityEffects postCodec postConfig mFinished
        [.certificate mainCertificate, .finished finishedBytes] ++
      (messageEffects postCodec crypto postConfig mFinished .client (.certificate mainCertificate) ++
        messageEffects postCodec crypto postConfig mResponding .client (.finished finishedBytes))
  | 0 => postEffects 0 | 1 => postEffects 1 | 2 => postEffects 2 | 3 => postEffects 3
  | _ => []

attribute [local simp] postConfig config start shared pAfterHello
  pAfterServerHello pAfterExtensions readTraffic writeTraffic
attribute [local simp]
  recordTraffic trafficSuite helloOf serverOf earlyPsk selectedIdentity
  selectedIndex selectedShare selectedPsk agreement extract derive expandLabel
attribute [local simp]
  zeros finished finishedBase authenticationTranscript authenticationCertificate
  certificateType certificateExtensions certificateFailure requestFor
  authenticationKey certificateKey peerKeyOf
attribute [local simp]
  publicValid spkiValid postCodec postExtension crypto info clientHello postHello serverHello
  encryptedExtensions certificate verify finishedBytes mainRequest mainCertificate
  Tls.ClientHello.exts Tls.ServerHello.exts Side.peer
attribute [local simp]
  findExt Has ExtIs extension sigs certSigs offered grouped modes
attribute [local simp] Tls.HashAlg.length Tls.suiteHash
attribute [local simp] placeVersions placeGroups placeSchemes placeShares
  placeCertificateTypes placeVersion placeShare placeCertificateType
attribute [local simp] goodNil goodCons handshakeChecks messageChecks quicChecks Tls.QuicExt helloChecks
  commonHelloChecks ServerChecks eeChecks certificateChecks cvChecks requestChecks
attribute [local simp] extChecks extTypes placements interpreted
attribute [local simp]
  Responses nextPhase SenderChecks SentHello SentCertificate legacySignature
  unallocatedSignature sha1 recordChecks contentChecks boundaryMessage compatibilityEffects
  messageEffects nameOf
attribute [local simp] mRecv mRequested mCertified mVerified mFinished mResponding mPlanned
  commitMessage applyMessage append bumpRead bump installApplication setTraffic

/-! ## The steps -/

theorem mainReceiveSteps : ∀ n ∈ [4, 5, 6, 7],
    Step postCodec crypto postConfig (mainStates n) (mainInputs n) (mainStates (n + 1))
      (mainEffects n) := by
  intro n member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact postReceiveStep pAfterExtensions (.certificateRequest mainRequest)
      (peerRecord (.certificateRequest mainRequest)) .serverCertificate
      (by simp) (by simp +decide [ReadsRecords, OwesFlight]) (by decide +kernel) (by simp +decide)
      (by simp) (by simp +decide)
  · exact postReceiveStep mRequested (.certificate certificate)
      (peerRecord (.certificate certificate)) .serverVerify
      (by simp) (by simp +decide [ReadsRecords, OwesFlight]) (by decide +kernel) (by
        simp +decide [peerRecord]
        decide +kernel)
      (by simp) (by simp +decide)
  · exact postReceiveStep mCertified (.certificateVerify verify)
      (peerRecord (.certificateVerify verify)) .serverFinished
      (by simp) (by simp +decide [ReadsRecords, OwesFlight]) (by decide +kernel) (by simp +decide)
      (by simp) (by simp +decide)
  · exact postReceiveStep mVerified (.finished finishedBytes)
      (peerRecord (.finished finishedBytes)) .clientStart
      (by simp) (by simp +decide [ReadsRecords, OwesFlight]) (by decide +kernel) (by simp +decide)
      (by simp) (by simp +decide)

/-- RFC 8446 sections 4.4.2 and 4.4.4: the client answers the request with
an empty Certificate and its Finished, in one record under its handshake
key. -/
theorem mainAnswerStep :
    Step postCodec crypto postConfig mFinished (mainInputs 8) mAnswered (mainEffects 8) := by
  have last : LocalFlight postCodec crypto postConfig mResponding [.finished finishedBytes]
      mPlanned (messageEffects postCodec crypto postConfig mResponding .client
        (.finished finishedBytes)) :=
    LocalFlight.last mResponding (.finished finishedBytes) .connected
      (by simp +decide) (by simp +decide) (by simp +decide)
      (by change True ∧ finishedBytes.length < 2 ^ 24; decide)
  have flight := LocalFlight.more (w := postCodec) (k := crypto) (cfg := postConfig) mFinished _
    (.certificate mainCertificate) [.finished finishedBytes] .clientFinished _ (by rfl)
    (by simp +decide) (by simp +decide) (by simp +decide)
    (by simp +decide [Codec.encodable, Tls.Body.syn, Tls.certificateG, Tls.listVec,
      Tls.Bound.Holds, Tls.vec, Tls.be])
    last
  have record : SendRecord postCodec crypto postConfig mFinished 22
      (encode (.certificate mainCertificate) ++ encode (.finished finishedBytes))
      (bumpWrite postConfig mFinished 22) mAnswerWire := by
    apply SendRecord.encrypted (padding := 0) (info := info)
    all_goals simp +decide [SendContentOk]
  have chunk : SendChunks postCodec crypto postConfig mFinished
      ([Tls.Body.certificate mainCertificate, .finished finishedBytes].flatMap postCodec.encode)
      (bumpWrite postConfig mFinished 22) [.wire mAnswerWire] := by
    simpa only [List.append_nil, List.flatMap_cons, List.flatMap_nil, encode_eq] using
      SendChunks.more mFinished _ _
        (encode (.certificate mainCertificate) ++ encode (.finished finishedBytes)) []
        mAnswerWire [] (by decide +kernel) record (SendChunks.done _)
  exact Step.sendFlight mFinished _ _ _ [.wire mAnswerWire] _ (by simp) (by simp)
    (by simp) flight chunk chunk.one_record (by simp) _ _ (Emit.all _ _)

theorem mAnsweredTickets : mAnswered.tickets = [] := by simp [mAnswered, sentFlight]

/-- `postRun`'s handshake with a main-handshake CertificateRequest and the
client's empty answer, then idle clock inputs. -/
def mainAuthRun : Run postCodec crypto postConfig where
  states := mainStates
  inputs := mainInputs
  effects := mainEffects
  supported := postSupported
  initial := rfl
  step n := by
    match n with
    | 0 => exact postRun.step 0
    | 1 => exact postRun.step 1
    | 2 => exact postRun.step 2
    | 3 => exact postRun.step 3
    | 4 => exact mainReceiveSteps 4 (by decide)
    | 5 => exact mainReceiveSteps 5 (by decide)
    | 6 => exact mainReceiveSteps 6 (by decide)
    | 7 => exact mainReceiveSteps 7 (by decide)
    | 8 => exact mainAnswerStep
    | n + 9 =>
      have t := Step.tick (w := postCodec) (k := crypto) (cfg := postConfig) mAnswered 0
        (by set_option linter.unusedSimpArgs false in simp [mAnswered, mFinished, mVerified, mCertified, mRequested, pAfterExtensions, pAfterServerHello, pAfterHello, shared, start, postConfig, config, mPlanned, connected, afterFinished, afterVerify, afterCertificate, afterExtensions, afterServerHello, afterHello, mResponding, commit_nowMs, bumpWrite_nowMs, sentFlight_nowMs, clockLimit])
      rwa [tick_idle mAnswered _ mAnsweredTickets] at t


#print axioms mainAuthRun

/-- The conclusion of `LabeledRun.clientCertificateEventOk` for
`mainAuthRun`'s empty client Certificate in the main handshake (step 8), in
`cvEnvironment`: the history before it is not complete, the request it
answers is outstanding, its context is the request's (empty), and it meets
`Tls.ClientCertificateOk` (RFC 8446 section 4.4.2). -/
theorem mainAuthRun_clientCertificateEventOk :
    ∃ r : LabeledRun postCodec crypto postConfig, r.toRun = mainAuthRun ∧
      ∃ i : Nat, (hist (r.trace 9))[i]? =
          some (⟨false, .certificate mainCertificate⟩ : Tls.HandshakeEvent) ∧
        ¬ Tls.MainComplete ((hist (r.trace 9)).take i) ∧
        (hist (r.trace 8)).length ≤ i ∧ i < (hist (r.trace 9)).length ∧
        ∃ own certificateType ee,
          (mainCertificate.certificateList = [] ∨ own ∈ cvEnvironment.ownCertificates false) ∧
          (⟨true, .encryptedExtensions ee⟩ : Tls.HandshakeEvent) ∈ (hist (r.trace 9)).take i ∧
          Tls.NegotiatedCertificateType ee false certificateType ∧
          ∃ cr ∈ Tls.outstandingRequests ((hist (r.trace 9)).take i),
            cr.context = mainCertificate.context ∧
            Tls.ClientCertificateOk cr cvEnvironment.facts own mainCertificate certificateType := by
  obtain ⟨r, hr⟩ := mainAuthRun.labeled
  have input : r.inputs 8 = .sendFlight [.certificate mainCertificate, .finished finishedBytes] :=
    congrArg (fun x => x.inputs 8) hr
  have states8 : r.states 8 = mFinished := congrArg (fun x => x.states 8) hr
  have step := r.labeled 8
  rw [input] at step
  have events := step.flight_events (fun _ h => by simp at h)
  have succ : hist (r.trace 9) = hist (r.trace 8) ++ obsEvents (r.labels 8) := by
    rw [r.trace_succ, hist_pushAll]
  have at_ : (hist (r.trace 9))[(hist (r.trace 8)).length]? =
      some ⟨false, .certificate mainCertificate⟩ := by
    rw [succ, events, List.getElem?_append_right (by omega)]
    simp [messageEvent]
  have last : (hist (r.trace 8)).length < (hist (r.trace 9)).length := by
    rw [succ, events]
    simp
  have take8 : (hist (r.trace 9)).take (hist (r.trace 8)).length = hist (r.trace 8) := by
    rw [succ, List.take_left' rfl]
  have main : ¬ Tls.MainComplete ((hist (r.trace 9)).take (hist (r.trace 8)).length) := by
    rw [take8]
    have hh := r.historyProgress 8 (by rw [states8]; simp)
    intro done
    have conn := (stageOf_connected _).mp (hh.mainComplete_iff.mp done)
    rw [states8] at conn
    simp at conn
  obtain ⟨m, _, le, lt, all⟩ := r.clientCertificateEventOk rfl at_
  exact ⟨r, hr, _, at_, main, le_refl _, last,
    all cvEnvironment cvEnvironment_signing cvEnvironment_certificates⟩

#print axioms mainAuthRun_clientCertificateEventOk

/-- `cvEnvironment` with `mainAuthRun`'s keys: the client's handshake and
application traffic secrets when it sends its Finished. -/
def mainKeysEnvironment : Tls.HandshakeEnvironment :=
  { cvEnvironment with
    keys := ⟨mFinished.clientHandshakeSecret, mVerified.serverHandshakeSecret,
      fun _ => mFinished.clientApplicationSecret⟩ }

/-- `LabeledRun.sentEventsOk` on `mainAuthRun`: in `mainKeysEnvironment`,
which meets every hypothesis, every message the client logged by step 9
(its ClientHello, its main-handshake empty Certificate and its main
Finished) meets `Tls.SentHandshakeEventOk`. -/
theorem mRecv_failed (c : State) (m : Body) (p : Phase) : (mRecv c m p).failed = c.failed := by
  show (commitMessage postCodec crypto postConfig
    (bumpRead postConfig { c with earlySkipEnded := true }) .server m p).failed = _
  rw [commit_failed]
  unfold bumpRead
  split <;> rfl

theorem mainStates_failed (j : Nat) : (mainStates j).failed = false := by
  have finished : mFinished.failed = false := by
    simp only [mFinished, mVerified, mCertified, mRequested, mRecv_failed]; rfl
  unfold mainStates
  split
  all_goals first
    | rfl
    | exact finished
    | (simp only [mVerified, mCertified, mRequested, mRecv_failed]; rfl)
    | (show mPlanned.failed = false
       unfold mPlanned mResponding
       rw [commit_failed, commit_failed]
       exact finished)

theorem mainAuthRun_sentEventsOk :
    ∃ r : LabeledRun postCodec crypto postConfig, r.toRun = mainAuthRun ∧
      KeysAgree postCodec crypto postConfig mainKeysEnvironment r 9 ∧
      (⟨false, .certificate mainCertificate⟩ : Tls.HandshakeEvent) ∈ hist (r.trace 9) ∧
      ∀ i e, (hist (r.trace 9))[i]? = some e → e.fromServer = fromServerOf postConfig →
        Tls.SentHandshakeEventOk mainKeysEnvironment r.clientPolicy r.serverFor r.ages
          ((hist (r.trace 9)).take i) e := by
  obtain ⟨r, hr⟩ := mainAuthRun.labeled
  have limits : PskLimits postConfig := fun p m => by simp at m
  have input : ∀ m, r.inputs m = mainInputs m := fun m => congrArg (fun x => x.inputs m) hr
  have states : ∀ m, r.states m = mainStates m := fun m => congrArg (fun x => x.states m) hr
  have keys : KeysAgree postCodec crypto postConfig mainKeysEnvironment r 9 := by
    constructor
    · intro m i v lt le lt' at_ _
      have sends := (r.finishedStep lt le lt' at_).1
      rw [input] at sends
      rw [states]
      rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | m
      all_goals try (simp [SendsFinished, mainInputs, postInputs] at sends; done)
      simp [baseHandshakeKey, handshakeSecretOf, mainKeysEnvironment, mainStates]
    · intro m i v lt le lt' at_ _
      have sends := (r.finishedStep lt le lt' at_).1
      rw [input] at sends
      rw [states]
      rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | m
      all_goals try (simp [SendsFinished, mainInputs, postInputs] at sends; done)
      rfl
    · -- the server's Finished, received at step 7
      intro m i v lt le lt' at_ _
      have running : ∀ j, (r.states j).failed = false := fun j => by
        rw [states]; exact mainStates_failed j
      obtain ⟨before, after⟩ :=
        r.serverFinishedStep (v := v) lt le lt' at_ (running m) (running (m + 1))
      simp only [states] at before after ⊢
      rcases m with _ | _ | _ | _ | _ | _ | _ | _ | m
      all_goals try (exact absurd after (by decide))
      · simp [baseHandshakeKey, handshakeSecretOf, mainKeysEnvironment, mainStates, Side.peer]
      · exfalso
        rcases m with _ | m
        · -- mFinished is past the server's Finished, whatever its flight
          have past : finishedStage (stageOf mFinished) = true := by
            unfold stageOf
            rw [show mFinished.phase = .clientStart from rfl]
            dsimp only
            split <;> (try split) <;> rfl
          change finishedStage (stageOf mFinished) = false at before
          rw [past] at before
          cases before
        · omega
    · exact r.clientPeerApplication rfl _ 9
  have step := r.labeled 8
  rw [input] at step
  have events := step.flight_events (fun _ h => by simp at h)
  have mem : (⟨false, .certificate mainCertificate⟩ : Tls.HandshakeEvent) ∈ hist (r.trace 9) := by
    rw [r.trace_succ, hist_pushAll, events]
    simp [messageEvent]
  have agrees := cvEnvironment_agrees.withKeys
    ⟨mFinished.clientHandshakeSecret, mVerified.serverHandshakeSecret,
      fun _ => mFinished.clientApplicationSecret⟩
  have signing := cvEnvironment_signing.withKeys
    ⟨mFinished.clientHandshakeSecret, mVerified.serverHandshakeSecret,
      fun _ => mFinished.clientApplicationSecret⟩
  have certs := cvEnvironment_certificates.withKeys
    ⟨mFinished.clientHandshakeSecret, mVerified.serverHandshakeSecret,
      fun _ => mFinished.clientApplicationSecret⟩
  exact ⟨r, hr, keys, mem, fun i e at_ own =>
    r.sentEventsOk limits mainKeysEnvironment agrees signing certs keys at_ own⟩

#print axioms mainAuthRun_sentEventsOk

end

end HandshakeExample

end TlsEngine
