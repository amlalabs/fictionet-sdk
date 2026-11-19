import TlsClientFlightWitness
import TlsClientCertificateExample

/-! # `mainCertRun`: the client answers a main-handshake request with its chain

`mainAuthRun` (TlsMainAuthExample.lean) answers the server's main-handshake
CertificateRequest with an empty Certificate. `mainCertRun` is the same
handshake up to step 8, where the client answers with its credential's
chain under the request's empty context (`mainClientCertificate`), the
CertificateVerify the credential signs, and its Finished: one
`.sendFlight [certificate, certificateVerify, finished]`, in one record
under the client handshake key (RFC 8446 sections 4.4.2, 4.4.3 and 4.4.4).

This is the explicit run behind `mFinished_flight_enabled_cert`
(TlsClientFlightWitness.lean), which gets the same flight from the general
`client_flight_enabled_with_verify`.

- `mainCertStep`: step 8 is that flight.
- `mainCertRun`: the run, then idle clock inputs.
- `mainCertRun_clientVerifyEventOk`: the hypotheses of
  `LabeledRun.clientVerifyEventOk` are met on the run, and its conclusion
  holds in `cvEnvironment` at the signing event: the history before the
  client's CertificateVerify is the main handshake, not yet complete, with
  the client's Certificate as its last event (section 4.4.1).
-/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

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
  Responses nextPhase SenderChecks SentHello SentCertificate SentVerify legacySignature
  unallocatedSignature sha1 recordChecks contentChecks boundaryMessage compatibilityEffects
  messageEffects nameOf
attribute [local simp] mRecv mRequested mCertified mVerified mFinished
  commitMessage applyMessage append bumpRead bump installApplication setTraffic
attribute [local simp] postRequest certCredential mainClientCertificate certVerify

/-- The client after its Certificate, owing its CertificateVerify. -/
def mcCertified : State :=
  commitMessage postCodec crypto postConfig mFinished .client
    (.certificate mainClientCertificate) .clientVerify

/-- The client after its CertificateVerify, owing its Finished. -/
def mcVerified : State :=
  commitMessage postCodec crypto postConfig mcCertified .client
    (.certificateVerify certVerify) .clientFinished

def mcPlanned : State :=
  commitMessage postCodec crypto postConfig mcVerified .client (.finished finishedBytes)
    .connected

/-- The flight's record: Certificate, CertificateVerify and Finished share
one record under the client handshake key. -/
def mcAnswerWire : Bytes :=
  recordBytes ⟨23, 0x0303,
    inner 22 (encode (.certificate mainClientCertificate) ++ encode (.certificateVerify certVerify) ++
      encode (.finished finishedBytes)) 0⟩

def mcAnswered : State := sentFlight mFinished mcPlanned (bumpWrite postConfig mFinished 22)

/-- The flight `mainCertRun` sends at step 8. -/
def mcFlight : List Body :=
  [.certificate mainClientCertificate, .certificateVerify certVerify, .finished finishedBytes]

def mcStates : Nat → State
  | _ + 9 => mcAnswered
  | n => mainStates n

def mcInputs : Nat → Input
  | 8 => .sendFlight mcFlight
  | n => mainInputs n

def mcEffects : Nat → List Effect
  | 8 => [.wire mcAnswerWire] ++ compatibilityEffects postCodec postConfig mFinished mcFlight ++
      (messageEffects postCodec crypto postConfig mFinished .client
          (.certificate mainClientCertificate) ++
        (messageEffects postCodec crypto postConfig mcCertified .client
            (.certificateVerify certVerify) ++
          messageEffects postCodec crypto postConfig mcVerified .client
            (.finished finishedBytes)))
  | n => mainEffects n

theorem mcCertified_initialRequest : mcCertified.initialRequest = some mainRequest := by
  simp [mcCertified]

theorem mcCertified_ownCertificate : mcCertified.ownCertificate = some mainClientCertificate := by
  simp [mcCertified]

theorem mcCertified_phase : mcCertified.phase = .clientVerify := by
  simp [mcCertified]

theorem mcVerified_phase : mcVerified.phase = .clientFinished := by
  simp [mcVerified, mcCertified]

/-- Section 4.4.3: the CertificateVerify the Certificate promised: ed25519,
offered by the request and listed by the credential, with the credential's
signature over the transcript through the Certificate. -/
theorem mcVerifyChecked :
    Good (handshakeChecks postCodec crypto postConfig mcCertified .client
      (.certificateVerify certVerify)) := by
  simp +decide [mcCertified]

theorem mcVerifySent :
    SenderChecks postCodec crypto postConfig mcCertified.nowMs mcCertified .client
      (.certificateVerify certVerify) := by
  simp [SenderChecks, mcCertified]

/-- RFC 8446 sections 4.4.2, 4.4.3 and 4.4.4: the client answers the
main-handshake request with its credential's chain, the CertificateVerify
and its Finished, in one record under its handshake key. -/
theorem mainCertStep :
    Step postCodec crypto postConfig mFinished (mcInputs 8) mcAnswered (mcEffects 8) := by
  have last : LocalFlight postCodec crypto postConfig mcVerified [.finished finishedBytes]
      mcPlanned (messageEffects postCodec crypto postConfig mcVerified .client
        (.finished finishedBytes)) :=
    LocalFlight.last mcVerified (.finished finishedBytes) .connected
      (by simp +decide) (by simp +decide [mcVerified, mcCertified])
      (by simp +decide)
      (by change True ∧ finishedBytes.length < 2 ^ 24; decide)
  have verify := LocalFlight.more (w := postCodec) (k := crypto) (cfg := postConfig) mcCertified _
    (.certificateVerify certVerify) [.finished finishedBytes] .clientFinished _ (by rfl)
    (by simp +decide) mcVerifyChecked mcVerifySent
    (by simp +decide [Codec.encodable, Tls.Body.syn, Tls.certificateVerifyG, Tls.Bound.Holds])
    last
  have flight := LocalFlight.more (w := postCodec) (k := crypto) (cfg := postConfig) mFinished _
    (.certificate mainClientCertificate) [.certificateVerify certVerify, .finished finishedBytes]
    .clientVerify _ (by rfl) mainClientCertificate_order mainClientCertificate_checked
    mainClientCertificate_sent mainClientCertificate_encodable verify
  have record : SendRecord postCodec crypto postConfig mFinished 22
      (encode (.certificate mainClientCertificate) ++ encode (.certificateVerify certVerify) ++
        encode (.finished finishedBytes))
      (bumpWrite postConfig mFinished 22) mcAnswerWire := by
    apply SendRecord.encrypted (padding := 0) (info := info)
    all_goals (try simp +decide [SendContentOk])
    all_goals decide +kernel
  have chunk : SendChunks postCodec crypto postConfig mFinished
      (mcFlight.flatMap postCodec.encode) (bumpWrite postConfig mFinished 22) [.wire mcAnswerWire] := by
    simpa only [mcFlight, List.append_nil, List.flatMap_cons, List.flatMap_nil, encode_eq,
      List.append_assoc] using
      SendChunks.more mFinished _ _
        (encode (.certificate mainClientCertificate) ++ encode (.certificateVerify certVerify) ++
          encode (.finished finishedBytes)) []
        mcAnswerWire [] (by decide +kernel) record (SendChunks.done _)
  exact Step.sendFlight mFinished _ _ _ [.wire mcAnswerWire] _ (by simp) (by simp)
    (by simp) flight chunk (chunk.one_record_of rfl) (by simp) _ _ (Emit.all _ _)


theorem mcAnsweredTickets : mcAnswered.tickets = [] := by
  simp [mcAnswered, mcPlanned, mcVerified, mcCertified, sentFlight]

theorem mcAnswered_nowMs : mcAnswered.nowMs = 0 := by
  set_option linter.unusedSimpArgs false in
  simp [mcAnswered, mcPlanned, mcVerified, mcCertified, mFinished, mVerified, mCertified,
    mRequested, pAfterExtensions, pAfterServerHello, pAfterHello, shared, start, postConfig,
    config, commit_nowMs, bumpWrite_nowMs, sentFlight_nowMs]

/-- `mainAuthRun`'s handshake up to the server's Finished, then the client's
answer with its credential's chain, its CertificateVerify and its Finished,
then idle clock inputs. -/
def mainCertRun : Run postCodec crypto postConfig where
  states := mcStates
  inputs := mcInputs
  effects := mcEffects
  supported := postSupported
  initial := rfl
  step n := by
    match n with
    | 0 => exact mainAuthRun.step 0
    | 1 => exact mainAuthRun.step 1
    | 2 => exact mainAuthRun.step 2
    | 3 => exact mainAuthRun.step 3
    | 4 => exact mainAuthRun.step 4
    | 5 => exact mainAuthRun.step 5
    | 6 => exact mainAuthRun.step 6
    | 7 => exact mainAuthRun.step 7
    | 8 => exact mainCertStep
    | n + 9 =>
      have t := Step.tick (w := postCodec) (k := crypto) (cfg := postConfig) mcAnswered 0
        (by rw [mcAnswered_nowMs]; decide)
      rwa [tick_idle mcAnswered _ mcAnsweredTickets] at t

#print axioms mainCertRun

/-- Step 8 logs the three bodies in order: the client's Certificate, its
CertificateVerify and its Finished (RFC 8446 section 4.4.1: the client's
messages follow the server's Finished in this order). -/
theorem mainCertRun_flight_events :
    ∃ r : LabeledRun postCodec crypto postConfig, r.toRun = mainCertRun ∧
      hist (r.trace 9) = hist (r.trace 8) ++
        [⟨false, .certificate mainClientCertificate⟩, ⟨false, .certificateVerify certVerify⟩,
          ⟨false, .finished finishedBytes⟩] := by
  obtain ⟨r, hr⟩ := mainCertRun.labeled
  have input : r.inputs 8 = .sendFlight mcFlight := congrArg (fun x => x.inputs 8) hr
  have step := r.labeled 8
  rw [input] at step
  have events := step.flight_events (fun _ h => by simp [mcFlight] at h)
  refine ⟨r, hr, ?_⟩
  rw [r.trace_succ, hist_pushAll, events]
  simp [mcFlight, messageEvent]

/-- The hypotheses of `LabeledRun.clientVerifyEventOk` are met on
`mainCertRun`, and its conclusion holds in `cvEnvironment` at the signing
event: the client's CertificateVerify is the event right after its
Certificate at step 8, the history before it is the main handshake, not yet
complete, ending in that Certificate, and the signature meets
`Tls.CertificateVerifyOk` (RFC 8446 section 4.4.3). -/
theorem mainCertRun_clientVerifyEventOk :
    ∃ r : LabeledRun postCodec crypto postConfig, r.toRun = mainCertRun ∧
      ∃ i : Nat, (hist (r.trace 9))[i]? =
          some (⟨false, .certificateVerify certVerify⟩ : Tls.HandshakeEvent) ∧
        (hist (r.trace 9)).take i =
          hist (r.trace 8) ++ [⟨false, .certificate mainClientCertificate⟩] ∧
        ¬ Tls.MainComplete ((hist (r.trace 9)).take i) ∧
        (hist (r.trace 8)).length ≤ i ∧ i < (hist (r.trace 9)).length ∧
        ∃ ctx fallback extensions,
          (Tls.HandshakeReceiver.certificateVerify ctx).Bound cvEnvironment
            ((hist (r.trace 9)).take i) false ∧
          Tls.HistorySignatureSource false ((hist (r.trace 9)).take i) extensions ∧
          Tls.CertificateVerifyOk false ctx.offered fallback ctx.keyCompatible ctx.sigVerify
            ctx.hash ctx.context certVerify cvEnvironment.facts extensions := by
  obtain ⟨r, hr, succ⟩ := mainCertRun_flight_events
  have states8 : r.states 8 = mFinished := congrArg (fun x => x.states 8) hr
  have at_ : (hist (r.trace 9))[(hist (r.trace 8)).length + 1]? =
      some ⟨false, .certificateVerify certVerify⟩ := by
    rw [succ, List.getElem?_append_right (by omega)]
    simp
  have take : (hist (r.trace 9)).take ((hist (r.trace 8)).length + 1) =
      hist (r.trace 8) ++ [⟨false, .certificate mainClientCertificate⟩] := by
    rw [succ, List.take_append]
    simp
  have notMain : ¬ Tls.MainComplete (hist (r.trace 8)) := by
    have hh := r.historyProgress 8 (by rw [states8]; simp)
    intro done
    have conn := (stageOf_connected _).mp (hh.mainComplete_iff.mp done)
    rw [states8] at conn
    simp at conn
  have main : ¬ Tls.MainComplete ((hist (r.trace 9)).take ((hist (r.trace 8)).length + 1)) := by
    rw [take]
    rintro ⟨e, mem, client, fin⟩
    rcases List.mem_append.mp mem with old | new
    · exact notMain ⟨e, old, client, fin⟩
    · simp only [List.mem_singleton] at new
      subst new
      simp [Tls.Body.msgType] at fin
      exact absurd fin (by decide)
  have last : (hist (r.trace 8)).length + 1 < (hist (r.trace 9)).length := by
    rw [succ]
    simp
  obtain ⟨m, _, le, lt, all⟩ := r.clientVerifyEventOk rfl at_
  obtain ⟨ctx, fallback, extensions, bound, source, ok⟩ :=
    all cvEnvironment cvEnvironment_agrees cvEnvironment_signing
  exact ⟨r, hr, _, at_, take, main, by omega, last, ctx, fallback, extensions, bound, source, ok⟩

#print axioms mainCertRun_flight_events
#print axioms mainCertRun_clientVerifyEventOk

end

end HandshakeExample

end TlsEngine
