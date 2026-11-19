import TlsClientWindow
import TlsSendCursor

/-! # The client's flight from a held send, on `mainAuthRun`

Fable's `client_flight_enabled` decision, witness 1 (`mHeld_flight`).
`mHeld` refutes the old statement: the client sent its empty Certificate
with every effect held, so no `.sendFlight` input has a step there. From
`⟨mHeld, []⟩` the client's own actions finish its flight: flush and drain
the held record, send its Finished in one record under the client handshake
key (sequence 1, after the Certificate's record at sequence 0), and drain
the Finished's effects. The connection reaches `mAnswered`, the state the
run reaches when it sends the Certificate and the Finished as one flight
(`mHeld_flight_state`).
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
  Responses nextPhase SenderChecks SentHello SentCertificate legacySignature
  unallocatedSignature sha1 recordChecks contentChecks boundaryMessage compatibilityEffects
  messageEffects nameOf
attribute [local simp] mRecv mRequested mCertified mVerified mFinished mResponding mPlanned
  commitMessage applyMessage append bumpRead bump installApplication setTraffic

/-- `mHeld` once its held effects are out. -/
def mReleased : State := { mHeld with outgoing := [] }

/-- The client's Finished alone, in one record under its handshake key. -/
def finishedWire : Bytes :=
  recordBytes ⟨23, 0x0303, inner 22 (encode (.finished finishedBytes)) 0⟩

def mHeldPlanned : State :=
  commitMessage postCodec crypto postConfig mReleased .client (.finished finishedBytes) .connected

def mHeldAnswered : State :=
  sentFlight mReleased mHeldPlanned (bumpWrite postConfig mReleased 22)

def finishedEffects : List Effect :=
  [.wire finishedWire] ++ compatibilityEffects postCodec postConfig mReleased [.finished finishedBytes] ++
    messageEffects postCodec crypto postConfig mReleased .client (.finished finishedBytes)

/-- The Certificate's record went out at sequence 0, so the Finished's is
at sequence 1, under the same client handshake key. -/
theorem mReleased_write : (writeTraffic postConfig mReleased).epoch = .handshake ∧
    (writeTraffic postConfig mReleased).sequence = 1 := by
  simp [mReleased, mHeld, bumpWrite]

/-- RFC 8446 section 4.4.4: the client sends its Finished as a flight of
one, in one record under its handshake key at sequence 1. -/
theorem mReleasedStep :
    Step postCodec crypto postConfig mReleased (.sendFlight [.finished finishedBytes])
      mHeldAnswered finishedEffects := by
  have last : LocalFlight postCodec crypto postConfig mReleased [.finished finishedBytes]
      mHeldPlanned (messageEffects postCodec crypto postConfig mReleased .client
        (.finished finishedBytes)) :=
    LocalFlight.last mReleased (.finished finishedBytes) .connected
      (by simp +decide) (by simp +decide [mReleased, mHeld])
      (by simp +decide)
      (by change True ∧ finishedBytes.length < 2 ^ 24; decide)
  have record : SendRecord postCodec crypto postConfig mReleased 22
      (encode (.finished finishedBytes)) (bumpWrite postConfig mReleased 22) finishedWire := by
    apply SendRecord.encrypted (padding := 0) (info := info)
    all_goals simp +decide [SendContentOk, mReleased, mHeld, bumpWrite]
  have chunk : SendChunks postCodec crypto postConfig mReleased
      ([Tls.Body.finished finishedBytes].flatMap postCodec.encode)
      (bumpWrite postConfig mReleased 22) [.wire finishedWire] := by
    simpa only [List.append_nil, List.flatMap_cons, List.flatMap_nil, encode_eq] using
      SendChunks.more mReleased _ _ (encode (.finished finishedBytes)) [] finishedWire []
        (by decide +kernel) record (SendChunks.done _)
  exact Step.sendFlight mReleased _ _ _ [.wire finishedWire] _ (by simp [mReleased, mHeld, bumpWrite])
    (by simp [mReleased, mHeld, bumpWrite]) (by simp [mReleased, mHeld, bumpWrite]) last chunk
    (chunk.one_record_of rfl) rfl _ _ (Emit.all _ _)

/-- The flight from the held send reaches the state of the one-flight
answer. -/
theorem mHeld_flight_state : mHeldAnswered = mAnswered := by
  simp [mHeldAnswered, mAnswered, mHeldPlanned, mReleased, mHeld, sentFlight, bumpWrite]

/-- The actions of the witness path: release and drain each held effect,
send the Finished, drain its effects. -/
def heldFlightActions : List Action :=
  heldEffects.flatMap (fun _ => [.input .flush, .drain]) ++
    (.input (.sendFlight [.finished finishedBytes]) :: List.replicate finishedEffects.length .drain)

def heldFlightObservations : List Observation :=
  heldEffects.flatMap (fun e => [.silent, .output (some e)]) ++
    (.silent :: finishedEffects.map fun e => .output (some e))

/-- Witness 1 of Fable's decision: from `⟨mHeld, []⟩`, where the old
statement fails, the client's own actions send its Finished and reach
`mAnswered` with nothing queued or held. -/
theorem mHeld_flight :
    Path postCodec crypto postConfig ⟨mHeld, []⟩ heldFlightActions heldFlightObservations
      ⟨mAnswered, []⟩ := by
  have release := flush_path (w := postCodec) (k := crypto) (cfg := postConfig) (by decide)
    heldEffects mHeld (by simp [mHeld, bumpWrite]) rfl
  have queue : (if mHeldAnswered.failed && !mReleased.failed then finishedEffects
      else [] ++ finishedEffects) = finishedEffects := by
    split <;> simp
  have fits : (if mHeldAnswered.failed && !mReleased.failed then finishedEffects
      else [] ++ finishedEffects).length ≤ postConfig.outputLimit := by
    rw [queue]
    simp only [finishedEffects, messageEffects, compatibilityEffects]
    split <;> split <;> simp
  have send := Transition.input mReleased mHeldAnswered [] finishedEffects _ mReleasedStep fits
  rw [queue] at send
  have drained := Path.drain postCodec crypto postConfig mHeldAnswered finishedEffects
  rw [mHeld_flight_state] at send drained
  exact release.append (Path.cons send drained)

/-- The path takes only the client's own actions, sends one flight, and
ends with the Finished sent, nothing failed, queued or held. -/
theorem mHeld_flight_facts :
    (∀ a ∈ heldFlightActions, Own a) ∧
      sends heldFlightActions = [.sendFlight [.finished finishedBytes]] ∧
      ClientFlight [.finished finishedBytes] ∧
      mAnswered.failed = false ∧ mAnswered.clientFinished = true ∧ mAnswered.outgoing = [] := by
  refine ⟨?_, ?_, trivial, ?_⟩
  · intro a member
    simp only [heldFlightActions, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.mem_replicate] at member
    rcases member with ⟨_, _, rfl | rfl | h⟩ | rfl | ⟨_, rfl⟩
    · exact Own.flush
    · exact Own.drain
    · simp at h
    · exact Own.sendFlight _
    · exact Own.drain
  · simp [sends, heldFlightActions, heldEffects, finishedEffects]
  · simp [mAnswered, mPlanned, mResponding, sentFlight]

/-- Witness 2 of Fable's decision: at `⟨mFinished, []⟩` (`mainAuthRun.states
8`) the run's own step 8 sends the client's whole flight, the empty
Certificate and the Finished, and draining its effects reaches
`⟨mAnswered, []⟩`. -/
theorem mFinished_flight :
    Path postCodec crypto postConfig ⟨mFinished, []⟩
      (.input (mainInputs 8) :: List.replicate (mainEffects 8).length .drain)
      (.silent :: (mainEffects 8).map fun e => .output (some e)) ⟨mAnswered, []⟩ := by
  have queue : (if mAnswered.failed && !mFinished.failed then mainEffects 8
      else [] ++ mainEffects 8) = mainEffects 8 := by
    split <;> simp
  have fits : (if mAnswered.failed && !mFinished.failed then mainEffects 8
      else [] ++ mainEffects 8).length ≤ postConfig.outputLimit := by
    rw [queue]
    simp [mainEffects]
  have send := Transition.input mFinished mAnswered [] (mainEffects 8) _ mainAnswerStep fits
  rw [queue] at send
  exact Path.cons send (Path.drain postCodec crypto postConfig mAnswered (mainEffects 8))

theorem mFinished_flight_facts :
    sends (.input (mainInputs 8) :: List.replicate (mainEffects 8).length .drain) =
        [.sendFlight [.certificate mainCertificate, .finished finishedBytes]] ∧
      ClientFlight [.certificate mainCertificate, .finished finishedBytes] := by
  refine ⟨?_, trivial⟩
  simp [sends, mainInputs]

#print axioms mHeld_flight
#print axioms mHeld_flight_facts
#print axioms mFinished_flight
#print axioms mFinished_flight_facts

end

end HandshakeExample

end TlsEngine
