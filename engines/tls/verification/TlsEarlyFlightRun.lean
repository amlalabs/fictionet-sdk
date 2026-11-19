import TlsEarlyClientExample
import TlsEarlyKeysExample
import TlsClientFlight
import TlsFlightEnabled

/-! # `earlyFlightRun`: a client that sends early data and finishes

RFC 8446 section 2.3, Figure 4, the client's side, over `keyedCrypto`: the
sibling of `earlyClientRun` (TlsEarlyClientExample.lean) that stays in the
client window instead of canceling. It shares that run's first four steps
and fixtures:

- step 0: the client sends `zeroRttHello` (pre_shared_key and early_data);
- step 1: one early application record under its early key, sequence 0;
- steps 2 and 3: the ServerHello and the EncryptedExtensions that accepts
  early data (state `cEe`);
- step 4: the server's Finished, under the server handshake key at
  sequence 1 (state `eClientFinished`: `.clientStart`, early data accepted
  and not ended);
- step 5: `.send .endOfEarlyData`, under the client early key at
  sequence 1 (section 4.5: "the client MUST send an EndOfEarlyData message
  after receiving the server Finished", under the early key, Appendix A.1);
- step 6: `.sendFlight [.finished finishedBytes]`, under the client
  handshake key at sequence 0 (sections 4.4.4 and 7.1), reaching
  `.connected`.

The two wires are the records `earlyRun` (TlsEarlyRunExample.lean) reads at
its steps 5 and 6 (`eoedRecord`, `clientFinRecord`), so the two endpoints
agree on both records, by value.
-/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

attribute [local simp] earlyCodec earlyExtension earlyMessage earlyConfig earlyClientConfig earlyPskEntry zeroRttHello
  acceptingExtensions keyedCrypto keyedInfo earlyInfo
attribute [local simp] pskCodec pskExtension pskConfig externalPsk offered offeredBytes
  ticketCodec ticketExtension ticketMessage pskReply
attribute [local simp] crypto info Tls.ClientHello.exts Tls.ServerHello.exts retryCodec
  retryExtension extension findExt Has ExtIs grouped modes helloOf Tls.HashAlg.length
  Tls.suiteHash Side.peer recordTraffic writeTraffic readTraffic trafficSuite
attribute [local simp] goodNil goodCons handshakeChecks messageChecks quicChecks Tls.QuicExt helloChecks
  commonHelloChecks ServerChecks extChecks extTypes placements interpreted Responses nextPhase
  SenderChecks selectedIndex selectedShare selectedPsk selectedIdentity SelectedBinder
  recordChecks contentChecks boundaryMessage

@[local simp] theorem encode_eq_ef (w : Codec) (m : Body) : w.encode m = encode m := rfl

/-! ## Step 4: the server's Finished -/

/-- The server's Finished under the server handshake traffic key at
sequence 1, as the client at `cEe` holds it. -/
def eServerFinRecord : TLSPlaintext :=
  sealedUnder cEe cEe.read 22 (encode (.finished finishedBytes))

/-- It is the record `earlyClientRun` reads at its step 5: the cancel there
moves neither the read key nor the hash. -/
theorem eServerFinRecord_eq : eServerFinRecord = serverFinRecord := by
  have same : cCanceled.read = cEe.read ∧ cCanceled.hash = cEe.hash ∧
      cCanceled.earlyHash = cEe.earlyHash := by
    simp [cCanceled, bumpWrite, earlyClientConfig, config]
    split <;> simp
  simp only [eServerFinRecord, serverFinRecord, sealedUnder, keyBytes, nonce, same.1, same.2.1,
    same.2.2]

def eClientFinRead : State := bumpRead earlyClientConfig { cEe with earlySkipEnded := true }

/-- The client after the server's Finished: its turn, early data accepted
and not ended. -/
def eClientFinished : State :=
  { commitMessage earlyCodec keyedCrypto earlyClientConfig eClientFinRead .server
      (.finished finishedBytes) .clientStart with incomingFragment := [] }

def eClientFinishedEffects : List Effect :=
  messageEffects earlyCodec keyedCrypto earlyClientConfig eClientFinRead .server
    (.finished finishedBytes) ++ []

theorem eClientFinRead_eq :
    eClientFinRead = { cEe with earlySkipEnded := true, read := ⟨.handshake, serverHandshakeValue, 2⟩ } := by
  have read := cEeIs.2.2.2.2.2.2.2.2.2.2.2.1
  unfold eClientFinRead bumpRead
  simp [earlyClientConfig, config, read, bump]

/-- Step 4: RFC 8446 section 4.4.4, the server's Finished. -/
theorem eClientFinishedStep :
    Step earlyCodec keyedCrypto earlyClientConfig cEe (.record (recordBytes eServerFinRecord))
      eClientFinished eClientFinishedEffects := by
  obtain ⟨failed, _, _, _, accepted, _, _, _, _, suite, _, read, phase, psk, hash, canceled,
    closed, fragment, server, _, request, _⟩ := cEeIs
  have traffic : readTraffic earlyClientConfig cEe = ⟨.handshake, serverHandshakeValue, 1⟩ := by
    simp [readTraffic, earlyClientConfig, config, read]
  have fits : (inner 22 (encode (.finished finishedBytes)) 0).length + tagLength ≤ 16640 := by
    decide
  have short : eServerFinRecord.fragment.length ≤ 16640 := by
    simpa [eServerFinRecord, sealedUnder, keyedSeal_length] using fits
  have decoded : earlyCodec.decode (encode (.finished finishedBytes)) =
      .message (.finished finishedBytes) [] := by decide +kernel
  have whole : Frame (encode (.finished finishedBytes)) (encode (.finished finishedBytes)) [] := by
    have valid := (earlyFraming.1 _ _ [] decoded).2
    exact ⟨by simp, by simpa using frameLength_encode earlyCodec _ valid.2 []⟩
  apply Step.receive _ _ _ eServerFinRecord _ failed closed
    (by simp [ReadsRecords, server, config, phase, cEeIs.2.2.2.1]) (decodeRecord_complete _ short)
  apply ReceiveRecord.encrypted (info := earlyInfo)
    (clear := inner 22 (encode (.finished finishedBytes)) 0)
    (content := encode (.finished finishedBytes)) (kind := 22)
  · simp only [goodNil, goodCons, recordChecks, traffic]
    simpa [eServerFinRecord, sealedUnder, keyedSeal_length] using fits
  · rfl
  · simp only [keyedCrypto, suite]; rfl
  · rw [traffic]; simp
  · rw [traffic]; simp
  · rw [traffic, ← read]; exact keyedOpen_seal _ _ _
  · decide +kernel
  · simp [inner, splitInner]
  · change Deliver earlyCodec keyedCrypto earlyClientConfig eClientFinRead 22
      (encode (.finished finishedBytes)) eClientFinished eClientFinishedEffects
    have canceled' : eClientFinRead.readCanceled = false := by
      rw [eClientFinRead_eq]; exact canceled
    have fragment' : eClientFinRead.incomingFragment = [] := by
      rw [eClientFinRead_eq]; exact fragment
    apply Deliver.handshake _ _ _ _ _ canceled'
    · simp +decide [contentChecks, goodNil, goodCons]
    · rw [fragment', List.nil_append]
      rw [show eClientFinishedEffects = eClientFinishedEffects ++ [] from (List.append_nil _).symm]
      refine Consume.message eClientFinRead _ _ (encode (.finished finishedBytes))
        (encode (.finished finishedBytes)) [] (.finished finishedBytes) _ [] 0 whole decoded
        (ReceiveHandshake.accept _ _ [] .clientStart ?_ ?_ (fun _ => rfl)) (Consume.empty _)
      · rw [eClientFinRead_eq]; simp [phase, psk, config]
      · rw [eClientFinRead_eq]
        simp +decide [phase, psk, hash, accepted, request, finished, finishedBytes, config]


/-! ## The client's state after the server's Finished -/

theorem cSh_write : cSh.write = ⟨.handshake, handshakeSecretValue, 0⟩ ∧ cSh.hash = .sha256 ∧
    cSh.clientHandshakeSecret = handshakeSecretValue := by
  have suite : keyedCrypto.suite pskReply.cipherSuite = some (keyedInfo .sha256) := rfl
  have phase := cDataIs.2.2.2.2.1
  simp only [cSh, commitMessage, applyMessage, pskReply_not_retry, ↓reduceIte,
    installHandshake, suite, keyed_derive, keyed_extract]
  simp [append, phase, earlyClientConfig, config, keyedInfo, info, handshakeSecretValue,
    Tls.HashAlg.length]

theorem cEe_write : cEe.write = ⟨.handshake, handshakeSecretValue, 0⟩ ∧
    cEe.clientHandshakeSecret = handshakeSecretValue ∧ cEe.earlyHash = cSh.earlyHash := by
  obtain ⟨write, _, secret⟩ := cSh_write
  have phase := cShIs.2.2.2.2.1
  rw [cEe, cEeRead_eq]
  simp [commitMessage, applyMessage, append, write, secret, phase]

theorem eClientFinishedIs : eClientFinished.failed = false ∧ eClientFinished.writeClosed = false ∧
    eClientFinished.writeCanceled = false ∧ eClientFinished.outgoing = [] ∧
    eClientFinished.phase = .clientStart ∧ eClientFinished.earlyAccepted = true ∧
    eClientFinished.earlyEnded = false ∧ eClientFinished.earlyOffered = true ∧
    eClientFinished.retry = none ∧ eClientFinished.earlySuite = 0x1301 ∧
    eClientFinished.suite = 0x1301 ∧ eClientFinished.hash = .sha256 ∧
    eClientFinished.earlyWrite = some ⟨.early, earlySecretValue, 1⟩ ∧
    eClientFinished.write = ⟨.handshake, handshakeSecretValue, 0⟩ ∧
    eClientFinished.clientHandshakeSecret = handshakeSecretValue ∧
    eClientFinished.earlyHash = cSh.earlyHash ∧
    eClientFinished.serverFinished = true ∧ eClientFinished.clientFinished = false ∧
    eClientFinished.initialRequest = none ∧ eClientFinished.response = none ∧
    eClientFinished.selectedPsk = some 0 ∧ eClientFinished.tickets = [] := by
  obtain ⟨failed, closed, canceled, outgoing, accepted, offered, retry, ended, earlySuite, suite,
    early, _, phase, psk, hash, _, _, _, _, client, request, response⟩ := cEeIs
  obtain ⟨write, secret, earlyHash⟩ := cEe_write
  have tickets : cEe.tickets = [] := by
    simp +decide [cEe, cEeRead, cSh, cData, cHello, cStart, commitMessage,
      applyMessage, installHandshake, installEarly, earlyPsk, bumpWrite, bumpRead, append,
      config, pskByIdentity]
  rw [eClientFinished, eClientFinRead_eq]
  simp [commitMessage, applyMessage, installApplication, setTraffic, append, failed, closed,
    canceled, outgoing, accepted, offered, retry, ended, earlySuite, suite, early, phase, psk,
    hash, client, request, response, write, secret, earlyHash, tickets, earlyClientConfig, config]

/-! ## Step 5: EndOfEarlyData under the early key -/

/-- EndOfEarlyData under the client early traffic key at sequence 1. -/
def eoedSent : TLSPlaintext :=
  sealedUnder eClientFinished ⟨.early, earlySecretValue, 1⟩ 22 (encode .endOfEarlyData)

def eClientEoedSent : State := bumpWrite earlyClientConfig eClientFinished 22

/-- The client after EndOfEarlyData: section 4.5, the early key is gone and
the Finished is owed. -/
def eClientEnded : State :=
  commitMessage earlyCodec keyedCrypto earlyClientConfig eClientEoedSent .client .endOfEarlyData
    .clientFinished

def eClientEndedEffects : List Effect :=
  [.wire (recordBytes eoedSent)] ++
    compatibilityEffects earlyCodec earlyClientConfig eClientFinished [.endOfEarlyData] ++
    messageEffects earlyCodec keyedCrypto earlyClientConfig eClientFinished .client .endOfEarlyData

theorem eClientFinished_eoedKey :
    recordTraffic earlyClientConfig eClientFinished 22 = ⟨.early, earlySecretValue, 1⟩ := by
  obtain ⟨_, _, _, _, _, _, ended, offered, retry, _, _, _, early, _⟩ := eClientFinishedIs
  simp [earlyClientConfig, config, offered, retry, ended, early]

/-- Step 5: RFC 8446 section 4.5 and Appendix A.1, EndOfEarlyData under the
client early traffic key, at early sequence 1. -/
theorem eoedSendStep :
    Step earlyCodec keyedCrypto earlyClientConfig eClientFinished (.send .endOfEarlyData)
      eClientEnded eClientEndedEffects := by
  obtain ⟨failed, closed, canceled, outgoing, phase, accepted, ended, _, _, earlySuite, _, _,
    _, _, _, _, _, _, request, _⟩ := eClientFinishedIs
  have key := eClientFinished_eoedKey
  have record : SendRecord earlyCodec keyedCrypto earlyClientConfig eClientFinished 22
      (encode .endOfEarlyData) eClientEoedSent (recordBytes eoedSent) := by
    apply SendRecord.encrypted (padding := 0) (info := earlyInfo)
    all_goals try rw [key]
    all_goals simp +decide [SendContentOk, trafficSuite, earlySuite, inner, tagLength]
  have chunk : SendChunks earlyCodec keyedCrypto earlyClientConfig eClientFinished
      (earlyCodec.encode .endOfEarlyData) eClientEoedSent [.wire (recordBytes eoedSent)] := by
    simpa only [List.append_nil, encode_eq_ef] using
      SendChunks.more eClientFinished _ _ (encode .endOfEarlyData) [] (recordBytes eoedSent) []
        (by decide +kernel) record (SendChunks.done _)
  have order : nextPhase earlyCodec eClientFinished .client .endOfEarlyData =
      some .clientFinished := by
    unfold nextPhase
    rw [phase]
    simp [request]
  exact Step.send eClientFinished _ .endOfEarlyData .clientFinished _ failed closed canceled
    order (by
      rw [show earlyClientConfig.side = .client from rfl]
      unfold handshakeChecks
      rw [order]
      simp [accepted, ended])
    (by simp [SenderChecks]) endOfEarlyData_encodable chunk (chunk.one_record_of rfl) outgoing _ _
    (Emit.all _ _)


/-! ## Step 6: the client's Finished under the handshake key -/

theorem eClientEndedIs : eClientEnded.failed = false ∧ eClientEnded.writeClosed = false ∧
    eClientEnded.writeCanceled = false ∧ eClientEnded.outgoing = [] ∧
    eClientEnded.phase = .clientFinished ∧ eClientEnded.earlyAccepted = true ∧
    eClientEnded.earlyEnded = true ∧ eClientEnded.earlyWrite = none ∧
    eClientEnded.suite = 0x1301 ∧ eClientEnded.hash = .sha256 ∧
    eClientEnded.write = ⟨.handshake, handshakeSecretValue, 0⟩ ∧
    eClientEnded.serverFinished = true ∧ eClientEnded.clientFinished = false ∧
    eClientEnded.initialRequest = none ∧ eClientEnded.response = none ∧
    eClientEnded.selectedPsk = some 0 ∧ eClientEnded.tickets = [] := by
  obtain ⟨failed, closed, canceled, outgoing, phase, accepted, ended, offered, retry, _, suite, hash,
    early, write, _, _, server, client, request, response, psk, tickets⟩ := eClientFinishedIs
  simp [eClientEnded, eClientEoedSent, bumpWrite, commitMessage, applyMessage, append, failed,
    closed, canceled, outgoing, accepted, ended, offered, retry, suite, hash, early, write, server,
    client, request, response, psk, tickets, phase, earlyClientConfig, config]

/-- The client's Finished under the client handshake traffic key at
sequence 0. -/
def finSent : TLSPlaintext :=
  sealedUnder eClientEnded ⟨.handshake, handshakeSecretValue, 0⟩ 22
    (encode (.finished finishedBytes))

def eClientPlanned : State :=
  commitMessage earlyCodec keyedCrypto earlyClientConfig eClientEnded .client
    (.finished finishedBytes) .connected

/-- The client after its Finished: connected. -/
def eClientConnected : State :=
  sentFlight eClientEnded eClientPlanned (bumpWrite earlyClientConfig eClientEnded 22)

def eClientConnectedEffects : List Effect :=
  [.wire (recordBytes finSent)] ++
    compatibilityEffects earlyCodec earlyClientConfig eClientEnded [.finished finishedBytes] ++
    messageEffects earlyCodec keyedCrypto earlyClientConfig eClientEnded .client
      (.finished finishedBytes)

theorem eClientEnded_finKey :
    recordTraffic earlyClientConfig eClientEnded 22 = ⟨.handshake, handshakeSecretValue, 0⟩ := by
  obtain ⟨_, _, _, _, _, _, ended, early, _, _, write, _⟩ := eClientEndedIs
  simp [earlyClientConfig, config, ended, early, write]

/-- Step 6: RFC 8446 sections 4.4.4 and 7.1, the client's Finished under the
client handshake traffic key at sequence 0, after EndOfEarlyData. -/
theorem finSendStep :
    Step earlyCodec keyedCrypto earlyClientConfig eClientEnded
      (.sendFlight [.finished finishedBytes]) eClientConnected eClientConnectedEffects := by
  obtain ⟨failed, closed, canceled, outgoing, phase, _, _, _, suite, hash, _, _, _, _, _, _,
    _⟩ := eClientEndedIs
  have key := eClientEnded_finKey
  have order : nextPhase earlyCodec eClientEnded .client (.finished finishedBytes) =
      some .connected := by
    unfold nextPhase
    rw [phase]
  have flight : LocalFlight earlyCodec keyedCrypto earlyClientConfig eClientEnded
      [.finished finishedBytes] eClientPlanned
      (messageEffects earlyCodec keyedCrypto earlyClientConfig eClientEnded .client
        (.finished finishedBytes)) :=
    LocalFlight.last eClientEnded (.finished finishedBytes) .connected order
      (by
        rw [show earlyClientConfig.side = .client from rfl]
        unfold handshakeChecks
        rw [order]
        simp +decide [hash, finished, finishedBytes, finishedBase, authenticationTranscript])
      (by simp [SenderChecks])
      (by change True ∧ finishedBytes.length < 2 ^ 24; decide)
  have record : SendRecord earlyCodec keyedCrypto earlyClientConfig eClientEnded 22
      (encode (.finished finishedBytes)) (bumpWrite earlyClientConfig eClientEnded 22)
      (recordBytes finSent) := by
    apply SendRecord.encrypted (padding := 0) (info := earlyInfo)
    all_goals try rw [key]
    all_goals simp +decide [SendContentOk, trafficSuite, suite, inner, tagLength]
  have chunk : SendChunks earlyCodec keyedCrypto earlyClientConfig eClientEnded
      ([Tls.Body.finished finishedBytes].flatMap earlyCodec.encode)
      (bumpWrite earlyClientConfig eClientEnded 22) [.wire (recordBytes finSent)] := by
    simpa only [List.append_nil, List.flatMap_cons, List.flatMap_nil, encode_eq_ef] using
      SendChunks.more eClientEnded _ _ (encode (.finished finishedBytes)) []
        (recordBytes finSent) [] (by decide +kernel) record (SendChunks.done _)
  exact Step.sendFlight eClientEnded _ _ _ [.wire (recordBytes finSent)] _ failed closed canceled
    flight chunk (chunk.one_record_of rfl) outgoing _ _ (Emit.all _ _)

/-! ## The run -/

theorem eClientConnectedIs : eClientConnected.tickets = [] ∧ eClientConnected.nowMs = 0 ∧
    eClientConnected.failed = false ∧ eClientConnected.clientFinished = true ∧
    eClientConnected.phase = .connected ∧ eClientConnected.earlyWrite = none := by
  obtain ⟨failed, _, _, _, phase, _, _, _, _, _, _, _, _, _, _, _, tickets⟩ := eClientEndedIs
  have now : eClientEnded.nowMs = 0 := by
    simp [eClientEnded, eClientEoedSent, eClientFinished, eClientFinRead, cEe, cEeRead, cSh, cData,
      cHello, cStart, commit_nowMs, bumpRead_nowMs, bumpWrite_nowMs, config]
  simp [eClientConnected, eClientPlanned, sentFlight, commitMessage, applyMessage, append,
    setTraffic, failed, phase, tickets, now, earlyClientConfig, config]

def efStates : Nat → State
  | 0 => cStart | 1 => cHello | 2 => cData | 3 => cSh | 4 => cEe | 5 => eClientFinished
  | 6 => eClientEnded | _ => eClientConnected

def efInputs : Nat → Input
  | 0 => cInputs 0 | 1 => cInputs 1 | 2 => cInputs 2 | 3 => cInputs 3
  | 4 => .record (recordBytes eServerFinRecord)
  | 5 => .send .endOfEarlyData
  | 6 => .sendFlight [.finished finishedBytes]
  | _ => .tick 0

def efEffects : Nat → List Effect
  | 0 => cEffectsAt 0 | 1 => cEffectsAt 1 | 2 => cEffectsAt 2 | 3 => cEffectsAt 3
  | 4 => eClientFinishedEffects | 5 => eClientEndedEffects | 6 => eClientConnectedEffects
  | _ => []

/-- RFC 8446 section 2.3, Figure 4, the client's side: the ClientHello with
early_data, one early record, the ServerHello, an accepting
EncryptedExtensions, the server's Finished, EndOfEarlyData under the early
key and the client's Finished under the handshake key, then idle clock
inputs. -/
def earlyFlightRun : Run earlyCodec keyedCrypto earlyClientConfig where
  states := efStates
  inputs := efInputs
  effects := efEffects
  supported := earlyClientSupported
  initial := rfl
  step n := by
    match n with
    | 0 => exact cHelloStep
    | 1 => exact cDataStep
    | 2 => exact cShStep
    | 3 => exact cEeStep
    | 4 => exact eClientFinishedStep
    | 5 => exact eoedSendStep
    | 6 => exact finSendStep
    | n + 7 =>
      have h := Step.tick (w := earlyCodec) (k := keyedCrypto) (cfg := earlyClientConfig)
        eClientConnected 0 (by rw [eClientConnectedIs.2.1]; decide)
      rwa [tick_idle eClientConnected _ eClientConnectedIs.1] at h

#print axioms earlyFlightRun

/-! ## What the run shows -/

/-- The first four steps are `earlyClientRun`'s, and step 4 reads the very
record `earlyClientRun` reads at its step 5. -/
theorem earlyFlightRun_shares :
    (∀ i < 4, earlyFlightRun.states i = earlyClientRun.states i ∧
      earlyFlightRun.inputs i = earlyClientRun.inputs i ∧
      earlyFlightRun.effects i = earlyClientRun.effects i) ∧
    earlyFlightRun.states 4 = earlyClientRun.states 4 ∧
    earlyFlightRun.inputs 4 = earlyClientRun.inputs 5 := by
  refine ⟨fun i lt => ?_, rfl, ?_⟩
  · match i, lt with
    | 0, _ | 1, _ | 2, _ | 3, _ => exact ⟨rfl, rfl, rfl⟩
  · simp [earlyFlightRun, earlyClientRun, efInputs, cInputs, eServerFinRecord_eq]

/-- The client's two records, by key and sequence: EndOfEarlyData under the
client early traffic key at sequence 1 (sections 4.5 and 5.3, after the one
early application record at sequence 0), and the Finished under the client
handshake traffic key at sequence 0 (sections 4.4.4 and 7.1). Both are on the
wire in that order, and the early key is gone after EndOfEarlyData. -/
theorem earlyFlightRun_keys :
    recordTraffic earlyClientConfig (earlyFlightRun.states 5) 22 = ⟨.early, earlySecretValue, 1⟩ ∧
    earlyFlightRun.effects 5 = .wire (recordBytes eoedSent) ::
      (compatibilityEffects earlyCodec earlyClientConfig eClientFinished [.endOfEarlyData] ++
        messageEffects earlyCodec keyedCrypto earlyClientConfig eClientFinished .client
          .endOfEarlyData) ∧
    (earlyFlightRun.states 6).earlyWrite = none ∧
    recordTraffic earlyClientConfig (earlyFlightRun.states 6) 22 =
      ⟨.handshake, handshakeSecretValue, 0⟩ ∧
    earlyFlightRun.effects 6 = .wire (recordBytes finSent) ::
      (compatibilityEffects earlyCodec earlyClientConfig eClientEnded [.finished finishedBytes] ++
        messageEffects earlyCodec keyedCrypto earlyClientConfig eClientEnded .client
          (.finished finishedBytes)) ∧
    (earlyFlightRun.states 7).phase = .connected ∧
    (earlyFlightRun.states 7).clientFinished = true :=
  ⟨eClientFinished_eoedKey, rfl, eClientEndedIs.2.2.2.2.2.2.2.1, eClientEnded_finKey, rfl,
    eClientConnectedIs.2.2.2.2.1, eClientConnectedIs.2.2.2.1⟩

/-- The two wires are the records `earlyRun` reads at its steps 5 and 6:
the server opens EndOfEarlyData under its early read key at sequence 1 and
the Finished under its client handshake read key at sequence 0. The two
endpoints' keys agree by value. -/
theorem earlyFlightRun_peer :
    eoedSent = eoedRecord ∧ finSent = clientFinRecord ∧
    earlyRun.inputs 5 = .record (recordBytes eoedSent) ∧
    earlyRun.inputs 6 = .record (recordBytes finSent) := by
  have eoed : eoedSent = eoedRecord := by
    have fields := eData_fields earlySecretValue eFinished_keys.1
    have ⟨_, _, _, _, _, _, _, _, _, _, _, accepted, ended, _⟩ := eFinishedIs
    have traffic : readTraffic earlyConfig eData = ⟨.early, earlySecretValue, 1⟩ := by
      rw [fields]; simp [accepted, ended, serverConfig]
    have client : eClientFinished.earlyHash = eData.earlyHash := by
      rw [eClientFinishedIs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fields]
      simp +decide [eFinished, eExtended, eAnswered, eHeard, cSh, cData, cHello, cStart,
        commitMessage, applyMessage, installHandshake, installEarly, earlyPsk, bumpWrite,
        append, config, pskByIdentity]
    simp only [eoedSent, eoedRecord, sealedUnder, keyBytes, nonce, traffic, client, ↓reduceIte]
  have fin : finSent = clientFinRecord := by
    obtain ⟨s, early⟩ := eFinished_earlyRead
    have ⟨_, _, _, _, _, hash, _, ended, _, _, read, _⟩ := eEnded_fields s early
    have traffic : readTraffic earlyConfig eEnded = ⟨.handshake, handshakeSecretValue, 0⟩ := by
      simp [ended, read, eFinished_keys.2, serverConfig]
    have same : eClientEnded.hash = eEnded.hash := by
      rw [eClientEndedIs.2.2.2.2.2.2.2.2.2.1, hash]
    simp only [finSent, clientFinRecord, sealedUnder, keyBytes, nonce, traffic, same, reduceCtorEq,
      ↓reduceIte]
  exact ⟨eoed, fin, by rw [eoed]; rfl, by rw [fin]; rfl⟩


/-! ## The client window on this run -/

theorem efEffects_fit : ∀ i < 5,
    (earlyFlightRun.effects i).length ≤ earlyClientConfig.outputLimit := by
  intro i lt
  match i, lt with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
    simp [earlyFlightRun, efEffects, cEffectsAt, cHelloEffects, cShEffects, cEeEffects,
      eClientFinishedEffects, messageEffects, compatibilityEffects, config]

/-- `eClientFinished` (`earlyFlightRun.states 5`) is reachable. -/
theorem eClientFinished_reachable :
    Reachable earlyCodec keyedCrypto earlyClientConfig ⟨eClientFinished, []⟩ :=
  Run.reachable_of_fits earlyFlightRun 5 efEffects_fit

theorem eClientFinished_owes : ClientOwes earlyClientConfig eClientFinished := by
  obtain ⟨failed, closed, canceled, _, _, _, _, _, _, _, _, _, _, _, _, _, server, client, _⟩ :=
    eClientFinishedIs
  exact ⟨rfl, server, client, failed, closed, canceled⟩

/-- Finding 2 on a run: at `eClientFinished` early data is accepted and not
ended, so any flight sent before EndOfEarlyData leaves the client's
Finished owed (`Step.sendFlight_eoed_owed`; section 4.5). -/
theorem eClientFinished_flight_owed {messages : List Body} {d : State} {effects : List Effect}
    (step : Step earlyCodec keyedCrypto earlyClientConfig eClientFinished (.sendFlight messages)
      d effects) : d.clientFinished = false :=
  Step.sendFlight_eoed_owed rfl eClientFinishedIs.2.2.2.2.1 eClientFinishedIs.2.2.2.2.2.1
    eClientFinishedIs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 step

/-- The explicit path from `⟨eClientFinished, []⟩`: EndOfEarlyData, its
effects drained, the Finished, its effects drained (steps 5 and 6). -/
def efActions : List Action :=
  .input (.send .endOfEarlyData) :: List.replicate eClientEndedEffects.length .drain ++
    .input (.sendFlight [.finished finishedBytes]) ::
      List.replicate eClientConnectedEffects.length .drain

def efObservations : List Observation :=
  .silent :: eClientEndedEffects.map (fun e => .output (some e)) ++
    .silent :: eClientConnectedEffects.map (fun e => .output (some e))

theorem eClientFinished_path :
    Path earlyCodec keyedCrypto earlyClientConfig ⟨eClientFinished, []⟩ efActions efObservations
      ⟨eClientConnected, []⟩ := by
  have endedFailed : eClientEnded.failed = false := eClientEndedIs.1
  have connectedFailed : eClientConnected.failed = false := eClientConnectedIs.2.2.1
  have eoed := Transition.input eClientFinished eClientEnded [] eClientEndedEffects _ eoedSendStep
    (by
      rw [endedFailed]
      simp [eClientEndedEffects, messageEffects, compatibilityEffects, earlyClientConfig, config])
  have fin := Transition.input eClientEnded eClientConnected [] eClientConnectedEffects _ finSendStep
    (by
      rw [connectedFailed]
      simp [eClientConnectedEffects, messageEffects, compatibilityEffects, earlyClientConfig,
        config]
      split <;> simp)
  rw [endedFailed, eClientFinishedIs.1] at eoed
  rw [connectedFailed, endedFailed] at fin
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append] at eoed fin
  exact (Path.cons eoed (Path.drain _ _ _ _ _)).append
    (Path.cons fin (Path.drain _ _ _ _ _))

/-- The path's facts: only own actions, EndOfEarlyData then the one-message
flight, and the client ends connected with its Finished sent, nothing
failed, queued or held. -/
theorem eClientFinished_path_facts :
    (∀ a ∈ efActions, Own a) ∧
      sends efActions = [.send .endOfEarlyData, .sendFlight [.finished finishedBytes]] ∧
      ClientFlight [.finished finishedBytes] ∧
      eClientConnected.failed = false ∧ eClientConnected.clientFinished = true ∧
      eClientConnected.outgoing = [] := by
  refine ⟨?_, ?_, trivial, eClientConnectedIs.2.2.1, eClientConnectedIs.2.2.2.1, ?_⟩
  · intro a member
    simp only [efActions, List.mem_cons, List.mem_append, List.mem_replicate] at member
    rcases member with (rfl | ⟨_, rfl⟩) | (rfl | ⟨_, rfl⟩)
    · exact Own.send _
    · exact Own.drain
    · exact Own.sendFlight _
    · exact Own.drain
  · simp [sends, efActions, List.filterMap_append]
  · simp [eClientConnected, eClientPlanned, sentFlight, commitMessage, applyMessage, append,
      setTraffic, eClientEndedIs.2.2.2.1, eClientEndedIs.2.2.2.2.1, config]

/-- `client_flight_enabled` at `eClientFinished`: the general theorem's
hypotheses hold on this run, with EndOfEarlyData first. -/
theorem eClientFinished_flight_enabled :
    ∃ actions observations e' flight,
      Path earlyCodec keyedCrypto earlyClientConfig ⟨eClientFinished, []⟩ actions observations e' ∧
      (∀ a ∈ actions, Own a) ∧ ClientFlight flight ∧
      sends actions = [.send .endOfEarlyData] ++ [.sendFlight flight] ∧
      e'.connection.failed = false ∧ e'.connection.clientFinished = true ∧
      e'.connection.outgoing = [] ∧ e'.output = [] := by
  obtain ⟨actions, observations, e', flight, path, owned, shape, sent, rest⟩ :=
    client_flight_enabled earlyClientSupported eClientFinished_reachable eClientFinished_owes
  have early : (eClientFinished.earlyAccepted = true ∧ eClientFinished.earlyEnded = false) :=
    ⟨eClientFinishedIs.2.2.2.2.2.1, eClientFinishedIs.2.2.2.2.2.2.1⟩
  simp only [early, and_self, ↓reduceIte] at sent
  exact ⟨actions, observations, e', flight, path, owned, shape, sent, rest⟩

#print axioms eServerFinRecord_eq
#print axioms earlyFlightRun_shares
#print axioms earlyFlightRun_keys
#print axioms earlyFlightRun_peer
#print axioms eClientFinished_reachable
#print axioms eClientFinished_flight_owed
#print axioms eClientFinished_path
#print axioms eClientFinished_path_facts
#print axioms eClientFinished_flight_enabled

end

end HandshakeExample

end TlsEngine
