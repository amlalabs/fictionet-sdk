import TlsEarlyRefusalExample
import TlsReadAdmission

/-! # Decision 11: early data waits for the reply, then the reply's rule skips it

RFC 8446 section 4.2.10 gives a server two ways to skip rejected early data,
and the reply names which one applies: after a ServerHello the server tries
the handshake traffic key and discards the records that fail. A server that
holds a ClientHello and has not answered reads no record (`ReadsRecords`).

`skipRun` is a server with a 64-octet skip budget (`skipConfig`, otherwise
`earlyConfig`) that receives `zeroRttHello` (step 0), sends its ServerHello
(step 1), and then reads the client's early application record
`earlyDataRecord`, sealed under the client early traffic key at sequence 0
(step 2). It has not accepted early data (no EncryptedExtensions is sent),
so the record is tried under the client handshake traffic key, fails, and
is skipped. At `skipRun.states 1`, before the ServerHello, the same record
has no step at all: it waits in the transport (`skipRun_waits_then_skips`). -/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

attribute [local simp] earlyCodec earlyExtension earlyMessage earlyConfig earlyPskEntry zeroRttHello
  acceptingExtensions keyedCrypto keyedInfo earlyInfo
attribute [local simp] pskCodec pskExtension pskConfig externalPsk offered offeredBytes
  ticketCodec ticketExtension ticketMessage pskReply
attribute [local simp] crypto info Tls.ClientHello.exts Tls.ServerHello.exts retryCodec
  retryExtension extension findExt Has ExtIs grouped modes helloOf Tls.HashAlg.length
  Tls.suiteHash Side.peer recordTraffic writeTraffic readTraffic trafficSuite
attribute [local simp] placeVersions placeGroups placeSchemes placeShares placeCertificateTypes
  placeVersion placeShare placeCertificateType placeOffered placeModes placeSelected placeEmpty42
attribute [local simp] goodNil goodCons handshakeChecks messageChecks quicChecks Tls.QuicExt helloChecks
  commonHelloChecks ServerChecks extChecks extTypes placements interpreted Responses nextPhase
  SenderChecks selectedIndex selectedShare selectedPsk selectedIdentity SelectedBinder
  recordChecks contentChecks boundaryMessage

/-- `earlyConfig` with a skip budget of 64 octets (section 4.2.10: the
server skips "up to the configured max_early_data_size"). -/
def skipConfig : Config := { earlyConfig with earlySkipLimit := 64 }

attribute [local simp] skipConfig

theorem skipSupported : Supported earlyCodec keyedCrypto skipConfig := earlySupported

/-- Receiving the ClientHello and sending the ServerHello do not read the
skip budget: the states are `earlyRun`'s. -/
theorem skip_heard :
    commitMessage earlyCodec keyedCrypto skipConfig serverStart .client
      (.clientHello zeroRttHello) .answerHello =
    commitMessage earlyCodec keyedCrypto earlyConfig serverStart .client
      (.clientHello zeroRttHello) .answerHello := rfl

theorem skip_answered :
    commitMessage earlyCodec keyedCrypto skipConfig eHeard .server (.serverHello pskReply)
      .encryptedExtensions = eAnswered := rfl

/-! ## Steps 0 and 1: the ClientHello and the ServerHello -/

def skipReceiveEffects : List Effect :=
  messageEffects earlyCodec keyedCrypto skipConfig serverStart .client (.clientHello zeroRttHello) ++ []

theorem skipReceiveStep :
    Step earlyCodec keyedCrypto skipConfig serverStart (.record (recordBytes earlyRecord)) eHeard
      skipReceiveEffects := by
  have accept := ReceiveHandshake.accept (w := earlyCodec) (k := keyedCrypto) (cfg := skipConfig)
    serverStart (.clientHello zeroRttHello) [] .answerHello
    (by simp [serverStart, serverConfig, config])
    (by simp +decide [serverStart, serverConfig, config]) (by simp)
  have consume := Consume.message serverStart _ _ (encode (.clientHello zeroRttHello))
    (encode (.clientHello zeroRttHello)) [] (.clientHello zeroRttHello) _ [] 0
    zeroRttHelloWhole zeroRttHelloDecoded accept (Consume.empty _)
  have deliver := Deliver.handshake (w := earlyCodec) (k := keyedCrypto) (cfg := skipConfig)
    serverStart _ (encode (.clientHello zeroRttHello)) _ _ (by rfl)
    (by simp [contentChecks, encode, Tls.handshakeG, Tls.u8, serverStart]) consume
  have record := ReceiveRecord.plain (w := earlyCodec) (k := keyedCrypto) (cfg := skipConfig)
    serverStart _ earlyRecord _ (by decide +kernel) (by simp +decide)
    (by rfl) (by simpa [earlyRecord] using deliver)
  exact Step.receive serverStart _ (recordBytes earlyRecord) earlyRecord _
    (by rfl) (by rfl) (by simp [ReadsRecords, serverConfig, serverStart]) (by decide +kernel) record

theorem skipReplyChecks :
    Good (handshakeChecks earlyCodec keyedCrypto skipConfig eHeard .server
      (.serverHello pskReply)) ∧
    SenderChecks earlyCodec keyedCrypto skipConfig eHeard.nowMs eHeard .server
      (.serverHello pskReply) := by
  obtain ⟨_, _, _, _, hello, first, retry, _, shares, now, _⟩ := eHeardIs
  have b43 := pskReply_bodies.1
  have b41 := pskReply_bodies.2
  simp +decide [hello, first, retry, shares, now, serverConfig, config,
    SentServerHello, pskByIdentity, binder, binderTranscript, finished]
  exact ⟨b43, b41⟩

def skipReplyEffects : List Effect :=
  [.wire eReplyWire] ++
    compatibilityEffects earlyCodec skipConfig eHeard [.serverHello pskReply] ++
    messageEffects earlyCodec keyedCrypto skipConfig eHeard .server (.serverHello pskReply)

theorem skipReplyStep :
    Step earlyCodec keyedCrypto skipConfig eHeard (.send (.serverHello pskReply)) eAnswered
      skipReplyEffects := by
  obtain ⟨failed, closed, canceled, _, _, _, _, _, _, _, epoch, _⟩ := eHeardIs
  have chunk : SendChunks earlyCodec keyedCrypto skipConfig eHeard
      (encode (.serverHello pskReply)) eHeard [.wire eReplyWire] := by
    simpa only [List.append_nil] using
      SendChunks.more eHeard eHeard eHeard (encode (.serverHello pskReply)) []
        eReplyWire [] (by decide +kernel)
        (SendRecord.plain (w := earlyCodec) eHeard 22 (encode (.serverHello pskReply))
          0x0303 (by simp [epoch, serverConfig, config]) (by decide) (by decide +kernel)
          (Or.inl rfl) (by simp [SendContentOk, encode, Tls.handshakeG, Tls.u8, Tls.be]))
        (SendChunks.done eHeard)
  exact Step.send eHeard eHeard (.serverHello pskReply) .encryptedExtensions _
    failed closed canceled (by simp +decide)
    skipReplyChecks.1 skipReplyChecks.2 pskReply_encodable' chunk chunk.one_record
    (by simp only [eHeard, commitMessage_outgoing]; rfl) _ _ (Emit.all _ _)

/-! ## Step 2: the early record, tried under the handshake key and skipped -/

/-- The server after its ServerHello, besides `eAnsweredIs`: it reads, holds
no sealed record, has not ended the skip window, holds a ServerHello and no
ticket. -/
theorem eAnswered_reads : eAnswered.readClosed = false ∧ eAnswered.outgoing = [] ∧
    eAnswered.earlySkipEnded = false ∧ eAnswered.serverHello.isSome = true ∧
    eAnswered.tickets = [] := by
  simp +decide [eAnswered, eHeard, commitMessage, applyMessage, installEarly, earlyPsk,
    installHandshake, serverStart, serverConfig, config, append, pskByIdentity]

/-- The early record is not sealed under the client handshake traffic key:
its tag is another (section 5.2). -/
theorem early_not_handshake :
    tag (keyBytes earlyCodec keyedCrypto eFinished (readTraffic earlyConfig eFinished) earlyInfo)
        (nonce earlyCodec keyedCrypto eFinished (readTraffic earlyConfig eFinished) earlyInfo) ≠
      tag (keyBytes earlyCodec keyedCrypto eAnswered eAnswered.read earlyInfo)
        (nonce earlyCodec keyedCrypto eAnswered eAnswered.read earlyInfo) := by
  rw [eFinished_readTraffic, eAnswered_keys.2]
  simp only [keyBytes, nonce, keyed_expandLabel]
  decide +kernel

theorem earlyDataRecord_short : earlyDataRecord.fragment.length ≤ 16640 := by
  simp [earlyDataRecord, sealedUnder, keyedSeal_length, inner, earlyBytes, tagLength]

/-- The trial decryption under the handshake read key fails. -/
theorem earlyDataRecord_trial :
    ∀ info, keyedCrypto.suite eAnswered.suite = some info →
      keyedCrypto.aeadOpen eAnswered.suite (keyBytes earlyCodec keyedCrypto eAnswered eAnswered.read info)
        (nonce earlyCodec keyedCrypto eAnswered eAnswered.read info)
        (earlyCodec.header earlyDataRecord.ctype earlyDataRecord.legacyRecordVersion
          earlyDataRecord.fragment.length) earlyDataRecord.fragment = none := by
  intro info found
  have suite := eAnsweredIs.2.2.2.2.2.1
  rw [suite] at found
  simp only [keyedCrypto, Tls.suiteHash] at found
  cases found
  exact keyedOpen_other _ early_not_handshake

theorem earlyDataRecord_skippable : Skippable skipConfig eAnswered earlyDataRecord := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, offered, _, _, _, client, _, _, _, _, declined, _⟩ :=
    eAnsweredIs
  exact ⟨by simp [serverConfig], offered, declined, client, eAnswered_reads.2.2.1, rfl,
    Or.inr eAnswered_reads.2.2.2.1⟩

/-- The server once the early record is skipped. -/
def eSkipped : State :=
  { eAnswered with earlySkipped := eAnswered.earlySkipped + earlyDataRecord.fragment.length }

theorem earlyDataRecord_fits :
    eAnswered.earlySkipped + earlyDataRecord.fragment.length ≤ skipConfig.earlySkipLimit := by
  rw [eAnsweredIs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  simp [earlyDataRecord, sealedUnder, keyedSeal_length, inner, earlyBytes, tagLength]

theorem skipStep :
    Step earlyCodec keyedCrypto skipConfig eAnswered (.record (recordBytes earlyDataRecord))
      eSkipped [] := by
  obtain ⟨failed, _⟩ := eAnsweredIs
  obtain ⟨closed, outgoing, _⟩ := eAnswered_reads
  exact Step.receive eAnswered _ _ earlyDataRecord _ failed closed
    ⟨by simp [serverConfig], by simp [eAnsweredIs.2.2.2.1], outgoing⟩
    (decodeRecord_complete _ earlyDataRecord_short)
    (ReceiveRecord.skip eAnswered earlyDataRecord earlyDataRecord_skippable earlyDataRecord_short
      (Or.inr earlyDataRecord_trial) earlyDataRecord_fits)

/-- Every step of the server after its ServerHello on the early record is
the skip: no alert, no delivery, the state only counts the octets. -/
theorem skipStep_unique {d : State} {effects : List Effect}
    (step : Step earlyCodec keyedCrypto skipConfig eAnswered
      (.record (recordBytes earlyDataRecord)) d effects) :
    d = eSkipped ∧ effects = [] := by
  obtain ⟨failed, _⟩ := eAnsweredIs
  have closed := eAnswered_reads.1
  have decoded := decodeRecord_complete _ earlyDataRecord_short
  have read := eAnswered_keys.2
  cases step with
  | receive _ _ _ r _ _ _ dec record =>
    rw [show recordBytes earlyDataRecord = Tls.tlsPlaintextG.enc earlyDataRecord from rfl,
      decoded] at dec
    cases dec
    exact ReceiveRecord.skipped_of_trial earlyDataRecord_skippable earlyDataRecord_short
      (info := earlyInfo) (by rw [eAnsweredIs.2.2.2.2.2.1]; rfl) (by rw [read]; simp)
      (by rw [read]; simp) (earlyDataRecord_trial earlyInfo (by rw [eAnsweredIs.2.2.2.2.2.1]; rfl))
      earlyDataRecord_fits record
  | malformedRecord _ _ _ _ _ _ _ dec _ =>
    rw [show recordBytes earlyDataRecord = Tls.tlsPlaintextG.enc earlyDataRecord from rfl,
      decoded] at dec
    cases dec
  | ignored =>
    rename_i stopped
    rcases stopped with h | h
    · rw [failed] at h; cases h
    · rw [closed] at h; cases h

/-! ## The run -/

def skipStates : Nat → State
  | 0 => serverStart | 1 => eHeard | 2 => eAnswered | _ => eSkipped

def skipInputs : Nat → Input
  | 0 => .record (recordBytes earlyRecord)
  | 1 => .send (.serverHello pskReply)
  | 2 => .record (recordBytes earlyDataRecord)
  | _ => .tick 0

def skipEffectsAt : Nat → List Effect
  | 0 => skipReceiveEffects | 1 => skipReplyEffects | _ => []

theorem eSkipped_idle : eSkipped.failed = false ∧ eSkipped.nowMs = 0 ∧ eSkipped.tickets = [] :=
  ⟨eAnsweredIs.1, eAnsweredIs.2.2.2.2.2.2.2.2.2.2.2.1, eAnswered_reads.2.2.2.2⟩

/-- RFC 8446 section 4.2.10: a server that has refused nothing yet answers
`zeroRttHello` with a ServerHello and skips the client's early record by a
failed trial under the client handshake traffic key. -/
def skipRun : Run earlyCodec keyedCrypto skipConfig where
  states := skipStates
  inputs := skipInputs
  effects := skipEffectsAt
  supported := skipSupported
  initial := rfl
  step n := by
    match n with
    | 0 => exact skipReceiveStep
    | 1 => exact skipReplyStep
    | 2 => exact skipStep
    | n + 3 =>
      have h := Step.tick (w := earlyCodec) (k := keyedCrypto) (cfg := skipConfig) eSkipped 0
        (by rw [eSkipped_idle.2.1]; decide)
      rwa [tick_idle eSkipped _ eSkipped_idle.2.2] at h

/-- Decision 11's witness. Before its reply (`skipRun.states 1`, phase
`.answerHello`) the server has no step on the early record: it stays in the
transport. After the ServerHello (`skipRun.states 2`) it reads under the
client handshake traffic key at sequence 0, the record does not open there,
and its only step skips it, with no effect. -/
theorem skipRun_waits_then_skips :
    (skipRun.states 1).phase = .answerHello ∧
    (∀ d effects, ¬ Step earlyCodec keyedCrypto skipConfig (skipRun.states 1)
      (.record (recordBytes earlyDataRecord)) d effects) ∧
    skipRun.inputs 2 = .record (recordBytes earlyDataRecord) ∧
    readTraffic skipConfig (skipRun.states 2) = ⟨.handshake, handshakeSecretValue, 0⟩ ∧
    (∀ info, keyedCrypto.suite (skipRun.states 2).suite = some info →
      keyedCrypto.aeadOpen (skipRun.states 2).suite
        (keyBytes earlyCodec keyedCrypto (skipRun.states 2) (skipRun.states 2).read info)
        (nonce earlyCodec keyedCrypto (skipRun.states 2) (skipRun.states 2).read info)
        (earlyCodec.header earlyDataRecord.ctype earlyDataRecord.legacyRecordVersion
          earlyDataRecord.fragment.length) earlyDataRecord.fragment = none) ∧
    skipRun.states 3 = { skipRun.states 2 with
      earlySkipped := (skipRun.states 2).earlySkipped + earlyDataRecord.fragment.length } ∧
    skipRun.effects 2 = [] ∧
    (∀ d effects, Step earlyCodec keyedCrypto skipConfig (skipRun.states 2)
      (.record (recordBytes earlyDataRecord)) d effects → d = skipRun.states 3 ∧ effects = []) := by
  refine ⟨eHeardIs.2.2.2.1, fun d effects => ?_, rfl, ?_, earlyDataRecord_trial, rfl, rfl,
    fun d effects step => skipStep_unique step⟩
  · show ¬ Step earlyCodec keyedCrypto skipConfig eHeard _ d effects
    exact answerHello_no_read (by simp [serverConfig]) eHeardIs.2.2.2.1 eHeardIs.1
      (by simp [eHeard, commitMessage, applyMessage, installEarly, earlyPsk, serverStart,
        serverConfig, config, append, pskByIdentity])
  · have declined := eAnsweredIs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp [skipRun, skipStates, readTraffic, declined, eAnswered_keys.2]

#print axioms skipRun
#print axioms skipRun_waits_then_skips

end

end HandshakeExample

end TlsEngine
