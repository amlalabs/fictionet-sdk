import TlsEarlyRefusalExample
import TlsReadAdmission

/-! # Decisions 11 and 18: early data waits for EncryptedExtensions

RFC 8446 section 4.2.10 gives a server two ways to skip rejected early data,
and its reply and EncryptedExtensions say which applies, or that early data
is accepted. A server that holds a ClientHello and has not sent its
EncryptedExtensions reads no record (`OwesFlight`).

`skipRun` is a server with a 64-octet skip budget (`skipConfig`, otherwise
`earlyConfig`) that receives `zeroRttHello` (step 0), sends its ServerHello
(step 1) and an EncryptedExtensions that refuses early data (step 2), and
then reads the client's early application record `earlyDataRecord`, sealed
under the client early traffic key at sequence 0 (step 3). The record is
tried under the client handshake traffic key, fails, and is skipped. Before
the ServerHello and between the ServerHello and the EncryptedExtensions the
same record has no step at all: it waits in the transport
(`skipRun_waits_then_skips`). On `earlyRun`, where the EncryptedExtensions
accepts, the record waits after the ServerHello in the same way and is then
read under the early key at sequence 0 (`earlyRun_waits_then_reads`). -/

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
    (by rfl) (by rfl) (by simp [ReadsRecords, OwesFlight, serverConfig, serverStart]) (by decide +kernel) record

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

/-! ## Step 2: the refusing EncryptedExtensions -/

/-- The server after its ServerHello, besides `eAnsweredIs`: it reads, holds
no sealed record, has not ended the skip window, holds a ServerHello and no
ticket. -/
theorem eAnswered_reads : eAnswered.readClosed = false ∧ eAnswered.outgoing = [] ∧
    eAnswered.earlySkipEnded = false ∧ eAnswered.serverHello.isSome = true ∧
    eAnswered.tickets = [] := by
  simp +decide [eAnswered, eHeard, commitMessage, applyMessage, installEarly, earlyPsk,
    installHandshake, serverStart, serverConfig, config, append, pskByIdentity]

/-- The refusing EncryptedExtensions (no early_data extension), the first
record under the server handshake key. -/
def refuseWire : Bytes :=
  recordBytes ⟨23, 0x0303, keyedSeal
    (keyBytes earlyCodec keyedCrypto eAnswered eAnswered.write earlyInfo)
    (nonce earlyCodec keyedCrypto eAnswered eAnswered.write earlyInfo)
    (inner 22 (encode (.encryptedExtensions [])) 0)⟩

/-- The server after refusing early data. -/
def eRefused : State :=
  commitMessage earlyCodec keyedCrypto skipConfig (bumpWrite skipConfig eAnswered 22) .server
    (.encryptedExtensions []) .serverAuth

def refuseEffects : List Effect :=
  [.wire refuseWire] ++
    compatibilityEffects earlyCodec skipConfig eAnswered [.encryptedExtensions []] ++
    messageEffects earlyCodec keyedCrypto skipConfig eAnswered .server (.encryptedExtensions [])

/-- Step 2: RFC 8446 section 4.2.10, the server refuses early data: its
EncryptedExtensions has no early_data extension. -/
theorem refuseStep :
    Step earlyCodec keyedCrypto skipConfig eAnswered (.send (.encryptedExtensions [])) eRefused
      refuseEffects := by
  obtain ⟨failed, closed, canceled, phase, hello, suite, _, psk, epoch, sequence, early, now,
    _, _, _, _, _, _, _, _⟩ := eAnsweredIs
  have record : SendRecord earlyCodec keyedCrypto skipConfig eAnswered 22
      (encode (.encryptedExtensions [])) (bumpWrite skipConfig eAnswered 22) refuseWire := by
    apply SendRecord.encrypted (padding := 0) (info := earlyInfo)
    all_goals simp +decide [SendContentOk, epoch, sequence, suite]
  have chunk : SendChunks earlyCodec keyedCrypto skipConfig eAnswered
      (encode (.encryptedExtensions [])) (bumpWrite skipConfig eAnswered 22) [.wire refuseWire] := by
    simpa only [List.append_nil] using
      SendChunks.more eAnswered _ _ (encode (.encryptedExtensions [])) []
        refuseWire [] (by decide +kernel) record (SendChunks.done _)
  exact Step.send eAnswered _ (.encryptedExtensions []) .serverAuth _ failed closed canceled
    (by simp [phase, serverConfig, config])
    (by simp +decide [eeChecks, hello, now, serverConfig, config])
    (by simp +decide [hello, serverConfig, config])
    (by simp +decide [Codec.encodable, Tls.Body.syn, Tls.encryptedExtensionsG, Tls.extsG,
      Tls.listVec, Tls.Bound.Holds, Tls.vec])
    chunk chunk.one_record eAnswered_reads.2.1 _ _ (Emit.all _ _)

/-- The server after refusing: it reads under the same handshake key as
after its ServerHello, has not accepted early data, and holds nothing. -/
theorem eRefusedIs : eRefused.failed = false ∧ eRefused.readClosed = false ∧
    eRefused.outgoing = [] ∧ eRefused.phase = .serverAuth ∧ eRefused.writeClosed = false ∧
    eRefused.earlyOffered = true ∧ eRefused.earlyAccepted = false ∧
    eRefused.clientFinished = false ∧ eRefused.earlySkipEnded = false ∧
    eRefused.serverHello.isSome = true ∧ eRefused.earlySkipped = 0 ∧ eRefused.tickets = [] ∧
    eRefused.nowMs = 0 ∧ eRefused.suite = eAnswered.suite ∧ eRefused.read = eAnswered.read ∧
    eRefused.hash = eAnswered.hash ∧ eRefused.earlyHash = eAnswered.earlyHash := by
  simp +decide [eRefused, eAnswered, eHeard, commitMessage, applyMessage, installEarly, earlyPsk,
    installHandshake, serverStart, serverConfig, config, append, pskByIdentity, bumpWrite, bump]

/-! ## Step 3: the early record, tried under the handshake key and skipped -/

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
    ∀ info, keyedCrypto.suite eRefused.suite = some info →
      keyedCrypto.aeadOpen eRefused.suite (keyBytes earlyCodec keyedCrypto eRefused eRefused.read info)
        (nonce earlyCodec keyedCrypto eRefused eRefused.read info)
        (earlyCodec.header earlyDataRecord.ctype earlyDataRecord.legacyRecordVersion
          earlyDataRecord.fragment.length) earlyDataRecord.fragment = none := by
  intro info found
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, suite, read, hash, earlyHash⟩ := eRefusedIs
  have keys : keyBytes earlyCodec keyedCrypto eRefused eRefused.read info =
      keyBytes earlyCodec keyedCrypto eAnswered eAnswered.read info := by
    simp only [keyBytes, read, hash, earlyHash]
  have nonces : nonce earlyCodec keyedCrypto eRefused eRefused.read info =
      nonce earlyCodec keyedCrypto eAnswered eAnswered.read info := by
    simp only [nonce, read, hash, earlyHash]
  rw [keys, nonces, suite]
  rw [suite, eAnsweredIs.2.2.2.2.2.1] at found
  simp only [keyedCrypto, Tls.suiteHash] at found
  cases found
  exact keyedOpen_other _ early_not_handshake

theorem earlyDataRecord_skippable : Skippable skipConfig eRefused earlyDataRecord := by
  obtain ⟨_, _, _, _, _, offered, declined, client, open_, hello, _⟩ := eRefusedIs
  exact ⟨by simp [serverConfig], offered, declined, client, open_, rfl, Or.inr hello⟩

/-- The server once the early record is skipped. -/
def eSkipped : State :=
  { eRefused with earlySkipped := eRefused.earlySkipped + earlyDataRecord.fragment.length }

theorem earlyDataRecord_fits :
    eRefused.earlySkipped + earlyDataRecord.fragment.length ≤ skipConfig.earlySkipLimit := by
  rw [eRefusedIs.2.2.2.2.2.2.2.2.2.2.1]
  simp [earlyDataRecord, sealedUnder, keyedSeal_length, inner, earlyBytes, tagLength]

/-- Decision 18: after its refusing EncryptedExtensions the server owes no
flight and reads. -/
theorem eRefused_reads : ReadsRecords skipConfig eRefused := by
  obtain ⟨_, _, outgoing, phase, _⟩ := eRefusedIs
  refine ⟨fun owes => ?_, outgoing⟩
  rcases owes.2 with ⟨side, _⟩ | ⟨_, early | late⟩
  · simp [serverConfig] at side
  · rw [phase] at early; cases early
  · rw [phase] at late; cases late

theorem skipStep :
    Step earlyCodec keyedCrypto skipConfig eRefused (.record (recordBytes earlyDataRecord))
      eSkipped [] := by
  obtain ⟨failed, closed, _⟩ := eRefusedIs
  exact Step.receive eRefused _ _ earlyDataRecord _ failed closed eRefused_reads
    (decodeRecord_complete _ earlyDataRecord_short)
    (ReceiveRecord.skip eRefused earlyDataRecord earlyDataRecord_skippable earlyDataRecord_short
      (Or.inr ⟨by rw [eRefusedIs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, eAnswered_keys.2]; simp, earlyDataRecord_trial⟩)
      earlyDataRecord_fits)

/-- Every step of the server after its refusing EncryptedExtensions on the
early record is the skip: no alert, no delivery, the state only counts the
octets. -/
theorem skipStep_unique {d : State} {effects : List Effect}
    (step : Step earlyCodec keyedCrypto skipConfig eRefused
      (.record (recordBytes earlyDataRecord)) d effects) :
    d = eSkipped ∧ effects = [] := by
  obtain ⟨failed, closed, _, _, _, _, _, _, _, _, _, _, _, suite, read, _⟩ := eRefusedIs
  have decoded := decodeRecord_complete _ earlyDataRecord_short
  have keyed := eAnswered_keys.2
  cases step with
  | receive _ _ _ r _ _ _ dec record =>
    rw [show recordBytes earlyDataRecord = Tls.tlsPlaintextG.enc earlyDataRecord from rfl,
      decoded] at dec
    cases dec
    exact ReceiveRecord.skipped_of_trial earlyDataRecord_skippable earlyDataRecord_short
      (info := earlyInfo) (by rw [suite, eAnsweredIs.2.2.2.2.2.1]; rfl) (by rw [read, keyed]; simp)
      (by rw [read, keyed]; simp)
      (earlyDataRecord_trial earlyInfo (by rw [suite, eAnsweredIs.2.2.2.2.2.1]; rfl))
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
  | 0 => serverStart | 1 => eHeard | 2 => eAnswered | 3 => eRefused | _ => eSkipped

def skipInputs : Nat → Input
  | 0 => .record (recordBytes earlyRecord)
  | 1 => .send (.serverHello pskReply)
  | 2 => .send (.encryptedExtensions [])
  | 3 => .record (recordBytes earlyDataRecord)
  | _ => .tick 0

def skipEffectsAt : Nat → List Effect
  | 0 => skipReceiveEffects | 1 => skipReplyEffects | 2 => refuseEffects | _ => []

theorem eSkipped_idle : eSkipped.failed = false ∧ eSkipped.nowMs = 0 ∧ eSkipped.tickets = [] :=
  ⟨eRefusedIs.1, eRefusedIs.2.2.2.2.2.2.2.2.2.2.2.2.1, eRefusedIs.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- RFC 8446 section 4.2.10: a server answers `zeroRttHello` with a
ServerHello and an EncryptedExtensions that refuses early data, and skips
the client's early record by a failed trial under the client handshake
traffic key. -/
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
    | 2 => exact refuseStep
    | 3 => exact skipStep
    | n + 4 =>
      have h := Step.tick (w := earlyCodec) (k := keyedCrypto) (cfg := skipConfig) eSkipped 0
        (by rw [eSkipped_idle.2.1]; decide)
      rwa [tick_idle eSkipped _ eSkipped_idle.2.2] at h

/-- Decisions 11 and 18. Before its reply (`skipRun.states 1`, phase
`.answerHello`) and after its ServerHello but before its EncryptedExtensions
(`skipRun.states 2`) the server has no step on the early record: it stays
in the transport. After the refusing EncryptedExtensions (`skipRun.states
3`) it reads under the client handshake traffic key at sequence 0, the
record does not open there, and its only step skips it, with no effect. -/
theorem skipRun_waits_then_skips :
    (skipRun.states 1).phase = .answerHello ∧
    (∀ d effects, ¬ Step earlyCodec keyedCrypto skipConfig (skipRun.states 1)
      (.record (recordBytes earlyDataRecord)) d effects) ∧
    (skipRun.states 2).phase = .encryptedExtensions ∧
    (∀ d effects, ¬ Step earlyCodec keyedCrypto skipConfig (skipRun.states 2)
      (.record (recordBytes earlyDataRecord)) d effects) ∧
    skipRun.inputs 2 = .send (.encryptedExtensions []) ∧
    (skipRun.states 3).earlyAccepted = false ∧
    skipRun.inputs 3 = .record (recordBytes earlyDataRecord) ∧
    readTraffic skipConfig (skipRun.states 3) = ⟨.handshake, handshakeSecretValue, 0⟩ ∧
    (∀ info, keyedCrypto.suite (skipRun.states 3).suite = some info →
      keyedCrypto.aeadOpen (skipRun.states 3).suite
        (keyBytes earlyCodec keyedCrypto (skipRun.states 3) (skipRun.states 3).read info)
        (nonce earlyCodec keyedCrypto (skipRun.states 3) (skipRun.states 3).read info)
        (earlyCodec.header earlyDataRecord.ctype earlyDataRecord.legacyRecordVersion
          earlyDataRecord.fragment.length) earlyDataRecord.fragment = none) ∧
    skipRun.states 4 = { skipRun.states 3 with
      earlySkipped := (skipRun.states 3).earlySkipped + earlyDataRecord.fragment.length } ∧
    skipRun.effects 3 = [] ∧
    (∀ d effects, Step earlyCodec keyedCrypto skipConfig (skipRun.states 3)
      (.record (recordBytes earlyDataRecord)) d effects → d = skipRun.states 4 ∧ effects = []) := by
  obtain ⟨_, _, _, _, _, _, declined, _, _, _, _, _, _, _, read, _⟩ := eRefusedIs
  refine ⟨eHeardIs.2.2.2.1, fun d effects => ?_, eAnsweredIs.2.2.2.1, fun d effects => ?_, rfl,
    declined, rfl, ?_, earlyDataRecord_trial, rfl, rfl, fun d effects step => skipStep_unique step⟩
  · show ¬ Step earlyCodec keyedCrypto skipConfig eHeard _ d effects
    exact owesFlight_no_read ⟨eHeardIs.2.1, Or.inr ⟨by simp [serverConfig], Or.inl eHeardIs.2.2.2.1⟩⟩
      eHeardIs.1
      (by simp [eHeard, commitMessage, applyMessage, installEarly, earlyPsk, serverStart,
        serverConfig, config, append, pskByIdentity])
  · show ¬ Step earlyCodec keyedCrypto skipConfig eAnswered _ d effects
    exact owesFlight_no_read
      ⟨eAnsweredIs.2.1, Or.inr ⟨by simp [serverConfig], Or.inr eAnsweredIs.2.2.2.1⟩⟩
      eAnsweredIs.1 eAnswered_reads.1
  · show readTraffic skipConfig eRefused = _
    simp [readTraffic, declined, read, eAnswered_keys.2]

/-! ## After an accepting EncryptedExtensions: the early key at sequence 0 -/

open Classical in
/-- Decision 18, the accepting side, on `earlyRun`. After its ServerHello
(`earlyRun.states 2`) the server has no step on the client's early record.
After its accepting EncryptedExtensions and its Finished (`earlyRun.states
4`) it reads the record under the client early traffic key at sequence 0
and delivers it as early data. -/
theorem earlyRun_waits_then_reads :
    (earlyRun.states 2).phase = .encryptedExtensions ∧
    (∀ d effects, ¬ Step earlyCodec keyedCrypto earlyConfig (earlyRun.states 2)
      (.record (recordBytes earlyDataRecord)) d effects) ∧
    earlyRun.inputs 2 = .send (.encryptedExtensions acceptingExtensions) ∧
    (earlyRun.states 4).earlyAccepted = true ∧
    earlyRun.inputs 4 = .record (recordBytes earlyDataRecord) ∧
    readTraffic earlyConfig (earlyRun.states 4) = ⟨.early, earlySecretValue, 0⟩ ∧
    Step earlyCodec keyedCrypto earlyConfig (earlyRun.states 4)
      (.record (recordBytes earlyDataRecord)) (earlyRun.states 5)
      [.application earlyBytes (decide (earlyAllowed earlyConfig eDataRead false))] := by
  refine ⟨eAnsweredIs.2.2.2.1, fun d effects => ?_, rfl, eFinishedIs.2.2.2.2.2.2.2.2.2.2.2.1, rfl,
    eFinished_readTraffic, eDataStep⟩
  show ¬ Step earlyCodec keyedCrypto earlyConfig eAnswered _ d effects
  exact owesFlight_no_read
    ⟨eAnsweredIs.2.1, Or.inr ⟨by simp [serverConfig], Or.inr eAnsweredIs.2.2.2.1⟩⟩
    eAnsweredIs.1 eAnswered_reads.1

#print axioms skipRun
#print axioms skipRun_waits_then_skips
#print axioms earlyRun_waits_then_reads

end

end HandshakeExample

end TlsEngine
