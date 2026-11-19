import TlsKeyedCrypto
import TlsReceiveOpened
import TlsCompleteness

/-! # `earlyRun`: a server that accepts early data

RFC 8446 section 2.3, Figure 4, the server's side, over `keyedCrypto`
(whose AEAD opens a record only under the key and nonce it was sealed
with). The server holds an external PSK that allows early data:

- step 0: it receives `zeroRttHello` (pre_shared_key and early_data);
- steps 1 to 3: it sends the ServerHello, an EncryptedExtensions with
  early_data (section 4.2.10, accepted) and its Finished;
- step 4: it receives an application record under the client early
  traffic key at sequence 0 and delivers it as early data;
- step 5: it receives EndOfEarlyData under the early key at sequence 1
  (section 4.5);
- step 6: it receives the client's Finished under the client handshake
  traffic key at sequence 0 and is connected.

At `earlyRun.states 4` it refuses the alerts user_canceled (⟨1, 90⟩) and
a fatal handshake_failure (⟨2, 40⟩) protected under the
client handshake traffic key: section 4.2.10 ("if the server fails to
decrypt a 0-RTT record following an accepted "early_data" extension, it
MUST terminate the connection with a "bad_record_mac" alert") and
Appendix A.2 (the server reads under the early key until EndOfEarlyData).
-/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

@[local simp] theorem encode_eq_er (w : Codec) (m : Body) : w.encode m = encode m := rfl

/-- The suite of every record in the run. -/
def earlyInfo : SuiteInfo := keyedInfo .sha256

/-- `content` of type `kind` sealed under traffic `t` as state `c` holds
it, with no padding (RFC 8446 sections 5.2 and 5.3). -/
def sealedUnder (c : State) (t : Traffic) (kind : UInt8) (content : Bytes) : TLSPlaintext :=
  ⟨23, 0x0303, keyedSeal (keyBytes earlyCodec keyedCrypto c t earlyInfo)
    (nonce earlyCodec keyedCrypto c t earlyInfo) (inner kind content 0)⟩

/-! ## The states -/

def earlyRecord : TLSPlaintext := ⟨22, 0x0301, encode (.clientHello zeroRttHello)⟩

/-- The server after accepting `zeroRttHello`: it holds the client early
traffic key, at sequence 0. -/
def eHeard : State :=
  { commitMessage earlyCodec keyedCrypto earlyConfig serverStart .client (.clientHello zeroRttHello)
      .answerHello with incomingFragment := [] }

def eAnswered : State :=
  commitMessage earlyCodec keyedCrypto earlyConfig eHeard .server (.serverHello pskReply)
    .encryptedExtensions

def eExtended : State :=
  commitMessage earlyCodec keyedCrypto earlyConfig (bumpWrite earlyConfig eAnswered 22) .server
    (.encryptedExtensions acceptingExtensions) .serverAuth

def eFinished : State :=
  commitMessage earlyCodec keyedCrypto earlyConfig (bumpWrite earlyConfig eExtended 22) .server
    (.finished finishedBytes) .clientStart

/-- The early application data. -/
def earlyBytes : Bytes := [104, 105]

theorem placeEmpty42 : payloadPlace 42 .empty = .ch := rfl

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

theorem eHeardIs : eHeard.failed = false ∧ eHeard.writeClosed = false ∧
    eHeard.writeCanceled = false ∧ eHeard.phase = .answerHello ∧
    eHeard.hello = some zeroRttHello ∧ eHeard.firstHello = some zeroRttHello ∧
    eHeard.retry = none ∧ eHeard.randomCounter = 2 ∧ eHeard.localShares = [] ∧
    eHeard.nowMs = 0 ∧ eHeard.write.epoch = .plaintext ∧ eHeard.earlyOffered = true ∧
    eHeard.firstServerMessage = false ∧ eHeard.earlySkipped = 0 ∧
    (eHeard.earlyRead.map Traffic.epoch) = some .early ∧
    (eHeard.earlyRead.map Traffic.sequence) = some 0 := by
  simp +decide [eHeard, commitMessage, applyMessage, installEarly, earlyPsk, serverStart,
    serverConfig, config, append, pskByIdentity]

/-! ## The server's flight -/

theorem zeroRttHelloDecoded :
    earlyCodec.decode (encode (.clientHello zeroRttHello)) = .message (.clientHello zeroRttHello) [] := by
  simp only [earlyCodec, earlyMessage, ↓reduceIte]

theorem zeroRttHelloWhole :
    Frame (encode (.clientHello zeroRttHello)) (encode (.clientHello zeroRttHello)) [] := by
  have valid := (earlyFraming.1 _ _ [] zeroRttHelloDecoded).2
  exact ⟨by simp, by simpa using frameLength_encode earlyCodec _ valid.2 []⟩

def eReceiveEffects : List Effect :=
  messageEffects earlyCodec keyedCrypto earlyConfig serverStart .client (.clientHello zeroRttHello) ++ []

/-- Step 0: the server accepts `zeroRttHello` in a plaintext record. -/
theorem eReceiveStep :
    Step earlyCodec keyedCrypto earlyConfig serverStart (.record (recordBytes earlyRecord)) eHeard
      eReceiveEffects := by
  have accept := ReceiveHandshake.accept (w := earlyCodec) (k := keyedCrypto) (cfg := earlyConfig)
    serverStart (.clientHello zeroRttHello) [] .answerHello
    (by simp [serverStart, serverConfig, config])
    (by simp +decide [serverStart, serverConfig, config]) (by simp)
  have consume := Consume.message serverStart _ _ (encode (.clientHello zeroRttHello))
    (encode (.clientHello zeroRttHello)) [] (.clientHello zeroRttHello) _ [] 0
    zeroRttHelloWhole zeroRttHelloDecoded accept (Consume.empty _)
  have deliver := Deliver.handshake (w := earlyCodec) (k := keyedCrypto) (cfg := earlyConfig)
    serverStart _ (encode (.clientHello zeroRttHello)) _ _ (by rfl)
    (by simp [contentChecks, encode, Tls.handshakeG, Tls.u8, serverStart]) consume
  have record := ReceiveRecord.plain (w := earlyCodec) (k := keyedCrypto) (cfg := earlyConfig)
    serverStart _ earlyRecord _ (by decide +kernel) (by simp +decide)
    (by rfl) (by simpa [earlyRecord] using deliver)
  exact Step.receive serverStart _ (recordBytes earlyRecord) earlyRecord _
    (by rfl) (by rfl) (by simp [ReadsRecords, OwesFlight, serverConfig, serverStart]) (by decide +kernel) record

theorem eReplyChecks :
    Good (handshakeChecks earlyCodec keyedCrypto earlyConfig eHeard .server
      (.serverHello pskReply)) ∧
    SenderChecks earlyCodec keyedCrypto earlyConfig eHeard.nowMs eHeard .server
      (.serverHello pskReply) := by
  obtain ⟨_, _, _, _, hello, first, retry, _, shares, now, _⟩ := eHeardIs
  have b43 := pskReply_bodies.1
  have b41 := pskReply_bodies.2
  simp +decide [hello, first, retry, shares, now, serverConfig, config,
    SentServerHello, pskByIdentity, binder, binderTranscript, finished]
  exact ⟨b43, b41⟩

def eReplyWire : Bytes := recordBytes ⟨22, 0x0303, encode (.serverHello pskReply)⟩

def eReplyEffects : List Effect :=
  [.wire eReplyWire] ++
    compatibilityEffects earlyCodec earlyConfig eHeard [.serverHello pskReply] ++
    messageEffects earlyCodec keyedCrypto earlyConfig eHeard .server (.serverHello pskReply)

/-- Step 1: the ServerHello, selecting the PSK at index 0. -/
theorem eReplyStep :
    Step earlyCodec keyedCrypto earlyConfig eHeard (.send (.serverHello pskReply)) eAnswered
      eReplyEffects := by
  obtain ⟨failed, closed, canceled, _, _, _, _, _, _, _, epoch, _⟩ := eHeardIs
  have chunk : SendChunks earlyCodec keyedCrypto earlyConfig eHeard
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
    eReplyChecks.1 eReplyChecks.2 pskReply_encodable' chunk chunk.one_record
    (by simp only [eHeard, commitMessage_outgoing]; rfl) _ _ (Emit.all _ _)

theorem eAnsweredIs : eAnswered.failed = false ∧ eAnswered.writeClosed = false ∧
    eAnswered.writeCanceled = false ∧ eAnswered.phase = .encryptedExtensions ∧
    eAnswered.hello = some zeroRttHello ∧ eAnswered.suite = 0x1301 ∧
    eAnswered.hash = .sha256 ∧ eAnswered.selectedPsk = some 0 ∧
    eAnswered.write.epoch = .handshake ∧ eAnswered.write.sequence = 0 ∧
    eAnswered.earlyOffered = true ∧ eAnswered.nowMs = 0 ∧
    eAnswered.response = none ∧ eAnswered.initialRequest = none ∧
    eAnswered.clientFinished = false ∧ eAnswered.serverFinished = false ∧
    eAnswered.retry = none ∧ eAnswered.earlySkipped = 0 ∧
    eAnswered.psk = some { earlyPskEntry with secret := [] } ∧
    eAnswered.earlyAccepted = false ∧ eAnswered.earlyEnded = false ∧
    eAnswered.earlyRead.isSome := by
  simp +decide [eAnswered, eHeard, commitMessage, applyMessage, installEarly, earlyPsk,
    installHandshake, serverStart, serverConfig, config, append, pskByIdentity]

/-- RFC 8446 section 4.2.10: an EncryptedExtensions early_data body is empty. -/
theorem eeEarlyBody : Tls.ExtBodyValid .ee 42 [] := by
  unfold Tls.ExtBodyValid
  repeat (first | exact Or.inl ⟨rfl, Or.inr rfl, (), emptyParses⟩ | apply Or.inr)

/-- The accepting EncryptedExtensions, the first record under the server
handshake key. -/
def eExtensionsWire : Bytes :=
  recordBytes ⟨23, 0x0303, keyedSeal
    (keyBytes earlyCodec keyedCrypto eAnswered eAnswered.write earlyInfo)
    (nonce earlyCodec keyedCrypto eAnswered eAnswered.write earlyInfo)
    (inner 22 (encode (.encryptedExtensions acceptingExtensions)) 0)⟩

def eExtensionsEffects : List Effect :=
  [.wire eExtensionsWire] ++
    compatibilityEffects earlyCodec earlyConfig eAnswered [.encryptedExtensions acceptingExtensions] ++
    messageEffects earlyCodec keyedCrypto earlyConfig eAnswered .server
      (.encryptedExtensions acceptingExtensions)

/-- Step 2: RFC 8446 section 4.2.10, the server accepts early data. -/
theorem eExtensionsStep :
    Step earlyCodec keyedCrypto earlyConfig eAnswered
      (.send (.encryptedExtensions acceptingExtensions)) eExtended eExtensionsEffects := by
  obtain ⟨failed, closed, canceled, phase, hello, suite, _, psk, epoch, sequence, early, now,
    _, _, _, _, retry, skipped, pskIs, accepted, ended, _⟩ := eAnsweredIs
  have record : SendRecord earlyCodec keyedCrypto earlyConfig eAnswered 22
      (encode (.encryptedExtensions acceptingExtensions)) (bumpWrite earlyConfig eAnswered 22)
      eExtensionsWire := by
    apply SendRecord.encrypted (padding := 0) (info := earlyInfo)
    all_goals simp +decide [SendContentOk, epoch, sequence, suite]
  have chunk : SendChunks earlyCodec keyedCrypto earlyConfig eAnswered
      (encode (.encryptedExtensions acceptingExtensions)) (bumpWrite earlyConfig eAnswered 22)
      [.wire eExtensionsWire] := by
    simpa only [List.append_nil] using
      SendChunks.more eAnswered _ _ (encode (.encryptedExtensions acceptingExtensions)) []
        eExtensionsWire [] (by decide +kernel) record (SendChunks.done _)
  exact Step.send eAnswered _ (.encryptedExtensions acceptingExtensions) .serverAuth _ failed
    closed canceled (by simp [phase, serverConfig, config])
    (by simp +decide [eeChecks, EarlyParameters, hello, retry, skipped, psk, pskIs, suite, now,
      serverConfig, config])
    (by simp +decide [hello, serverConfig, config]; exact eeEarlyBody)
    acceptingExtensions_encodable
    chunk chunk.one_record
    (by simp only [eAnswered, eHeard, commitMessage_outgoing]; rfl) _ _ (Emit.all _ _)

theorem eExtendedIs : eExtended.failed = false ∧ eExtended.writeClosed = false ∧
    eExtended.writeCanceled = false ∧ eExtended.phase = .serverAuth ∧
    eExtended.suite = 0x1301 ∧ eExtended.hash = .sha256 ∧
    eExtended.selectedPsk = some 0 ∧
    eExtended.write.epoch = .handshake ∧ eExtended.write.sequence = 1 ∧
    eExtended.earlyOffered = true ∧ eExtended.nowMs = 0 ∧
    eExtended.response = none ∧ eExtended.initialRequest = none ∧
    eExtended.clientFinished = false ∧ eExtended.serverFinished = false ∧
    eExtended.earlyAccepted = true ∧ eExtended.earlyEnded = false ∧
    eExtended.retry = none := by
  obtain ⟨failed, closed, canceled, _, _, suite, hash, psk, epoch, sequence, early, now,
    response, request, client, server, retry, _, _, _, ended, _⟩ := eAnsweredIs
  simp +decide [eExtended, commitMessage, applyMessage, bumpWrite, bump, append, failed,
    closed, canceled, suite, hash, psk, epoch, sequence, early, now, response, request, client,
    server, retry, ended]

/-- The server's Finished, the second record under its handshake key. -/
def eFinishedWire : Bytes :=
  recordBytes ⟨23, 0x0303, keyedSeal
    (keyBytes earlyCodec keyedCrypto eExtended eExtended.write earlyInfo)
    (nonce earlyCodec keyedCrypto eExtended eExtended.write earlyInfo)
    (inner 22 (encode (.finished finishedBytes)) 0)⟩

def eFinishedEffects : List Effect :=
  [.wire eFinishedWire] ++
    compatibilityEffects earlyCodec earlyConfig eExtended [.finished finishedBytes] ++
    messageEffects earlyCodec keyedCrypto earlyConfig eExtended .server (.finished finishedBytes)

/-- Step 3: the server's Finished (section 4.4.4). It does not wait for
EndOfEarlyData (section 4.5). -/
theorem eFinishedStep :
    Step earlyCodec keyedCrypto earlyConfig eExtended (.send (.finished finishedBytes)) eFinished
      eFinishedEffects := by
  obtain ⟨failed, closed, canceled, phase, suite, hash, psk, epoch, sequence, _⟩ := eExtendedIs
  have record : SendRecord earlyCodec keyedCrypto earlyConfig eExtended 22
      (encode (.finished finishedBytes)) (bumpWrite earlyConfig eExtended 22)
      eFinishedWire := by
    apply SendRecord.encrypted (padding := 0) (info := earlyInfo)
    all_goals simp +decide [SendContentOk, epoch, sequence, suite]
  have chunk : SendChunks earlyCodec keyedCrypto earlyConfig eExtended
      (encode (.finished finishedBytes)) (bumpWrite earlyConfig eExtended 22)
      [.wire eFinishedWire] := by
    simpa only [List.append_nil] using
      SendChunks.more eExtended _ _ (encode (.finished finishedBytes)) []
        eFinishedWire [] (by decide +kernel) record (SendChunks.done _)
  exact Step.send eExtended _ (.finished finishedBytes) .clientStart _ failed closed canceled
    (by simp [phase, psk, serverConfig, config])
    (by simp +decide [phase, psk, hash, finished, finishedBytes, serverConfig, config])
    trivial
    (by simp +decide)
    chunk chunk.one_record
    (by simp only [eExtended, bumpWrite_outgoing, eAnswered, eHeard, commitMessage_outgoing]; rfl)
    _ _ (Emit.all _ _)

/-- What the client's records are read against: early data accepted, not
ended, the early read key at sequence 0, the client handshake read key at
sequence 0. -/
theorem eFinishedIs : eFinished.failed = false ∧ eFinished.readClosed = false ∧
    eFinished.readCanceled = false ∧ eFinished.incomingFragment = [] ∧
    eFinished.writeClosed = false ∧ eFinished.suite = 0x1301 ∧ eFinished.hash = .sha256 ∧
    eFinished.phase = .clientStart ∧ eFinished.initialRequest = none ∧
    eFinished.serverFinished = true ∧ eFinished.clientFinished = false ∧
    eFinished.earlyAccepted = true ∧ eFinished.earlyEnded = false ∧
    eFinished.earlyOffered = true ∧ eFinished.earlyReceived = 0 ∧
    eFinished.earlySkipEnded = false ∧ eFinished.tickets = [] ∧
    eFinished.hello = some zeroRttHello ∧ eFinished.response = none ∧
    eFinished.read.epoch = .handshake ∧ eFinished.read.sequence = 0 ∧
    (eFinished.earlyRead.map Traffic.epoch) = some .early ∧
    (eFinished.earlyRead.map Traffic.sequence) = some 0 := by
  simp +decide [eFinished, eExtended, eAnswered, eHeard, commitMessage, applyMessage,
    installEarly, earlyPsk, installHandshake, installApplication, setTraffic, bumpWrite, bump,
    serverStart, append, pskByIdentity, serverConfig, config]

/-- The server's flight has left: nothing it sealed is held. -/
theorem eFinished_outgoing : eFinished.outgoing = [] := by
  simp +decide [eFinished, eExtended, eAnswered, eHeard, commitMessage, applyMessage,
    installEarly, earlyPsk, installHandshake, installApplication, setTraffic, bumpWrite, bump,
    serverStart, append, pskByIdentity, serverConfig, config]

/-- The server writes under its application key at sequence 0 after its
Finished (RFC 8446 section 7.1). -/
theorem eFinished_write : eFinished.write.epoch = .application false ∧
    eFinished.write.sequence = 0 := by
  simp +decide [eFinished, eExtended, eAnswered, eHeard, commitMessage, applyMessage,
    installEarly, earlyPsk, installHandshake, installApplication, setTraffic, bumpWrite, bump,
    serverStart, append, pskByIdentity, serverConfig, config]

/-! ## The client's records -/

/-- The early application record: `earlyBytes` under the client early
traffic key at sequence 0. -/
def earlyDataRecord : TLSPlaintext :=
  sealedUnder eFinished (readTraffic earlyConfig eFinished) 23 earlyBytes

/-- The server once the early record is opened: the early read sequence is 1. -/
def eDataRead : State := bumpRead earlyConfig { eFinished with earlySkipEnded := true }

open Classical in
/-- The server after delivering the early data. -/
def eData : State :=
  { eDataRead with earlyReceived := if earlyAllowed earlyConfig eDataRead false then
      eDataRead.earlyReceived + earlyBytes.length else eDataRead.earlyReceived }

open Classical in
def eDataEffects : List Effect :=
  [.application earlyBytes (decide (earlyAllowed earlyConfig eDataRead false))]

theorem eDataRead_eq :
    eDataRead = { eFinished with earlySkipEnded := true, earlyRead := eFinished.earlyRead.map bump } := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, accepted, ended, _⟩ := eFinishedIs
  unfold eDataRead bumpRead
  simp [accepted, ended, serverConfig]

/-- The client early traffic key the server reads with, at sequence 0. -/
theorem eFinished_earlyRead : ∃ s, eFinished.earlyRead = some ⟨.early, s, 0⟩ := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, epoch, sequence⟩ :=
    eFinishedIs
  cases h : eFinished.earlyRead with
  | none => rw [h] at epoch; cases epoch
  | some t =>
    rw [h] at epoch sequence
    simp only [Option.map_some, Option.some.injEq] at epoch sequence
    exact ⟨t.secret, by cases t; simp_all⟩

/-- The early data is delivered as early data (`Effect.application _ true`). -/
theorem eData_early : earlyAllowed earlyConfig eDataRead false := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, accepted, ended, _⟩ := eFinishedIs
  obtain ⟨s, early⟩ := eFinished_earlyRead
  rw [eDataRead_eq]
  exact ⟨rfl, accepted, ended, by simp [early]⟩

theorem eData_eq : eData = { eDataRead with earlyReceived := eDataRead.earlyReceived + 2 } := by
  unfold eData
  simp only [eData_early, ↓reduceIte]
  rfl

open Classical in
theorem eDataEffects_eq : eDataEffects = [.application earlyBytes true] := by
  unfold eDataEffects
  rw [decide_eq_true eData_early]

/-- Step 4: RFC 8446 sections 4.2.10 and 5.2, the server opens the record
under the client early traffic key and delivers it as early data. -/
theorem eDataStep :
    Step earlyCodec keyedCrypto earlyConfig eFinished (.record (recordBytes earlyDataRecord))
      eData eDataEffects := by
  obtain ⟨failed, closed, canceled, fragment, _, suite, _, _, _, _, client,
    accepted, ended, _, received, _, _, hello, _⟩ := eFinishedIs
  obtain ⟨s, early⟩ := eFinished_earlyRead
  have traffic : readTraffic earlyConfig eFinished = ⟨.early, s, 0⟩ := by
    simp [accepted, ended, early, serverConfig]
  have short : earlyDataRecord.fragment.length ≤ 16640 := by
    simp [earlyDataRecord, sealedUnder, keyedSeal_length, inner, earlyBytes, tagLength]
  apply Step.receive _ _ _ earlyDataRecord _ failed closed
    (by simp [ReadsRecords, OwesFlight, serverConfig, config, eFinishedIs.2.2.2.2.2.2.2.1,
      eFinished_outgoing]) (decodeRecord_complete _ short)
  apply ReceiveRecord.encrypted (info := earlyInfo) (clear := inner 23 earlyBytes 0)
    (content := earlyBytes) (kind := 23)
  · simp only [goodNil, goodCons, recordChecks, traffic]
    simp [earlyDataRecord, sealedUnder, keyedSeal_length, inner, earlyBytes, serverConfig, tagLength]
  · rfl
  · simp only [keyedCrypto, suite]; rfl
  · rw [traffic]; simp
  · rw [traffic]; simp
  · exact keyedOpen_seal _ _ _
  · decide +kernel
  · simp [inner, splitInner]
  · change Deliver earlyCodec keyedCrypto earlyConfig eDataRead 23 earlyBytes eData eDataEffects
    have canceled' : eDataRead.readCanceled = false := by rw [eDataRead_eq]; exact canceled
    have checks : Good (contentChecks earlyCodec earlyConfig eDataRead 23 earlyBytes) := by
      have allowed := eData_early
      rw [eDataRead_eq] at allowed ⊢
      simp only [contentChecks, shapeChecks, List.cons_append, List.nil_append, goodNil,
        goodCons, allowed, or_true, true_implies]
      simp +decide [fragment, earlyLimit, received, hello, earlyPsk, pskByIdentity]
    exact Deliver.application _ _ checks canceled'


/-- The client handshake traffic key the server holds, at sequence 0. -/
theorem eFinished_read : ∃ s, eFinished.read = ⟨.handshake, s, 0⟩ := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, epoch, sequence, _⟩ :=
    eFinishedIs
  cases h : eFinished.read with
  | mk e s n =>
    rw [h] at epoch sequence
    simp only at epoch sequence
    subst epoch sequence
    exact ⟨s, rfl⟩

/-- After the early data: the early read key at sequence 1; the rest is
`eFinished`'s. -/
theorem eData_fields (s : Bytes) (early : eFinished.earlyRead = some ⟨.early, s, 0⟩) :
    eData = { eFinished with earlySkipEnded := true, earlyRead := some ⟨.early, s, 1⟩, earlyReceived := 2 } := by
  have received := eFinishedIs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [eData_eq, eDataRead_eq, early]
  simp [bump, received]

/-! ## EndOfEarlyData -/

/-- EndOfEarlyData under the client early traffic key at sequence 1. -/
def eoedRecord : TLSPlaintext :=
  sealedUnder eData (readTraffic earlyConfig eData) 22 (encode .endOfEarlyData)

def eEoedRead : State := bumpRead earlyConfig { eData with earlySkipEnded := true }

/-- The server after EndOfEarlyData: section 4.5, it now reads under the
client handshake traffic key. -/
def eEnded : State :=
  { commitMessage earlyCodec keyedCrypto earlyConfig eEoedRead .client .endOfEarlyData
      .clientFinished with incomingFragment := [] }

def eEndedEffects : List Effect :=
  messageEffects earlyCodec keyedCrypto earlyConfig eEoedRead .client .endOfEarlyData

theorem eEoedRead_eq (s : Bytes) (early : eFinished.earlyRead = some ⟨.early, s, 0⟩) :
    eEoedRead = { eFinished with earlySkipEnded := true, earlyRead := some ⟨.early, s, 2⟩, earlyReceived := 2 } := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, accepted, ended, _⟩ := eFinishedIs
  unfold eEoedRead bumpRead
  rw [eData_fields s early]
  simp [accepted, ended, serverConfig, bump]

theorem eoedInner_length : (inner 22 (encode .endOfEarlyData) 0).length = 5 := by decide

theorem eoedDecoded :
    earlyCodec.decode (encode .endOfEarlyData) = .message .endOfEarlyData [] := by
  decide +kernel

theorem eoedWhole : Frame (encode .endOfEarlyData) (encode .endOfEarlyData) [] := by
  have valid := (earlyFraming.1 _ _ [] eoedDecoded).2
  exact ⟨by simp, by simpa using frameLength_encode earlyCodec _ valid.2 []⟩

/-- Step 5: RFC 8446 section 4.5, EndOfEarlyData under the early key. -/
theorem eoedStep :
    Step earlyCodec keyedCrypto earlyConfig eData (.record (recordBytes eoedRecord))
      eEnded eEndedEffects := by
  obtain ⟨failed, closed, canceled, fragment, _, suite, _, phase, request, _, client,
    accepted, ended, _⟩ := eFinishedIs
  obtain ⟨s, early⟩ := eFinished_earlyRead
  have fields := eData_fields s early
  have traffic : readTraffic earlyConfig eData = ⟨.early, s, 1⟩ := by
    rw [fields]; simp [accepted, ended, serverConfig]
  have short : eoedRecord.fragment.length ≤ 16640 := by
    simp only [eoedRecord, sealedUnder, keyedSeal_length]
    decide
  apply Step.receive _ _ _ eoedRecord _ (by rw [fields]; exact failed)
    (by rw [fields]; exact closed)
    (by rw [fields]; simp [ReadsRecords, OwesFlight, serverConfig, config, client, phase, eFinished_outgoing])
    (decodeRecord_complete _ short)
  apply ReceiveRecord.encrypted (info := earlyInfo)
    (clear := inner 22 (encode .endOfEarlyData) 0) (content := encode .endOfEarlyData) (kind := 22)
  · simp only [goodNil, goodCons, recordChecks, traffic]
    simp [eoedRecord, sealedUnder, keyedSeal_length, eoedInner_length, tagLength]
  · rfl
  · rw [fields]; simp only [keyedCrypto, suite]; rfl
  · rw [traffic]; simp
  · rw [traffic]; simp
  · exact keyedOpen_seal _ _ _
  · decide +kernel
  · simp [inner, splitInner]
  · change Deliver earlyCodec keyedCrypto earlyConfig eEoedRead 22 (encode .endOfEarlyData)
      eEnded eEndedEffects
    have read := eEoedRead_eq s early
    have canceled' : eEoedRead.readCanceled = false := by rw [read]; exact canceled
    have fragment' : eEoedRead.incomingFragment = [] := by rw [read]; exact fragment
    apply Deliver.handshake _ _ _ _ _ canceled'
    · simp +decide [contentChecks, goodNil, goodCons, fragment', encode, Tls.handshakeG]
    · rw [fragment', List.nil_append]
      rw [show eEndedEffects = eEndedEffects ++ [] from (List.append_nil _).symm]
      refine Consume.message eEoedRead _ _ (encode .endOfEarlyData) (encode .endOfEarlyData) []
        .endOfEarlyData _ [] 0 eoedWhole eoedDecoded
        (ReceiveHandshake.accept _ .endOfEarlyData [] .clientFinished ?_ ?_ (fun _ => rfl))
        (Consume.empty _)
      · rw [read]; simp [phase, request, serverConfig, config]
      · rw [read]
        simp +decide [phase, request, accepted, ended, serverConfig, config]

/-! ## The client's Finished -/

/-- The client's Finished under the client handshake traffic key at
sequence 0. -/
def clientFinRecord : TLSPlaintext :=
  sealedUnder eEnded (readTraffic earlyConfig eEnded) 22 (encode (.finished finishedBytes))

def eFinRead : State := bumpRead earlyConfig { eEnded with earlySkipEnded := true }

/-- The server after the client's Finished: connected. -/
def eConnected : State :=
  { commitMessage earlyCodec keyedCrypto earlyConfig eFinRead .client (.finished finishedBytes)
      .connected with incomingFragment := [] }

def eConnectedEffects : List Effect :=
  messageEffects earlyCodec keyedCrypto earlyConfig eFinRead .client (.finished finishedBytes)

theorem eEnded_fields (s : Bytes) (early : eFinished.earlyRead = some ⟨.early, s, 0⟩) :
    eEnded.failed = false ∧ eEnded.readClosed = false ∧ eEnded.readCanceled = false ∧
    eEnded.incomingFragment = [] ∧ eEnded.suite = 0x1301 ∧ eEnded.hash = .sha256 ∧
    eEnded.phase = .clientFinished ∧ eEnded.earlyEnded = true ∧ eEnded.earlyAccepted = true ∧
    eEnded.earlyRead = none ∧ eEnded.read = eFinished.read ∧
    eEnded.serverFinished = true ∧ eEnded.clientFinished = false ∧
    eEnded.response = none ∧ eEnded.initialRequest = none ∧ eEnded.tickets = [] := by
  have ⟨failed, closed, canceled, _, _, suite, hash, phase, request, server, client, accepted, _,
    _, _, _, tickets, _, response, _⟩ := eFinishedIs
  have read := eEoedRead_eq s early
  simp [eEnded, read, commitMessage, applyMessage, append, failed, closed, canceled, suite,
    hash, phase, request, server, client, accepted, tickets, response]

/-- Nothing the server sealed is held after EndOfEarlyData. -/
theorem eEnded_outgoing (s : Bytes) (early : eFinished.earlyRead = some ⟨.early, s, 0⟩) :
    eEnded.outgoing = [] := by
  have read := eEoedRead_eq s early
  simp [eEnded, read, commitMessage, applyMessage, append, eFinished_outgoing,
    eFinishedIs.2.2.2.2.2.2.2.1]

/-- RFC 8446 section 4.4.4: the client's Finished is the next message, and
its verify_data checks out (the example's HMAC is 32 zero octets). -/
theorem clientFinChecks (s : Bytes) (early : eFinished.earlyRead = some ⟨.early, s, 0⟩) :
    nextPhase earlyCodec eFinRead earlyConfig.side.peer (.finished finishedBytes) = some .connected ∧
    Good (handshakeChecks earlyCodec keyedCrypto earlyConfig eFinRead earlyConfig.side.peer
      (.finished finishedBytes)) := by
  obtain ⟨_, _, _, _, _, hash, phase, ended, accepted, _, _, server, client, response, request,
    _⟩ := eEnded_fields s early
  have read : eFinRead = { eEnded with earlySkipEnded := true, read := bump eEnded.read } := by
    unfold eFinRead bumpRead; simp [ended]
  rw [read]
  constructor
  · simp [nextPhase, phase, serverConfig, config]
  · simp +decide [goodNil, goodCons, handshakeChecks, messageChecks, phase, ended, accepted,
      request, server, client, hash, response, finished, finishedBytes, serverConfig, config]

/-- Step 6: RFC 8446 sections 4.4.4 and 5.2, the server opens the client's
Finished under the client handshake traffic key, checks it, and is
connected. -/
theorem clientFinStep :
    Step earlyCodec keyedCrypto earlyConfig eEnded (.record (recordBytes clientFinRecord))
      eConnected eConnectedEffects := by
  obtain ⟨s, early⟩ := eFinished_earlyRead
  obtain ⟨sc, hs⟩ := eFinished_read
  obtain ⟨failed, closed, canceled, fragment, suite, _, _, ended, _, _, read, _, client, _⟩ :=
    eEnded_fields s early
  have traffic : readTraffic earlyConfig eEnded = ⟨.handshake, sc, 0⟩ := by
    simp [ended, read, hs]
  have short : clientFinRecord.fragment.length ≤ 16640 := by
    simp [clientFinRecord, sealedUnder, keyedSeal_length, inner, encode, Tls.handshakeG,
      finishedBytes, Tls.u8, Tls.be, Tls.Body.msgType, Tls.Body.enc, tagLength]
  have decoded : earlyCodec.decode (encode (.finished finishedBytes)) =
      .message (.finished finishedBytes) [] := by decide +kernel
  have whole : Frame (encode (.finished finishedBytes)) (encode (.finished finishedBytes)) [] := by
    have valid := (earlyFraming.1 _ _ [] decoded).2
    exact ⟨by simp, by simpa using frameLength_encode earlyCodec _ valid.2 []⟩
  apply Step.receive _ _ _ clientFinRecord _ failed closed
    (by simp [ReadsRecords, OwesFlight, serverConfig, config, client, (eEnded_fields s early).2.2.2.2.2.2.1,
      eEnded_outgoing s early]) (decodeRecord_complete _ short)
  apply ReceiveRecord.encrypted (info := earlyInfo)
    (clear := inner 22 (encode (.finished finishedBytes)) 0)
    (content := encode (.finished finishedBytes)) (kind := 22)
  · simp only [goodNil, goodCons, recordChecks, traffic]
    simp only [clientFinRecord, sealedUnder, keyedSeal_length] at short ⊢
    simp; omega
  · rfl
  · simp only [keyedCrypto, suite]; rfl
  · rw [traffic]; simp
  · rw [traffic]; simp
  · exact keyedOpen_seal _ _ _
  · decide +kernel
  · simp [inner, splitInner]
  · change Deliver earlyCodec keyedCrypto earlyConfig eFinRead 22 (encode (.finished finishedBytes))
      eConnected eConnectedEffects
    have readEq : eFinRead = { eEnded with earlySkipEnded := true, read := bump eEnded.read } := by
      unfold eFinRead bumpRead; simp [ended]
    have canceled' : eFinRead.readCanceled = false := by rw [readEq]; exact canceled
    have fragment' : eFinRead.incomingFragment = [] := by rw [readEq]; exact fragment
    apply Deliver.handshake _ _ _ _ _ canceled'
    · simp +decide [contentChecks, goodNil, goodCons, fragment']
    · rw [fragment', List.nil_append]
      rw [show eConnectedEffects = eConnectedEffects ++ [] from (List.append_nil _).symm]
      exact Consume.message eFinRead _ _ (encode (.finished finishedBytes))
        (encode (.finished finishedBytes)) [] (.finished finishedBytes) _ [] 0 whole decoded
        (ReceiveHandshake.accept _ (.finished finishedBytes) [] .connected
          (clientFinChecks s early).1 (clientFinChecks s early).2 (fun _ => rfl))
        (Consume.empty _)

theorem eConnectedIs : eConnected.tickets = [] ∧ eConnected.nowMs = 0 ∧
    eConnected.phase = .connected ∧ eConnected.failed = false := by
  obtain ⟨s, early⟩ := eFinished_earlyRead
  obtain ⟨failed, _, _, _, _, _, phase, ended, _, _, _, _, _, _, _, tickets⟩ := eEnded_fields s early
  have now : eEnded.nowMs = 0 := by
    simp [eEnded, eEoedRead, eData, eDataRead, eFinished, eExtended, eAnswered, eHeard,
      commit_nowMs, bumpRead_nowMs, bumpWrite_nowMs, serverStart, serverConfig, config]
  have readEq : eFinRead = { eEnded with earlySkipEnded := true, read := bump eEnded.read } := by
    unfold eFinRead bumpRead; simp [ended]
  simp [eConnected, readEq, commitMessage, applyMessage, setTraffic, append, tickets, now,
    failed, phase, serverConfig]

/-! ## The run -/

def earlyStates : Nat → State
  | 0 => serverStart | 1 => eHeard | 2 => eAnswered | 3 => eExtended | 4 => eFinished
  | 5 => eData | 6 => eEnded | _ => eConnected

def earlyInputs : Nat → Input
  | 0 => .record (recordBytes earlyRecord)
  | 1 => .send (.serverHello pskReply)
  | 2 => .send (.encryptedExtensions acceptingExtensions)
  | 3 => .send (.finished finishedBytes)
  | 4 => .record (recordBytes earlyDataRecord)
  | 5 => .record (recordBytes eoedRecord)
  | 6 => .record (recordBytes clientFinRecord)
  | _ => .tick 0

def earlyEffectsAt : Nat → List Effect
  | 0 => eReceiveEffects | 1 => eReplyEffects | 2 => eExtensionsEffects | 3 => eFinishedEffects
  | 4 => eDataEffects | 5 => eEndedEffects | 6 => eConnectedEffects | _ => []

/-- RFC 8446 section 2.3, Figure 4, the server's side: it accepts
`zeroRttHello` with early data, sends its flight, reads early data and
EndOfEarlyData under the client early traffic key and the client's
Finished under the client handshake traffic key, and is connected. -/
def earlyRun : Run earlyCodec keyedCrypto earlyConfig where
  states := earlyStates
  inputs := earlyInputs
  effects := earlyEffectsAt
  supported := earlySupported
  initial := rfl
  step n := by
    match n with
    | 0 => exact eReceiveStep
    | 1 => exact eReplyStep
    | 2 => exact eExtensionsStep
    | 3 => exact eFinishedStep
    | 4 => exact eDataStep
    | 5 => exact eoedStep
    | 6 => exact clientFinStep
    | n + 7 =>
      have h := Step.tick (w := earlyCodec) (k := keyedCrypto) (cfg := earlyConfig) eConnected 0
        (by rw [eConnectedIs.2.1]; decide)
      rwa [tick_idle eConnected _ eConnectedIs.1] at h

#print axioms earlyRun

/-- Steps 4 and 5 read under the client early traffic key at sequences 0
and 1, step 6 under the client handshake traffic key at sequence 0
(RFC 8446 sections 4.2.10, 4.5 and 5.3, Appendix A.2). Step 4 delivers the
early data as early data. -/
theorem earlyRun_readKeys :
    (readTraffic earlyConfig (earlyRun.states 4)).epoch = .early ∧
    (readTraffic earlyConfig (earlyRun.states 4)).sequence = 0 ∧
    (readTraffic earlyConfig (earlyRun.states 5)).epoch = .early ∧
    (readTraffic earlyConfig (earlyRun.states 5)).sequence = 1 ∧
    (readTraffic earlyConfig (earlyRun.states 6)).epoch = .handshake ∧
    (readTraffic earlyConfig (earlyRun.states 6)).sequence = 0 ∧
    earlyRun.effects 4 = [.application earlyBytes true] ∧
    (earlyRun.states 7).phase = .connected := by
  obtain ⟨s, early⟩ := eFinished_earlyRead
  obtain ⟨sc, hs⟩ := eFinished_read
  have ⟨_, _, _, _, _, _, _, _, _, _, _, accepted, ended, _⟩ := eFinishedIs
  obtain ⟨_, _, _, _, _, _, _, ended6, _, _, read6, _⟩ := eEnded_fields s early
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, eDataEffects_eq, eConnectedIs.2.2.1⟩
  all_goals
    first
    | (show (readTraffic earlyConfig eFinished).epoch = _; simp [accepted, ended, early, serverConfig])
    | (show (readTraffic earlyConfig eFinished).sequence = _; simp [accepted, ended, early, serverConfig])
    | (show (readTraffic earlyConfig eData).epoch = _
       rw [eData_fields s early]; simp [accepted, ended, serverConfig])
    | (show (readTraffic earlyConfig eData).sequence = _
       rw [eData_fields s early]; simp [accepted, ended, serverConfig])
    | (show (readTraffic earlyConfig eEnded).epoch = _; simp [ended6, read6, hs])
    | (show (readTraffic earlyConfig eEnded).sequence = _; simp [ended6, read6, hs])

#print axioms earlyRun_readKeys

end

end HandshakeExample

end TlsEngine
