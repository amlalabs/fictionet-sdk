import TlsSentEvents
import TlsPskRetryExample
import TlsBadBinderExample

/-! # A PSK-only server run that issues a NewSessionTicket

RFC 8446 section 2.2, Figure 3, the server's side without (EC)DHE: a server
with one external PSK accepts `pskHello` (the PSK with psk_ke and a valid
binder, no key share), answers with a ServerHello that selects that PSK,
then sends EncryptedExtensions and its Finished under the handshake key,
and then a NewSessionTicket under its application key. Section 4.6.1 lets a
server that does not request client authentication send the ticket right
after its Finished. The run meets the hypotheses of
`LabeledRun.newSessionTicketEventOk`.
-/

namespace TlsEngine

/-- A step asked to send a NewSessionTicket logs it alone. -/
theorem StepL.ticket_events {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {t : NewSessionTicket} {effects : List Effect} {obs : List Obs}
    (step : StepL w k cfg c (.send (.newSessionTicket t)) d effects obs) :
    obsEvents obs = [messageEvent cfg.side (.newSessionTicket t)] := by
  cases step with
  | send => exact committed_events _ _ _ _ _

namespace HandshakeExample

noncomputable section

/-- The PSK codec, also decoding the ServerHello's pre_shared_key and a
NewSessionTicket's early_data with QUIC's sentinel size 0xffffffff (RFC 9001
section 4.6.1). -/
def ticketExtension (place : Place) (kind : UInt16) (bytes : Bytes) : Option ExtValue :=
  match place, kind with
  | .sh, 41 => if bytes = [0, 0] then some (.selectedPsk 0) else none
  | .ticket, 42 => if bytes = [0xff, 0xff, 0xff, 0xff] then some (.earlyLimit 0xffffffff) else none
  | _, _ => pskExtension place kind bytes

/-- The PSK codec's message decoder, also decoding `pskHello`. -/
def ticketMessage (bytes : Bytes) : Decode :=
  if bytes = encode (.clientHello pskHello) then .message (.clientHello pskHello) []
  else retryMessage bytes

def ticketCodec : Codec := { pskCodec with decode := ticketMessage, extension := ticketExtension }

theorem ticketExtension_cases {p : Place} {t : UInt16} {b : Bytes} {v : ExtValue}
    (h : ticketExtension p t b = some v) :
    (p = .sh ∧ t = 41 ∧ b = [0, 0] ∧ v = .selectedPsk 0) ∨
      (p = .ticket ∧ t = 42 ∧ b = [0xff, 0xff, 0xff, 0xff] ∧ v = .earlyLimit 0xffffffff) ∨
      pskExtension p t b = some v := by
  unfold ticketExtension at h
  split at h
  · split at h
    · cases h; exact Or.inl ⟨rfl, rfl, by assumption, rfl⟩
    · cases h
  · split at h
    · cases h; exact Or.inr (Or.inl ⟨rfl, rfl, by assumption, rfl⟩)
    · cases h
  · exact Or.inr (Or.inr h)

theorem ticketExtension_old {p : Place} {t : UInt16} {b : Bytes} {v : ExtValue}
    (h : pskExtension p t b = some v) : ticketExtension p t b = some v := by
  unfold ticketExtension
  split
  · simp [pskExtension, retryExtension, extension] at h
  · simp [pskExtension, retryExtension, extension] at h
  · exact h

/-- RFC 8446 section 4.2.10: the NewSessionTicket early_data body is the
four-octet max_early_data_size. -/
theorem sentinelParses : Tls.earlyDataNST.Parses [0xff, 0xff, 0xff, 0xff] 0xffffffff := by
  simp +decide [Tls.earlyDataNST, Tls.Grammar.Parses, Tls.u32G]

theorem ticketCodec_extensions : CodecExtensions ticketCodec := by
  have old := pskCodec_extensions
  constructor
  · intro p t b v inter dec
    rcases ticketExtension_cases dec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | h
    · exact ⟨rfl, rfl, selectedParses⟩
    · exact ⟨rfl, rfl, sentinelParses⟩
    · exact old.sound p t b v inter h
  · intro p t b v inter dec
    rcases ticketExtension_cases dec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | h
    · rfl
    · rfl
    · exact ticketExtension_old (old.context p t b v inter h)

theorem pskHello_encodable : ticketCodec.encodable (.clientHello pskHello) := by
  simp +decide [Codec.encodable, Tls.Body.syn, Tls.clientHelloG, Tls.extsG, Tls.listVec,
    Tls.extensionG, Tls.Bound.Holds, Tls.vec, pskHello, offeredBytes]

theorem ticketFraming : CodecFraming ticketCodec := by
  have old := retryFraming
  refine ⟨fun bytes m rest decoded => ?_, fun frame len => ?_⟩
  · simp only [ticketCodec, ticketMessage] at decoded
    split_ifs at decoded with h
    · injection decoded with hm hr
      subst hm hr
      exact ⟨by simp only [List.append_nil]; exact h, pskHello_encodable⟩
    · exact old.1 bytes m rest decoded
  · simp only [ticketCodec, ticketMessage]
    split_ifs
    · simp
    · exact old.2 frame len

/-- The example's server configuration with the external PSK meets
`Supported` under the ticket codec. -/
theorem ticketSupported : Supported ticketCodec crypto pskConfig := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, _, a19,
    a20, a21, _, a23⟩ := pskSupported
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
    ticketFraming, a19, a20, ⟨a21.1, a21.2, a21.3, a21.4, a21.5, a21.6, a21.7⟩,
    ticketCodec_extensions, a23⟩

/-! ## The server's states -/

@[local simp] theorem encode_eq'' (w : Codec) (m : Body) : w.encode m = encode m := rfl

/-- `pskHello`, in the record a server receives. -/
def pskRecord : TLSPlaintext := ⟨22, 0x0301, encode (.clientHello pskHello)⟩

/-- The server after accepting `pskHello`. It answers with `pskReply`
(TlsBadBinderExample): the offered PSK at index 0, no key share (psk_ke),
and the crypto services' fresh random. -/
def pskHeard : State :=
  { commitMessage ticketCodec crypto pskConfig serverStart .client (.clientHello pskHello)
      .answerHello with incomingFragment := [] }

/-- The server after its ServerHello. -/
def pskAnswered : State :=
  commitMessage ticketCodec crypto pskConfig pskHeard .server (.serverHello pskReply)
    .encryptedExtensions

/-- The server after its EncryptedExtensions, which carry no extension. -/
def pskExtended : State :=
  commitMessage ticketCodec crypto pskConfig (bumpWrite pskConfig pskAnswered 22) .server
    (.encryptedExtensions []) .serverAuth

/-- The server after its Finished. Under the example's crypto services every
HMAC is 32 zero octets, so its verify_data is `finishedBytes`. -/
def pskFinished : State :=
  commitMessage ticketCodec crypto pskConfig (bumpWrite pskConfig pskExtended 22) .server
    (.finished finishedBytes) .clientStart

/-- RFC 8446 section 4.6.1: the server's ticket. Its lifetime is 0 (the
configuration keeps ticket material for 1 ms), its age_add is the crypto
services' fresh value, and its nonce is one octet. -/
def ticket : NewSessionTicket := ⟨0, 0, [0], [1], []⟩

/-- The server after its NewSessionTicket. -/
def pskTicketed : State :=
  commitMessage ticketCodec crypto pskConfig (bumpWrite pskConfig pskFinished 22) .server
    (.newSessionTicket ticket) .clientStart

theorem placeOffered (o : Tls.OfferedPsks) : payloadPlace 41 (.offeredPsks o) = .ch := rfl
theorem placeModes (ms : Bytes) : payloadPlace 45 (.modes ms) = .ch := rfl
theorem placeSelected (i : UInt16) : payloadPlace 41 (.selectedPsk i) = .sh := rfl

attribute [local simp] pskCodec pskExtension pskConfig pskHello externalPsk offered offeredBytes
  ticketCodec ticketExtension ticketMessage pskReply ticket
attribute [local simp] crypto info Tls.ClientHello.exts Tls.ServerHello.exts retryCodec
  retryExtension extension findExt Has ExtIs grouped modes helloOf Tls.HashAlg.length
  Tls.suiteHash Side.peer recordTraffic writeTraffic trafficSuite
attribute [local simp] placeVersions placeGroups placeSchemes placeShares placeCertificateTypes
  placeVersion placeShare placeCertificateType placeOffered placeModes placeSelected
attribute [local simp] goodNil goodCons handshakeChecks messageChecks quicChecks Tls.QuicExt helloChecks
  commonHelloChecks ServerChecks extChecks extTypes placements interpreted Responses nextPhase
  SenderChecks selectedIndex selectedShare selectedPsk selectedIdentity SelectedBinder
  recordChecks contentChecks boundaryMessage

theorem pskHeardIs : pskHeard.failed = false ∧ pskHeard.writeClosed = false ∧
    pskHeard.writeCanceled = false ∧ pskHeard.phase = .answerHello ∧
    pskHeard.hello = some pskHello ∧ pskHeard.firstHello = some pskHello ∧
    pskHeard.retry = none ∧ pskHeard.randomCounter = 2 ∧ pskHeard.localShares = [] ∧
    pskHeard.nowMs = 0 ∧ pskHeard.write.epoch = .plaintext ∧ pskHeard.earlyOffered = false ∧
    pskHeard.firstServerMessage = false := by
  simp +decide [pskHeard, commitMessage, applyMessage, installEarly, earlyPsk, serverStart,
    serverConfig, config, append, pskByIdentity]

/-! ## The steps -/

theorem pskHelloDecoded :
    ticketCodec.decode (encode (.clientHello pskHello)) = .message (.clientHello pskHello) [] := by
  simp only [ticketCodec, ticketMessage, ↓reduceIte]

theorem pskHelloWhole :
    Frame (encode (.clientHello pskHello)) (encode (.clientHello pskHello)) [] := by
  have valid := (ticketFraming.1 _ _ [] pskHelloDecoded).2
  exact ⟨by simp, by simpa using frameLength_encode ticketCodec _ valid.2 []⟩

def pskReceiveEffects : List Effect :=
  messageEffects ticketCodec crypto pskConfig serverStart .client (.clientHello pskHello) ++ []

theorem pskReceiveStep :
    Step ticketCodec crypto pskConfig serverStart (.record (recordBytes pskRecord)) pskHeard
      pskReceiveEffects := by
  have accept := ReceiveHandshake.accept (w := ticketCodec) (k := crypto) (cfg := pskConfig)
    serverStart (.clientHello pskHello) [] .answerHello
    (by simp [serverStart, serverConfig, config])
    (by simp +decide [serverStart, serverConfig, config]) (by simp)
  have consume := Consume.message serverStart _ _ (encode (.clientHello pskHello))
    (encode (.clientHello pskHello)) [] (.clientHello pskHello) _ [] 0
    pskHelloWhole pskHelloDecoded accept (Consume.empty _)
  have deliver := Deliver.handshake (w := ticketCodec) (k := crypto) (cfg := pskConfig)
    serverStart _ (encode (.clientHello pskHello)) _ _ (by rfl)
    (by simp [contentChecks, encode, Tls.handshakeG, Tls.u8, serverStart]) consume
  have record := ReceiveRecord.plain (w := ticketCodec) (k := crypto) (cfg := pskConfig)
    serverStart _ pskRecord _ (by decide +kernel) (by simp +decide)
    (by rfl) (by simpa [pskRecord] using deliver)
  exact Step.receive serverStart _ (recordBytes pskRecord) pskRecord _
    (by rfl) (by rfl) (by simp [ReadsRecords, OwesFlight, serverConfig, serverStart]) (by decide +kernel) record

theorem pskReply_encodable : ticketCodec.encodable (.serverHello pskReply) := by
  simp +decide [Codec.encodable, Tls.Body.syn, Tls.serverHelloG, Tls.extsG, Tls.listVec,
    Tls.extensionG, Tls.Bound.Holds, Tls.vec]

/-- RFC 8446 sections 4.1.3, 4.2 and 4.2.11: the ServerHello's two bodies
are valid ServerHello bodies. -/
theorem pskReply_bodies :
    Tls.ExtBodyValid .sh 43 [3, 4] ∧ Tls.ExtBodyValid .sh 41 [0, 0] := by
  constructor
  · unfold Tls.ExtBodyValid
    repeat (first | exact Or.inl ⟨rfl, Or.inl rfl, 0x0304, versionParses⟩ | apply Or.inr)
  · unfold Tls.ExtBodyValid
    repeat (first | exact Or.inl ⟨rfl, rfl, 0, selectedParses⟩ | apply Or.inr)

theorem pskReplyChecks :
    Good (handshakeChecks ticketCodec crypto pskConfig pskHeard .server
      (.serverHello pskReply)) ∧
    SenderChecks ticketCodec crypto pskConfig pskHeard.nowMs pskHeard .server
      (.serverHello pskReply) := by
  obtain ⟨_, _, _, _, hello, first, retry, _, shares, now, _, _, _⟩ := pskHeardIs
  have b43 := pskReply_bodies.1
  have b41 := pskReply_bodies.2
  simp +decide [hello, first, retry, shares, now, serverConfig, config,
    SentServerHello, pskByIdentity, binder, binderTranscript, finished]
  exact ⟨b43, b41⟩

def pskReplyWire : Bytes := recordBytes ⟨22, 0x0303, encode (.serverHello pskReply)⟩

def pskReplyEffects : List Effect :=
  [.wire pskReplyWire] ++
    compatibilityEffects ticketCodec pskConfig pskHeard [.serverHello pskReply] ++
    messageEffects ticketCodec crypto pskConfig pskHeard .server (.serverHello pskReply)

theorem pskReplyStep :
    Step ticketCodec crypto pskConfig pskHeard (.send (.serverHello pskReply)) pskAnswered
      pskReplyEffects := by
  obtain ⟨failed, closed, canceled, _, _, _, _, _, _, _, epoch, _, _⟩ := pskHeardIs
  have chunk : SendChunks ticketCodec crypto pskConfig pskHeard
      (encode (.serverHello pskReply)) pskHeard [.wire pskReplyWire] := by
    simpa only [List.append_nil] using
      SendChunks.more pskHeard pskHeard pskHeard (encode (.serverHello pskReply)) []
        pskReplyWire [] (by decide +kernel)
        (SendRecord.plain (w := ticketCodec) pskHeard 22 (encode (.serverHello pskReply))
          0x0303 (by simp [epoch, serverConfig, config]) (by decide) (by decide +kernel)
          (Or.inl rfl) (by simp [SendContentOk, encode, Tls.handshakeG, Tls.u8, Tls.be]))
        (SendChunks.done pskHeard)
  exact Step.send pskHeard pskHeard (.serverHello pskReply) .encryptedExtensions _
    failed closed canceled (by simp +decide)
    pskReplyChecks.1 pskReplyChecks.2 pskReply_encodable chunk chunk.one_record (by simp only [pskHeard, commitMessage_outgoing]; rfl) _ _ (Emit.all _ _)

/-- What the EncryptedExtensions and Finished are checked against: the
state after the ServerHello holds PSK 0 for suite 0x1301 and writes under
its handshake key. -/
theorem pskAnsweredIs : pskAnswered.failed = false ∧ pskAnswered.writeClosed = false ∧
    pskAnswered.writeCanceled = false ∧ pskAnswered.phase = .encryptedExtensions ∧
    pskAnswered.hello = some pskHello ∧ pskAnswered.suite = 0x1301 ∧
    pskAnswered.hash = .sha256 ∧ pskAnswered.selectedPsk = some 0 ∧
    pskAnswered.write.epoch = .handshake ∧ pskAnswered.write.sequence = 0 ∧
    pskAnswered.earlyOffered = false ∧ pskAnswered.nowMs = 0 ∧
    pskAnswered.response = none ∧ pskAnswered.initialRequest = none ∧
    pskAnswered.clientFinished = false ∧ pskAnswered.serverFinished = false ∧
    pskAnswered.ticketNonces = [] ∧ pskAnswered.tickets = [] ∧
    pskAnswered.firstServerMessage = true := by
  simp +decide [pskAnswered, pskHeard, commitMessage, applyMessage, installEarly, earlyPsk,
    installHandshake, serverStart, serverConfig, config, append, pskByIdentity]

/-- The server's EncryptedExtensions record: the first record under its
handshake key (the example's AEAD returns its input). -/
def pskExtensionsWire : Bytes :=
  recordBytes ⟨23, 0x0303, inner 22 (encode (.encryptedExtensions [])) 0⟩

def pskExtensionsEffects : List Effect :=
  [.wire pskExtensionsWire] ++
    compatibilityEffects ticketCodec pskConfig pskAnswered [.encryptedExtensions []] ++
    messageEffects ticketCodec crypto pskConfig pskAnswered .server (.encryptedExtensions [])

theorem pskExtensionsStep :
    Step ticketCodec crypto pskConfig pskAnswered (.send (.encryptedExtensions [])) pskExtended
      pskExtensionsEffects := by
  obtain ⟨failed, closed, canceled, phase, hello, suite, _, _, epoch, sequence, _⟩ := pskAnsweredIs
  have record : SendRecord ticketCodec crypto pskConfig pskAnswered 22
      (encode (.encryptedExtensions [])) (bumpWrite pskConfig pskAnswered 22)
      pskExtensionsWire := by
    apply SendRecord.encrypted (padding := 0) (info := info)
    all_goals simp +decide [SendContentOk, epoch, sequence, suite]
  have chunk : SendChunks ticketCodec crypto pskConfig pskAnswered
      (encode (.encryptedExtensions [])) (bumpWrite pskConfig pskAnswered 22)
      [.wire pskExtensionsWire] := by
    simpa only [List.append_nil] using
      SendChunks.more pskAnswered _ _ (encode (.encryptedExtensions [])) []
        pskExtensionsWire [] (by decide +kernel) record (SendChunks.done _)
  exact Step.send pskAnswered _ (.encryptedExtensions []) .serverAuth _ failed closed canceled
    (by simp [phase, serverConfig, config]) (by simp +decide [eeChecks, hello])
    (by simp +decide [hello, serverConfig, config])
    (by simp +decide [Codec.encodable, Tls.Body.syn, Tls.encryptedExtensionsG, Tls.extsG,
      Tls.listVec, Tls.Bound.Holds, Tls.vec])
    chunk chunk.one_record (by simp only [pskAnswered, pskHeard, commitMessage_outgoing]; rfl) _ _ (Emit.all _ _)

theorem pskExtendedIs : pskExtended.failed = false ∧ pskExtended.writeClosed = false ∧
    pskExtended.writeCanceled = false ∧ pskExtended.phase = .serverAuth ∧
    pskExtended.suite = 0x1301 ∧ pskExtended.hash = .sha256 ∧
    pskExtended.selectedPsk = some 0 ∧
    pskExtended.write.epoch = .handshake ∧ pskExtended.write.sequence = 1 ∧
    pskExtended.earlyOffered = false ∧ pskExtended.nowMs = 0 ∧
    pskExtended.response = none ∧ pskExtended.initialRequest = none ∧
    pskExtended.clientFinished = false ∧ pskExtended.serverFinished = false ∧
    pskExtended.ticketNonces = [] ∧ pskExtended.tickets = [] := by
  obtain ⟨failed, closed, canceled, _, _, suite, hash, psk, epoch, sequence, early, now,
    response, request, client, server, nonces, tickets, _⟩ := pskAnsweredIs
  simp +decide [pskExtended, commitMessage, applyMessage, bumpWrite, bump, append, failed,
    closed, canceled, suite, hash, psk, epoch, sequence, early, now, response, request, client,
    server, nonces, tickets]

/-- The server's Finished record: the second record under its handshake key. -/
def pskFinishedWire : Bytes :=
  recordBytes ⟨23, 0x0303, inner 22 (encode (.finished finishedBytes)) 0⟩

def pskFinishedEffects : List Effect :=
  [.wire pskFinishedWire] ++
    compatibilityEffects ticketCodec pskConfig pskExtended [.finished finishedBytes] ++
    messageEffects ticketCodec crypto pskConfig pskExtended .server (.finished finishedBytes)

theorem pskFinishedStep :
    Step ticketCodec crypto pskConfig pskExtended (.send (.finished finishedBytes)) pskFinished
      pskFinishedEffects := by
  obtain ⟨failed, closed, canceled, phase, suite, hash, psk, epoch, sequence, _⟩ := pskExtendedIs
  have record : SendRecord ticketCodec crypto pskConfig pskExtended 22
      (encode (.finished finishedBytes)) (bumpWrite pskConfig pskExtended 22)
      pskFinishedWire := by
    apply SendRecord.encrypted (padding := 0) (info := info)
    all_goals simp +decide [SendContentOk, epoch, sequence, suite]
  have chunk : SendChunks ticketCodec crypto pskConfig pskExtended
      (encode (.finished finishedBytes)) (bumpWrite pskConfig pskExtended 22)
      [.wire pskFinishedWire] := by
    simpa only [List.append_nil] using
      SendChunks.more pskExtended _ _ (encode (.finished finishedBytes)) []
        pskFinishedWire [] (by decide +kernel) record (SendChunks.done _)
  exact Step.send pskExtended _ (.finished finishedBytes) .clientStart _ failed closed canceled
    (by simp [phase, psk, serverConfig, config])
    (by simp +decide [phase, psk, hash, finished, finishedBytes, serverConfig, config])
    trivial
    (by simp +decide)
    chunk chunk.one_record (by simp only [pskExtended, bumpWrite_outgoing, pskAnswered, pskHeard, commitMessage_outgoing]; rfl) _ _ (Emit.all _ _)

theorem pskFinishedIs : pskFinished.failed = false ∧ pskFinished.writeClosed = false ∧
    pskFinished.writeCanceled = false ∧ pskFinished.phase = .clientStart ∧
    pskFinished.suite = 0x1301 ∧ pskFinished.write.epoch = .application false ∧
    pskFinished.write.sequence = 0 ∧ pskFinished.earlyOffered = false ∧
    pskFinished.nowMs = 0 ∧ pskFinished.initialRequest = none ∧
    pskFinished.clientFinished = false ∧ pskFinished.serverFinished = true ∧
    pskFinished.ticketNonces = [] ∧ pskFinished.tickets = [] := by
  obtain ⟨failed, closed, canceled, phase, suite, _, _, _, _, early, now, _, request, client, _,
    nonces, tickets⟩ := pskExtendedIs
  simp +decide [pskFinished, commitMessage, applyMessage, installApplication, setTraffic,
    bumpWrite, append, failed, closed, canceled, phase, suite, early, now, request, client, nonces,
    tickets]

/-- The server's NewSessionTicket record: the first record under its
application key. -/
def ticketWire : Bytes :=
  recordBytes ⟨23, 0x0303, inner 22 (encode (.newSessionTicket ticket)) 0⟩

def ticketEffects : List Effect :=
  [.wire ticketWire] ++
    compatibilityEffects ticketCodec pskConfig pskFinished [.newSessionTicket ticket] ++
    messageEffects ticketCodec crypto pskConfig pskFinished .server (.newSessionTicket ticket)

theorem ticketStep :
    Step ticketCodec crypto pskConfig pskFinished (.send (.newSessionTicket ticket)) pskTicketed
      ticketEffects := by
  obtain ⟨failed, closed, canceled, phase, suite, epoch, sequence, _, _, request, client, server,
    nonces, _⟩ := pskFinishedIs
  have record : SendRecord ticketCodec crypto pskConfig pskFinished 22
      (encode (.newSessionTicket ticket)) (bumpWrite pskConfig pskFinished 22) ticketWire := by
    apply SendRecord.encrypted (padding := 0) (info := info)
    all_goals simp +decide [SendContentOk, epoch, sequence, suite]
  have chunk : SendChunks ticketCodec crypto pskConfig pskFinished
      (encode (.newSessionTicket ticket)) (bumpWrite pskConfig pskFinished 22)
      [.wire ticketWire] := by
    simpa only [List.append_nil] using
      SendChunks.more pskFinished _ _ (encode (.newSessionTicket ticket)) []
        ticketWire [] (by decide +kernel) record (SendChunks.done _)
  exact Step.send pskFinished _ (.newSessionTicket ticket) .clientStart _ failed closed canceled
    (by simp [phase, request, client, server, serverConfig, config])
    (by simp +decide [request, client, server])
    (by simp +decide [nonces, serverConfig, config])
    (by simp +decide [Codec.encodable, Tls.Body.syn, Tls.newSessionTicketG, Tls.extsG,
      Tls.listVec, Tls.Bound.Holds, Tls.vec])
    chunk chunk.one_record (by simp only [pskFinished, bumpWrite_outgoing, pskExtended, pskAnswered, pskHeard, commitMessage_outgoing]; rfl) _ _ (Emit.all _ _)

theorem ticketedTickets : pskTicketed.tickets = [] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nonces, tickets⟩ := pskFinishedIs
  simp +decide [pskTicketed, commitMessage, applyMessage, bumpWrite, nonces, tickets, serverConfig,
    config]

/-! ## The run -/

def ticketStates : Nat → State
  | 0 => serverStart | 1 => pskHeard | 2 => pskAnswered | 3 => pskExtended | 4 => pskFinished
  | _ => pskTicketed

def ticketInputs : Nat → Input
  | 0 => .record (recordBytes pskRecord)
  | 1 => .send (.serverHello pskReply)
  | 2 => .send (.encryptedExtensions [])
  | 3 => .send (.finished finishedBytes)
  | 4 => .send (.newSessionTicket ticket)
  | _ => .tick 0

def ticketEffectsAt : Nat → List Effect
  | 0 => pskReceiveEffects | 1 => pskReplyEffects | 2 => pskExtensionsEffects
  | 3 => pskFinishedEffects | 4 => ticketEffects | _ => []

/-- RFC 8446 section 2.2, the server's side of a PSK-only handshake, then a
ticket (section 4.6.1): the server accepts `pskHello`, selects its PSK,
sends EncryptedExtensions and its Finished, then a NewSessionTicket; the
clock inputs after it change nothing. -/
def ticketRun : Run ticketCodec crypto pskConfig where
  states := ticketStates
  inputs := ticketInputs
  effects := ticketEffectsAt
  supported := ticketSupported
  initial := rfl
  step n := by
    match n with
    | 0 => exact pskReceiveStep
    | 1 => exact pskReplyStep
    | 2 => exact pskExtensionsStep
    | 3 => exact pskFinishedStep
    | 4 => exact ticketStep
    | n + 5 =>
      have h := Step.tick (w := ticketCodec) (k := crypto) (cfg := pskConfig) pskTicketed 0
        (by set_option linter.unusedSimpArgs false in simp [pskTicketed, pskFinished, pskExtended, pskAnswered, pskHeard, serverStart, serverConfig, config, pskConfig, commit_nowMs, bumpWrite_nowMs, sentFlight_nowMs, clockLimit])
      rwa [tick_idle pskTicketed _ ticketedTickets] at h

#print axioms ticketRun

/-- The hypotheses of `LabeledRun.newSessionTicketEventOk` are met: in a
labeling of `ticketRun`, the log after step 4 holds the server's own
NewSessionTicket, and the theorem applies to it. -/
theorem ticketRun_newSessionTicketEventOk :
    ∃ r : LabeledRun ticketCodec crypto pskConfig, r.toRun = ticketRun ∧
      ∃ i : Nat, (hist (r.trace 5))[i]? =
          some (⟨true, .newSessionTicket ticket⟩ : Tls.HandshakeEvent) ∧
        Tls.NewSessionTicketOk (ticketNoncesOf ((hist (r.trace 5)).take i)) ticket := by
  obtain ⟨r, hr⟩ := ticketRun.labeled
  have limits : PskLimits pskConfig := fun p m external => by
    simp only [pskConfig, List.mem_singleton] at m
    subst m
    simp [externalPsk] at external
  have input : r.inputs 4 = .send (.newSessionTicket ticket) := congrArg (fun x => x.inputs 4) hr
  have step := r.labeled 4
  rw [input] at step
  have events := step.ticket_events
  have at_ : (hist (r.trace 5))[(hist (r.trace 4)).length]? =
      some ⟨true, .newSessionTicket ticket⟩ := by
    rw [r.trace_succ, hist_pushAll, events, List.getElem?_append_right (Nat.le_refl _)]
    simp [messageEvent, serverConfig]
  exact ⟨r, hr, _, at_, r.newSessionTicketEventOk limits (by simp [serverConfig]) at_⟩

#print axioms ticketRun_newSessionTicketEventOk

end

end HandshakeExample

end TlsEngine
