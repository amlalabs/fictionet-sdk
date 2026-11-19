import TlsServerFinishedExample
import TlsPostAuthExample

/-! # A server receives a post-handshake client Finished

The peer of `cvRun` and `postRun`, on the server's side. RFC 8446 section
4.6.2: the PSK server of `ticketFinishedRun` accepts a ClientHello that
also offers post_handshake_auth (section 4.2.6), completes the PSK-only
handshake and receives the client's main Finished. Once connected it sends
a CertificateRequest with a fresh one-octet context under its application
key, and receives the client's answer under the client application key: an
empty Certificate with that context (section 4.4.2: a client without a
certificate sends an empty list; the server accepts an unauthenticated
client) and the client's Finished (section 4.4.4). Its log then holds a
client Finished after the main handshake is complete, so
`KeysAgree.peerApplication` is met with a real key:
`postServerRun_peerFinished` shows that Finished was checked against the
environment's client application traffic secret.
-/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

@[local simp] theorem encode_eq_spa (w : Codec) (m : Body) : w.encode m = encode m := rfl

/-- `pskHello` with post_handshake_auth, before the pre_shared_key
extension, which stays last (RFC 8446 section 4.2.11). -/
def pskPostHello : ClientHello :=
  ⟨0x0303, List.replicate 32 0, [], [0x1301], [0], some [
    ⟨43, [2, 3, 4]⟩, ⟨45, [1, 0]⟩, ⟨49, []⟩, ⟨41, offeredBytes⟩]⟩

/-- RFC 8446 sections 4.3.2 and 4.6.2: the server's post-handshake
request. Its context is the crypto services' fresh octet; its one
extension is signature_algorithms offering ed25519. -/
def serverPostRequest : CertificateRequest := ⟨[0], [⟨13, [0, 2, 8, 7]⟩]⟩

/-- RFC 8446 section 4.4.2: the client's empty answer to it. -/
def clientEmptyCertificate : Certificate := ⟨[0], []⟩

/-- The ticket codec's extensions, also decoding post_handshake_auth in a
ClientHello. -/
def spExtension (place : Place) (kind : UInt16) (bytes : Bytes) : Option ExtValue :=
  match place, kind with
  | .ch, 49 => if bytes = [] then some .empty else none
  | _, _ => ticketExtension place kind bytes

/-- The ticket codec's messages, also decoding `pskPostHello` and the
client's empty Certificate. -/
def spMessage (bytes : Bytes) : Decode :=
  if bytes = encode (.clientHello pskPostHello) then .message (.clientHello pskPostHello) []
  else if bytes = encode (.certificate clientEmptyCertificate) then
    .message (.certificate clientEmptyCertificate) []
  else ticketMessage bytes

def spCodec : Codec := { ticketCodec with decode := spMessage, extension := spExtension }

theorem spExtension_cases {p : Place} {t : UInt16} {b : Bytes} {v : ExtValue}
    (h : spExtension p t b = some v) :
    (p = .ch ∧ t = 49 ∧ b = [] ∧ v = .empty) ∨
    ticketExtension p t b = some v := by
  unfold spExtension at h
  split at h
  · split at h
    · cases h; exact Or.inl ⟨rfl, rfl, by assumption, rfl⟩
    · cases h
  · exact Or.inr h

theorem spExtension_old {p : Place} {t : UInt16} {b : Bytes} {v : ExtValue}
    (h : ticketExtension p t b = some v) : spExtension p t b = some v := by
  unfold spExtension
  split
  · simp [ticketExtension, pskExtension, retryExtension, extension] at h
  · exact h

theorem spCodec_extensions : CodecExtensions spCodec := by
  have old := ticketCodec_extensions
  constructor
  · intro p t b v inter dec
    rcases spExtension_cases dec with ⟨rfl, rfl, rfl, rfl⟩ | h
    · exact ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), trivial, rfl⟩
    · exact old.sound p t b v inter h
  · intro p t b v inter dec
    rcases spExtension_cases dec with ⟨rfl, rfl, rfl, rfl⟩ | h
    · rfl
    · exact spExtension_old (old.context p t b v inter h)

theorem pskPostHello_encodable : spCodec.encodable (.clientHello pskPostHello) := by
  simp +decide [Codec.encodable, Tls.Body.syn, Tls.clientHelloG, Tls.extsG, Tls.listVec,
    Tls.extensionG, Tls.Bound.Holds, Tls.vec, pskPostHello, offeredBytes]

theorem serverPostRequest_encodable : spCodec.encodable (.certificateRequest serverPostRequest) := by
  simp +decide [Codec.encodable, Tls.Body.syn, Tls.certificateRequestG, serverPostRequest,
    Tls.extsG, Tls.listVec, Tls.extensionG, Tls.Bound.Holds, Tls.vec, Tls.u16, Tls.be]

/-- RFC 8446 sections 4.2.3, 4.3.2 and 4.6.2: the server's sender rules
for its post-handshake request, at a connected state whose random counter
gives the context. -/
theorem serverPostRequest_sender (c : State)
    (counter : crypto.fresh c.randomCounter 1 = [0]) :
    SenderChecks spCodec crypto pskConfig c.nowMs c .server
      (.certificateRequest serverPostRequest) := by
  refine ⟨fun _ => ⟨by decide, counter.symm⟩, ?_, ?_, ?_, ?_⟩
  · intro ss h
    obtain ⟨d, found, dec⟩ := h
    have hd : findExt serverPostRequest.extensions 13 = some [0, 2, 8, 7] := by decide
    rw [hd] at found
    cases found
    have known : spExtension .cr 13 [0, 2, 8, 7] = some (.schemes [0x0807]) := by decide
    have dec' : spExtension .cr 13 [0, 2, 8, 7] = some (.schemes ss) := dec
    rw [known] at dec'
    cases dec'
    refine ⟨fun scheme mem => ?_, fun i j a b _ ha _ s1 => ?_⟩
    · simp only [List.mem_singleton] at mem
      subst mem
      exact ⟨by decide, Or.inl (by simp [pskConfig, serverConfig, config])⟩
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
        subst ha
        exact absurd s1 (by decide)
      | succ i => simp at ha
  · intro ss h
    obtain ⟨d, found, _⟩ := h
    have hd : findExt serverPostRequest.extensions 50 = none := by decide
    rw [hd] at found
    cases found
  · intro e mem
    simp only [serverPostRequest, List.mem_singleton] at mem
    subst mem
    refine ⟨⟨(Tls.ExtType.signatureAlgorithms, [.ch, .cr]), by simp [Tls.extTable], rfl,
      by simp⟩, fun _ => ?_⟩
    unfold Tls.ExtBodyValid
    repeat (first
      | exact Or.inl ⟨rfl, Or.inr rfl, [0x0807], by
          simp +decide [Tls.signatureSchemeListG, Tls.u16Vec, Tls.vec, Tls.Grammar.Parses,
            Tls.Bound.Holds, Tls.u16, Tls.be]⟩
      | apply Or.inr)
  · intro fs h
    obtain ⟨d, found, _⟩ := h
    simp [serverPostRequest, Tls.findExt, Tls.ExtType.oidFilters] at found

theorem clientEmptyCertificate_encodable : spCodec.encodable (.certificate clientEmptyCertificate) := by
  simp +decide [Codec.encodable, Tls.Body.syn, Tls.certificateG, clientEmptyCertificate,
    Tls.listVec, Tls.Bound.Holds, Tls.vec]

theorem spFraming : CodecFraming spCodec := by
  have old := ticketFraming
  refine ⟨fun bytes m rest decoded => ?_, fun frame len => ?_⟩
  · simp only [spCodec, spMessage] at decoded
    split_ifs at decoded with h h'
    · injection decoded with hm hr
      subst hm hr
      exact ⟨by simp only [List.append_nil]; exact h, pskPostHello_encodable⟩
    · injection decoded with hm hr
      subst hm hr
      exact ⟨by simp only [List.append_nil]; exact h', clientEmptyCertificate_encodable⟩
    · exact old.1 bytes m rest decoded
  · simp only [spCodec, spMessage]
    split_ifs
    · simp
    · simp
    · exact old.2 frame len

theorem spSupported : Supported spCodec crypto pskConfig := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, _, a19,
    a20, a21, _, a23⟩ := ticketSupported
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
    spFraming, a19, a20, ⟨a21.1, a21.2, a21.3, a21.4, a21.5, a21.6, a21.7⟩,
    spCodec_extensions, a23⟩

theorem spWhole (m : Body) (decoded : spCodec.decode (encode m) = .message m []) :
    Frame (encode m) (encode m) [] := by
  have valid := (spFraming.1 _ m [] decoded).2
  exact ⟨by simp, by simpa using frameLength_encode spCodec m valid.2 []⟩

/-! ## Receiving and sending, for this codec and configuration -/

/-- A successful encrypted record receive of one whole client handshake
message, for any protected read epoch. -/
theorem spReceiveStep (c : State) (m : Body) (record : TLSPlaintext) (phase : Phase)
    (ready : c.failed = false ∧ c.readClosed = false ∧ c.readCanceled = false ∧
      c.incomingFragment = [] ∧ (readTraffic pskConfig c).epoch ≠ .plaintext ∧
      c.suite = 0x1301 ∧ (readTraffic pskConfig c).sequence < 2 ^ 64)
    (reads : ReadsRecords pskConfig c)
    (framed : decodeRecord (recordBytes record) = .ok record ∧
      spCodec.decode (encode m) = .message m [] ∧ record.ctype = 23 ∧
      record.fragment = inner 22 (encode m) 0 ∧
      (inner 22 (encode m) 0).length ≤ 16385 ∧ encode m ≠ [])
    (recordGood : Good (recordChecks pskConfig c record))
    (order : nextPhase spCodec (bumpRead pskConfig { c with earlySkipEnded := true }) .client m =
      some phase)
    (checked : Good (handshakeChecks spCodec crypto pskConfig
      (bumpRead pskConfig { c with earlySkipEnded := true }) .client m)) :
    Step spCodec crypto pskConfig c (.record (recordBytes record))
      { commitMessage spCodec crypto pskConfig
          (bumpRead pskConfig { c with earlySkipEnded := true }) .client m phase with
          incomingFragment := [] }
      (messageEffects spCodec crypto pskConfig
        (bumpRead pskConfig { c with earlySkipEnded := true }) .client m) := by
  apply Step.receive _ _ _ record _ ready.1 ready.2.1 reads framed.1
  apply ReceiveRecord.encrypted (info := info) (clear := inner 22 (encode m) 0)
    (content := encode m) (kind := 22)
  · exact recordGood
  · exact framed.2.2.1
  · simp only [crypto, ready.2.2.2.2.2.1]
    rfl
  · exact ready.2.2.2.2.1
  · exact ready.2.2.2.2.2.2
  · simp only [crypto, framed.2.2.2.1]
  · exact framed.2.2.2.2.1
  · simp [inner, splitInner]
  · apply Deliver.handshake
    · unfold bumpRead; split <;> exact ready.2.2.1
    · have fragment : (bumpRead pskConfig { c with earlySkipEnded := true }).incomingFragment = [] := by
        unfold bumpRead; split <;> exact ready.2.2.2.1
      simp [contentChecks, goodNil, goodCons, framed.2.2.2.2.2, fragment]
    · rw [show (bumpRead pskConfig { c with earlySkipEnded := true }).incomingFragment ++ encode m =
          encode m by unfold bumpRead; split <;> simp [ready.2.2.2.1]]
      convert Consume.message _ _ _ (encode m) (encode m) [] m _ [] 0
        (spWhole m framed.2.1) framed.2.1
        (ReceiveHandshake.accept _ m [] phase order checked (by simp)) (Consume.empty _)
        using 1 <;> simp only [List.append_nil, pskConfig, serverConfig, config, Side.peer]

/-! ## The server's states -/

attribute [local simp] pskCodec pskExtension pskConfig pskHello externalPsk offered offeredBytes
  ticketCodec ticketExtension ticketMessage pskReply spCodec spExtension spMessage pskPostHello
  serverPostRequest clientEmptyCertificate serverConfig config
attribute [local simp] crypto info Tls.ClientHello.exts Tls.ServerHello.exts retryCodec
  retryExtension extension findExt Has ExtIs grouped modes helloOf Tls.HashAlg.length
  Tls.suiteHash Side.peer recordTraffic writeTraffic readTraffic trafficSuite
attribute [local simp] placeVersions placeGroups placeSchemes placeShares placeCertificateTypes
  placeVersion placeShare placeCertificateType placeOffered placeModes placeSelected
attribute [local simp] goodNil goodCons handshakeChecks messageChecks quicChecks Tls.QuicExt helloChecks
  commonHelloChecks ServerChecks extChecks extTypes placements interpreted Responses nextPhase
  SenderChecks selectedIndex selectedShare selectedPsk selectedIdentity SelectedBinder
  recordChecks contentChecks boundaryMessage

/-- `pskPostHello`, in the record a server receives. -/
def spRecord : TLSPlaintext := ⟨22, 0x0301, encode (.clientHello pskPostHello)⟩

def spHeard : State :=
  { commitMessage spCodec crypto pskConfig serverStart .client (.clientHello pskPostHello)
      .answerHello with incomingFragment := [] }

def spAnswered : State :=
  commitMessage spCodec crypto pskConfig spHeard .server (.serverHello pskReply) .encryptedExtensions

def spExtended : State :=
  commitMessage spCodec crypto pskConfig (bumpWrite pskConfig spAnswered 22) .server
    (.encryptedExtensions []) .serverAuth

def spFinished : State :=
  commitMessage spCodec crypto pskConfig (bumpWrite pskConfig spExtended 22) .server
    (.finished finishedBytes) .clientStart

/-- The server after a received client message. -/
def spRecv (c : State) (m : Body) (phase : Phase) : State :=
  { commitMessage spCodec crypto pskConfig (bumpRead pskConfig { c with earlySkipEnded := true })
      .client m phase with incomingFragment := [] }

def spRecvEffects (c : State) (m : Body) : List Effect :=
  messageEffects spCodec crypto pskConfig (bumpRead pskConfig { c with earlySkipEnded := true })
    .client m

def spConnected : State := spRecv spFinished (.finished finishedBytes) .connected

def spRequested : State :=
  commitMessage spCodec crypto pskConfig (bumpWrite pskConfig spConnected 22) .server
    (.certificateRequest serverPostRequest) .connected

def spCertified : State := spRecv spRequested (.certificate clientEmptyCertificate) .connected

def spDone : State := spRecv spCertified (.finished finishedBytes) .connected

/-! ## The steps -/

theorem spHeardIs : spHeard.failed = false ∧ spHeard.writeClosed = false ∧
    spHeard.writeCanceled = false ∧ spHeard.phase = .answerHello ∧
    spHeard.hello = some pskPostHello ∧ spHeard.firstHello = some pskPostHello ∧
    spHeard.retry = none ∧ spHeard.randomCounter = 2 ∧ spHeard.localShares = [] ∧
    spHeard.nowMs = 0 ∧ spHeard.write.epoch = .plaintext ∧ spHeard.earlyOffered = false ∧
    spHeard.firstServerMessage = false := by
  simp +decide [spHeard, commitMessage, applyMessage, installEarly, earlyPsk, serverStart,
    serverConfig, config, append, pskByIdentity]

theorem spHelloDecoded :
    spCodec.decode (encode (.clientHello pskPostHello)) = .message (.clientHello pskPostHello) [] := by
  simp only [spCodec, spMessage, ↓reduceIte]

def spReceiveEffects : List Effect :=
  messageEffects spCodec crypto pskConfig serverStart .client (.clientHello pskPostHello) ++ []

theorem spHelloStep :
    Step spCodec crypto pskConfig serverStart (.record (recordBytes spRecord)) spHeard
      spReceiveEffects := by
  have accept := ReceiveHandshake.accept (w := spCodec) (k := crypto) (cfg := pskConfig)
    serverStart (.clientHello pskPostHello) [] .answerHello
    (by simp [serverStart, serverConfig, config])
    (by simp +decide [serverStart, serverConfig, config]) (by simp)
  have consume := Consume.message serverStart _ _ (encode (.clientHello pskPostHello))
    (encode (.clientHello pskPostHello)) [] (.clientHello pskPostHello) _ [] 0
    (spWhole _ spHelloDecoded) spHelloDecoded accept (Consume.empty _)
  have deliver := Deliver.handshake (w := spCodec) (k := crypto) (cfg := pskConfig)
    serverStart _ (encode (.clientHello pskPostHello)) _ _ (by rfl)
    (by simp [contentChecks, encode, Tls.handshakeG, Tls.u8, serverStart]) consume
  have record := ReceiveRecord.plain (w := spCodec) (k := crypto) (cfg := pskConfig)
    serverStart _ spRecord _ (by decide +kernel) (by simp +decide)
    (by rfl) (by simpa [spRecord] using deliver)
  exact Step.receive serverStart _ (recordBytes spRecord) spRecord _
    (by rfl) (by rfl) (by simp [ReadsRecords, OwesFlight, serverConfig, serverStart]) (by decide +kernel) record

theorem spReplyChecks :
    Good (handshakeChecks spCodec crypto pskConfig spHeard .server (.serverHello pskReply)) ∧
    SenderChecks spCodec crypto pskConfig spHeard.nowMs spHeard .server (.serverHello pskReply) := by
  obtain ⟨_, _, _, _, hello, first, retry, _, shares, now, _, _, _⟩ := spHeardIs
  have b43 := pskReply_bodies.1
  have b41 := pskReply_bodies.2
  simp +decide [hello, first, retry, shares, now, serverConfig, config,
    SentServerHello, pskByIdentity, binder, binderTranscript, finished]
  exact ⟨b43, b41⟩

def spReplyEffects : List Effect :=
  [.wire pskReplyWire] ++
    compatibilityEffects spCodec pskConfig spHeard [.serverHello pskReply] ++
    messageEffects spCodec crypto pskConfig spHeard .server (.serverHello pskReply)

theorem spReplyStep :
    Step spCodec crypto pskConfig spHeard (.send (.serverHello pskReply)) spAnswered
      spReplyEffects := by
  obtain ⟨failed, closed, canceled, _, _, _, _, _, _, _, epoch, _, _⟩ := spHeardIs
  have chunk : SendChunks spCodec crypto pskConfig spHeard
      (encode (.serverHello pskReply)) spHeard [.wire pskReplyWire] := by
    simpa only [List.append_nil] using
      SendChunks.more spHeard spHeard spHeard (encode (.serverHello pskReply)) []
        pskReplyWire [] (by decide +kernel)
        (SendRecord.plain (w := spCodec) spHeard 22 (encode (.serverHello pskReply))
          0x0303 (by simp [epoch, serverConfig, config]) (by decide) (by decide +kernel)
          (Or.inl rfl) (by simp [SendContentOk, encode, Tls.handshakeG, Tls.u8, Tls.be]))
        (SendChunks.done spHeard)
  exact Step.send spHeard spHeard (.serverHello pskReply) .encryptedExtensions _
    failed closed canceled (by simp +decide)
    spReplyChecks.1 spReplyChecks.2
    (by simp +decide [Codec.encodable, Tls.Body.syn, Tls.serverHelloG, Tls.extsG, Tls.listVec,
      Tls.extensionG, Tls.Bound.Holds, Tls.vec])
    chunk chunk.one_record (by simp only [spHeard, commitMessage_outgoing]; rfl) _ _ (Emit.all _ _)

theorem spAnsweredIs : spAnswered.failed = false ∧ spAnswered.writeClosed = false ∧
    spAnswered.writeCanceled = false ∧ spAnswered.phase = .encryptedExtensions ∧
    spAnswered.hello = some pskPostHello ∧ spAnswered.suite = 0x1301 ∧
    spAnswered.hash = .sha256 ∧ spAnswered.selectedPsk = some 0 ∧
    spAnswered.write.epoch = .handshake ∧ spAnswered.write.sequence = 0 ∧
    spAnswered.earlyOffered = false ∧ spAnswered.nowMs = 0 := by
  simp +decide [spAnswered, spHeard, commitMessage, applyMessage, installEarly, earlyPsk,
    installHandshake, serverStart, serverConfig, config, append, pskByIdentity]

def spExtensionsEffects : List Effect :=
  [.wire pskExtensionsWire] ++
    compatibilityEffects spCodec pskConfig spAnswered [.encryptedExtensions []] ++
    messageEffects spCodec crypto pskConfig spAnswered .server (.encryptedExtensions [])

theorem spExtensionsStep :
    Step spCodec crypto pskConfig spAnswered (.send (.encryptedExtensions [])) spExtended
      spExtensionsEffects := by
  obtain ⟨failed, closed, canceled, phase, hello, suite, _, _, epoch, sequence, _⟩ := spAnsweredIs
  have record : SendRecord spCodec crypto pskConfig spAnswered 22
      (encode (.encryptedExtensions [])) (bumpWrite pskConfig spAnswered 22)
      pskExtensionsWire := by
    apply SendRecord.encrypted (padding := 0) (info := info)
    all_goals simp +decide [SendContentOk, epoch, sequence, suite]
  have chunk : SendChunks spCodec crypto pskConfig spAnswered
      (encode (.encryptedExtensions [])) (bumpWrite pskConfig spAnswered 22)
      [.wire pskExtensionsWire] := by
    simpa only [List.append_nil] using
      SendChunks.more spAnswered _ _ (encode (.encryptedExtensions [])) []
        pskExtensionsWire [] (by decide +kernel) record (SendChunks.done _)
  exact Step.send spAnswered _ (.encryptedExtensions []) .serverAuth _ failed closed canceled
    (by simp [phase, serverConfig, config]) (by simp +decide [eeChecks, hello])
    (by simp +decide [hello, serverConfig, config])
    (by simp +decide [Codec.encodable, Tls.Body.syn, Tls.encryptedExtensionsG, Tls.extsG,
      Tls.listVec, Tls.Bound.Holds, Tls.vec])
    chunk chunk.one_record (by simp only [spAnswered, spHeard, commitMessage_outgoing]; rfl) _ _ (Emit.all _ _)

theorem spExtendedIs : spExtended.failed = false ∧ spExtended.writeClosed = false ∧
    spExtended.writeCanceled = false ∧ spExtended.phase = .serverAuth ∧
    spExtended.suite = 0x1301 ∧ spExtended.hash = .sha256 ∧
    spExtended.selectedPsk = some 0 ∧
    spExtended.write.epoch = .handshake ∧ spExtended.write.sequence = 1 := by
  obtain ⟨failed, closed, canceled, _, _, suite, hash, psk, epoch, sequence, _⟩ := spAnsweredIs
  simp +decide [spExtended, commitMessage, applyMessage, bumpWrite, bump, append, failed,
    closed, canceled, suite, hash, psk, epoch, sequence]

def spFinishedEffects : List Effect :=
  [.wire pskFinishedWire] ++
    compatibilityEffects spCodec pskConfig spExtended [.finished finishedBytes] ++
    messageEffects spCodec crypto pskConfig spExtended .server (.finished finishedBytes)

theorem spFinishedStep :
    Step spCodec crypto pskConfig spExtended (.send (.finished finishedBytes)) spFinished
      spFinishedEffects := by
  obtain ⟨failed, closed, canceled, phase, suite, hash, psk, epoch, sequence⟩ := spExtendedIs
  have record : SendRecord spCodec crypto pskConfig spExtended 22
      (encode (.finished finishedBytes)) (bumpWrite pskConfig spExtended 22)
      pskFinishedWire := by
    apply SendRecord.encrypted (padding := 0) (info := info)
    all_goals simp +decide [SendContentOk, epoch, sequence, suite]
  have chunk : SendChunks spCodec crypto pskConfig spExtended
      (encode (.finished finishedBytes)) (bumpWrite pskConfig spExtended 22)
      [.wire pskFinishedWire] := by
    simpa only [List.append_nil] using
      SendChunks.more spExtended _ _ (encode (.finished finishedBytes)) []
        pskFinishedWire [] (by decide +kernel) record (SendChunks.done _)
  exact Step.send spExtended _ (.finished finishedBytes) .clientStart _ failed closed canceled
    (by simp [phase, psk, serverConfig, config])
    (by simp +decide [phase, psk, hash, finished, finishedBytes, serverConfig, config])
    trivial
    (by simp +decide)
    chunk chunk.one_record (by simp only [spExtended, bumpWrite_outgoing, spAnswered, spHeard,
      commitMessage_outgoing]; rfl) _ _ (Emit.all _ _)

theorem spFinishedIs : spFinished.failed = false ∧ spFinished.readClosed = false ∧
    spFinished.readCanceled = false ∧ spFinished.incomingFragment = [] ∧
    spFinished.read.epoch = .handshake ∧ spFinished.read.sequence = 0 ∧
    spFinished.suite = 0x1301 ∧ spFinished.earlyAccepted = false ∧
    spFinished.phase = .clientStart ∧ spFinished.initialRequest = none ∧
    spFinished.serverFinished = true ∧ spFinished.clientFinished = false ∧
    spFinished.hash = .sha256 := by
  simp +decide [spFinished, spExtended, spAnswered, spHeard, commitMessage, applyMessage,
    installEarly, earlyPsk, installHandshake, installApplication, setTraffic, bumpWrite, bump,
    serverStart, append, pskByIdentity, serverConfig, config]

/-- Nothing the server sealed is held at the three reads of this run. -/
theorem spFinished_outgoing : spFinished.outgoing = [] := by
  simp +decide [spFinished, spExtended, spAnswered, spHeard, commitMessage, applyMessage,
    installEarly, earlyPsk, installHandshake, installApplication, setTraffic, bumpWrite, bump,
    serverStart, append, pskByIdentity, serverConfig, config]

/-- The client's main Finished, as `clientFinishedRecord`. -/
theorem spConnectedStep :
    Step spCodec crypto pskConfig spFinished (.record (recordBytes clientFinishedRecord))
      spConnected (spRecvEffects spFinished (.finished finishedBytes)) := by
  obtain ⟨failed, rclosed, rcanceled, fragment, epoch, sequence, suite, early, phase, request,
    server, client, hash⟩ := spFinishedIs
  exact spReceiveStep spFinished (.finished finishedBytes) clientFinishedRecord .connected
    ⟨failed, rclosed, rcanceled, fragment, by simp [epoch, early, serverConfig, config], suite,
      by simp [sequence, early, serverConfig, config]⟩
    (by simp [ReadsRecords, OwesFlight, serverConfig, config, phase, spFinished_outgoing])
    (by decide +kernel)
    (by simp +decide [epoch, early])
    (by simp [bumpRead, early, phase, request, serverConfig, config])
    (by simp +decide [bumpRead, bump, early, phase, request, server, client, hash, finished,
      finishedBytes])

theorem spConnectedIs : spConnected.failed = false ∧ spConnected.writeClosed = false ∧
    spConnected.writeCanceled = false ∧ spConnected.phase = .connected ∧
    spConnected.hello = some pskPostHello ∧ spConnected.suite = 0x1301 ∧
    spConnected.write.epoch = .application false ∧ spConnected.write.sequence = 0 ∧
    spConnected.requestContexts = [] ∧ spConnected.requests = [] ∧
    spConnected.randomCounter = 3 ∧ spConnected.response = none ∧
    spConnected.updatePending = false ∧ spConnected.clientFinished = true ∧
    spConnected.serverFinished = true ∧ spConnected.outgoing = [] := by
  simp +decide [spConnected, spRecv, spFinished, spExtended, spAnswered, spHeard, commitMessage,
    applyMessage, installEarly, earlyPsk, installHandshake, installApplication, setTraffic,
    bumpWrite, bumpRead, bump, serverStart, append, pskByIdentity, serverConfig, config]

/-- The server's post-handshake request: the first record under its
application key. -/
def spRequestWire : Bytes :=
  recordBytes ⟨23, 0x0303, inner 22 (encode (.certificateRequest serverPostRequest)) 0⟩

def spRequestEffects : List Effect :=
  [.wire spRequestWire] ++
    compatibilityEffects spCodec pskConfig spConnected [.certificateRequest serverPostRequest] ++
    messageEffects spCodec crypto pskConfig spConnected .server
      (.certificateRequest serverPostRequest)

theorem spRequestStep :
    Step spCodec crypto pskConfig spConnected (.send (.certificateRequest serverPostRequest))
      spRequested spRequestEffects := by
  obtain ⟨failed, closed, canceled, phase, hello, suite, epoch, sequence, contexts, _, counter,
    _, _, _, _, outgoing⟩ := spConnectedIs
  have record : SendRecord spCodec crypto pskConfig spConnected 22
      (encode (.certificateRequest serverPostRequest)) (bumpWrite pskConfig spConnected 22)
      spRequestWire := by
    apply SendRecord.encrypted (padding := 0) (info := info)
    all_goals simp +decide [SendContentOk, epoch, sequence, suite]
  have chunk : SendChunks spCodec crypto pskConfig spConnected
      (encode (.certificateRequest serverPostRequest)) (bumpWrite pskConfig spConnected 22)
      [.wire spRequestWire] := by
    simpa only [List.append_nil] using
      SendChunks.more spConnected _ _ (encode (.certificateRequest serverPostRequest)) []
        spRequestWire [] (by decide +kernel) record (SendChunks.done _)
  exact Step.send (w := spCodec) (k := crypto) (cfg := pskConfig) spConnected _
    (.certificateRequest serverPostRequest) .connected _ failed closed
    canceled (by simp [phase])
    (by simp +decide [requestChecks, hello, contexts])
    (serverPostRequest_sender spConnected (by simp [counter, crypto]))
    serverPostRequest_encodable chunk chunk.one_record outgoing _ _ (Emit.all _ _)

/-- What the client's post-handshake messages are checked against: the
server, connected, holds its request and reads under the client
application key. -/
theorem spRequestedIs : spRequested.failed = false ∧ spRequested.readClosed = false ∧
    spRequested.readCanceled = false ∧ spRequested.incomingFragment = [] ∧
    spRequested.read.epoch = .application false ∧ spRequested.read.sequence = 0 ∧
    spRequested.suite = 0x1301 ∧ spRequested.earlyAccepted = false ∧
    spRequested.phase = .connected ∧ spRequested.response = none ∧
    spRequested.requests = [serverPostRequest] ∧ spRequested.peerCertificateType = 0 ∧
    spRequested.tickets = [] := by
  simp +decide [spRequested, spConnected, spRecv, spFinished, spExtended, spAnswered, spHeard,
    commitMessage, applyMessage, installEarly, earlyPsk, installHandshake, installApplication,
    setTraffic, bumpWrite, bumpRead, bump, serverStart, append, pskByIdentity, serverConfig, config]

theorem spRequested_outgoing : spRequested.outgoing = [] := by
  simp +decide [spRequested, spConnected, spRecv, spFinished, spExtended, spAnswered, spHeard,
    commitMessage, applyMessage, installEarly, earlyPsk, installHandshake, installApplication,
    setTraffic, bumpWrite, bumpRead, bump, serverStart, append, pskByIdentity, serverConfig, config]

/-- The client's empty Certificate: the first record under the client
application key. -/
def spCertificateRecord : TLSPlaintext :=
  ⟨23, 0x0303, inner 22 (encode (.certificate clientEmptyCertificate)) 0⟩

theorem spCertificateStep :
    Step spCodec crypto pskConfig spRequested (.record (recordBytes spCertificateRecord))
      spCertified (spRecvEffects spRequested (.certificate clientEmptyCertificate)) := by
  obtain ⟨failed, rclosed, rcanceled, fragment, epoch, sequence, suite, early, phase, response,
    requests, kind, _⟩ := spRequestedIs
  exact spReceiveStep spRequested (.certificate clientEmptyCertificate) spCertificateRecord
    .connected
    ⟨failed, rclosed, rcanceled, fragment, by simp [epoch, early, serverConfig, config], suite,
      by simp [sequence, early, serverConfig, config]⟩
    (by simp [ReadsRecords, OwesFlight, serverConfig, config, phase, spRequested_outgoing])
    (by decide +kernel)
    (by simp +decide [epoch, early])
    (by simp [bumpRead, early, phase, response])
    (by simp +decide [bumpRead, bump, early, phase, response, requests, kind, certificateChecks,
      certificateFailure, requestFor, certificateType, certificateExtensions])

theorem spCertifiedIs : spCertified.failed = false ∧ spCertified.readClosed = false ∧
    spCertified.readCanceled = false ∧ spCertified.incomingFragment = [] ∧
    spCertified.read.epoch = .application false ∧ spCertified.read.sequence = 1 ∧
    spCertified.suite = 0x1301 ∧ spCertified.earlyAccepted = false ∧
    spCertified.phase = .connected ∧
    (spCertified.response.map AuthResponse.awaitingFinished) = some true ∧
    spCertified.hash = .sha256 ∧ spCertified.tickets = [] := by
  obtain ⟨failed, rclosed, rcanceled, _, epoch, sequence, suite, early, phase, response,
    requests, _, tickets⟩ := spRequestedIs
  have hash : spRequested.hash = .sha256 := by
    simp +decide [spRequested, spConnected, spRecv, spFinished, spExtended, spAnswered, spHeard,
      commitMessage, applyMessage, installEarly, earlyPsk, installHandshake, installApplication,
      setTraffic, bumpWrite, bumpRead, bump, serverStart, append, pskByIdentity, serverConfig,
      config]
  simp +decide [spCertified, spRecv, commitMessage, applyMessage, startResponse, bumpRead, bump,
    failed, rclosed, rcanceled, epoch, sequence, suite, early, phase, response, requests, hash,
    tickets,
    serverConfig, config]

theorem spCertified_outgoing : spCertified.outgoing = [] := by
  obtain ⟨failed, rclosed, rcanceled, _, epoch, sequence, suite, early, phase, response,
    requests, _, tickets⟩ := spRequestedIs
  simp +decide [spCertified, spRecv, commitMessage, applyMessage, startResponse, bumpRead, bump,
    failed, rclosed, rcanceled, epoch, sequence, suite, early, phase, response, requests,
    tickets, spRequested_outgoing, serverConfig, config]

/-- The client's post-handshake Finished: the second record under the
client application key. -/
def spFinishedRecord : TLSPlaintext := ⟨23, 0x0303, inner 22 (encode (.finished finishedBytes)) 0⟩

theorem spDoneStep :
    Step spCodec crypto pskConfig spCertified (.record (recordBytes spFinishedRecord))
      spDone (spRecvEffects spCertified (.finished finishedBytes)) := by
  obtain ⟨failed, rclosed, rcanceled, fragment, epoch, sequence, suite, early, phase, awaiting,
    hash⟩ := spCertifiedIs
  obtain ⟨resp, hresp, hfin⟩ : ∃ a, spCertified.response = some a ∧ a.awaitingFinished = true := by
    simpa using awaiting
  exact spReceiveStep spCertified (.finished finishedBytes) spFinishedRecord .connected
    ⟨failed, rclosed, rcanceled, fragment, by simp [epoch, early, serverConfig, config], suite,
      by simp [sequence, early, serverConfig, config]⟩
    (by simp [ReadsRecords, OwesFlight, serverConfig, config, phase, spCertified_outgoing])
    (by decide +kernel)
    (by simp +decide [epoch, early])
    (by simpa [bumpRead, early, phase] using awaiting)
    (by simp +decide [bumpRead, bump, early, phase, hash.1, hresp, hfin, finished, finishedBytes])

theorem spDoneTickets : spDone.tickets = [] := by
  obtain ⟨_, _, _, _, _, _, _, early, phase, _, _, tickets⟩ := spCertifiedIs
  simp [spDone, spRecv, commitMessage, applyMessage, bumpRead, early, phase, tickets]

/-- RFC 8446 section 4.6.2: after the empty Certificate the answer waits
for the client's Finished; after the Finished nothing is outstanding. -/
theorem spPosts : (progressOf spCertified).post = .gotCertificate [] false ∧
    (progressOf spDone).post = .idle [] := by
  obtain ⟨_, _, _, _, _, _, _, early, phase, response, requests, _⟩ := spRequestedIs
  constructor <;>
    simp +decide [progressOf, postOf, spDone, spCertified, spRecv, commitMessage, applyMessage,
      startResponse, bumpRead, bump, early, phase, response, requests]

/-! ## The run -/

def spStates : Nat → State
  | 0 => serverStart | 1 => spHeard | 2 => spAnswered | 3 => spExtended | 4 => spFinished
  | 5 => spConnected | 6 => spRequested | 7 => spCertified | _ => spDone

def spInputs : Nat → Input
  | 0 => .record (recordBytes spRecord)
  | 1 => .send (.serverHello pskReply)
  | 2 => .send (.encryptedExtensions [])
  | 3 => .send (.finished finishedBytes)
  | 4 => .record (recordBytes clientFinishedRecord)
  | 5 => .send (.certificateRequest serverPostRequest)
  | 6 => .record (recordBytes spCertificateRecord)
  | 7 => .record (recordBytes spFinishedRecord)
  | _ => .tick 0

def spEffectsAt : Nat → List Effect
  | 0 => spReceiveEffects | 1 => spReplyEffects | 2 => spExtensionsEffects
  | 3 => spFinishedEffects | 4 => spRecvEffects spFinished (.finished finishedBytes)
  | 5 => spRequestEffects | 6 => spRecvEffects spRequested (.certificate clientEmptyCertificate)
  | 7 => spRecvEffects spCertified (.finished finishedBytes) | _ => []

/-- RFC 8446 sections 2.2 and 4.6.2, the server's side: a PSK-only
handshake with a client that offered post_handshake_auth, then a
post-handshake CertificateRequest answered by an empty Certificate and the
client's Finished; the clock inputs after it change nothing. -/
def postServerRun : Run spCodec crypto pskConfig where
  states := spStates
  inputs := spInputs
  effects := spEffectsAt
  supported := spSupported
  initial := rfl
  step n := by
    match n with
    | 0 => exact spHelloStep
    | 1 => exact spReplyStep
    | 2 => exact spExtensionsStep
    | 3 => exact spFinishedStep
    | 4 => exact spConnectedStep
    | 5 => exact spRequestStep
    | 6 => exact spCertificateStep
    | 7 => exact spDoneStep
    | _ + 8 =>
      have h := Step.tick (w := spCodec) (k := crypto) (cfg := pskConfig) spDone 0
        (by set_option linter.unusedSimpArgs false in simp [spDone, connected, afterFinished, afterVerify, afterCertificate, afterExtensions, afterServerHello, afterHello, shared, start, spCertified, spRequested, spConnected, spFinished, spExtended, spAnswered, spHeard, serverStart, serverConfig, config, pskConfig, spRecv, commit_nowMs, bumpWrite_nowMs, sentFlight_nowMs, bumpRead_nowMs, clockLimit])
      rwa [tick_idle spDone _ spDoneTickets] at h

#print axioms postServerRun

/-! ## The keys -/

/-- The environment of this run: the engine's hash functions and PSK
knowledge, with the client handshake traffic secret the server held when
the client's main Finished arrived, the server handshake traffic secret it
held before its own Finished, and the client application traffic secret it
held when the client's post-handshake Finished arrived. -/
def postServerEnvironment : Tls.HandshakeEnvironment :=
  { engineEnvironment spCodec crypto pskConfig spSupported.records exampleBase with
    keys := ⟨spFinished.clientHandshakeSecret, spExtended.serverHandshakeSecret,
      fun _ => spCertified.clientApplicationSecret⟩ }

theorem spStates_failed (j : Nat) : (spStates j).failed = false := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j
  · rfl
  · exact spHeardIs.1
  · exact spAnsweredIs.1
  · exact spExtendedIs.1
  · exact spFinishedIs.1
  · exact spConnectedIs.1
  · exact spRequestedIs.1
  · exact spCertifiedIs.1
  · simp only [spStates, spDone, spRecv, commit_failed]
    unfold bumpRead; split <;> exact spCertifiedIs.1

/-- The client's application traffic secret, computed with the server's
Finished, does not change after it: no KeyUpdate arrives in this run. -/
theorem spApplicationSecret :
    spFinished.clientApplicationSecret = spCertified.clientApplicationSecret ∧
    spConnected.clientApplicationSecret = spCertified.clientApplicationSecret ∧
    spRequested.clientApplicationSecret = spCertified.clientApplicationSecret := by
  have connected : spConnected.clientApplicationSecret = spFinished.clientApplicationSecret := by
    obtain ⟨_, _, _, _, _, _, _, early, phase, _⟩ := spFinishedIs
    simp [spConnected, spRecv, commitMessage, applyMessage, setTraffic, bumpRead, early, phase,
      append]
  have request : spRequested.clientApplicationSecret = spConnected.clientApplicationSecret := by
    rw [spRequested, commit_clientApplicationSecret (by rfl)]
    unfold bumpWrite; split <;> rfl
  have certificate : spCertified.clientApplicationSecret = spRequested.clientApplicationSecret := by
    simp only [spCertified, spRecv]
    rw [commit_clientApplicationSecret (by rfl)]
    exact (bumpRead_secrets (cfg := pskConfig) spRequested).2.2
  exact ⟨(certificate.trans (request.trans connected)).symm, (certificate.trans request).symm,
    certificate.symm⟩

/-- `KeysAgree` on `postServerRun` up to step 8, with every clause read on
real keys: the server's own Finished (step 3), the client's main Finished
(step 4) and the client's post-handshake Finished (step 7). -/
theorem postServerRun_keys :
    ∃ r : LabeledRun spCodec crypto pskConfig, r.toRun = postServerRun ∧
      KeysAgree spCodec crypto pskConfig postServerEnvironment r 8 := by
  obtain ⟨r, hr⟩ := postServerRun.labeled
  have input : ∀ m, r.inputs m = spInputs m := fun m => congrArg (fun x => x.inputs m) hr
  have states : ∀ m, r.states m = spStates m := fun m => congrArg (fun x => x.states m) hr
  have server : pskConfig.side = .server := rfl
  have running : ∀ j, (r.states j).failed = false := fun j => by
    rw [states]; exact spStates_failed j
  -- A client Finished is logged by step 4 or later: states 0 to 4 are not connected.
  have late : ∀ m i v, m < 8 → i < (hist (r.trace (m + 1))).length →
      (hist (r.trace 8))[i]? = some ⟨false, .finished v⟩ → 4 ≤ m := by
    intro m i v lt lt' at_
    have conn := r.clientFinishedStep lt lt' at_ (running _)
    rw [states] at conn
    rcases m with _ | _ | _ | _ | m
    all_goals first | omega | (exfalso; revert conn; decide)
  have peer : (!fromServerOf pskConfig) = false := by simp [fromServerOf]
  refine ⟨r, hr, ?_⟩
  constructor
  · intro m i v lt le lt' at_ _
    have sends := (r.finishedStep lt le lt' at_).1
    rw [input] at sends
    rcases m with _ | _ | _ | _ | _ | _ | _ | _ | m
    all_goals try (simp [SendsFinished, spInputs] at sends; done)
    · rw [states]
      simp [baseHandshakeKey, handshakeSecretOf, postServerEnvironment, spStates]
  · exact r.serverApplication server _ 8
  · -- The client's main Finished: before it the history is not complete.
    intro m i v lt le lt' at_ open_
    rw [peer] at at_
    have four := late m i v lt lt' at_
    rcases m with _ | _ | _ | _ | _ | m
    all_goals try omega
    · rw [states]
      simp [baseHandshakeKey, handshakeSecretOf, postServerEnvironment, spStates]
    · -- Step 5 or later: state m is connected, so the log before it is complete.
      exfalso
      apply open_
      have conn : (r.states (m + 5)).phase = .connected := by
        rw [states]; rcases m with _ | _ | _ | m <;> rfl
      have done := (r.historyProgress (m + 5) (running _)).mainComplete_iff.mpr
        ((stageOf_connected _).mpr conn)
      obtain ⟨e, mem, h1, h2⟩ := done
      obtain ⟨t, ht⟩ := r.hist_prefix (show m + 5 ≤ 8 by omega)
      refine ⟨e, ?_, h1, h2⟩
      rw [← ht, List.take_append, List.take_of_length_le le]
      exact List.mem_append_left _ mem
  · -- Every client Finished is read under the same client application secret.
    intro m i v lt _ lt' at_ _
    rw [peer] at at_
    have four := late m i v lt lt' at_
    rw [states]
    rcases m with _ | _ | _ | _ | _ | _ | _ | _ | m
    all_goals try omega
    · exact spApplicationSecret.1.symm
    · exact spApplicationSecret.2.1.symm
    · exact spApplicationSecret.2.2.symm
    · rfl

#print axioms postServerRun_keys

/-- `postServerRun`: a client Finished in the server's log after the main
handshake is complete (the post-handshake one, RFC 8446 section 4.6.2) was
accepted at a state whose client application traffic secret is
`postServerEnvironment`'s. The check read `env.keys`. -/
theorem postServerRun_peerFinished :
    ∃ r : LabeledRun spCodec crypto pskConfig, r.toRun = postServerRun ∧
      ∃ (i : Nat) (v : Bytes), (hist (r.trace 8))[i]? = some ⟨false, .finished v⟩ ∧
        Tls.MainComplete ((hist (r.trace 8)).take i) ∧
        ∃ c', (nextPhase spCodec c' .client (.finished v)).isSome ∧
          Good (handshakeChecks spCodec crypto pskConfig c' .client (.finished v)) ∧
          postServerEnvironment.keys.clientApplication
              (Tls.historyKeyUpdates false ((hist (r.trace 8)).take i)) =
            c'.clientApplicationSecret := by
  obtain ⟨r, hr, keys⟩ := postServerRun_keys
  have input : ∀ m, r.inputs m = spInputs m := fun m => congrArg (fun x => x.inputs m) hr
  have states : ∀ m, r.states m = spStates m := fun m => congrArg (fun x => x.states m) hr
  have peer : (!fromServerOf pskConfig) = false := by simp [fromServerOf]
  have running : ∀ j, (r.states j).failed = false := fun j => by
    rw [states]; exact spStates_failed j
  have h7 := r.historyProgress 7 (running 7)
  have h8 := r.historyProgress 8 (running 8)
  simp only [states, spStates] at h7 h8
  -- Step 7 logs the client's events.
  have succ : hist (r.trace 8) = hist (r.trace 7) ++ obsEvents (r.labels 7) := by
    rw [r.trace_succ, hist_pushAll]
  have fromPeer : ∀ e ∈ obsEvents (r.labels 7), e.fromServer = false := by
    intro e mem
    rcases (r.labeled 7).peer_or_sends with all | ⟨m, eq, _⟩ | ⟨ms, _, _, eq, _⟩
    · have := all _ (obsEvents_mem mem)
      simpa [Obs.FromPeer, fromServerOf] using this
    · rw [input] at eq; cases eq
    · rw [input] at eq; cases eq
  -- It logs one: the progress moved from an answer in progress to idle.
  obtain ⟨e, rest, events⟩ : ∃ e rest, obsEvents (r.labels 7) = e :: rest := by
    cases h : obsEvents (r.labels 7) with
    | cons e rest => exact ⟨e, rest, rfl⟩
    | nil =>
      rw [succ, h, List.append_nil] at h8
      have same := congrArg Tls.HandshakeProgress.post (h7.unique h8)
      rw [spPosts.1, spPosts.2] at same
      cases same
  have at_ : (hist (r.trace 8))[(hist (r.trace 7)).length]? = some e := by
    rw [succ, events, List.getElem?_append_right (Nat.le_refl _)]
    simp
  have client : e.fromServer = false := fromPeer e (by rw [events]; exact List.mem_cons_self ..)
  have take : (hist (r.trace 8)).take (hist (r.trace 7)).length = hist (r.trace 7) := by
    rw [succ]; simp
  obtain ⟨before, after, replay, next⟩ := r.eachEvent 8 _ e at_
  rw [take] at replay
  have b := replay.unique h7
  subst b
  have stage : (progressOf spCertified).stage = .connected :=
    (stageOf_connected _).mpr spCertifiedIs.2.2.2.2.2.2.2.2.1
  have post : (progressOf spCertified).post = .gotCertificate [] false := spPosts.1
  obtain ⟨fs, body⟩ := e
  simp only at client
  subst client
  -- From an answer in progress with an empty Certificate, only a Finished follows.
  cases next with
  | postFinished v outstanding _ _ =>
    have done : Tls.MainComplete ((hist (r.trace 8)).take (hist (r.trace 7)).length) := by
      rw [take]
      exact h7.mainComplete_iff.mpr ((stageOf_connected _).mpr spCertifiedIs.2.2.2.2.2.2.2.2.1)
    have at' : (hist (r.trace 8))[(hist (r.trace 7)).length]? =
        some ⟨!fromServerOf pskConfig, .finished v⟩ := by
      rw [peer]; exact at_
    obtain ⟨m, lt, le, lt'⟩ := r.stepOf (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨c', order, checked, _, secret⟩ := r.peerFinishedAt lt le lt' at'
    have key := keys.peerApplication m _ v lt le lt' at' done
    exact ⟨r, hr, _, v, at_, done, c', order, checked, key.trans secret.symm⟩
  | clientHello _ _ s _ => rw [stage] at s; cases s
  | endOfEarlyData s => rw [stage] at s; cases s
  | clientCertificate _ s => rw [stage] at s; cases s
  | clientVerify _ s => rw [stage] at s; cases s
  | clientFinished _ s => rw [stage] at s; cases s
  | clientKeyUpdate _ _ _ p => rw [post] at p; cases p
  | postCertificate _ _ _ p _ => rw [post] at p; cases p
  | postVerify _ _ _ p => rw [post] at p; cases p

#print axioms postServerRun_peerFinished

end

end HandshakeExample

end TlsEngine
