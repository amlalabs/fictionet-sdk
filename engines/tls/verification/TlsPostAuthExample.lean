import TlsFinished
import TlsRetryExample
import TlsEnvironmentExample
import TlsServerCertificateExample

/-! # A client answers a post-handshake CertificateRequest

The client of `HandshakeExample`, with post_handshake_auth (RFC 8446
section 4.2.6) added to its ClientHello, completes the same handshake. Once
connected it receives a CertificateRequest under the server's application
key (section 4.6.2) and answers with the flight [Certificate (empty),
Finished] under its own application key. A client that has no certificate
sends an empty Certificate (section 4.4.2) and then its Finished, with no
CertificateVerify (section 4.4.3: "Servers MUST send this message when
authenticating via a certificate. Clients MUST send this message whenever
authenticating via a certificate").

`postRun_postFinishedEventOk` meets every hypothesis of
`LabeledRun.postFinishedEventOk` with this run.
-/

namespace TlsEngine

/-- A step asked to send a flight logs the flight's messages, in order,
unless the flight is a lone ServerHello whose selected binder fails (then
the step is the decrypt_error abort, `StepL.invalidSelectedBinderFlight`). -/
theorem StepL.flight_events {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect} {obs : List Obs}
    (notHello : ∀ sh, messages ≠ [.serverHello sh])
    (step : StepL w k cfg c (.sendFlight messages) d effects obs) :
    obsEvents obs = messages.map (messageEvent cfg.side) := by
  cases step with
  | sendFlight _ _ _ _ _ _ _ _ _ flight _ => exact flight.events
  | invalidSelectedBinderFlight => exact absurd rfl (notHello _)

namespace HandshakeExample

noncomputable section

/-- RFC 8446 section 4.2.6: the example ClientHello with post_handshake_auth
added last. Its body is empty. -/
def postHello : ClientHello :=
  ⟨0x0303, List.replicate 32 0, [], [0x1301], [0], some (clientHello.exts ++ [⟨49, []⟩])⟩

/-- RFC 8446 sections 4.3.2 and 4.6.2: a post-handshake CertificateRequest
with a one-octet context and the one required extension,
signature_algorithms. -/
def postRequest : CertificateRequest := ⟨[1], [⟨13, [0, 2, 8, 7]⟩]⟩

/-- RFC 8446 section 4.4.2: a client without a certificate answers with an
empty certificate list and the request's context. -/
def emptyCertificate : Certificate := ⟨[1], []⟩

/-- The example's extension decoder, extended with post_handshake_auth in a
ClientHello and signature_algorithms in a CertificateRequest. -/
def postExtension (place : Place) (kind : UInt16) (bytes : Bytes) : Option ExtValue :=
  match place, kind with
  | .ch, 49 => if bytes = [] then some .empty else none
  | .cr, 13 => if bytes = [0, 2, 8, 7] then some (.schemes [0x0807]) else none
  | _, _ => extension place kind bytes

/-- RFC 8446 sections 4.3.2: a main-handshake CertificateRequest, with an
empty context and the one required extension, signature_algorithms. -/
def mainRequest : CertificateRequest := ⟨[], [⟨13, [0, 2, 8, 7]⟩]⟩

/-- The example's message decoder, extended with the two
CertificateRequests. -/
def postMessage (bytes : Bytes) : Decode :=
  if bytes = encode (.certificateRequest postRequest) then
    .message (.certificateRequest postRequest) []
  else if bytes = encode (.certificateRequest mainRequest) then
    .message (.certificateRequest mainRequest) []
  else peerMessage bytes

def postCodec : Codec := { codec with decode := postMessage, extension := postExtension }

theorem postExtension_cases {p : Place} {t : UInt16} {b : Bytes} {v : ExtValue}
    (h : postExtension p t b = some v) :
    (p = .ch ∧ t = 49 ∧ b = [] ∧ v = .empty) ∨
    (p = .cr ∧ t = 13 ∧ b = [0, 2, 8, 7] ∧ v = .schemes [0x0807]) ∨
    extension p t b = some v := by
  unfold postExtension at h
  split at h
  · split at h
    · cases h; exact Or.inl ⟨rfl, rfl, by assumption, rfl⟩
    · cases h
  · split at h
    · cases h; exact Or.inr (Or.inl ⟨rfl, rfl, by assumption, rfl⟩)
    · cases h
  · exact Or.inr (Or.inr h)

theorem postExtension_old {p : Place} {t : UInt16} {b : Bytes} {v : ExtValue}
    (h : extension p t b = some v) : postExtension p t b = some v := by
  unfold postExtension
  split
  · simp [extension] at h
  · simp [extension] at h
  · exact h

theorem schemesParses : Tls.signatureSchemeListG.Parses [0, 2, 8, 7] [0x0807] := by
  simp +decide [Tls.signatureSchemeListG, Tls.u16Vec, Tls.vec,
    Tls.Grammar.Parses, Tls.Bound.Holds, Tls.u16, Tls.be]

theorem postCodec_extensions : CodecExtensions postCodec := by
  have old := codec_extensions
  constructor
  · intro p t b v inter dec
    rcases postExtension_cases dec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | h
    · exact ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), trivial, rfl⟩
    · exact ⟨Or.inl rfl, Or.inr rfl, schemesParses⟩
    · exact old.sound p t b v inter h
  · intro p t b v inter dec
    rcases postExtension_cases dec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | h
    · rfl
    · rfl
    · exact postExtension_old (old.context p t b v inter h)

theorem postRequest_encodable : postCodec.encodable (.certificateRequest postRequest) := by
  simp +decide [Codec.encodable, Tls.Body.syn, Tls.certificateRequestG, postRequest,
    Tls.extsG, Tls.listVec, Tls.extensionG, Tls.Bound.Holds, Tls.vec, Tls.u16, Tls.be]

theorem mainRequest_encodable : postCodec.encodable (.certificateRequest mainRequest) := by
  simp +decide [Codec.encodable, Tls.Body.syn, Tls.certificateRequestG, mainRequest,
    Tls.extsG, Tls.listVec, Tls.extensionG, Tls.Bound.Holds, Tls.vec, Tls.u16, Tls.be]

theorem postFraming : CodecFraming postCodec := by
  refine ⟨fun bytes m rest decoded => ?_, fun frame len => ?_⟩
  · simp only [postCodec, postMessage] at decoded
    split_ifs at decoded with h h'
    · injection decoded with hm hr
      subst hm hr
      exact ⟨by simp only [List.append_nil]; exact h, postRequest_encodable⟩
    · injection decoded with hm hr
      subst hm hr
      exact ⟨by simp only [List.append_nil]; exact h', mainRequest_encodable⟩
    · exact framing.1 bytes m rest decoded
  · simp only [postCodec, postMessage]
    split_ifs
    · simp
    · simp
    · exact framing.2 frame len

/-- The example client configuration with one X.509 credential, the
X.509 example's leaf signing with ed25519 (`certCredential`). A client
with a credential may still answer a request with an empty Certificate
(RFC 8446 section 4.4.2); `postRun` does, `TlsClientVerifyExample` does
not. -/
def postConfig : Config := { config with credentials := [certCredential] }

/-- The extended codec, with the example's crypto and `postConfig`, meets
`Supported`. -/
theorem postSupported : Supported postCodec crypto postConfig := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, _, a19,
    a20, a21, _, a23⟩ := supported
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
    postFraming, a19, a20, ⟨a21.1, a21.2, a21.3, a21.4, a21.5, a21.6, a21.7⟩,
    postCodec_extensions, a23.1.withCredentials rfl rfl fun cred hc s hs => ?_,
    credentialsOk_crypto _ (fun cred hc s hs => ?_), freshOk_crypto⟩
  all_goals
    simp only [postConfig, List.mem_singleton] at hc
    subst hc
    simp only [certCredential, List.mem_singleton] at hs
    subst hs
    decide

theorem postWhole (m : Body) (decoded : postCodec.decode (encode m) = .message m []) :
    Frame (encode m) (encode m) [] := by
  have valid := (postFraming.1 _ m [] decoded).2
  exact ⟨by simp, by simpa [encode_eq] using frameLength_encode postCodec m valid.2 []⟩

/-! ## The run's states

The states of `acceptedRun`, with `postHello` in place of `clientHello`,
then the request and the answer. -/

def pAfterHello : State :=
  { shared with
    firstHello := some postHello, hello := some postHello,
    phase := .answerHello, randomCounter := 3, transcript := encode (.clientHello postHello) }
def pAfterServerHello : State :=
  { pAfterHello with
    serverHello := some serverHello, phase := .encryptedExtensions,
    suite := 0x1301, randomCounter := 4, firstServerMessage := true, localShares := [],
    clientHandshakeSecret := finishedBytes, serverHandshakeSecret := finishedBytes,
    masterSecret := finishedBytes, read := ⟨.handshake, finishedBytes, 0⟩,
    write := ⟨.handshake, finishedBytes, 0⟩,
    transcript := pAfterHello.transcript ++ encode (.serverHello serverHello) }
def pAfterExtensions : State :=
  { pAfterServerHello with
    phase := .serverAuth, peerCertificateType := 2,
    read := ⟨.handshake, finishedBytes, 1⟩, earlySkipEnded := true,
    transcript := pAfterServerHello.transcript ++ encode (.encryptedExtensions encryptedExtensions) }
def pAfterCertificate : State :=
  { pAfterExtensions with
    phase := .serverVerify, peerCertificate := some certificate, peerKey := some spki.der.encode,
    read := ⟨.handshake, finishedBytes, 2⟩,
    transcript := pAfterExtensions.transcript ++ encode (.certificate certificate) }
def pAfterVerify : State :=
  { pAfterCertificate with
    phase := .serverFinished, read := ⟨.handshake, finishedBytes, 3⟩,
    transcript := pAfterCertificate.transcript ++ encode (.certificateVerify verify) }
def pAfterFinished : State :=
  { pAfterVerify with
    phase := .clientStart, serverFinished := true,
    serverHandshakeSecret := [], clientApplicationSecret := finishedBytes,
    serverApplicationSecret := finishedBytes, exporterMaster := finishedBytes,
    read := ⟨.application false, finishedBytes, 0⟩,
    transcript := pAfterVerify.transcript ++ encode (.finished finishedBytes) }
def pConnected : State :=
  { pAfterFinished with
    phase := .connected, clientFinished := true, masterSecret := [],
    clientHandshakeSecret := [], resumptionMaster := finishedBytes,
    write := ⟨.application false, finishedBytes, 0⟩,
    transcript := pAfterFinished.transcript ++ encode (.finished finishedBytes),
    initialTranscript := pAfterFinished.transcript ++ encode (.finished finishedBytes) }
/-- After the post-handshake CertificateRequest (section 4.6.2): the request
is held, its context recorded, and the transcript left alone. -/
def pRequested : State :=
  { pConnected with
    requests := [postRequest], requestContexts := [[1]], randomCounter := 5,
    read := ⟨.application false, finishedBytes, 1⟩ }
/-- After the answer: no request or response is held. -/
def pAnswered : State :=
  { pRequested with requests := [], write := ⟨.application false, finishedBytes, 1⟩ }

/-- The CertificateRequest's record, under the server's application key
(the example's AEAD returns its input). -/
def requestRecord : TLSPlaintext :=
  ⟨23, 0x0303, inner 22 (encode (.certificateRequest postRequest)) 0⟩

/-- The answer's record: Certificate and Finished share one record. -/
def answerWire : Bytes :=
  recordBytes ⟨23, 0x0303,
    inner 22 (encode (.certificate emptyCertificate) ++ encode (.finished finishedBytes)) 0⟩

def postStates : Nat → State
  | 0 => start | 1 => shared | 2 => pAfterHello | 3 => pAfterServerHello
  | 4 => pAfterExtensions | 5 => pAfterCertificate | 6 => pAfterVerify
  | 7 => pAfterFinished | 8 => pConnected | 9 => pRequested | _ => pAnswered

def postInputs : Nat → Input
  | 0 => .prepareShare 29
  | 1 => .send (.clientHello postHello)
  | 2 => .record (recordBytes (peerRecord (.serverHello serverHello)))
  | 3 => .record (recordBytes (peerRecord (.encryptedExtensions encryptedExtensions)))
  | 4 => .record (recordBytes (peerRecord (.certificate certificate)))
  | 5 => .record (recordBytes (peerRecord (.certificateVerify verify)))
  | 6 => .record (recordBytes (peerRecord (.finished finishedBytes)))
  | 7 => .send (.finished finishedBytes)
  | 8 => .record (recordBytes requestRecord)
  | 9 => .sendFlight [.certificate emptyCertificate, .finished finishedBytes]
  | _ => .tick 0

def postEffects : Nat → List Effect
  | 1 => [.wire (recordBytes ⟨22, 0x0301, encode (.clientHello postHello)⟩)]
  | 7 => [.wire (recordBytes ⟨23, 0x0303, inner 22 (encode (.finished finishedBytes)) 0⟩),
      .parameters 0x1301 none [], .groups []]
  | 9 => [.wire answerWire]
  | _ => []

attribute [local simp] encode_eq

/-- RFC 8446 section 4.2.8: the hello offers a key share for group 29. -/
theorem postOffered : TlsEngine.offered postCodec postHello 29 :=
  ⟨[⟨29, publicValue 29⟩],
    ⟨[0, 36, 0, 29, 0, 32] ++ publicValue 29, by decide +kernel, by decide +kernel⟩,
    ⟨29, publicValue 29⟩, List.mem_singleton_self _, rfl⟩

attribute [local simp] postConfig config postStates postInputs postEffects start shared pAfterHello
  pAfterServerHello pAfterExtensions pAfterCertificate pAfterVerify pAfterFinished
  pConnected pRequested pAnswered readTraffic writeTraffic
attribute [local simp]
  recordTraffic trafficSuite helloOf serverOf earlyPsk selectedIdentity
  selectedIndex selectedShare selectedPsk agreement extract derive expandLabel
attribute [local simp]
  zeros finished finishedBase authenticationTranscript authenticationCertificate
  certificateType certificateExtensions certificateFailure requestFor
  authenticationKey certificateKey peerKeyOf
attribute [local simp]
  publicValid spkiValid postCodec postExtension crypto info clientHello postHello serverHello
  encryptedExtensions certificate verify finishedBytes postRequest emptyCertificate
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

/-! ## The steps -/

/-- RFC 8446 sections 4.2 and 4.2.6: the hello's six extension bodies are
valid ClientHello bodies. -/
theorem postHello_bodies :
    ∀ e ∈ postHello.exts, Tls.ExtBodyValid .ch e.etype e.data := by
  intro e he
  simp only [postHello, Tls.ClientHello.exts, Option.getD_some, List.mem_append,
    List.mem_singleton] at he
  rcases he with old | rfl
  · exact clientHello_bodies e old
  · unfold Tls.ExtBodyValid
    repeat apply Or.inr
    exact ⟨rfl, rfl, (), by simp [Tls.postHandshakeAuthG, Tls.emptyG, Tls.Grammar.Parses]⟩

theorem postSendChecks :
    Good (handshakeChecks postCodec crypto postConfig shared .client (.clientHello postHello)) ∧
    SenderChecks postCodec crypto postConfig shared.nowMs shared .client (.clientHello postHello) ∧
    Good (handshakeChecks postCodec crypto postConfig pAfterFinished .client
      (.finished finishedBytes)) := by
  dsimp
  simp
  have body : ∀ e ∈ postHello.exts, Tls.ExtBodyValid .ch e.etype e.data := postHello_bodies
  simp only [postHello, clientHello, Tls.ClientHello.exts, Option.getD_some, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at body
  refine ⟨?_, body⟩
  intro i j a b _ atA _ sha
  cases i with
  | zero =>
    have equal := Option.some.inj atA
    subst a
    simp +decide at sha
  | succ i => simp at atA

theorem postHelloStep :
    Step postCodec crypto postConfig shared (postInputs 1) pAfterHello (postEffects 1) := by
  have chunk : SendChunks postCodec crypto postConfig shared (encode (.clientHello postHello))
      shared [.wire (recordBytes ⟨22, 0x0301, encode (.clientHello postHello)⟩)] := by
    simpa only [List.append_nil] using
      SendChunks.more shared shared shared (encode (.clientHello postHello)) []
        (recordBytes ⟨22, 0x0301, encode (.clientHello postHello)⟩) []
        (by decide +kernel)
        (SendRecord.plain shared 22 (encode (.clientHello postHello)) 0x0301
          (by simp) (by decide) (by decide +kernel) (by simp)
          (by simp [SendContentOk, encode, Tls.handshakeG, Tls.u8, Tls.be]))
        (SendChunks.done shared)
  have step := Step.send shared shared (.clientHello postHello) .answerHello
    [.wire (recordBytes ⟨22, 0x0301, encode (.clientHello postHello)⟩)]
    (by rfl) (by rfl) (by rfl) (by simp) postSendChecks.1 postSendChecks.2.1
    (by
      dsimp only [Codec.encodable, Tls.Body.syn, Tls.clientHelloG, Tls.extsG,
        Tls.listVec, Tls.extensionG, Tls.Bound.Holds]
      simp +decide) chunk (chunk.one_record_of rfl) (by rfl) _ _ (Emit.all _ _)
  simpa [commitMessage, applyMessage, append, installEarly] using step

theorem postFinishedStep :
    Step postCodec crypto postConfig pAfterFinished (postInputs 7) pConnected (postEffects 7) := by
  let bumped := bumpWrite postConfig pAfterFinished 22
  let wire := recordBytes ⟨23, 0x0303, inner 22 (encode (.finished finishedBytes)) 0⟩
  have record : SendRecord postCodec crypto postConfig pAfterFinished 22
      (encode (.finished finishedBytes)) bumped wire := by
    apply SendRecord.encrypted (padding := 0) (info := info)
    all_goals simp +decide [SendContentOk]
  have chunk : SendChunks postCodec crypto postConfig pAfterFinished (encode (.finished finishedBytes))
      bumped [.wire wire] := by
    simpa only [List.append_nil] using
      SendChunks.more pAfterFinished bumped bumped (encode (.finished finishedBytes)) [] wire []
        (by decide +kernel) record (SendChunks.done bumped)
  have step := Step.send pAfterFinished bumped (.finished finishedBytes) .connected [.wire wire]
    (by rfl) (by rfl) (by rfl) (by simp) postSendChecks.2.2 (by trivial)
    (by change True ∧ finishedBytes.length < 2 ^ 24; decide) chunk chunk.one_record (by rfl) _ _ (Emit.all _ _)
  convert step using 1 <;>
    simp [bumped, wire, commitMessage, applyMessage, append, setTraffic, bumpWrite, bump,
      List.append_assoc]

/-- A successful encrypted record receive of one whole handshake message, as
`receiveStep`, for the extended codec and any protected read epoch. -/
theorem postReceiveStep (c : State) (m : Body) (record : TLSPlaintext) (phase : Phase)
    (ready : c.failed = false ∧ c.readClosed = false ∧ c.readCanceled = false ∧
      c.incomingFragment = [] ∧ (readTraffic postConfig c).epoch ≠ .plaintext ∧
      c.suite = 0x1301 ∧ (readTraffic postConfig c).sequence < 2 ^ 64)
    (reads : ReadsRecords postConfig c)
    (framed : decodeRecord (recordBytes record) = .ok record ∧
      postCodec.decode (encode m) = .message m [] ∧ record.ctype = 23 ∧
      record.fragment = inner 22 (encode m) 0 ∧
      (inner 22 (encode m) 0).length ≤ 16385 ∧ encode m ≠ [])
    (recordGood : Good (recordChecks postConfig c record))
    (order : nextPhase postCodec (bumpRead postConfig { c with earlySkipEnded := true }) .server m =
      some phase)
    (checked : Good (handshakeChecks postCodec crypto postConfig
      (bumpRead postConfig { c with earlySkipEnded := true }) .server m)) :
    Step postCodec crypto postConfig c (.record (recordBytes record))
      { commitMessage postCodec crypto postConfig
          (bumpRead postConfig { c with earlySkipEnded := true }) .server m phase with
          incomingFragment := [] }
      (messageEffects postCodec crypto postConfig
        (bumpRead postConfig { c with earlySkipEnded := true }) .server m) := by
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
    · simpa [bumpRead] using ready.2.2.1
    · simp [contentChecks, framed.2.2.2.2.2, bumpRead, ready.2.2.2.1]
    · rw [show (bumpRead postConfig { c with earlySkipEnded := true }).incomingFragment ++ encode m =
          encode m by simp [bumpRead, ready.2.2.2.1]]
      convert Consume.message _ _ _ (encode m) (encode m) [] m _ [] 0
        (postWhole m framed.2.1) framed.2.1
        (ReceiveHandshake.accept _ m [] phase order checked (by simp)) (Consume.empty _)
        using 1 <;> simp only [List.append_nil, postConfig, config, Side.peer]

theorem postServerHelloStep :
    Step postCodec crypto postConfig pAfterHello (postInputs 2) pAfterServerHello [] := by
  have accept := ReceiveHandshake.accept (w := postCodec) (k := crypto) (cfg := postConfig)
    pAfterHello (.serverHello serverHello) [] .encryptedExtensions
    (by simp +decide) (by simp +decide; exact postOffered) (by simp)
  have decoded : postCodec.decode (encode (.serverHello serverHello)) =
      .message (.serverHello serverHello) [] := by
    decide +kernel
  have consume := Consume.message pAfterHello _ _ (encode (.serverHello serverHello))
    (encode (.serverHello serverHello)) [] (.serverHello serverHello) [] [] 0
    (postWhole _ decoded) decoded accept (Consume.empty _)
  have deliver := Deliver.handshake (w := postCodec) (k := crypto) (cfg := postConfig)
    pAfterHello _ (encode (.serverHello serverHello)) [] _ (by rfl) (by simp +decide) consume
  have record := ReceiveRecord.plain (w := postCodec) (k := crypto) (cfg := postConfig)
    pAfterHello _ (peerRecord (.serverHello serverHello)) []
    (by decide +kernel) (by simp +decide) (by rfl)
    (by simpa [peerRecord] using deliver)
  have step := Step.receive pAfterHello _
    (recordBytes (peerRecord (.serverHello serverHello))) (peerRecord (.serverHello serverHello)) []
    (by rfl) (by rfl) (by simp +decide [ReadsRecords, OwesFlight]) (by decide +kernel) record
  simpa +decide [commitMessage, applyMessage, installHandshake, append] using step

theorem postEncryptedSteps : ∀ n ∈ [3, 4, 5, 6],
    Step postCodec crypto postConfig (postStates n) (postInputs n) (postStates (n + 1))
      (postEffects n) := by
  intro n member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · have step := postReceiveStep pAfterServerHello (.encryptedExtensions encryptedExtensions)
      (peerRecord (.encryptedExtensions encryptedExtensions)) .serverAuth
      (by simp) (by simp +decide [ReadsRecords, OwesFlight]) (by decide +kernel) (by simp +decide)
      (by simp [bumpRead, bump]) (by simp [bumpRead, bump])
    simpa [commitMessage, applyMessage, append, bumpRead, bump] using step
  · have step := postReceiveStep pAfterExtensions (.certificate certificate)
      (peerRecord (.certificate certificate)) .serverVerify
      (by simp) (by simp +decide [ReadsRecords, OwesFlight]) (by decide +kernel) (by
        simp +decide [peerRecord]
        decide +kernel)
      (by simp [bumpRead, bump]) (by simp [bumpRead, bump])
    simpa [commitMessage, applyMessage, append, bumpRead, bump] using step
  · have step := postReceiveStep pAfterCertificate (.certificateVerify verify)
      (peerRecord (.certificateVerify verify)) .serverFinished
      (by simp) (by simp +decide [ReadsRecords, OwesFlight]) (by decide +kernel) (by simp +decide)
      (by simp [bumpRead, bump]) (by simp [bumpRead, bump])
    simpa [commitMessage, applyMessage, append, bumpRead, bump] using step
  · have step := postReceiveStep pAfterVerify (.finished finishedBytes)
      (peerRecord (.finished finishedBytes)) .clientStart
      (by simp) (by simp +decide [ReadsRecords, OwesFlight]) (by decide +kernel) (by simp +decide)
      (by simp [bumpRead, bump]) (by simp [bumpRead, bump])
    convert step using 1 <;>
      simp [commitMessage, applyMessage, installApplication, setTraffic, append, bumpRead, bump,
        List.append_assoc]

/-- RFC 8446 section 4.6.2: once connected, the client accepts the
CertificateRequest, since its hello offered post_handshake_auth. -/
theorem requestStep :
    Step postCodec crypto postConfig pConnected (postInputs 8) pRequested (postEffects 8) := by
  have step := postReceiveStep pConnected (.certificateRequest postRequest) requestRecord
    .connected
    (by simp) (by simp +decide [ReadsRecords, OwesFlight]) (by decide +kernel)
    (by simp +decide)
    (by simp [bumpRead, bump]) (by simp [bumpRead, bump])
  simpa [commitMessage, applyMessage, append, bumpRead, bump] using step

/-- The client after its empty Certificate: the response awaits Finished. -/
def pResponding : State :=
  commitMessage postCodec crypto postConfig pRequested .client (.certificate emptyCertificate)
    .connected

/-- Section 4.6.2: the response in progress, over the initial handshake,
the request and the empty Certificate, waiting only for Finished. -/
def pResponse : AuthResponse :=
  ⟨postRequest,
    pConnected.initialTranscript ++ encode (.certificateRequest postRequest) ++
      encode (.certificate emptyCertificate),
    some emptyCertificate, none, false, true⟩

theorem pRespondingIs : pResponding =
    { pRequested with requests := [], response := some pResponse } := by
  simp [pResponding, pResponse, commitMessage, applyMessage, startResponse]

/-- RFC 8446 sections 4.4.2, 4.4.4 and 4.6.2: the answer, an empty
Certificate and a Finished over the initial handshake, the request and the
Certificate, keyed by the client's application traffic secret. -/
theorem answerStep :
    Step postCodec crypto postConfig pRequested (postInputs 9) pAnswered (postEffects 9) := by
  have flight : LocalFlight postCodec crypto postConfig pRequested
      [.certificate emptyCertificate, .finished finishedBytes]
      (commitMessage postCodec crypto postConfig pResponding .client (.finished finishedBytes)
        .connected) [] := by
    have last : LocalFlight postCodec crypto postConfig pResponding [.finished finishedBytes]
        (commitMessage postCodec crypto postConfig pResponding .client (.finished finishedBytes)
          .connected)
        (messageEffects postCodec crypto postConfig pResponding .client
          (.finished finishedBytes)) :=
      LocalFlight.last pResponding (.finished finishedBytes) .connected
        (by rw [pRespondingIs]; simp [pResponse])
        (by rw [pRespondingIs]; simp [pResponse])
        (by rw [pRespondingIs]; simp)
        (by change True ∧ finishedBytes.length < 2 ^ 24; decide)
    have more := LocalFlight.more (w := postCodec) (k := crypto) (cfg := postConfig) pRequested _
      (.certificate emptyCertificate) [.finished finishedBytes] .connected _ (by rfl) (by simp)
      (by simp +decide)
      (by simp)
      (by simp +decide [Codec.encodable, Tls.Body.syn, Tls.certificateG, Tls.listVec,
        Tls.Bound.Holds, Tls.vec, Tls.be])
      last
    convert more using 1
    rw [pRespondingIs]
    simp
  let bumped := bumpWrite postConfig pRequested 22
  have record : SendRecord postCodec crypto postConfig pRequested 22
      (encode (.certificate emptyCertificate) ++ encode (.finished finishedBytes)) bumped
      answerWire := by
    apply SendRecord.encrypted (padding := 0) (info := info)
    all_goals simp +decide [SendContentOk]
  have chunk : SendChunks postCodec crypto postConfig pRequested
      ([Tls.Body.certificate emptyCertificate, .finished finishedBytes].flatMap postCodec.encode)
      bumped [.wire answerWire] := by
    simpa only [List.append_nil, List.flatMap_cons, List.flatMap_nil, encode_eq] using
      SendChunks.more pRequested bumped bumped
        (encode (.certificate emptyCertificate) ++ encode (.finished finishedBytes)) []
        answerWire [] (by decide +kernel) record (SendChunks.done bumped)
  have step := Step.sendFlight pRequested _ bumped _ [.wire answerWire] [] (by rfl) (by rfl)
    (by rfl) flight chunk (chunk.one_record_of rfl) (by rfl) _ _ (Emit.all _ _)
  convert step using 1
  · rfl
  · rw [pRespondingIs]
    simp [sentFlight, commitMessage, applyMessage, bumped, bumpWrite, bump]
  · simp

theorem pAnsweredTickets : pAnswered.tickets = [] := rfl

/-- The handshake of `acceptedRun` with post_handshake_auth offered, then a
post-handshake CertificateRequest and the client's answer, then idle clock
inputs. -/
def postRun : Run postCodec crypto postConfig where
  states := postStates
  inputs := postInputs
  effects := postEffects
  supported := postSupported
  initial := rfl
  step n := by
    match n with
    | 0 => exact Step.share start 29 rfl (Or.inl rfl) (by decide)
    | 1 => exact postHelloStep
    | 2 => exact postServerHelloStep
    | 3 => exact postEncryptedSteps 3 (by decide)
    | 4 => exact postEncryptedSteps 4 (by decide)
    | 5 => exact postEncryptedSteps 5 (by decide)
    | 6 => exact postEncryptedSteps 6 (by decide)
    | 7 => exact postFinishedStep
    | 8 => exact requestStep
    | 9 => exact answerStep
    | n + 10 =>
      have h := Step.tick (w := postCodec) (k := crypto) (cfg := postConfig) pAnswered 0
        (by set_option linter.unusedSimpArgs false in simp [pAnswered, pRequested, pConnected, pAfterFinished, pAfterVerify, pAfterCertificate, pAfterExtensions, pAfterServerHello, pAfterHello, shared, start, connected, afterFinished, afterVerify, afterCertificate, afterExtensions, afterServerHello, afterHello, commit_nowMs, bumpWrite_nowMs, sentFlight_nowMs, clockLimit])
      rwa [tick_idle pAnswered _ pAnsweredTickets] at h

#print axioms postRun

/-- The environment for `postRun`: the engine's hash functions and PSK
knowledge, and, as every client application traffic secret, the one the
client holds when it answers (section 7.1 derives it; the protocol takes it
as an input). -/
def postEnvironment : Tls.HandshakeEnvironment :=
  { engineEnvironment postCodec crypto postConfig postSupported.records exampleBase with
    keys := ⟨[], [], fun _ => finishedBytes⟩ }

theorem postEnvironment_agrees : EngineEnvironment postCodec crypto postConfig postEnvironment :=
  ⟨rfl, rfl, rfl, rfl, engineEnvironment_clientPskHash (w := postCodec) (k := crypto)
    (services := postSupported.records) (base := exampleBase), rfl⟩

/-- The hypotheses of `LabeledRun.postFinishedEventOk` are met, and its
conclusion holds in `postEnvironment`: in a labeling of `postRun`, the log
after step 9 holds the client's post-handshake Finished, after the main
handshake is complete, and step 9 logged it. -/
theorem postRun_postFinishedEventOk :
    ∃ r : LabeledRun postCodec crypto postConfig, r.toRun = postRun ∧
      ∃ i : Nat, (hist (r.trace 10))[i]? =
          some (⟨false, .finished finishedBytes⟩ : Tls.HandshakeEvent) ∧
        Tls.MainComplete ((hist (r.trace 10)).take i) ∧
        (hist (r.trace 9)).length ≤ i ∧ i < (hist (r.trace 10)).length ∧
        postEnvironment.keys.clientApplication
            (Tls.historyKeyUpdates false ((hist (r.trace 10)).take i)) =
          (r.states 9).clientApplicationSecret ∧
        ∃ ctx, (Tls.HandshakeReceiver.finished ctx).Bound postEnvironment
            ((hist (r.trace 10)).take i) false ∧ Tls.FinishedOk ctx finishedBytes := by
  obtain ⟨r, hr⟩ := postRun.labeled
  have input : r.inputs 9 = .sendFlight [.certificate emptyCertificate, .finished finishedBytes] :=
    congrArg (fun x => x.inputs 9) hr
  have states9 : r.states 9 = pRequested := congrArg (fun x => x.states 9) hr
  have step := r.labeled 9
  rw [input] at step
  have events := step.flight_events (fun _ h => by simp at h)
  have succ : hist (r.trace 10) = hist (r.trace 9) ++ obsEvents (r.labels 9) := by
    rw [r.trace_succ, hist_pushAll]
  have at_ : (hist (r.trace 10))[(hist (r.trace 9)).length + 1]? =
      some ⟨false, .finished finishedBytes⟩ := by
    rw [succ, events, List.getElem?_append_right (by omega)]
    simp [messageEvent, postConfig]
  have take9 : (hist (r.trace 10)).take ((hist (r.trace 9)).length + 1) =
      hist (r.trace 9) ++ [messageEvent .client (.certificate emptyCertificate)] := by
    rw [succ, events, List.take_append]
    simp [postConfig]
  have main : Tls.MainComplete ((hist (r.trace 10)).take ((hist (r.trace 9)).length + 1)) := by
    rw [take9]
    apply mainComplete_append
    have hh := r.historyProgress 9 (by rw [states9]; rfl)
    exact hh.mainComplete_iff.mpr ((stageOf_connected _).mpr (by rw [states9]; rfl))
  have last : (hist (r.trace 9)).length + 1 < (hist (r.trace 10)).length := by
    rw [succ, events]
    simp
  have key : postEnvironment.keys.clientApplication
      (Tls.historyKeyUpdates false
        ((hist (r.trace 10)).take ((hist (r.trace 9)).length + 1))) =
      (r.states 9).clientApplicationSecret := by
    rw [states9]
    rfl
  obtain ⟨m, _, le, lt, all⟩ := r.postFinishedEventOk rfl at_ main
  have m9 : m = 9 := r.logStep_unique le lt (by omega) (by omega)
  subst m9
  obtain ⟨ctx, bound, ok⟩ := all postEnvironment postEnvironment_agrees key
  exact ⟨r, hr, _, at_, main, by omega, last, key, ctx, bound, ok⟩

#print axioms postRun_postFinishedEventOk

end

end HandshakeExample

end TlsEngine
