import TlsServerRetry
import X509PathExamples

/-! # A retried handshake meets the hypotheses of the second-hello bridge

`SentHello.secondClientHelloOk` (TlsSecondHello) has many hypotheses. This
file shows they can all be met at once, by a concrete client: the client of
`HandshakeExample` sends its first ClientHello, the server answers with a
HelloRetryRequest that carries a cookie (RFC 8446 sections 4.1.4 and 4.2.2),
and the client sends a second ClientHello that echoes the cookie
(section 4.1.2). The codec is the example's codec, extended to decode the
HelloRetryRequest and the cookie extension, with its own `Supported` proof.
-/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

/-- RFC 8446 section 4.2.2: a cookie of one octet, as its two-octet length
and its value. -/
def cookieBytes : Bytes := [0, 1, 7]

/-- RFC 8446 section 4.1.4: a HelloRetryRequest for the example's first
ClientHello. It selects TLS 1.3 and the hello's one suite, and asks only
for the cookie to be echoed. -/
def retryRequest : ServerHello :=
  ⟨0x0303, Tls.helloRetryRequestRandom, [], 0x1301, 0, some [⟨43, [3, 4]⟩, ⟨44, cookieBytes⟩]⟩

/-- RFC 8446 section 4.1.2: the second ClientHello is the first with the
cookie added. -/
def secondHello : ClientHello :=
  ⟨0x0303, List.replicate 32 0, [], [0x1301], [0], some (clientHello.exts ++ [⟨44, cookieBytes⟩])⟩

/-- The example's extension decoder, extended with the cookie (in a
ClientHello and a HelloRetryRequest), supported_versions in a
HelloRetryRequest, the server's supported_groups list (groups 23 and
29, which an EncryptedExtensions carries, section 4.2.7), and
signature_algorithms (ed25519) in a CertificateRequest (section 4.3.2). -/
def retryExtension (place : Place) (kind : UInt16) (bytes : Bytes) : Option ExtValue :=
  match place, kind with
  | .ch, 44 => if bytes = cookieBytes then some (.cookie [7]) else none
  | .hrr, 44 => if bytes = cookieBytes then some (.cookie [7]) else none
  | .hrr, 43 => if bytes = [3, 4] then some (.version 0x0304) else none
  | .ee, 10 => if bytes = [0, 4, 0, 23, 0, 29] then some (.groups [23, 29]) else none
  | .ch, 10 => if bytes = [0, 4, 0, 23, 0, 29] then some (.groups [23, 29])
      else extension place kind bytes
  | .cr, 13 => if bytes = [0, 2, 8, 7] then some (.schemes [0x0807]) else none
  | _, _ => extension place kind bytes

/-- The example's message decoder, extended with the HelloRetryRequest and,
for a server, the first ClientHello. -/
def retryMessage (bytes : Bytes) : Decode :=
  if bytes = encode (.serverHello retryRequest) then .message (.serverHello retryRequest) []
  else if bytes = encode (.clientHello clientHello) then .message (.clientHello clientHello) []
  else peerMessage bytes

def retryCodec : Codec := { codec with decode := retryMessage, extension := retryExtension }

theorem retryExtension_cases {p : Place} {t : UInt16} {b : Bytes} {v : ExtValue}
    (h : retryExtension p t b = some v) :
    (p = .ch ∧ t = 44 ∧ b = cookieBytes ∧ v = .cookie [7]) ∨
    (p = .hrr ∧ t = 44 ∧ b = cookieBytes ∧ v = .cookie [7]) ∨
    (p = .hrr ∧ t = 43 ∧ b = [3, 4] ∧ v = .version 0x0304) ∨
    ((p = .ee ∨ p = .ch) ∧ t = 10 ∧ b = [0, 4, 0, 23, 0, 29] ∧ v = .groups [23, 29]) ∨
    (p = .cr ∧ t = 13 ∧ b = [0, 2, 8, 7] ∧ v = .schemes [0x0807]) ∨
    extension p t b = some v := by
  unfold retryExtension at h
  split at h
  · split at h
    · cases h; exact Or.inl ⟨rfl, rfl, by assumption, rfl⟩
    · cases h
  · split at h
    · cases h; exact Or.inr (Or.inl ⟨rfl, rfl, by assumption, rfl⟩)
    · cases h
  · split at h
    · cases h; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by assumption, rfl⟩))
    · cases h
  · split at h
    · cases h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, rfl, by assumption, rfl⟩)))
    · cases h
  · split at h
    · cases h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, rfl, by assumption, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · split at h
    · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by assumption, rfl⟩))))
    · cases h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

theorem retryExtension_old {p : Place} {t : UInt16} {b : Bytes} {v : ExtValue}
    (h : extension p t b = some v) : retryExtension p t b = some v := by
  unfold retryExtension
  split
  · simp [extension] at h
  · simp [extension] at h
  · simp [extension] at h
  · simp [extension] at h
  · split
    · rename_i same
      subst same
      simp [extension] at h
    · exact h
  · simp [extension] at h
  · exact h

theorem cookieParses : Tls.cookieG.Parses cookieBytes [7] := by
  simp +decide [Tls.cookieG, Tls.opaqueVec, Tls.Grammar.Parses, Tls.Bound.Holds]

theorem serverGroupsParses : Tls.namedGroupListG.Parses [0, 4, 0, 23, 0, 29] [23, 29] := by
  simp +decide [Tls.namedGroupListG, Tls.u16Vec, Tls.vec,
    Tls.Grammar.Parses, Tls.Bound.Holds, Tls.u16, Tls.be]

theorem retryCodec_extensions : CodecExtensions retryCodec := by
  have old := codec_extensions
  constructor
  · intro p t b v inter dec
    rcases retryExtension_cases dec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨place, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | h
    · refine ⟨rfl, Or.inl rfl, ?_⟩
      exact cookieParses
    · refine ⟨rfl, Or.inr rfl, ?_⟩
      exact cookieParses
    · refine ⟨rfl, Or.inr rfl, ?_⟩
      simp +decide [Tls.supportedVersionsSH, Tls.Grammar.Parses, Tls.u16G]
    · exact ⟨rfl, place.symm, serverGroupsParses⟩
    · refine ⟨Or.inl rfl, Or.inr rfl, ?_⟩
      simp +decide [Tls.signatureSchemeListG, Tls.u16Vec, Tls.vec,
        Tls.Grammar.Parses, Tls.Bound.Holds, Tls.u16, Tls.be]
    · exact old.sound p t b v inter h
  · intro p t b v inter dec
    rcases retryExtension_cases dec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | h
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact retryExtension_old (old.context p t b v inter h)

theorem retryRequest_encodable : retryCodec.encodable (.serverHello retryRequest) := by
  simp +decide [Codec.encodable, Tls.Body.syn, Tls.serverHelloG, retryRequest, cookieBytes,
    Tls.helloRetryRequestRandom, Tls.extsG, Tls.listVec, Tls.extensionG, Tls.Bound.Holds,
    Tls.vec, Tls.u16, Tls.u8, Tls.be]

theorem retryFraming : CodecFraming retryCodec := by
  refine ⟨fun bytes m rest decoded => ?_, fun frame len => ?_⟩
  · simp only [retryCodec, retryMessage] at decoded
    split_ifs at decoded with h h'
    · injection decoded with hm hr
      subst hm hr
      exact ⟨by simp only [List.append_nil]; exact h, retryRequest_encodable⟩
    · injection decoded with hm hr
      subst hm hr
      refine ⟨by simp only [List.append_nil]; exact h', ?_⟩
      dsimp only [Codec.encodable, Tls.Body.syn, Tls.clientHelloG, Tls.extsG,
        Tls.listVec, Tls.extensionG, Tls.Bound.Holds]
      simp +decide [clientHello, publicValue]
    · exact framing.1 bytes m rest decoded
  · simp only [retryCodec, retryMessage]
    split_ifs
    · simp
    · simp
    · exact framing.2 frame len

/-- The extended codec, with the example's crypto and configuration,
meets `Supported`. -/
theorem retrySupported : Supported retryCodec crypto config := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, _, a19,
    a20, a21, _, a23⟩ := supported
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
    retryFraming, a19, a20, ⟨a21.1, a21.2, a21.3, a21.4, a21.5, a21.6, a21.7⟩, retryCodec_extensions, a23⟩

/-! ## The retried run's states -/

/-- After the HelloRetryRequest: the transcript restarts from the
message_hash of the first ClientHello (RFC 8446 section 4.4.1). -/
def afterRetry : State :=
  { afterHello with
    retry := some retryRequest, phase := .retryHello, randomCounter := 4,
    firstServerMessage := true,
    transcript := Tls.messageHash (List.replicate 32 0) ++ encode (.serverHello retryRequest) }

/-- After the second ClientHello. -/
def afterSecond : State :=
  { afterRetry with
    hello := some secondHello, phase := .answerHello, randomCounter := 6,
    transcript := afterRetry.transcript ++ encode (.clientHello secondHello) }

@[local simp] theorem encode_eq (w : Codec) (m : Body) : w.encode m = encode m := rfl

attribute [local simp] config start shared afterHello afterRetry afterSecond readTraffic
  writeTraffic recordTraffic trafficSuite helloOf
attribute [local simp] crypto info clientHello secondHello retryRequest cookieBytes
  Tls.ClientHello.exts Tls.ServerHello.exts Side.peer
attribute [local simp] retryCodec retryExtension extension findExt Has ExtIs sigs certSigs
  offered grouped modes
attribute [local simp] Tls.HashAlg.length Tls.suiteHash
attribute [local simp] placeVersions placeGroups placeSchemes placeShares
  placeCertificateTypes placeVersion placeShare placeCertificateType
attribute [local simp] goodNil goodCons handshakeChecks messageChecks quicChecks Tls.QuicExt helloChecks
  commonHelloChecks RetryChecks extChecks extTypes placements interpreted Responses nextPhase
  SenderChecks SentHello legacySignature unallocatedSignature sha1 RetryHello RetryOrder
  recordChecks contentChecks boundaryMessage

/-- RFC 8446 section 4.2.2: the cookie is a valid ClientHello body. -/
theorem cookieBody : Tls.ExtBodyValid .ch 44 cookieBytes := by
  unfold Tls.ExtBodyValid
  repeat (first | exact Or.inl ⟨rfl, Or.inl rfl, [7], cookieParses⟩ | apply Or.inr)

/-- The example's one signature scheme, 0x0807, is not a SHA-1 scheme, so the
SHA-1-last ordering rule holds vacuously. -/
theorem schemeOrder : ∀ (i j : Nat) (a b : UInt16), i < j → [(2055 : UInt16)][i]? = some a →
    [(2055 : UInt16)][j]? = some b → a = 513 ∨ a = 515 → b = 513 ∨ b = 515 := by
  intro i j a b lt _ hj _
  cases j with
  | zero => omega
  | succ j => simp at hj

/-- The second ClientHello's six extension bodies are valid ClientHello
bodies (RFC 8446 section 4.2): the first hello's five and the cookie. -/
theorem secondHello_bodies :
    ∀ e ∈ secondHello.exts, Tls.ExtBodyValid .ch e.etype e.data := by
  intro e he
  simp only [secondHello, Tls.ClientHello.exts, Option.getD_some, List.mem_append,
    List.mem_singleton] at he
  rcases he with he | rfl
  · exact clientHello_bodies e he
  · exact cookieBody

theorem firstSendChecks :
    Good (handshakeChecks retryCodec crypto config shared .client (.clientHello clientHello)) ∧
    SenderChecks retryCodec crypto config shared.nowMs shared .client (.clientHello clientHello) := by
  dsimp
  simp [publicValid]
  have body := clientHello_bodies
  simp only [clientHello, Tls.ClientHello.exts, Option.getD_some, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at body
  exact ⟨schemeOrder, body⟩

theorem retryReceiveChecks :
    Good (handshakeChecks retryCodec crypto config afterHello .server (.serverHello retryRequest)) := by
  dsimp
  simp +decide [RetryChanges, RetryAsks]

theorem secondSendChecks :
    Good (handshakeChecks retryCodec crypto config afterRetry .client (.clientHello secondHello)) ∧
    SenderChecks retryCodec crypto config afterRetry.nowMs afterRetry .client
      (.clientHello secondHello) := by
  dsimp
  simp [publicValid]
  have body := secondHello_bodies
  simp only [secondHello, clientHello, Tls.ClientHello.exts, Option.getD_some, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at body
  exact ⟨schemeOrder, body⟩

theorem firstEncodable : retryCodec.encodable (.clientHello clientHello) := by
  dsimp only [Codec.encodable, Tls.Body.syn, Tls.clientHelloG, Tls.extsG,
    Tls.listVec, Tls.extensionG, Tls.Bound.Holds]
  simp +decide [publicValue]

theorem secondEncodable : retryCodec.encodable (.clientHello secondHello) := by
  dsimp only [Codec.encodable, Tls.Body.syn, Tls.clientHelloG, Tls.extsG,
    Tls.listVec, Tls.extensionG, Tls.Bound.Holds]
  simp +decide [publicValue]

/-! ## The retried run -/

def retryStates : Nat → State
  | 0 => start | 1 => shared | 2 => afterHello | 3 => afterRetry | _ => afterSecond

/-- The server's HelloRetryRequest arrives in one plaintext record. -/
def retryRecord : TLSPlaintext := ⟨22, 0x0303, encode (.serverHello retryRequest)⟩

def retryInputs : Nat → Input
  | 0 => .prepareShare 29
  | 1 => .send (.clientHello clientHello)
  | 2 => .record (recordBytes retryRecord)
  | 3 => .send (.clientHello secondHello)
  | _ => .tick 0

def retryEffects : Nat → List Effect
  | 1 => [.wire (recordBytes ⟨22, 0x0301, encode (.clientHello clientHello)⟩)]
  | 3 => [.wire (recordBytes ⟨22, 0x0303, encode (.clientHello secondHello)⟩)]
  | _ => []

theorem firstHelloStep :
    Step retryCodec crypto config shared (retryInputs 1) afterHello (retryEffects 1) := by
  have chunk : SendChunks retryCodec crypto config shared (encode (.clientHello clientHello))
      shared [.wire (recordBytes ⟨22, 0x0301, encode (.clientHello clientHello)⟩)] := by
    simpa only [List.append_nil] using
      SendChunks.more shared shared shared (encode (.clientHello clientHello)) []
        (recordBytes ⟨22, 0x0301, encode (.clientHello clientHello)⟩) []
        (by decide +kernel)
        (SendRecord.plain (w := retryCodec) shared 22 (encode (.clientHello clientHello)) 0x0301
          (by simp) (by decide) (by decide +kernel) (by simp)
          (by simp [SendContentOk, encode, Tls.handshakeG, Tls.u8, Tls.be]))
        (SendChunks.done shared)
  have step := Step.send shared shared (.clientHello clientHello) .answerHello
    [.wire (recordBytes ⟨22, 0x0301, encode (.clientHello clientHello)⟩)]
    (by rfl) (by rfl) (by rfl) (by simp) firstSendChecks.1 firstSendChecks.2 firstEncodable chunk chunk.one_record (by rfl) _ _ (Emit.all _ _)
  simpa [retryInputs, retryEffects, commitMessage, applyMessage, append, installEarly, earlyPsk,
    selectedIdentity, selectedIndex, selectedPsk,
    compatibilityEffects, messageEffects] using step

theorem retryDecoded :
    retryCodec.decode (encode (.serverHello retryRequest)) = .message (.serverHello retryRequest) [] := by
  simp [retryCodec, retryMessage]

theorem retryWhole : Frame (encode (.serverHello retryRequest)) (encode (.serverHello retryRequest)) [] := by
  have valid := (retryFraming.1 _ _ [] retryDecoded).2
  exact ⟨by simp, by simpa using frameLength_encode retryCodec _ valid.2 []⟩

theorem retryStep :
    Step retryCodec crypto config afterHello (retryInputs 2) afterRetry (retryEffects 2) := by
  have accept := ReceiveHandshake.accept (w := retryCodec) (k := crypto) (cfg := config)
    afterHello (.serverHello retryRequest) [] .retryHello
    (by simp +decide) retryReceiveChecks (by simp)
  have consume := Consume.message afterHello _ _ (encode (.serverHello retryRequest))
    (encode (.serverHello retryRequest)) [] (.serverHello retryRequest) [] [] 0
    retryWhole retryDecoded accept (Consume.empty _)
  have deliver := Deliver.handshake (w := retryCodec) (k := crypto) (cfg := config)
    afterHello _ (encode (.serverHello retryRequest)) [] _ (by rfl) (by simp +decide) consume
  have record := ReceiveRecord.plain (w := retryCodec) (k := crypto) (cfg := config)
    afterHello _ retryRecord [] (by decide +kernel) (by simp +decide) (by rfl)
    (by simpa [retryRecord] using deliver)
  have step := Step.receive afterHello _ (recordBytes retryRecord) retryRecord []
    (by rfl) (by rfl) (by simp +decide [ReadsRecords, OwesFlight]) (by decide +kernel) record
  simpa +decide [retryInputs, retryEffects, commitMessage, applyMessage, append] using step

theorem secondHelloStep :
    Step retryCodec crypto config afterRetry (retryInputs 3) afterSecond (retryEffects 3) := by
  have chunk : SendChunks retryCodec crypto config afterRetry (encode (.clientHello secondHello))
      afterRetry [.wire (recordBytes ⟨22, 0x0303, encode (.clientHello secondHello)⟩)] := by
    simpa only [List.append_nil] using
      SendChunks.more afterRetry afterRetry afterRetry (encode (.clientHello secondHello)) []
        (recordBytes ⟨22, 0x0303, encode (.clientHello secondHello)⟩) []
        (by decide +kernel)
        (SendRecord.plain (w := retryCodec) afterRetry 22 (encode (.clientHello secondHello)) 0x0303
          (by simp) (by decide) (by decide +kernel) (Or.inl rfl)
          (by simp [SendContentOk, encode, Tls.handshakeG, Tls.u8, Tls.be]))
        (SendChunks.done afterRetry)
  have step := Step.send afterRetry afterRetry (.clientHello secondHello) .answerHello
    [.wire (recordBytes ⟨22, 0x0303, encode (.clientHello secondHello)⟩)]
    (by rfl) (by rfl) (by rfl) (by simp) secondSendChecks.1 secondSendChecks.2 secondEncodable chunk
    (by rw [encode_eq]; exact chunk.one_record) (by rfl) _ _ (Emit.all _ _)
  simpa [retryInputs, retryEffects, commitMessage, applyMessage, append,
    compatibilityEffects, messageEffects] using step

/-- RFC 8446 section 2, Figure 2 (its first two flights): the client sends
a ClientHello, receives a HelloRetryRequest that asks for a cookie, and
sends its second ClientHello; the clock inputs after it change nothing. -/
def retryRun : Run retryCodec crypto config where
  states := retryStates
  inputs := retryInputs
  effects := retryEffects
  supported := retrySupported
  initial := rfl
  step n := by
    match n with
    | 0 => exact Step.share start 29 rfl (Or.inl rfl) (by decide)
    | 1 => exact firstHelloStep
    | 2 => exact retryStep
    | 3 => exact secondHelloStep
    | n + 4 => simpa [retryStates, retryInputs, retryEffects] using
        Step.tick (w := retryCodec) (k := crypto) (cfg := config) afterSecond 0 (by set_option linter.unusedSimpArgs false in simp [afterSecond, afterRetry, afterHello, shared, start, commit_nowMs, bumpWrite_nowMs, sentFlight_nowMs, clockLimit])

#print axioms retryRun

/-! ## The hypotheses of the second-hello bridge, met by the run -/

/-- The retried run's first ClientHello (step 1, at time 0) meets
`Tls.ClientHelloOk`. -/
theorem retryFirstHelloOk :
    Tls.ClientHelloOk (senderPolicy retryCodec crypto config retrySupported.records
      (retryRun.states 1).nowMs (some clientHello)) clientHello :=
  SentHello.clientHelloOk retrySupported (retryRun.sharesGenerated 1) rfl rfl
    firstSendChecks.1 firstSendChecks.2 firstEncodable

/-- What the HelloRetryRequest's checks established about it. -/
theorem retryFacts : RetryFacts retryCodec crypto clientHello retryRequest := by
  simp +decide [RetryFacts, RetryChanges, RetryAsks]

theorem retryEarlyOffer : EarlyOffer retryCodec crypto config clientHello := by
  simp [EarlyOffer]

/-- Every hypothesis of `SentHello.secondClientHelloOk` is met by the
retried run: the state is the one the run reaches after the
HelloRetryRequest (step 3), the hello is the one that step sends, and the
first hello's time is that of step 1. -/
theorem secondClientHelloOk :
    retryRun.inputs 3 = .send (.clientHello secondHello) ∧
    Tls.SecondClientHelloOk
      (senderPolicy retryCodec crypto config retrySupported.records
        (retryRun.states 1).nowMs (some clientHello))
      (retryAges retryCodec config (retryRun.states 1).nowMs (retryRun.states 3).nowMs clientHello)
      clientHello retryRequest secondHello :=
  ⟨rfl, SentHello.secondClientHelloOk (c := retryRun.states 3) retrySupported
    (retryRun.sharesGenerated 3) rfl rfl retryFacts retryEarlyOffer
    retryFirstHelloOk (Nat.le_refl _) secondSendChecks.1 secondSendChecks.2 secondEncodable⟩

#print axioms secondClientHelloOk

/-- The hypotheses of `LabeledRun.secondClientHelloOk` are met: in a
labeling of the retried run, step 3 sends the second ClientHello, and the
history before it holds the HelloRetryRequest. -/
theorem retryRun_secondClientHelloOk :
    ∃ r : LabeledRun retryCodec crypto config,
      r.toRun = retryRun ∧
      SendsHello (r.inputs 3) secondHello ∧
      Tls.historyRetry (hist (r.trace 3)) = some retryRequest ∧
      ∃ m ch1, m < 3 ∧ SendsHello (r.inputs m) ch1 ∧ Tls.headHello (r.trace m) = none ∧
        (Tls.historyClientHellos (hist (r.trace 3))).head? = some ch1 ∧
        Tls.SecondClientHelloOk
          (senderPolicy retryCodec crypto config r.supported.records (r.states m).nowMs (some ch1))
          (retryAges retryCodec config (r.states m).nowMs (r.states 3).nowMs ch1)
          ch1 retryRequest secondHello := by
  obtain ⟨r, hr⟩ := retryRun.labeled
  have limits : PskLimits config := fun p m => by simp [config] at m
  have input : SendsHello (r.inputs 3) secondHello :=
    Or.inl (congrArg (fun x => x.inputs 3) hr)
  have state : r.states 3 = afterRetry := congrArg (fun x => x.states 3) hr
  have run := (r.agree limits 3).running (by rw [state]; rfl)
  have retried : Tls.historyRetry (hist (r.trace 3)) = some retryRequest := by
    rw [← run.retry_eq r.supported.retryRandom, state]
    rfl
  exact ⟨r, hr, input, retried, r.secondClientHelloOk limits input retried⟩

#print axioms retryRun_secondClientHelloOk

/-! ## The server's side: the HelloRetryRequest it sends -/

/-- The X.509 example's leaf certificate, DER encoded. -/
def certLeaf : Bytes := X509Spec.Path.Examples.leaf.encode

/-- RFC 8446 sections 4.4.2 and 4.4.3: one X.509 credential, the leaf alone,
signing with ed25519. -/
def certCredential : Credential where
  chain := [certLeaf]
  signingKey := []
  schemes := [0x0807]

/-- The example's configuration, as a server. It holds one credential: a
ServerHello that selects no PSK commits the server to a Certificate and a
CertificateVerify (RFC 8446 sections 4.1.1 and 4.4.3, `SentServerHello`). -/
def serverConfig : Config := { config with side := .server, credentials := [certCredential] }

theorem serverSupported : Supported retryCodec crypto serverConfig := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21, a22, ⟨groups, _, alpn⟩, _⟩ := retrySupported
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21, a22, ⟨groups, fun cred hc s hs => ?_, alpn⟩,
    credentialsOk_crypto _ (fun cred hc s hs => ?_), freshOk_crypto⟩
  all_goals
    simp only [serverConfig, List.mem_singleton] at hc
    subst hc
    simp only [certCredential, List.mem_singleton] at hs
    subst hs
    decide

/-- RFC 8446 sections 4.4.2.2 and 4.4.3: under the example crypto, a
configuration whose one credential is an X.509 chain signing with ed25519,
and which allows ed25519, has a usable credential for every ClientHello that
offers ed25519 in signature_algorithms. -/
theorem single_usable {w : Codec} {cfg : Config} {c : State} {cred : Credential}
    (creds : cfg.credentials = [cred]) {leaf : Bytes} {rest : List Bytes}
    (chain : cred.chain = leaf :: rest) (signs : (0x0807 : UInt16) ∈ cred.schemes)
    (x509 : cred.certificateType = 0) (allowed : (0x0807 : UInt16) ∈ cfg.signatureAlgorithms)
    {schemes : List UInt16} (offered : sigs w (helloOf c).exts schemes) (mem : (0x0807 : UInt16) ∈ schemes) :
    UsableCredential w crypto cfg c := by
  rw [UsableCredential, creds]
  refine ⟨cred, List.mem_singleton_self _, leaf, rest, 0x0807, chain,
    signs, allowed, by decide, by decide, rfl, fun _ => rfl, Or.inl x509, ?_, ?_,
    ?_, ?_, ?_, schemes, offered, mem⟩
  · rintro ⟨available, hmem, _, fits⟩
    rw [List.mem_singleton.mp hmem] at fits
    exact fits
  · intro _ certificate _ begins
    simp [crypto] at begins
  · rintro ⟨available, hmem, _, none_⟩
    rw [List.mem_singleton.mp hmem] at none_
    exact none_
  · rintro _ ⟨available, hmem, signed⟩
    rw [List.mem_singleton.mp hmem] at signed
    exact signed
  · rintro _ ⟨available, hmem, _, _, _, none_⟩
    rw [List.mem_singleton.mp hmem] at none_
    exact none_

/-- `single_usable` for `certCredential`. -/
theorem certCredential_usable {w : Codec} {cfg : Config} {c : State}
    (creds : cfg.credentials = [certCredential]) (allowed : (0x0807 : UInt16) ∈ cfg.signatureAlgorithms)
    {schemes : List UInt16} (offered : sigs w (helloOf c).exts schemes) (mem : (0x0807 : UInt16) ∈ schemes) :
    UsableCredential w crypto cfg c :=
  single_usable creds rfl (List.mem_singleton_self _) rfl allowed offered mem

/-- A server that accepted the example's first ClientHello. -/
def serverAnswering : State :=
  { phase := .answerHello, firstHello := some clientHello, hello := some clientHello }

/-- An implementation with the example configuration's suites and groups. -/
def serverImpl : Tls.Implementation where
  suites := [0x1301, 0x1302, 0x1303]
  groups := [23, 29]
  cvSchemes := [0x0804, 0x0403, 0x0807]
  certSchemes := [0x0401, 0x0804, 0x0403]
  mtiSuite := by decide
  mtiGroup := by decide
  mtiCv := by decide
  mtiCert := by decide

/-- A server policy with the example configuration's suites and groups,
and no PSKs, ALPN or early data. -/
def serverPolicy : Tls.ServerPolicy where
  impl := serverImpl
  suites := [0x1301, 0x1302, 0x1303]
  groups := [23, 29]
  sigSchemes := []
  suitesSupported := fun _ h => h
  groupsSupported := fun _ h => h
  sigSchemesSupported := fun _ h => by cases h
  alpn := []
  pskHash := fun _ => none
  binderKey := fun _ => []
  fns := fun h => ⟨fun _ => List.replicate h.length 0, fun _ _ => List.replicate h.length 0,
    fun _ _ _ n => List.replicate n 0⟩
  fnsValid := fun h => ⟨fun _ => by simp, fun _ _ => by simp, fun _ _ _ _ _ => by simp⟩
  prior := none
  selectedPsk := none
  selectedKnown := fun _ h => by cases h
  usesSni := fun _ => false
  usesSniSent := fun _ h => by cases h
  earlyDataParamsMatch := fun _ _ => False
  earlyDataOrigin := none
  earlyDataParameters := fun _ _ => by simp
  answeredAt := 0
  pskTicket := fun _ => none
  ticketAgeToleranceMs := 0
  ticketAgeChecks := []
  earlyTicketSource := fun _ _ _ _ _ h => by cases h
  recognizesName := fun _ => True
  transport := .stream
  zeroRttAccepted := []
  apparentReplay := fun _ => False
  replayRecorded := fun _ h => by cases h
  replayKeyValidated := fun _ _ _ => Iff.rfl

theorem versionParses : Tls.supportedVersionsSH.Parses [3, 4] 0x0304 := by
  simp +decide [Tls.supportedVersionsSH, Tls.Grammar.Parses, Tls.u16G]

/-- RFC 8446 sections 4.1.4 and 4.2: the HelloRetryRequest's two bodies are
valid HelloRetryRequest bodies. -/
theorem retryRequest_bodies :
    Tls.ExtBodyValid .hrr 43 [3, 4] ∧ Tls.ExtBodyValid .hrr 44 cookieBytes := by
  constructor
  · unfold Tls.ExtBodyValid
    repeat (first | exact Or.inl ⟨rfl, Or.inr rfl, 0x0304, versionParses⟩ | apply Or.inr)
  · unfold Tls.ExtBodyValid
    repeat (first | exact Or.inl ⟨rfl, Or.inr rfl, [7], cookieParses⟩ | apply Or.inr)

/-- RFC 8446 sections 4.1.1 and 4.2.3: after the cookie HelloRetryRequest
the example's handshake stays open: group 29 is common and the hello has
signature_algorithms. -/
theorem retryOpen_of {c : State} (hc : c.hello = some clientHello) :
    RetryOpen retryCodec crypto serverConfig c := by
  refine Or.inl ⟨⟨29, by simp [serverConfig], ?_⟩, ?_⟩ <;> simp +decide [hc]

theorem serverRetryChecks :
    Good (handshakeChecks retryCodec crypto serverConfig serverAnswering .server
      (.serverHello retryRequest)) ∧
    SentServerHello retryCodec crypto serverConfig serverAnswering retryRequest := by
  simp +decide [serverConfig, serverAnswering, SentServerHello, RetryChanges, RetryAsks]
  exact ⟨retryOpen_of rfl, retryRequest_bodies⟩

/-- The hypotheses of `SentServerHello.helloRetryRequestOk` are met: a
server holding the example's first ClientHello sends the cookie
HelloRetryRequest. -/
theorem serverHelloRetryRequestOk : Tls.HelloRetryRequestOk serverPolicy clientHello retryRequest :=
  SentServerHello.helloRetryRequestOk (c := serverAnswering) serverSupported serverPolicy
    (fun _ h => h) (fun _ h => h) (by simp +decide) rfl serverRetryChecks.1
    serverRetryChecks.2 retryRequest_encodable

#print axioms serverHelloRetryRequestOk

/-! ## A server run that sends the HelloRetryRequest -/

/-- The example's first ClientHello, in the record a server receives. -/
def helloRecord : TLSPlaintext := ⟨22, 0x0301, encode (.clientHello clientHello)⟩

def serverStart : State := { nowMs := serverConfig.startTimeMs }

/-- The server after accepting the ClientHello. -/
def serverHeard : State :=
  { commitMessage retryCodec crypto serverConfig serverStart .client (.clientHello clientHello)
      .answerHello with incomingFragment := [] }

/-- The server after sending the HelloRetryRequest. -/
def serverRetried : State :=
  commitMessage retryCodec crypto serverConfig serverHeard .server (.serverHello retryRequest)
    .retryHello

/-- A clock tick of no time leaves a state with no cached tickets as it was. -/
theorem tick_idle (s : State) (q : Psk → Bool) (none_ : s.tickets = []) :
    { s with nowMs := s.nowMs + 0, tickets := s.tickets.filter q } = s := by
  cases s
  simp only at none_
  subst none_
  simp

theorem retriedTickets : serverRetried.tickets = [] := by
  rw [serverRetried, commitMessage_proj (fun s => s.tickets) (fun _ _ => rfl) (fun _ _ _ => rfl)]
  simp [applyMessage, serverHeard, serverStart, codec, commitMessage, append,
    installEarly, earlyPsk, selectedIdentity]

def serverStates : Nat → State
  | 0 => serverStart | 1 => serverHeard | _ => serverRetried

def serverInputs : Nat → Input
  | 0 => .record (recordBytes helloRecord)
  | 1 => .send (.serverHello retryRequest)
  | _ => .tick 0

def serverEffects : Nat → List Effect
  | 0 => messageEffects retryCodec crypto serverConfig serverStart .client
      (.clientHello clientHello) ++ []
  | 1 => [.wire (recordBytes ⟨22, 0x0303, encode (.serverHello retryRequest)⟩)] ++
      compatibilityEffects retryCodec serverConfig serverHeard [.serverHello retryRequest] ++
      messageEffects retryCodec crypto serverConfig serverHeard .server (.serverHello retryRequest)
  | _ => []

theorem helloDecoded :
    retryCodec.decode (encode (.clientHello clientHello)) = .message (.clientHello clientHello) [] := by
  have ne : encode (.clientHello clientHello) ≠ encode (.serverHello retryRequest) := by
    intro h
    have := congrArg List.head? h
    simp [encode, Tls.handshakeG, Tls.u8, Tls.Body.msgType, Tls.HsType.clientHello,
      Tls.HsType.serverHello] at this
  simp only [retryCodec, retryMessage, ne, ↓reduceIte]

theorem helloWhole : Frame (encode (.clientHello clientHello)) (encode (.clientHello clientHello)) [] := by
  have valid := (retryFraming.1 _ _ [] helloDecoded).2
  exact ⟨by simp, by simpa using frameLength_encode retryCodec _ valid.2 []⟩

theorem serverReceiveStep :
    Step retryCodec crypto serverConfig serverStart (serverInputs 0) serverHeard (serverEffects 0) := by
  have accept := ReceiveHandshake.accept (w := retryCodec) (k := crypto) (cfg := serverConfig)
    serverStart (.clientHello clientHello) [] .answerHello
    (by simp [serverConfig, serverStart]) (by dsimp; simp [serverStart, serverConfig]) (by simp)
  have consume := Consume.message serverStart _ _ (encode (.clientHello clientHello))
    (encode (.clientHello clientHello)) [] (.clientHello clientHello) _ [] 0
    helloWhole helloDecoded accept (Consume.empty _)
  have deliver := Deliver.handshake (w := retryCodec) (k := crypto) (cfg := serverConfig)
    serverStart _ (encode (.clientHello clientHello)) _ _ (by rfl)
    (by simp [contentChecks, encode, Tls.handshakeG, Tls.u8, serverStart]) consume
  have record := ReceiveRecord.plain (w := retryCodec) (k := crypto) (cfg := serverConfig)
    serverStart _ helloRecord _ (by decide +kernel) (by simp +decide)
    (by rfl) (by simpa [helloRecord] using deliver)
  exact Step.receive serverStart _ (recordBytes helloRecord) helloRecord _
    (by rfl) (by rfl) (by simp [ReadsRecords, OwesFlight, serverConfig, serverStart]) (by decide +kernel) record

theorem serverRetryStep :
    Step retryCodec crypto serverConfig serverHeard (serverInputs 1) serverRetried
      (serverEffects 1) := by
  have heard : serverHeard = { serverStart with
      phase := .answerHello, firstHello := some clientHello, hello := some clientHello,
      randomCounter := 2, transcript := encode (.clientHello clientHello) } := by
    simp [serverHeard, serverStart, commitMessage, applyMessage, installEarly, earlyPsk,
      selectedIdentity, append]
  have checks : Good (handshakeChecks retryCodec crypto serverConfig serverHeard .server
      (.serverHello retryRequest)) ∧
      SenderChecks retryCodec crypto serverConfig serverHeard.nowMs serverHeard .server
        (.serverHello retryRequest) := by
    simp +decide [serverConfig, serverHeard, serverStart, commitMessage, applyMessage, append,
      installEarly, earlyPsk, selectedIdentity, SentServerHello, RetryChanges, RetryAsks]
    exact ⟨retryOpen_of rfl, retryRequest_bodies⟩
  have chunk : SendChunks retryCodec crypto serverConfig serverHeard
      (encode (.serverHello retryRequest)) serverHeard
      [.wire (recordBytes ⟨22, 0x0303, encode (.serverHello retryRequest)⟩)] := by
    simpa only [List.append_nil] using
      SendChunks.more serverHeard serverHeard serverHeard (encode (.serverHello retryRequest)) []
        (recordBytes ⟨22, 0x0303, encode (.serverHello retryRequest)⟩) []
        (by decide +kernel)
        (SendRecord.plain (w := retryCodec) serverHeard 22 (encode (.serverHello retryRequest))
          0x0303 (by simp [serverHeard, serverStart, serverConfig, commitMessage, applyMessage,
            append, installEarly, earlyPsk, selectedIdentity]) (by decide) (by decide +kernel)
          (Or.inl rfl) (by simp [SendContentOk, encode, Tls.handshakeG, Tls.u8, Tls.be]))
        (SendChunks.done serverHeard)
  exact Step.send serverHeard serverHeard (.serverHello retryRequest) .retryHello _
    (by simp [heard, serverStart]) (by simp [heard, serverStart]) (by simp [heard, serverStart])
    (by simp +decide)
    checks.1 checks.2 retryRequest_encodable chunk chunk.one_record
    (by simp only [serverHeard, commitMessage_outgoing]; rfl) _ _ (Emit.all _ _)

/-- RFC 8446 section 2, Figure 2, the server's side of its first two
flights: the server accepts a ClientHello and answers with the cookie
HelloRetryRequest; the clock inputs after it change nothing. -/
def serverRun : Run retryCodec crypto serverConfig where
  states := serverStates
  inputs := serverInputs
  effects := serverEffects
  supported := serverSupported
  initial := rfl
  step n := by
    match n with
    | 0 => exact serverReceiveStep
    | 1 => exact serverRetryStep
    | n + 2 =>
      have h := Step.tick (w := retryCodec) (k := crypto) (cfg := serverConfig) serverRetried 0
        (by simp [serverRetried, serverHeard, commit_nowMs, clockLimit, serverStart, serverConfig, config])
      rwa [tick_idle serverRetried _ retriedTickets] at h

#print axioms serverRun

/-- The hypotheses of `LabeledRun.helloRetryRequestOk` are met: in a
labeling of the server run, step 1 sends the HelloRetryRequest. -/
theorem serverRun_helloRetryRequestOk :
    ∃ r : LabeledRun retryCodec crypto serverConfig,
      r.toRun = serverRun ∧ r.inputs 1 = .send (.serverHello retryRequest) ∧
      ∃ ch, (Tls.historyClientHellos (hist (r.trace 1))).getLast? = some ch ∧
        Tls.historyRetry (hist (r.trace 1)) = none ∧
        Tls.HelloRetryRequestOk serverPolicy ch retryRequest := by
  obtain ⟨r, hr⟩ := serverRun.labeled
  have limits : PskLimits serverConfig := fun p m => by simp [serverConfig, config] at m
  have input : r.inputs 1 = .send (.serverHello retryRequest) := congrArg (fun x => x.inputs 1) hr
  exact ⟨r, hr, input, r.helloRetryRequestOk limits serverPolicy (fun _ h => h) (fun _ h => h)
    (Or.inl input) rfl⟩

#print axioms serverRun_helloRetryRequestOk

/-- The hypotheses of `SentServerHello.retryReplyOk` are met: a server
holding the example's first ClientHello sends the cookie HelloRetryRequest,
and no MUST-abort applies (group 29 is common and the hello has
signature_algorithms). -/
theorem serverRetryReplyOk :
    Tls.ServerReplyOk (answerPolicy retryCodec crypto serverConfig serverSupported.records
      serverAnswering none) serverAnswering.retry clientHello (.retry retryRequest) :=
  SentServerHello.retryReplyOk (c := serverAnswering) serverSupported (by simp +decide) rfl
    serverRetryChecks.1 ⟨serverRetryChecks.2, fun h => absurd (by simp [serverConfig]) h⟩
    retryRequest_encodable

#print axioms serverRetryReplyOk

/-- The hypotheses of `LabeledRun.retryReplyOk` are met: in a labeling of
the server run, step 1 sends the HelloRetryRequest, a reply
`Tls.ServerReplyOk` allows under the engine's server policy. -/
theorem serverRun_retryReplyOk :
    ∃ r : LabeledRun retryCodec crypto serverConfig,
      r.toRun = serverRun ∧ r.inputs 1 = .send (.serverHello retryRequest) ∧
      ∃ ch, (Tls.historyClientHellos (hist (r.trace 1))).getLast? = some ch ∧
        Tls.ServerReplyOk (answerPolicy retryCodec crypto serverConfig serverSupported.records
          (r.states 1) none) (Tls.historyRetry (hist (r.trace 1))) ch (.retry retryRequest) := by
  obtain ⟨r, hr⟩ := serverRun.labeled
  have limits : PskLimits serverConfig := fun p m => by simp [serverConfig, config] at m
  have input : r.inputs 1 = .send (.serverHello retryRequest) := congrArg (fun x => x.inputs 1) hr
  exact ⟨r, hr, input, r.retryReplyOk limits (Or.inl input) rfl⟩

#print axioms serverRun_retryReplyOk

/-! ## A client receiving a HelloRetryRequest that asks for nothing

RFC 8446 sections 4.1.2 and 4.1.4: a HelloRetryRequest carrying only
supported_versions changes a ClientHello that offered early data (the
second hello removes early_data), so the client goes on; the same
HelloRetryRequest to the same hello without early_data changes nothing,
and the client aborts with illegal_parameter. -/

/-- A HelloRetryRequest with only supported_versions. -/
def bareRetry : ServerHello :=
  ⟨0x0303, Tls.helloRetryRequestRandom, [], 0x1301, 0, some [⟨43, [3, 4]⟩]⟩

/-- The example ClientHello with early_data added. -/
def earlyHello : ClientHello :=
  ⟨0x0303, List.replicate 32 0, [], [0x1301], [0], some (clientHello.exts ++ [⟨42, []⟩])⟩

/-- The client that sent `earlyHello`. -/
def afterEarlyHello : State :=
  { afterHello with firstHello := some earlyHello, hello := some earlyHello }

/-- Every check a client runs on `bareRetry` passes when its hello offered
early data. -/
theorem bareRetry_early :
    Good (handshakeChecks retryCodec crypto config afterEarlyHello .server
      (.serverHello bareRetry)) := by
  simp +decide [bareRetry, earlyHello, afterEarlyHello, RetryChanges, RetryAsks]

/-- Without early data the change check fails, and its alert is
illegal_parameter (47). -/
theorem bareRetry_noChange :
    (RetryChanges bareRetry clientHello, (47 : UInt8)) ∈
        handshakeChecks retryCodec crypto config afterHello .server (.serverHello bareRetry) ∧
      ¬ RetryChanges bareRetry clientHello := by
  have hr : bareRetry.random = retryCodec.retryRandom := rfl
  have hh : helloOf afterHello = clientHello := rfl
  refine ⟨?_, ?_⟩
  · simp only [handshakeChecks, messageChecks, RetryChecks, hr, hh, ite_true, List.mem_append,
      List.mem_cons, true_or, or_true]
  · simp +decide [RetryChanges, RetryAsks]

#print axioms bareRetry_early
#print axioms bareRetry_noChange

end

end HandshakeExample

end TlsEngine
