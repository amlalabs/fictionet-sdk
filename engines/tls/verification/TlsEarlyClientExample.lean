import TlsEarlyRefusalExample

/-! # `earlyClientRun`: a client that sends early data and cancels

RFC 8446 section 2.3, Figure 4, the client's side, over `keyedCrypto`. The
client holds the external PSK that allows early data:

- step 0: it sends `zeroRttHello` (pre_shared_key and early_data);
- step 1: it sends one early application record under its client early
  traffic key, at sequence 0 (section 4.2.10);
- steps 2 and 3: it receives the ServerHello and an EncryptedExtensions
  that accepts early data;
- step 4: it cancels (section 6.1, user_canceled). Section 6 protects an
  alert "as specified by the current connection state", and the server
  reads under the early key until EndOfEarlyData (Appendix A.2), so the
  alert goes under the early key, at early sequence 1;
- step 5: it receives the server's Finished.

`earlyRun.states 5`, the server after the early record, reads that
alert's wire under the early key and delivers it as `Deliver.canceled`. -/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

/-- The client with `earlyPskEntry`. -/
def earlyClientConfig : Config := { config with psks := [earlyPskEntry] }

theorem earlyClientSupported : Supported earlyCodec keyedCrypto earlyClientConfig := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _, a12, a13, a14, a15, a16, a17, _, _,
    a20, a21, _, a23⟩ := supported
  have keyed := earlySupported
  obtain ⟨_, _, _, _, _, _, _, _, _, _, k11, _, _, _, _, _, _, k18, k19, _, k21, k22, _⟩ := keyed
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, k11, a12, a13, a14, a15, a16, a17, k18, k19,
    a20, k21, k22, a23⟩

/-- RFC 8446 section 4.2: the four extension bodies of `zeroRttHello` are
valid ClientHello bodies. -/
theorem zeroRttHello_bodies :
    ∀ e ∈ zeroRttHello.exts, Tls.ExtBodyValid .ch e.etype e.data := by
  intro e he
  simp only [zeroRttHello, Tls.ClientHello.exts, Option.getD_some, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact clientHello_bodies ⟨43, [2, 3, 4]⟩ (by simp [clientHello, Tls.ClientHello.exts])
  · unfold Tls.ExtBodyValid
    repeat (first | exact Or.inl ⟨rfl, rfl, _, modesParses⟩ | apply Or.inr)
  · unfold Tls.ExtBodyValid
    repeat (first | exact Or.inl ⟨rfl, Or.inl rfl, (), emptyParses⟩ | apply Or.inr)
  · unfold Tls.ExtBodyValid
    repeat (first | exact Or.inl ⟨rfl, rfl, _, offeredParses⟩ | apply Or.inr)


attribute [local simp] earlyCodec earlyExtension earlyMessage earlyConfig earlyClientConfig earlyPskEntry zeroRttHello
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


@[local simp] theorem encode_eq_ec (w : Codec) (m : Body) : w.encode m = encode m := rfl

/-! ## The client's states -/

def cStart : State := { nowMs := earlyClientConfig.startTimeMs }

/-- The client after sending `zeroRttHello`: it holds the client early
traffic key at sequence 0. -/
def cHello : State :=
  commitMessage earlyCodec keyedCrypto earlyClientConfig cStart .client
    (.clientHello zeroRttHello) .answerHello

def cHelloWire : Bytes := recordBytes ⟨22, 0x0301, encode (.clientHello zeroRttHello)⟩

def cHelloEffects : List Effect :=
  [.wire cHelloWire] ++
    compatibilityEffects earlyCodec earlyClientConfig cStart [.clientHello zeroRttHello] ++
    messageEffects earlyCodec keyedCrypto earlyClientConfig cStart .client (.clientHello zeroRttHello)

theorem cHelloChecks :
    Good (handshakeChecks earlyCodec keyedCrypto earlyClientConfig cStart .client
      (.clientHello zeroRttHello)) ∧
    SenderChecks earlyCodec keyedCrypto earlyClientConfig cStart.nowMs cStart .client
      (.clientHello zeroRttHello) := by
  have body := zeroRttHello_bodies
  simp only [zeroRttHello, Tls.ClientHello.exts, Option.getD_some, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, offeredBytes] at body
  constructor
  · simp +decide [cStart, config]
  · simp [cStart, SentHello, pskByIdentity, binder, binderTranscript, finished, config,
      nameOf, body, sigs, Tls.Suite.aes128GcmSha256, List.getElem?_eq_some_iff]
    exact body.2.2.2

/-- Step 0: the ClientHello, in one plaintext record (RFC 8446 section 5.1). -/
theorem cHelloStep :
    Step earlyCodec keyedCrypto earlyClientConfig cStart (.send (.clientHello zeroRttHello)) cHello
      cHelloEffects := by
  have chunk : SendChunks earlyCodec keyedCrypto earlyClientConfig cStart
      (encode (.clientHello zeroRttHello)) cStart [.wire cHelloWire] := by
    simpa only [List.append_nil] using
      SendChunks.more cStart cStart cStart (encode (.clientHello zeroRttHello)) []
        cHelloWire [] (by decide +kernel)
        (SendRecord.plain cStart 22 (encode (.clientHello zeroRttHello)) 0x0301
          (by simp [cStart]) (by decide) (by decide +kernel)
          (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
          (by simp [SendContentOk, encode, Tls.handshakeG, Tls.u8, Tls.be]))
        (SendChunks.done cStart)
  exact Step.send cStart cStart (.clientHello zeroRttHello) .answerHello _ rfl rfl rfl
    (by simp [cStart, config]) cHelloChecks.1 cHelloChecks.2 zeroRttHello_encodable chunk chunk.one_record
    rfl _ _ (Emit.all _ _)

theorem cHelloIs : cHello.failed = false ∧ cHello.writeClosed = false ∧
    cHello.writeCanceled = false ∧ cHello.phase = .answerHello ∧
    cHello.hello = some zeroRttHello ∧ cHello.retry = none ∧ cHello.earlyOffered = true ∧
    cHello.earlyEnded = false ∧ cHello.updatePending = false ∧ cHello.outgoing = [] ∧
    cHello.earlySent = 0 ∧ cHello.earlySuite = 0x1301 ∧ cHello.earlyAccepted = false ∧
    cHello.write.epoch = .plaintext ∧ cHello.nowMs = 0 ∧ cHello.readClosed = false ∧
    cHello.readCanceled = false ∧ cHello.incomingFragment = [] ∧ cHello.serverFinished = false ∧
    cHello.firstHello = some zeroRttHello ∧ cHello.localShares = [] := by
  simp +decide [cHello, cStart, commitMessage, applyMessage, installEarly, earlyPsk, config,
    append, pskByIdentity]

theorem cHello_earlyWrite : cHello.earlyWrite = some ⟨.early, earlySecretValue, 0⟩ := by
  have known : earlyPsk earlyCodec earlyClientConfig zeroRttHello = some earlyPskEntry := by
    decide
  simp only [cHello, commitMessage, applyMessage, cStart, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, installEarly, known, keyed_derive, keyed_extract]
  simp [append, earlyClientConfig, config, earlyPskEntry, externalPsk, earlySecretValue,
    Tls.HashAlg.length]

/-- The client's early write traffic at `cHello`. -/
theorem cHello_writeTraffic : writeTraffic earlyClientConfig cHello = ⟨.early, earlySecretValue, 0⟩ := by
  obtain ⟨_, _, _, _, _, retry, offered, ended, _⟩ := cHelloIs
  simp [writeTraffic, earlyClientConfig, config, retry, offered, ended, cHello_earlyWrite]

/-- The early application record: `earlyBytes` under the client early
traffic key at sequence 0. -/
def cDataWire : Bytes :=
  recordBytes (sealedUnder cHello ⟨.early, earlySecretValue, 0⟩ 23 earlyBytes)

/-- The client after its early record. -/
def cData : State := { bumpWrite earlyClientConfig cHello 23 with earlySent := 0 + earlyBytes.length }

/-- Step 1: RFC 8446 section 4.2.10, early data under the client early
traffic key at sequence 0. -/
theorem cDataStep :
    Step earlyCodec keyedCrypto earlyClientConfig cHello (.earlyApplication earlyBytes) cData
      [.wire cDataWire] := by
  obtain ⟨failed, closed, canceled, _, hello, retry, offered, ended, pending, outgoing, sent,
    suite, _⟩ := cHelloIs
  have traffic := cHello_writeTraffic
  have record : SendRecord earlyCodec keyedCrypto earlyClientConfig cHello 23 earlyBytes
      (bumpWrite earlyClientConfig cHello 23) cDataWire := by
    have key : recordTraffic earlyClientConfig cHello 23 = ⟨.early, earlySecretValue, 0⟩ := by
      unfold recordTraffic
      split
      · rename_i h; exact absurd h.1 (by decide)
      · exact traffic
    apply SendRecord.encrypted (padding := 0) (info := earlyInfo)
    all_goals try rw [key]
    all_goals simp +decide [SendContentOk, trafficSuite, suite, earlyBytes, inner,
      tagLength]
  have step := Step.earlyApplication (w := earlyCodec) (k := keyedCrypto)
    (cfg := earlyClientConfig) cHello _ earlyBytes cDataWire failed closed canceled
    (by simp [earlyAllowed, offered, retry, ended, pending, cHello_earlyWrite, earlyClientConfig,
      config])
    (by simp [sent, earlyLimit, hello, earlyPsk, pskByIdentity, earlyBytes])
    record outgoing
  rw [sent] at step
  exact step

theorem cDataIs : cData.failed = false ∧ cData.readClosed = false ∧ cData.readCanceled = false ∧
    cData.incomingFragment = [] ∧ cData.phase = .answerHello ∧ cData.read.epoch = .plaintext ∧
    cData.hello = some zeroRttHello ∧ cData.retry = none ∧ cData.serverFinished = false ∧
    cData.earlyAccepted = false ∧ cData.earlyWrite = some ⟨.early, earlySecretValue, 1⟩ ∧
    cData.firstHello = some zeroRttHello ∧ cData.localShares = [] ∧ cData.nowMs = 0 ∧
    cData.earlyOffered = true ∧ cData.earlyEnded = false := by
  obtain ⟨failed, _, _, phase, hello, retry, offered, ended, _, _, _, _, accepted, _, now, rclosed,
    rcanceled, fragment, server, first, shares⟩ := cHelloIs
  have read : cHello.read.epoch = .plaintext := by
    simp [cHello, cStart, commitMessage, applyMessage, installEarly, earlyPsk, config, append,
      pskByIdentity]
  simp [cData, bumpWrite, cHello_earlyWrite, bump, failed, phase, hello, retry, offered, ended,
    accepted, now, rclosed, rcanceled, fragment, server, first, shares, read, earlyClientConfig,
    config]

/-- Nothing the client sealed is held: its early data record has left. -/
theorem cData_outgoing : cData.outgoing = [] := by
  simp +decide [cData, cHello, cStart, commitMessage, applyMessage, installEarly, earlyPsk,
    bumpWrite, append, config, pskByIdentity]

def cShRecord : TLSPlaintext := ⟨22, 0x0303, encode (.serverHello pskReply)⟩

/-- The client after the ServerHello: it holds the server handshake traffic
key for reading. -/
def cSh : State :=
  { commitMessage earlyCodec keyedCrypto earlyClientConfig cData .server (.serverHello pskReply)
      .encryptedExtensions with incomingFragment := [] }

def cShEffects : List Effect :=
  messageEffects earlyCodec keyedCrypto earlyClientConfig cData .server (.serverHello pskReply) ++ []

theorem pskReplyDecoded :
    earlyCodec.decode (encode (.serverHello pskReply)) = .message (.serverHello pskReply) [] := by
  decide +kernel

/-- Step 2: the ServerHello selecting the PSK, in plaintext. -/
theorem cShStep :
    Step earlyCodec keyedCrypto earlyClientConfig cData (.record (recordBytes cShRecord)) cSh
      cShEffects := by
  obtain ⟨failed, closed, canceled, fragment, phase, epoch, hello, retry, server, _, _, first,
    shares, now, offered, _⟩ := cDataIs
  have whole : Frame (encode (.serverHello pskReply)) (encode (.serverHello pskReply)) [] := by
    have valid := (earlyFraming.1 _ _ [] pskReplyDecoded).2
    exact ⟨by simp, by simpa using frameLength_encode earlyCodec _ valid.2 []⟩
  have accept := ReceiveHandshake.accept (w := earlyCodec) (k := keyedCrypto)
    (cfg := earlyClientConfig) cData (.serverHello pskReply) [] .encryptedExtensions
    (by simp +decide [phase, config])
    (by simp +decide [phase, hello, retry, shares, config, pskByIdentity])
    (fun _ => rfl)
  have consume := Consume.message cData _ _ (encode (.serverHello pskReply))
    (encode (.serverHello pskReply)) [] (.serverHello pskReply) _ [] 0 whole pskReplyDecoded accept
    (Consume.empty _)
  have deliver := Deliver.handshake (w := earlyCodec) (k := keyedCrypto) (cfg := earlyClientConfig)
    cData _ (encode (.serverHello pskReply)) _ _ canceled
    (by simp [contentChecks, fragment, encode, Tls.handshakeG, Tls.u8])
    (by rw [fragment, List.nil_append]; exact consume)
  have record := ReceiveRecord.plain (w := earlyCodec) (k := keyedCrypto) (cfg := earlyClientConfig)
    cData _ cShRecord _ (by decide) (by simp +decide [epoch])
    (by simp [epoch, config]) (by simpa [cShRecord] using deliver)
  exact Step.receive cData _ (recordBytes cShRecord) cShRecord _ failed closed
    (by simp [ReadsRecords, OwesFlight, server, config, cData_outgoing]) (by decide +kernel) record

theorem cShIs : cSh.failed = false ∧ cSh.readClosed = false ∧ cSh.readCanceled = false ∧
    cSh.incomingFragment = [] ∧ cSh.phase = .encryptedExtensions ∧ cSh.suite = 0x1301 ∧
    cSh.hello = some zeroRttHello ∧ cSh.retry = none ∧ cSh.serverFinished = false ∧
    cSh.selectedPsk = some 0 ∧ cSh.earlySkipped = 0 ∧ cSh.earlyAccepted = false ∧
    cSh.psk = some { earlyPskEntry with secret := [] } ∧ cSh.nowMs = 0 ∧
    cSh.earlyWrite = some ⟨.early, earlySecretValue, 1⟩ ∧ cSh.earlyOffered = true ∧
    cSh.earlyEnded = false ∧ cSh.earlySkipEnded = false ∧ cSh.initialRequest = none := by
  obtain ⟨failed, rclosed, rcanceled, _, phase, _, hello, retry, server, accepted, early, first,
    shares, now, offered, ended⟩ := cDataIs
  have more : cData.earlySkipped = 0 ∧ cData.earlySkipEnded = false ∧
      cData.initialRequest = none := by
    simp [cData, bumpWrite, cHello, cStart, commitMessage, applyMessage, installEarly, earlyPsk,
      config, append, pskByIdentity]
  simp +decide [cSh, commitMessage, applyMessage, installHandshake, append, failed, rclosed,
    rcanceled, phase, hello, retry, server, accepted, early, first, now, offered, ended,
    more, config, pskByIdentity]

/-- Nor after the ServerHello. -/
theorem cSh_outgoing : cSh.outgoing = [] := by
  simp +decide [cSh, cData, cHello, cStart, commitMessage, applyMessage, installHandshake,
    installEarly, earlyPsk, bumpWrite, append, config, pskByIdentity]

theorem cSh_read : cSh.read = ⟨.handshake, serverHandshakeValue, 0⟩ := by
  have suite : keyedCrypto.suite pskReply.cipherSuite = some (keyedInfo .sha256) := rfl
  have phase := cDataIs.2.2.2.2.1
  simp only [cSh, commitMessage, applyMessage, pskReply_not_retry, ↓reduceIte,
    installHandshake, suite, keyed_derive, keyed_extract]
  simp [append, phase, earlyClientConfig, config, keyedInfo, info, serverHandshakeValue,
    Tls.HashAlg.length]

/-- The accepting EncryptedExtensions under the server handshake traffic
key at sequence 0. -/
def cEeRecord : TLSPlaintext :=
  sealedUnder cSh cSh.read 22 (encode (.encryptedExtensions acceptingExtensions))

def cEeRead : State := bumpRead earlyClientConfig { cSh with earlySkipEnded := true }

/-- The client after the accepting EncryptedExtensions. -/
def cEe : State :=
  { commitMessage earlyCodec keyedCrypto earlyClientConfig cEeRead .server
      (.encryptedExtensions acceptingExtensions) .serverAuth with incomingFragment := [] }

def cEeEffects : List Effect :=
  messageEffects earlyCodec keyedCrypto earlyClientConfig cEeRead .server
    (.encryptedExtensions acceptingExtensions) ++ []

theorem cEeRead_eq : cEeRead = { cSh with earlySkipEnded := true, read := ⟨.handshake, serverHandshakeValue, 1⟩ } := by
  unfold cEeRead bumpRead
  simp [earlyClientConfig, config, cSh_read, bump]

theorem acceptingDecoded :
    earlyCodec.decode (encode (.encryptedExtensions acceptingExtensions)) =
      .message (.encryptedExtensions acceptingExtensions) [] := by
  decide +kernel

/-- Step 3: RFC 8446 section 4.2.10, the server accepted early data. -/
theorem cEeStep :
    Step earlyCodec keyedCrypto earlyClientConfig cSh (.record (recordBytes cEeRecord)) cEe
      cEeEffects := by
  obtain ⟨failed, closed, canceled, fragment, phase, suite, hello, retry, server, psk, skipped,
    accepted, pskIs, now, _⟩ := cShIs
  have traffic : readTraffic earlyClientConfig cSh = ⟨.handshake, serverHandshakeValue, 0⟩ := by
    simp [readTraffic, earlyClientConfig, config, cSh_read]
  have short : cEeRecord.fragment.length ≤ 16640 := by
    simp only [cEeRecord, sealedUnder, keyedSeal_length]
    decide
  have whole : Frame (encode (.encryptedExtensions acceptingExtensions))
      (encode (.encryptedExtensions acceptingExtensions)) [] := by
    have valid := (earlyFraming.1 _ _ [] acceptingDecoded).2
    exact ⟨by simp, by simpa using frameLength_encode earlyCodec _ valid.2 []⟩
  apply Step.receive _ _ _ cEeRecord _ failed closed
    (by simp [ReadsRecords, OwesFlight, server, config, cSh_outgoing]) (decodeRecord_complete _ short)
  apply ReceiveRecord.encrypted (info := earlyInfo)
    (clear := inner 22 (encode (.encryptedExtensions acceptingExtensions)) 0)
    (content := encode (.encryptedExtensions acceptingExtensions)) (kind := 22)
  · have fits : (inner 22 (encode (.encryptedExtensions acceptingExtensions)) 0).length +
        tagLength ≤ 16640 := by decide
    simp only [goodNil, goodCons, recordChecks, traffic]
    simpa [cEeRecord, sealedUnder, keyedSeal_length] using fits
  · rfl
  · simp only [keyedCrypto, suite]; rfl
  · rw [traffic]; simp
  · rw [traffic]; simp
  · rw [traffic, ← cSh_read]; exact keyedOpen_seal _ _ _
  · decide +kernel
  · simp [inner, splitInner]
  · change Deliver earlyCodec keyedCrypto earlyClientConfig cEeRead 22
      (encode (.encryptedExtensions acceptingExtensions)) cEe cEeEffects
    have canceled' : cEeRead.readCanceled = false := by rw [cEeRead_eq]; exact canceled
    have fragment' : cEeRead.incomingFragment = [] := by rw [cEeRead_eq]; exact fragment
    apply Deliver.handshake _ _ _ _ _ canceled'
    · simp +decide [contentChecks, goodNil, goodCons]
    · rw [fragment', List.nil_append]
      rw [show cEeEffects = cEeEffects ++ [] from (List.append_nil _).symm]
      refine Consume.message cEeRead _ _ (encode (.encryptedExtensions acceptingExtensions))
        (encode (.encryptedExtensions acceptingExtensions)) [] (.encryptedExtensions acceptingExtensions)
        _ [] 0 whole acceptingDecoded
        (ReceiveHandshake.accept _ _ [] .serverAuth ?_ ?_ (fun _ => rfl)) (Consume.empty _)
      · rw [cEeRead_eq]; simp [phase, config]
      · rw [cEeRead_eq]
        simp +decide [eeChecks, EarlyParameters, hello, retry, skipped, psk, pskIs, suite,
          config]

theorem cEeIs : cEe.failed = false ∧ cEe.writeClosed = false ∧ cEe.writeCanceled = false ∧
    cEe.outgoing = [] ∧ cEe.earlyAccepted = true ∧ cEe.earlyOffered = true ∧ cEe.retry = none ∧
    cEe.earlyEnded = false ∧ cEe.earlySuite = 0x1301 ∧ cEe.suite = 0x1301 ∧
    cEe.earlyWrite = some ⟨.early, earlySecretValue, 1⟩ ∧
    cEe.read = ⟨.handshake, serverHandshakeValue, 1⟩ ∧ cEe.phase = .serverAuth ∧
    cEe.selectedPsk = some 0 ∧ cEe.hash = .sha256 ∧ cEe.readCanceled = false ∧
    cEe.readClosed = false ∧ cEe.incomingFragment = [] ∧ cEe.serverFinished = false ∧
    cEe.clientFinished = false ∧ cEe.initialRequest = none ∧ cEe.response = none := by
  have h := cShIs
  have more : cSh.writeClosed = false ∧ cSh.writeCanceled = false ∧ cSh.outgoing = [] ∧
      cSh.earlySuite = 0x1301 ∧ cSh.hash = .sha256 ∧ cSh.clientFinished = false ∧
      cSh.response = none := by
    simp +decide [cSh, cData, cHello, cStart, commitMessage, applyMessage, installHandshake,
      installEarly, earlyPsk, bumpWrite, append, config, pskByIdentity]
  rw [cEe, cEeRead_eq]
  simp +decide [commitMessage, applyMessage, append, h, more]

/-- The cancel alert under the client early traffic key at early sequence 1
(RFC 8446 sections 6 and 6.1, Appendix A.1). -/
def cancelRecord : TLSPlaintext :=
  sealedUnder cEe ⟨.early, earlySecretValue, 1⟩ 21 (Tls.alertG.enc ⟨1, 90⟩)

def cCanceled : State := { bumpWrite earlyClientConfig cEe 21 with writeCanceled := true }

/-- Step 4: `.cancel` sends user_canceled under the early key. -/
theorem cCancelStep :
    Step earlyCodec keyedCrypto earlyClientConfig cEe .cancel cCanceled
      [.wire (recordBytes cancelRecord)] := by
  obtain ⟨failed, closed, canceled, outgoing, accepted, offered, retry, ended, earlySuite, _, early,
    _⟩ := cEeIs
  have key : recordTraffic earlyClientConfig cEe 21 = ⟨.early, earlySecretValue, 1⟩ := by
    unfold recordTraffic
    split
    · rename_i h
      exact absurd ⟨rfl, accepted⟩ h.2
    · simp [writeTraffic, earlyClientConfig, config, offered, retry, ended, early]
  have record : SendRecord earlyCodec keyedCrypto earlyClientConfig cEe 21
      (Tls.alertG.enc ⟨1, 90⟩) (bumpWrite earlyClientConfig cEe 21) (recordBytes cancelRecord) := by
    apply SendRecord.encrypted (padding := 0) (info := earlyInfo)
    all_goals try rw [key]
    all_goals simp +decide [SendContentOk, trafficSuite, earlySuite, inner, tagLength, Tls.alertG]
  have room : AlertRoom keyedCrypto earlyClientConfig cEe 2 := by
    right
    refine ⟨earlyInfo, ?_, ?_⟩ <;> rw [key]
    all_goals simp +decide [trafficSuite, earlySuite]
  exact Step.cancel cEe _ _ failed closed canceled room record outgoing

theorem cCanceledIs : cCanceled.failed = false ∧ cCanceled.readClosed = false ∧
    cCanceled.readCanceled = false ∧ cCanceled.incomingFragment = [] ∧
    cCanceled.read = ⟨.handshake, serverHandshakeValue, 1⟩ ∧ cCanceled.phase = .serverAuth ∧
    cCanceled.selectedPsk = some 0 ∧ cCanceled.hash = .sha256 ∧ cCanceled.suite = 0x1301 ∧
    cCanceled.serverFinished = false ∧ cCanceled.clientFinished = false ∧
    cCanceled.earlyAccepted = true ∧ cCanceled.initialRequest = none ∧
    cCanceled.writeCanceled = true ∧
    cCanceled.earlyWrite = some ⟨.early, earlySecretValue, 2⟩ := by
  obtain ⟨failed, _, _, _, accepted, offered, retry, ended, _, suite, early, read, phase, psk,
    hash, rcanceled, rclosed, fragment, server, client, request, _⟩ := cEeIs
  simp [cCanceled, bumpWrite, earlyClientConfig, config, failed, accepted, offered, retry, ended,
    suite, early, read, phase, psk, hash, rcanceled, rclosed, fragment, server, client, request,
    bump]

/-- The cancel alert has left: nothing the client sealed is held. -/
theorem cCanceled_outgoing : cCanceled.outgoing = [] := by
  obtain ⟨_, _, _, outgoing, accepted, offered, retry, ended, _, _, early, _⟩ := cEeIs
  simp [cCanceled, bumpWrite, earlyClientConfig, config, outgoing, accepted, offered, retry, ended,
    early, bump]

/-- The server's Finished under the server handshake traffic key at
sequence 1. -/
def serverFinRecord : TLSPlaintext :=
  sealedUnder cCanceled cCanceled.read 22 (encode (.finished finishedBytes))

def cFinRead : State := bumpRead earlyClientConfig { cCanceled with earlySkipEnded := true }

/-- The client after the server's Finished. -/
def cFinished : State :=
  { commitMessage earlyCodec keyedCrypto earlyClientConfig cFinRead .server
      (.finished finishedBytes) .clientStart with incomingFragment := [] }

def cFinishedEffects : List Effect :=
  messageEffects earlyCodec keyedCrypto earlyClientConfig cFinRead .server
    (.finished finishedBytes) ++ []

/-- Step 5: RFC 8446 section 4.4.4, the server's Finished, read after the
cancel (section 6.1: user_canceled leaves the read side open). -/
theorem cFinishedStep :
    Step earlyCodec keyedCrypto earlyClientConfig cCanceled (.record (recordBytes serverFinRecord))
      cFinished cFinishedEffects := by
  obtain ⟨failed, closed, canceled, fragment, read, phase, psk, hash, suite, server, _, accepted,
    request, _⟩ := cCanceledIs
  have traffic : readTraffic earlyClientConfig cCanceled = ⟨.handshake, serverHandshakeValue, 1⟩ := by
    simp [readTraffic, earlyClientConfig, config, read]
  have fits : (inner 22 (encode (.finished finishedBytes)) 0).length + tagLength ≤ 16640 := by
    decide
  have short : serverFinRecord.fragment.length ≤ 16640 := by
    simpa [serverFinRecord, sealedUnder, keyedSeal_length] using fits
  have decoded : earlyCodec.decode (encode (.finished finishedBytes)) =
      .message (.finished finishedBytes) [] := by decide +kernel
  have whole : Frame (encode (.finished finishedBytes)) (encode (.finished finishedBytes)) [] := by
    have valid := (earlyFraming.1 _ _ [] decoded).2
    exact ⟨by simp, by simpa using frameLength_encode earlyCodec _ valid.2 []⟩
  have readEq :
      cFinRead = { cCanceled with earlySkipEnded := true, read := ⟨.handshake, serverHandshakeValue, 2⟩ } := by
    unfold cFinRead bumpRead; simp [earlyClientConfig, config, read, bump]
  apply Step.receive _ _ _ serverFinRecord _ failed closed
    (by simp [ReadsRecords, OwesFlight, server, config, cCanceled_outgoing]) (decodeRecord_complete _ short)
  apply ReceiveRecord.encrypted (info := earlyInfo)
    (clear := inner 22 (encode (.finished finishedBytes)) 0)
    (content := encode (.finished finishedBytes)) (kind := 22)
  · simp only [goodNil, goodCons, recordChecks, traffic]
    simpa [serverFinRecord, sealedUnder, keyedSeal_length] using fits
  · rfl
  · simp only [keyedCrypto, suite]; rfl
  · rw [traffic]; simp
  · rw [traffic]; simp
  · rw [traffic, ← read]; exact keyedOpen_seal _ _ _
  · decide +kernel
  · simp [inner, splitInner]
  · change Deliver earlyCodec keyedCrypto earlyClientConfig cFinRead 22
      (encode (.finished finishedBytes)) cFinished cFinishedEffects
    have canceled' : cFinRead.readCanceled = false := by rw [readEq]; exact canceled
    have fragment' : cFinRead.incomingFragment = [] := by rw [readEq]; exact fragment
    apply Deliver.handshake _ _ _ _ _ canceled'
    · simp +decide [contentChecks, goodNil, goodCons, fragment']
    · rw [fragment', List.nil_append]
      rw [show cFinishedEffects = cFinishedEffects ++ [] from (List.append_nil _).symm]
      refine Consume.message cFinRead _ _ (encode (.finished finishedBytes))
        (encode (.finished finishedBytes)) [] (.finished finishedBytes) _ [] 0 whole decoded
        (ReceiveHandshake.accept _ _ [] .clientStart ?_ ?_ (fun _ => rfl)) (Consume.empty _)
      · rw [readEq]; simp [phase, psk, config]
      · rw [readEq]
        simp +decide [phase, psk, hash, accepted, request, finished, finishedBytes, config]

/-! ## The run -/

def cStates : Nat → State
  | 0 => cStart | 1 => cHello | 2 => cData | 3 => cSh | 4 => cEe | 5 => cCanceled
  | _ => cFinished

def cInputs : Nat → Input
  | 0 => .send (.clientHello zeroRttHello)
  | 1 => .earlyApplication earlyBytes
  | 2 => .record (recordBytes cShRecord)
  | 3 => .record (recordBytes cEeRecord)
  | 4 => .cancel
  | 5 => .record (recordBytes serverFinRecord)
  | _ => .tick 0

def cEffectsAt : Nat → List Effect
  | 0 => cHelloEffects | 1 => [.wire cDataWire] | 2 => cShEffects | 3 => cEeEffects
  | 4 => [.wire (recordBytes cancelRecord)] | 5 => cFinishedEffects | _ => []

theorem cFinishedIs : cFinished.tickets = [] ∧ cFinished.nowMs = 0 := by
  have now : cCanceled.nowMs = 0 := by
    simp [cCanceled, cEe, cEeRead, cSh, cData, cHello, cStart, commit_nowMs, bumpRead_nowMs,
      bumpWrite_nowMs, config]
  have tickets : cCanceled.tickets = [] := by
    simp +decide [cCanceled, cEe, cEeRead, cSh, cData, cHello, cStart, commitMessage,
      applyMessage, installHandshake, installEarly, earlyPsk, bumpWrite, bumpRead, append,
      config, pskByIdentity]
  have phase := cCanceledIs.2.2.2.2.2.1
  simp [cFinished, cFinRead, bumpRead, commitMessage, applyMessage, installApplication,
    setTraffic, append, now, tickets, phase, config]

/-- RFC 8446 section 2.3, Figure 4, the client's side: the ClientHello
with early_data, one early record, the ServerHello and an accepting
EncryptedExtensions, a cancel under the early key, then the server's
Finished. -/
def earlyClientRun : Run earlyCodec keyedCrypto earlyClientConfig where
  states := cStates
  inputs := cInputs
  effects := cEffectsAt
  supported := earlyClientSupported
  initial := rfl
  step n := by
    match n with
    | 0 => exact cHelloStep
    | 1 => exact cDataStep
    | 2 => exact cShStep
    | 3 => exact cEeStep
    | 4 => exact cCancelStep
    | 5 => exact cFinishedStep
    | n + 6 =>
      have h := Step.tick (w := earlyCodec) (k := keyedCrypto) (cfg := earlyClientConfig)
        cFinished 0 (by rw [cFinishedIs.2]; decide)
      rwa [tick_idle cFinished _ cFinishedIs.1] at h

#print axioms earlyClientRun

/-- Witness 3: the cancel alert goes under the client early traffic key at
early sequence 1, and the server at `earlyRun.states 5` (which has read the
early record) opens that very wire under its early read key and delivers it
as `Deliver.canceled`: the peer alert user_canceled, reading goes on. -/
theorem earlyClientRun_cancel :
    recordTraffic earlyClientConfig cEe 21 = ⟨.early, earlySecretValue, 1⟩ ∧
    earlyClientRun.effects 4 = [.wire (recordBytes cancelRecord)] ∧
    readTraffic earlyConfig eData = ⟨.early, earlySecretValue, 1⟩ ∧
    Step earlyCodec keyedCrypto earlyConfig eData (.record (recordBytes cancelRecord))
      { bumpRead earlyConfig { eData with earlySkipEnded := true } with readCanceled := true }
      [.peerAlert 90] := by
  obtain ⟨_, _, _, _, accepted, offered, retry, ended, _, _, early, _⟩ := cEeIs
  have key : recordTraffic earlyClientConfig cEe 21 = ⟨.early, earlySecretValue, 1⟩ := by
    unfold recordTraffic
    split
    · rename_i h
      exact absurd ⟨rfl, accepted⟩ h.2
    · simp [writeTraffic, earlyClientConfig, config, offered, retry, ended, early]
  have ⟨failed, closed, _, fragment, _, suite, _, _, _, _, _, saccepted, sended, _⟩ := eFinishedIs
  have fields := eData_fields earlySecretValue eFinished_keys.1
  have traffic : readTraffic earlyConfig eData = ⟨.early, earlySecretValue, 1⟩ := by
    rw [fields]; simp [saccepted, sended, serverConfig]
  have fits : (inner 21 (Tls.alertG.enc ⟨1, 90⟩) 0).length + tagLength ≤ 16640 := by decide
  have short : cancelRecord.fragment.length ≤ 16640 := by
    simpa [cancelRecord, sealedUnder, keyedSeal_length] using fits
  refine ⟨key, rfl, traffic, ?_⟩
  apply Step.receive _ _ _ cancelRecord _ (by rw [fields]; exact failed) (by rw [fields]; exact closed)
    (by simp [ReadsRecords, OwesFlight, serverConfig, fields, eFinishedIs.2.2.2.2.2.2.2.1,
      eFinished_outgoing]) (decodeRecord_complete _ short)
  apply ReceiveRecord.encrypted (info := earlyInfo) (clear := inner 21 (Tls.alertG.enc ⟨1, 90⟩) 0)
    (content := Tls.alertG.enc ⟨1, 90⟩) (kind := 21)
  · simp only [goodNil, goodCons, recordChecks, traffic]
    simpa [cancelRecord, sealedUnder, keyedSeal_length] using fits
  · rfl
  · rw [fields]; simp only [keyedCrypto, suite]; rfl
  · rw [traffic]; simp
  · rw [traffic]; simp
  · rw [traffic]
    simp only [cancelRecord, sealedUnder, keyBytes, nonce, keyed_expandLabel]
    exact keyedOpen_seal _ _ _
  · decide +kernel
  · simp [inner, splitInner, Tls.alertG]
  · apply Deliver.canceled _ _ ⟨1, 90⟩
    · rw [fields]
      simp +decide [contentChecks, goodNil, goodCons, bumpRead, fragment, saccepted, sended,
        serverConfig, Tls.alertG]
    · decide
    · rfl

#print axioms earlyClientRun_cancel

/-- The states `earlyClientRun_cancel` reads: the client before its cancel and
the server after the early record. -/
theorem earlyClientRun_cancel_states :
    earlyClientRun.states 4 = cEe ∧ earlyRun.states 5 = eData := ⟨rfl, rfl⟩

end

end HandshakeExample

end TlsEngine
