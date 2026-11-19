import TlsServerCertificateExample
import TlsSendCursor

/-! # A Certificate of 100,048 octets through an output queue of six

Review finding S10 (RFC 8446 sections 4.4.2 and 5.1), decision 8: a
Certificate larger than one output queue still goes out. The server is
`certRun`'s, with a credential whose chain is 820 copies of the X.509
example leaf (100,048 octets encoded, so seven records of at most 2^14
octets), `ticketLimit = 0` and `outputLimit = 6`, the smallest queue
`Supported` allows.

* `largeCertificate_needs_cursor`: every send of it that emits all its
  effects at once has more than six, so no `Transition.input` takes it whole.
* `largeCertificate_sent`: from the initial endpoint, the server reads the
  ClientHello, answers with ServerHello and EncryptedExtensions, sends the
  Certificate with its seven records held (`send_any_limit`), and flushes
  and drains them one at a time, ending with an empty queue in the state
  the one-step send would reach.

The records come from `SendChunks.exists_records`, the reusable existence
of a send in 2^14-octet records under a protected write key.
-/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

@[local simp] theorem encode_eq''' (w : Codec) (m : Body) : w.encode m = encode m := rfl

attribute [local simp] config recordTraffic writeTraffic readTraffic trafficSuite helloOf
attribute [local simp] crypto info clientHello Tls.ClientHello.exts Tls.ServerHello.exts Side.peer
attribute [local simp] retryCodec retryExtension extension findExt Has ExtIs sigs certSigs
  offered grouped modes
attribute [local simp] Tls.HashAlg.length Tls.suiteHash
attribute [local simp] goodNil goodCons handshakeChecks messageChecks quicChecks Tls.QuicExt commonHelloChecks
  ServerChecks extChecks extTypes placements interpreted Responses nextPhase SenderChecks
  selectedIndex selectedShare selectedPsk SelectedBinder recordChecks contentChecks
  boundaryMessage

/-- 820 copies of the X.509 example leaf. -/
def largeChain : List Bytes := List.replicate 820 certLeaf

/-- RFC 8446 sections 4.4.2 and 4.4.3: one X.509 credential with that
chain, signing with ed25519. -/
def largeCredential : Credential where
  chain := largeChain
  signingKey := []
  schemes := [0x0807]

/-- `certConfig` with the large credential and the smallest output queue
`Supported` allows: no tickets, six effects. -/
def largeConfig : Config where
  side := .server
  suites := [0x1301, 0x1302, 0x1303]
  groups := [23, 29]
  signatureAlgorithms := [0x0804, 0x0403, 0x0807]
  certificateAlgorithms := [0x0401, 0x0804, 0x0403]
  credentials := [largeCredential]
  psks := []
  serverName := []
  alpn := []
  cachedSessionId := none
  allowUnauthenticatedClient := true
  earlySkipLimit := 0
  ticketMaterialLifetime := 1
  ticketAgeTolerance := 0
  requestLimit := 4
  ticketLimit := 0
  outputLimit := 6
  x509 := x509Config
  trustStore := trustStore
  utc _ := ⟨2026, 1, 2, 0, 0, 0, []⟩

/-- It is `certConfig` with that credential, no tickets and six effects. -/
theorem largeConfig_eq :
    largeConfig =
      { certConfig with credentials := [largeCredential], ticketLimit := 0, outputLimit := 6 } :=
  rfl

theorem largeSupported : Supported retryCodec crypto largeConfig := by
  have s := retrySupported
  unfold Supported at s ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    _, h21, h22, h23⟩ := s
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    by decide, h21, h22, h23.1.withCredentials rfl rfl fun cred hc s hs => ?_,
    credentialsOk_crypto _ (fun cred hc s hs => ?_), freshOk_crypto⟩
  all_goals
    simp only [largeConfig, List.mem_singleton] at hc
    subst hc
    simp only [largeCredential, List.mem_singleton] at hs
    subst hs
    decide

/-- The Certificate entries: each copy of the leaf, with no extensions. -/
def largeEntries : List CertificateEntry := largeChain.map fun d => ⟨d, []⟩

/-- The server's Certificate. -/
def largeCertificate : Certificate := ⟨[], largeEntries⟩

/-- The encoded certificate_list body. -/
def largeList : Bytes := largeEntries.flatMap Tls.certificateEntryG.enc

theorem leafEntry_length : (Tls.certificateEntryG.enc ⟨certLeaf, []⟩).length = 122 := by
  simp [Tls.certificateEntryG, Tls.extsG, Tls.listVec, Tls.vec, Tls.be, Tls.lenWidth, leaf_length]

theorem largeList_length : largeList.length = 100040 := by
  unfold largeList largeEntries largeChain
  rw [List.length_flatMap, List.map_map, List.map_replicate]
  simp only [Function.comp_def, leafEntry_length, List.sum_replicate, smul_eq_mul]

theorem largeBody : (Tls.Body.certificate largeCertificate).enc =
    Tls.vec ⟨0, 2 ^ 8 - 1⟩ [] ++ Tls.vec ⟨0, 2 ^ 24 - 1⟩ largeList := rfl

theorem largeBody_length : (Tls.Body.certificate largeCertificate).enc.length = 100044 := by
  rw [largeBody]
  simp [Tls.vec, Tls.be, Tls.lenWidth, largeList_length]

/-- The Certificate is 100,048 octets on the wire: seven records of at most
2^14 octets. -/
theorem largeEncode_length : (encode (.certificate largeCertificate)).length = 100048 := by
  have body := largeBody_length
  simp only [encode, Tls.handshakeG, Tls.u8, Tls.be, List.length_append, List.length_cons,
    List.length_nil, List.length_map, List.length_reverse, List.length_range] at body ⊢
  omega

theorem largeEntry_mem {entry : CertificateEntry} (mem : entry ∈ largeEntries) :
    entry = ⟨certLeaf, []⟩ := by
  unfold largeEntries largeChain at mem
  simp only [List.map_replicate, List.mem_replicate] at mem
  exact mem.2

theorem largeEncodable : retryCodec.encodable (.certificate largeCertificate) := by
  refine ⟨?_, by rw [largeBody_length]; decide⟩
  show Tls.certificateG.syn largeCertificate
  refine ⟨by simp [Tls.Bound.Holds, largeCertificate], fun entry mem => ?_, ?_⟩
  · rw [largeEntry_mem mem]
    simp [Tls.certificateEntryG, Tls.extsG, Tls.listVec, Tls.Bound.Holds, leaf_length]
  · show (Tls.Bound.mk 0 (2 ^ 24 - 1)).Holds largeList
    simp [Tls.Bound.Holds, largeList_length]

def largeHeard : State :=
  { commitMessage retryCodec crypto largeConfig serverStart .client (.clientHello clientHello)
      .answerHello with incomingFragment := [] }

def largeShared : State :=
  { largeHeard with
    localShares := largeHeard.localShares.filter (fun p => p.1 != 29) ++
      [(29, crypto.privateKey 29 (crypto.fresh largeHeard.randomCounter 64))]
    randomCounter := largeHeard.randomCounter + 1 }

theorem largeHeardIs : largeHeard = { serverStart with
    phase := .answerHello, firstHello := some clientHello, hello := some clientHello,
    randomCounter := 2, transcript := encode (.clientHello clientHello) } := by
  simp [largeHeard, serverStart, commitMessage, applyMessage, installEarly, earlyPsk,
    selectedIdentity, append]

theorem largeSharedIs : largeShared = { serverStart with
    phase := .answerHello, firstHello := some clientHello, hello := some clientHello,
    randomCounter := 3, transcript := encode (.clientHello clientHello),
    localShares := [(29, List.replicate 64 0)] } := by
  simp [largeShared, largeHeardIs, serverStart, crypto, privateKeyLimit]

def largeAnswered : State :=
  commitMessage retryCodec crypto largeConfig largeShared .server (.serverHello serverReply)
    .encryptedExtensions

def largeExtended : State :=
  commitMessage retryCodec crypto largeConfig (bumpWrite largeConfig largeAnswered 22) .server
    (.encryptedExtensions serverExtensions) .serverAuth

def largeEffects : Nat → List Effect
  | 0 => messageEffects retryCodec crypto largeConfig serverStart .client
      (.clientHello clientHello) ++ []
  | 1 => []
  | 2 => [.wire (recordBytes ⟨22, 0x0303, encode (.serverHello serverReply)⟩)] ++
      compatibilityEffects retryCodec largeConfig largeShared [.serverHello serverReply] ++
      messageEffects retryCodec crypto largeConfig largeShared .server (.serverHello serverReply)
  | 3 => [.wire (handshakeWire (.encryptedExtensions serverExtensions))] ++
      compatibilityEffects retryCodec largeConfig largeAnswered [.encryptedExtensions serverExtensions] ++
      messageEffects retryCodec crypto largeConfig largeAnswered .server
        (.encryptedExtensions serverExtensions)
  | _ => []

theorem largeReceiveStep :
    Step retryCodec crypto largeConfig serverStart (.record (recordBytes helloRecord)) largeHeard (largeEffects 0) := by
  have accept := ReceiveHandshake.accept (w := retryCodec) (k := crypto) (cfg := largeConfig)
    serverStart (.clientHello clientHello) [] .answerHello
    (by simp [largeConfig, serverStart]) (by
      dsimp; simp [serverStart, largeConfig, placeVersions, helloChecks])
    (by simp)
  have consume := Consume.message serverStart _ _ (encode (.clientHello clientHello))
    (encode (.clientHello clientHello)) [] (.clientHello clientHello) _ [] 0
    helloWhole helloDecoded accept (Consume.empty _)
  have deliver := Deliver.handshake (w := retryCodec) (k := crypto) (cfg := largeConfig)
    serverStart _ (encode (.clientHello clientHello)) _ _ (by rfl)
    (by simp [contentChecks, encode, Tls.handshakeG, Tls.u8, serverStart]) consume
  have record := ReceiveRecord.plain (w := retryCodec) (k := crypto) (cfg := largeConfig)
    serverStart _ helloRecord _ (by decide +kernel) (by simp +decide)
    (by rfl) (by simpa [helloRecord] using deliver)
  exact Step.receive serverStart _ (recordBytes helloRecord) helloRecord _
    (by rfl) (by rfl) (by simp [ReadsRecords, OwesFlight, largeConfig, serverStart]) (by decide +kernel) record

theorem largeShareStep :
    Step retryCodec crypto largeConfig largeHeard (.prepareShare 29) largeShared (largeEffects 1) := by
  have heard : largeHeard.failed = false ∧ largeHeard.phase = .answerHello := by
    simp [largeHeardIs, serverStart]
  exact Step.share largeHeard 29 heard.1 (Or.inr (Or.inr heard.2))
    (by simp [largeConfig])

theorem largeReplyStep :
    Step retryCodec crypto largeConfig largeShared (.send (.serverHello serverReply)) largeAnswered (largeEffects 2) := by
  have shared : largeShared.failed = false ∧ largeShared.writeClosed = false ∧
      largeShared.writeCanceled = false := by
    simp [largeSharedIs, serverStart]
  have same : largeShared = serverShared := by rw [largeSharedIs, sharedIs]
  have checks : Good (handshakeChecks retryCodec crypto largeConfig largeShared .server
      (.serverHello serverReply)) ∧
      SenderChecks retryCodec crypto largeConfig largeShared.nowMs largeShared .server
        (.serverHello serverReply) := by
    rw [same]
    exact replyChecksWith (cred := largeCredential) (leaf := certLeaf)
      (rest := List.replicate 819 certLeaf) rfl (List.mem_singleton_self _) rfl 0 6
  have chunk : SendChunks retryCodec crypto largeConfig largeShared
      (encode (.serverHello serverReply)) largeShared
      [.wire (recordBytes ⟨22, 0x0303, encode (.serverHello serverReply)⟩)] := by
    simpa only [List.append_nil] using
      SendChunks.more largeShared largeShared largeShared (encode (.serverHello serverReply)) []
        (recordBytes ⟨22, 0x0303, encode (.serverHello serverReply)⟩) []
        (by decide +kernel)
        (SendRecord.plain (w := retryCodec) largeShared 22 (encode (.serverHello serverReply))
          0x0303 (by simp [largeSharedIs, serverStart, largeConfig]) (by decide)
          (by decide +kernel)
          (Or.inl rfl) (by simp [SendContentOk, encode, Tls.handshakeG, Tls.u8, Tls.be]))
        (SendChunks.done largeShared)
  exact Step.send largeShared largeShared (.serverHello serverReply) .encryptedExtensions _
    shared.1 shared.2.1 shared.2.2 (by simp +decide)
    checks.1 checks.2 serverReply_encodable chunk chunk.one_record (by simp only [largeShared, largeHeard, commitMessage_outgoing]; rfl) _ _ (Emit.all _ _)

theorem largeAnsweredIs : largeAnswered.failed = false ∧ largeAnswered.writeClosed = false ∧
    largeAnswered.writeCanceled = false ∧ largeAnswered.phase = .encryptedExtensions ∧
    largeAnswered.hello = some clientHello ∧ largeAnswered.suite = 0x1301 ∧
    largeAnswered.write.epoch = .handshake ∧ largeAnswered.write.sequence = 0 := by
  simp +decide [largeAnswered, commitMessage, applyMessage, installHandshake, largeSharedIs,
    serverStart, serverReply, append]

theorem largeExtensionsStep :
    Step retryCodec crypto largeConfig largeAnswered (.send (.encryptedExtensions serverExtensions)) largeExtended (largeEffects 3) := by
  obtain ⟨failed, writeClosed, canceled, phase, hello, suite, epoch, sequence⟩ := largeAnsweredIs
  have record : SendRecord retryCodec crypto largeConfig largeAnswered 22
      (encode (.encryptedExtensions serverExtensions)) (bumpWrite largeConfig largeAnswered 22)
      (handshakeWire (.encryptedExtensions serverExtensions)) := by
    apply SendRecord.encrypted (padding := 0) (info := info)
    all_goals simp +decide [SendContentOk, recordTraffic, writeTraffic, trafficSuite, epoch,
      sequence, suite]
  have chunk : SendChunks retryCodec crypto largeConfig largeAnswered
      (encode (.encryptedExtensions serverExtensions)) (bumpWrite largeConfig largeAnswered 22)
      [.wire (handshakeWire (.encryptedExtensions serverExtensions))] := by
    simpa only [List.append_nil] using
      SendChunks.more largeAnswered _ _ (encode (.encryptedExtensions serverExtensions)) []
        (handshakeWire (.encryptedExtensions serverExtensions)) []
        (by decide +kernel) record (SendChunks.done _)
  exact Step.send largeAnswered _ (.encryptedExtensions serverExtensions) .serverAuth _ failed
    writeClosed
    canceled (by simp [phase, largeConfig]) (by simp +decide [eeChecks, hello, serverExtensions])
    (by
      simp +decide [hello, largeConfig, serverExtensions]
      refine ⟨?_, fun groups h => ?_⟩
      · unfold Tls.ExtBodyValid
        repeat (first | exact Or.inl ⟨rfl, Or.inr rfl, [23, 29], serverGroupsParses⟩ | apply Or.inr)
      · change some (ExtValue.groups [23, 29]) = some (.groups groups) at h
        cases h
        rfl)
    (by simp +decide [Codec.encodable, Tls.Body.syn, Tls.encryptedExtensionsG, Tls.extsG,
      Tls.listVec, Tls.extensionG, Tls.Bound.Holds, Tls.vec, serverExtensions, Tls.u16, Tls.be])
    chunk chunk.one_record (by simp only [largeAnswered, largeShared, largeHeard, commitMessage_outgoing]; rfl) _ _ (Emit.all _ _)

theorem largeExtendedIs : largeExtended.failed = false ∧ largeExtended.writeClosed = false ∧
    largeExtended.writeCanceled = false ∧ largeExtended.phase = .serverAuth ∧
    largeExtended.hello = some clientHello ∧ largeExtended.suite = 0x1301 ∧
    largeExtended.selectedPsk = none ∧ largeExtended.ownCertificateType = 0 ∧
    largeExtended.write.epoch = .handshake ∧ largeExtended.write.sequence = 1 := by
  simp +decide [largeExtended, largeAnswered, commitMessage, applyMessage, installHandshake,
    bumpWrite, largeSharedIs, serverStart, serverReply, serverExtensions, append]

/-! ## The Certificate step -/

/-- Moving the write key any number of times keeps everything else. -/
theorem SameButWrite.iterate (cfg : Config) (c : State) (n : Nat) :
    SameButWrite c ((fun s => bumpWrite cfg s 22)^[n] c) := by
  induction n generalizing c with
  | zero => exact SameButWrite.refl c
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (sameButWrite_bumpWrite cfg c 22).trans (ih _)

/-- The write key after the seven records. -/
def largeSent : State := (fun s => bumpWrite largeConfig s 22)^[7] largeExtended

def largeCertified : State :=
  commitMessage retryCodec crypto largeConfig largeSent .server (.certificate largeCertificate)
    .serverVerify

theorem largeExtended_outgoing : largeExtended.outgoing = [] := by
  simp only [largeExtended, bumpWrite_outgoing, largeAnswered, largeShared, largeHeard,
    commitMessage_outgoing]
  rfl

theorem largeChecks : Good (handshakeChecks retryCodec crypto largeConfig largeExtended .server
    (.certificate largeCertificate)) := by
  obtain ⟨failed, writeClosed, canceled, phase, hello, suite, psk, kind, epoch, sequence⟩ :=
    largeExtendedIs
  have server : certificateFailure crypto largeConfig largeExtended .server largeCertificate = none := by
    simp [certificateFailure, largeConfig]
  have type : certificateType largeConfig largeExtended .server = 0 := by
    simp [certificateType, kind, largeConfig]
  have entries : largeCertificate.certificateList ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [show largeCertificate.certificateList = largeEntries from rfl, largeEntries, largeChain,
      List.map_replicate, List.length_replicate] at this
    cases this
  have syntax_ : ∀ entry ∈ largeCertificate.certificateList,
      crypto.certificateSyntax 0 entry.certData = true := by
    intro entry mem
    rw [largeEntry_mem mem]
    simpa using certLeaf_x509v3
  have extensions : ∀ entry ∈ largeCertificate.certificateList, ∀ p ∈ extChecks retryCodec .cert
      entry.extensions (some (certificateExtensions largeExtended .server largeCertificate)), p.1 := by
    intro entry mem p pMem
    rw [largeEntry_mem mem] at pMem
    have good : Good (extChecks retryCodec .cert []
        (some (certificateExtensions largeExtended .server largeCertificate))) :=
      (good_cons _ _ _).mpr ⟨List.nodup_nil, (good_cons _ _ _).mpr ⟨(fun _ m => by cases m),
        (good_cons _ _ _).mpr ⟨(fun _ m => by cases m), (good_cons _ _ _).mpr
          ⟨(fun _ m => by cases m), goodNil⟩⟩⟩⟩
    exact good p pMem
  rw [handshakeChecks, good_append, good_cons]
  refine ⟨⟨by simp [phase, psk], goodNil⟩, ?_⟩
  rw [messageChecks, certificateChecks, server, good_append, good_append, good_append]
  refine ⟨⟨⟨?_, ?_⟩, goodNil⟩, ?_⟩
  · have ctx : largeCertificate.context = [] := rfl
    have small : certificateType largeConfig largeExtended .server = 2 →
        largeCertificate.certificateList.length ≤ 1 := by
      intro h; rw [type] at h; cases h
    have syntax' : ∀ entry ∈ largeCertificate.certificateList,
        crypto.certificateSyntax (certificateType largeConfig largeExtended .server) entry.certData =
          true := by
      rw [type]; exact syntax_
    refine (good_cons _ _ _).mpr ⟨(by simp [ctx]), (good_cons _ _ _).mpr
      ⟨fun _ => entries, (good_cons _ _ _).mpr ⟨fun h => absurd rfl h, (good_cons _ _ _).mpr
      ⟨Or.inl type, (good_cons _ _ _).mpr ⟨small, (good_cons _ _ _).mpr ⟨syntax', goodNil⟩⟩⟩⟩⟩⟩
  · intro p mem
    obtain ⟨entry, entryMem, pMem⟩ := List.mem_flatMap.mp mem
    exact extensions entry entryMem p pMem
  · exact (good_cons _ _ _).mpr ⟨fun _ _ _ _ h => absurd rfl h, goodNil⟩

theorem largeSender : SenderChecks retryCodec crypto largeConfig largeExtended.nowMs largeExtended .server
    (.certificate largeCertificate) := by
  obtain ⟨failed, writeClosed, canceled, phase, hello, suite, psk, kind, epoch, sequence⟩ :=
    largeExtendedIs
  have es : certificateExtensions largeExtended largeConfig.side largeCertificate = clientHello.exts := by
    simp [certificateExtensions, helloOf, hello, largeConfig]
  have es' : certificateExtensions largeExtended .server largeCertificate = clientHello.exts := es
  have path : ∀ x ∈ largeCredential.chain, crypto.beginsPath x = false → False := by
    intro x _ bp
    simp at bp
  have chain : largeCredential.chain = certLeaf :: List.replicate 819 certLeaf := rfl
  have fits : ChainFits retryCodec crypto clientHello.exts largeCredential :=
    ⟨⟨certLeaf, _, chain, [0x0807], 0x0807, helloSigs, List.mem_singleton_self _,
      List.mem_singleton_self _, rfl⟩, fun _ x hx bp => (path x hx bp).elim⟩
  refine Or.inr ⟨largeCredential, List.mem_singleton_self _, ?_,
    by simp [certificateType, kind, largeConfig, largeCredential], ?_, ?_, ?_⟩
  · simp [largeCertificate, largeEntries, largeCredential, List.map_map, Function.comp_def]
  · intro _ i a b _ _
    rfl
  · dsimp only
    rw [es']
    exact ⟨fun h => (by cases h), fun _ => ⟨certLeaf, _, [0x0807], 0x0807, chain, helloSigs,
      List.mem_singleton_self _, List.mem_singleton_self _, rfl⟩, fun _ => fits,
      fun _ x hx bp => (path x hx bp).elim, fun _ x hx bp => (path x hx bp).elim,
      fun _ _ _ => ⟨rfl, by rw [chain]; exact List.cons_ne_nil _ _,
        fun x hx bp => (path x hx bp).elim⟩,
      fun _ _ _ x hx bp => (path x hx bp).elim,
      fun entry mem e emem => by
        rw [largeEntry_mem mem] at emem
        cases emem⟩
  · intro leaf rest _
    refine ⟨fun _ => rfl, fun h => by simp at h, ?_⟩
    intro _ fs _ f _ recognized
    simp at recognized

/-- The seven records of the Certificate under the server's handshake key. -/
theorem largeChunks : ∃ effects, SendChunks retryCodec crypto largeConfig largeExtended
    (retryCodec.encode (.certificate largeCertificate)) largeSent effects ∧ effects.length = 7 := by
  obtain ⟨failed, writeClosed, canceled, phase, hello, suite, psk, kind, epoch, sequence⟩ :=
    largeExtendedIs
  have aead : AeadServicesOk crypto := largeSupported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have len : (retryCodec.encode (.certificate largeCertificate)).length = 100048 := largeEncode_length
  have traffic : writeTraffic largeConfig largeExtended = largeExtended.write := by
    simp [largeConfig]
  have exists_ := SendChunks.exists_records (w := retryCodec) (cfg := largeConfig) aead
    (info := info) (by decide) 7 (retryCodec.encode (.certificate largeCertificate)) largeExtended
    (by rw [len]; decide)
    (by rw [traffic]; simp +decide [epoch, suite])
    (by rw [traffic, epoch]; decide)
    (by rw [traffic, sequence, len]; decide)
  rw [len] at exists_
  exact exists_

theorem largeCertificateStep : ∃ effects,
    Step retryCodec crypto largeConfig largeExtended (.send (.certificate largeCertificate))
      largeCertified effects ∧ effects.length = 7 := by
  obtain ⟨failed, writeClosed, canceled, phase, hello, suite, psk, kind, epoch, sequence⟩ :=
    largeExtendedIs
  obtain ⟨effects, chunks, len⟩ := largeChunks
  refine ⟨effects ++ compatibilityEffects retryCodec largeConfig largeExtended
    [.certificate largeCertificate] ++
    messageEffects retryCodec crypto largeConfig largeExtended .server (.certificate largeCertificate),
    Step.send largeExtended largeSent (.certificate largeCertificate) .serverVerify effects failed
      writeClosed canceled (by simp [phase, psk, largeConfig])
      largeChecks largeSender largeEncodable chunks (by rw [len, encode_eq''', largeEncode_length])
      largeExtended_outgoing _ _ (Emit.all _ _), ?_⟩
  simp [compatibilityEffects, messageEffects, len, largeConfig]

/-! ## Why the cursor is needed -/

/-- RFC 8446 section 5.1: every send of the large Certificate that emits all
its effects in its own step has more than `outputLimit = 6` of them, so no
`Transition.input` from any queue takes it that way. -/
theorem largeCertificate_needs_cursor {d : State} {effects : List Effect}
    (step : Step retryCodec crypto largeConfig largeExtended (.send (.certificate largeCertificate)) d
      effects)
    (whole : d.outgoing = []) : largeConfig.outputLimit < effects.length := by
  cases step with
  | send =>
    obtain ⟨sent, phase, chunkEffects, chunks, emit⟩ : ∃ sent phase chunkEffects,
        SendChunks retryCodec crypto largeConfig largeExtended
          (retryCodec.encode (.certificate largeCertificate)) sent chunkEffects ∧
        Emit (commitMessage retryCodec crypto largeConfig sent largeConfig.side
            (.certificate largeCertificate) phase)
          (chunkEffects ++ compatibilityEffects retryCodec largeConfig largeExtended
            [.certificate largeCertificate] ++ messageEffects retryCodec crypto largeConfig
            largeExtended largeConfig.side (.certificate largeCertificate)) d effects :=
      ⟨_, _, _, ‹_›, ‹_›⟩
    have quiet := largeExtended_outgoing
    have empty : (commitMessage retryCodec crypto largeConfig sent largeConfig.side
        (.certificate largeCertificate) phase).outgoing = [] := by
      rw [commitMessage_outgoing, chunks.outgoing, quiet]
    have full := emit.whole empty
    rw [whole, List.append_nil] at full
    have needed := chunks.records_needed
    have total := congrArg List.length full
    have len : (retryCodec.encode (Tls.Body.certificate largeCertificate)).length = 100048 :=
      largeEncode_length
    rw [len] at needed
    simp only [List.length_append] at total
    show 6 < effects.length
    omega

/-! ## The run -/

/-- One input from an empty queue, then one drain per effect. -/
theorem Path.input_drain {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {i : Input}
    {effects : List Effect} (step : Step w k cfg c i d effects)
    (room : effects.length ≤ cfg.outputLimit) :
    Path w k cfg ⟨c, []⟩ (.input i :: List.replicate effects.length .drain)
      (.silent :: effects.map fun e => .output (some e)) ⟨d, []⟩ := by
  have queue : queueAfter c d [] effects = effects := queueAfter_nil _ _ _
  have t := Transition.input c d [] effects i step (by rw [queue]; exact room)
  rw [queue] at t
  exact Path.cons t (Path.drain w k cfg d effects)

theorem largeEffects_room (n : Nat) (small : n < 4) : (largeEffects n).length ≤ 6 := by
  have c1 := compatibilityEffects_length retryCodec largeConfig largeShared [.serverHello serverReply]
  have c2 := compatibilityEffects_length retryCodec largeConfig largeAnswered
    [.encryptedExtensions serverExtensions]
  have m0 := messageEffects_length retryCodec crypto largeConfig serverStart .client
    (.clientHello clientHello)
  have m2 := messageEffects_length retryCodec crypto largeConfig largeShared .server
    (.serverHello serverReply)
  have m3 := messageEffects_length retryCodec crypto largeConfig largeAnswered .server
    (.encryptedExtensions serverExtensions)
  match n, small with
  | 0, _ => simp only [largeEffects, List.length_append, List.length_nil]; omega
  | 1, _ => simp [largeEffects]
  | 2, _ => simp only [largeEffects, List.length_append, List.length_singleton]; omega
  | 3, _ => simp only [largeEffects, List.length_append, List.length_singleton]; omega

/-- Review finding S10, closed on a real run: from the initial endpoint with
`outputLimit = 6`, the server reads the ClientHello, answers with
ServerHello and EncryptedExtensions, then sends its 100,048-octet
Certificate in seven records, held and released one flush at a time, and
ends with an empty queue in the state the one-step send reaches. -/
theorem largeCertificate_sent :
    100000 ≤ (retryCodec.encode (.certificate largeCertificate)).length ∧
    ∃ actions observations,
      Path retryCodec crypto largeConfig (initial largeConfig) actions observations
        ⟨largeCertified, []⟩ ∧
      largeCertified.ownCertificate = some largeCertificate ∧
      largeCertified.phase = .serverVerify ∧ largeCertified.failed = false := by
  have certified : largeCertified.ownCertificate = some largeCertificate ∧
      largeCertified.phase = .serverVerify ∧ largeCertified.failed = false ∧
      largeCertified.outgoing = [] := by
    obtain ⟨failed, writeClosed, canceled, phase, hello, suite, psk, kind, epoch, sequence⟩ :=
      largeExtendedIs
    have same := SameButWrite.iterate largeConfig largeExtended 7
    have sentPhase : largeSent.phase = .serverAuth := (congrArg State.phase same).trans phase
    have sentFailed : largeSent.failed = false := (congrArg State.failed same).trans failed
    have sentOutgoing : largeSent.outgoing = [] :=
      (congrArg State.outgoing same).trans largeExtended_outgoing
    refine ⟨?_, rfl, ?_, ?_⟩
    · simp [largeCertified, commitMessage, applyMessage, append, sentPhase, largeConfig]
    · simp [largeCertified, commitMessage, applyMessage, append, sentPhase, sentFailed, largeConfig]
    · rw [largeCertified, commitMessage_outgoing, sentOutgoing]
  have len : (retryCodec.encode (Tls.Body.certificate largeCertificate)).length = 100048 :=
    largeEncode_length
  refine ⟨by rw [len]; decide, ?_⟩
  obtain ⟨effects, step, len⟩ := largeCertificateStep
  have last := send_any_limit (by decide) step largeExtended_outgoing certified.2.2.2 certified.2.2.1
  have p0 := Path.input_drain largeReceiveStep (largeEffects_room 0 (by decide))
  have p1 := Path.input_drain largeShareStep (largeEffects_room 1 (by decide))
  have p2 := Path.input_drain largeReplyStep (largeEffects_room 2 (by decide))
  have p3 := Path.input_drain largeExtensionsStep (largeEffects_room 3 (by decide))
  have start : initial largeConfig = ⟨serverStart, []⟩ := rfl
  rw [start]
  exact ⟨_, _, p0.append (p1.append (p2.append (p3.append last))), certified.1, certified.2.1,
    certified.2.2.1⟩

#print axioms SendChunks.exists_records
#print axioms largeCertificate_needs_cursor
#print axioms largeCertificate_sent

end

end HandshakeExample

end TlsEngine
