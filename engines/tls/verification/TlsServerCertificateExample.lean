import TlsCertificateVerify
import TlsServerHelloExample
import TlsEnvironmentExample
import TlsX509Example

/-! # A server that authenticates with a certificate

RFC 8446 section 2, Figure 1, the server's side through its
CertificateVerify: the server accepts the example ClientHello, generates an
X25519 share, answers with a ServerHello, sends EncryptedExtensions, then
its Certificate (one X.509v3 certificate, the X.509 example's leaf) and a
CertificateVerify with ed25519, the scheme the ClientHello offers. It is
the steps of `helloRun` with a configured credential, then two more sends.

`certRun_serverVerifyEventOk` meets every hypothesis of
`LabeledRun.serverVerifyEventOk` on it, in an environment whose certificate
facts hold the credential's chain as the one locally available chain, so
the contracts of `SigningEnvironment` are met with a real chain.
-/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

@[local simp] theorem encode_eq'' (w : Codec) (m : Body) : w.encode m = encode m := rfl

attribute [local simp] config recordTraffic writeTraffic readTraffic trafficSuite helloOf
attribute [local simp] crypto info clientHello Tls.ClientHello.exts Tls.ServerHello.exts Side.peer
attribute [local simp] retryCodec retryExtension extension findExt Has ExtIs sigs certSigs
  offered grouped modes
attribute [local simp] Tls.HashAlg.length Tls.suiteHash
attribute [local simp] goodNil goodCons handshakeChecks messageChecks quicChecks Tls.QuicExt commonHelloChecks
  ServerChecks extChecks extTypes placements interpreted Responses nextPhase SenderChecks
  selectedIndex selectedShare selectedPsk SelectedBinder recordChecks contentChecks
  boundaryMessage

/-- The X.509 example's leaf certificate, DER encoded. -/
def certLeaf : Bytes := X509Spec.Path.Examples.leaf.encode

/-- It is an X.509 version 3 certificate (RFC 8446 section 4.4.2.2). -/
theorem certLeaf_x509v3 : Tls.DerX509v3 certLeaf :=
  ⟨X509Spec.Path.Examples.leaf.cert, ⟨X509Spec.Path.Examples.leafSyntax, rfl⟩, rfl⟩

/-- RFC 8446 sections 4.4.2 and 4.4.3: one X.509 credential, the leaf alone,
signing with ed25519. -/
def certCredential : Credential where
  chain := [certLeaf]
  signingKey := []
  schemes := [0x0807]

/-- The example server configuration with that credential. -/
def certConfig : Config := { serverConfig with credentials := [certCredential] }

theorem certSupported : Supported retryCodec crypto certConfig := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21, a22, ⟨groups, _, alpn⟩, _⟩ := retrySupported
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21, a22, ⟨groups, fun cred hc s hs => ?_, alpn⟩,
    credentialsOk_crypto _ (fun cred hc s hs => ?_), freshOk_crypto⟩
  all_goals
    simp only [certConfig, List.mem_singleton] at hc
    subst hc
    simp only [certCredential, List.mem_singleton] at hs
    subst hs
    decide

/-- The server's Certificate: its credential's chain, with no extensions. -/
def certCertificate : Certificate := ⟨[], [⟨certLeaf, []⟩]⟩

/-- The server's CertificateVerify: ed25519, with the example crypto's signature. -/
def certVerify : CertificateVerify := ⟨0x0807, [1]⟩

theorem leaf_length : certLeaf.length = 117 := by decide +kernel

theorem certEncode_length : (encode (.certificate certCertificate)).length = 130 := by
  decide +kernel

/-- The example ClientHello offers ed25519 in "signature_algorithms". -/
theorem helloSigs : sigs retryCodec clientHello.exts [0x0807] := ⟨[0, 2, 8, 7], rfl, rfl⟩

theorem certEncode_ne : encode (.certificate certCertificate) ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [certEncode_length] at this
  cases this


/-! ## The states -/

def certHeard : State :=
  { commitMessage retryCodec crypto certConfig serverStart .client (.clientHello clientHello)
      .answerHello with incomingFragment := [] }

def certShared : State :=
  { certHeard with
    localShares := certHeard.localShares.filter (fun p => p.1 != 29) ++
      [(29, crypto.privateKey 29 (crypto.fresh certHeard.randomCounter 64))]
    randomCounter := certHeard.randomCounter + 1 }

theorem certHeardIs : certHeard = { serverStart with
    phase := .answerHello, firstHello := some clientHello, hello := some clientHello,
    randomCounter := 2, transcript := encode (.clientHello clientHello) } := by
  simp [certHeard, serverStart, commitMessage, applyMessage, installEarly, earlyPsk,
    selectedIdentity, append]

theorem certSharedIs : certShared = { serverStart with
    phase := .answerHello, firstHello := some clientHello, hello := some clientHello,
    randomCounter := 3, transcript := encode (.clientHello clientHello),
    localShares := [(29, List.replicate 64 0)] } := by
  simp [certShared, certHeardIs, serverStart, crypto, privateKeyLimit]

def certAnswered : State :=
  commitMessage retryCodec crypto certConfig certShared .server (.serverHello serverReply)
    .encryptedExtensions

def certExtended : State :=
  commitMessage retryCodec crypto certConfig (bumpWrite certConfig certAnswered 22) .server
    (.encryptedExtensions serverExtensions) .serverAuth

def certCertified : State :=
  commitMessage retryCodec crypto certConfig (bumpWrite certConfig certExtended 22) .server
    (.certificate certCertificate) .serverVerify

def certVerified : State :=
  commitMessage retryCodec crypto certConfig (bumpWrite certConfig certCertified 22) .server
    (.certificateVerify certVerify) .serverFinished

theorem certVerifiedTickets : certVerified.tickets = [] := by
  simp +decide [certVerified, certCertified, certExtended, certAnswered, commitMessage,
    applyMessage, installHandshake, bumpWrite, certSharedIs, serverStart, serverReply, append]

/-- The wire record of a handshake message under the handshake key (the
example's AEAD returns its input). -/
def handshakeWire (m : Body) : Bytes := recordBytes ⟨23, 0x0303, inner 22 (encode m) 0⟩

def certStates : Nat → State
  | 0 => serverStart | 1 => certHeard | 2 => certShared | 3 => certAnswered
  | 4 => certExtended | 5 => certCertified | _ => certVerified

def certInputs : Nat → Input
  | 0 => .record (recordBytes helloRecord)
  | 1 => .prepareShare 29
  | 2 => .send (.serverHello serverReply)
  | 3 => .send (.encryptedExtensions serverExtensions)
  | 4 => .send (.certificate certCertificate)
  | 5 => .send (.certificateVerify certVerify)
  | _ => .tick 0

def certEffects : Nat → List Effect
  | 0 => messageEffects retryCodec crypto certConfig serverStart .client
      (.clientHello clientHello) ++ []
  | 1 => []
  | 2 => [.wire (recordBytes ⟨22, 0x0303, encode (.serverHello serverReply)⟩)] ++
      compatibilityEffects retryCodec certConfig certShared [.serverHello serverReply] ++
      messageEffects retryCodec crypto certConfig certShared .server (.serverHello serverReply)
  | 3 => [.wire (handshakeWire (.encryptedExtensions serverExtensions))] ++
      compatibilityEffects retryCodec certConfig certAnswered [.encryptedExtensions serverExtensions] ++
      messageEffects retryCodec crypto certConfig certAnswered .server
        (.encryptedExtensions serverExtensions)
  | 4 => [.wire (handshakeWire (.certificate certCertificate))] ++
      compatibilityEffects retryCodec certConfig certExtended [.certificate certCertificate] ++
      messageEffects retryCodec crypto certConfig certExtended .server (.certificate certCertificate)
  | 5 => [.wire (handshakeWire (.certificateVerify certVerify))] ++
      compatibilityEffects retryCodec certConfig certCertified [.certificateVerify certVerify] ++
      messageEffects retryCodec crypto certConfig certCertified .server
        (.certificateVerify certVerify)
  | _ => []

/-! ## The steps -/

theorem certReceiveStep :
    Step retryCodec crypto certConfig serverStart (certInputs 0) certHeard (certEffects 0) := by
  have accept := ReceiveHandshake.accept (w := retryCodec) (k := crypto) (cfg := certConfig)
    serverStart (.clientHello clientHello) [] .answerHello
    (by simp [certConfig, serverConfig, serverStart]) (by
      dsimp; simp [serverStart, certConfig, serverConfig, placeVersions, helloChecks])
    (by simp)
  have consume := Consume.message serverStart _ _ (encode (.clientHello clientHello))
    (encode (.clientHello clientHello)) [] (.clientHello clientHello) _ [] 0
    helloWhole helloDecoded accept (Consume.empty _)
  have deliver := Deliver.handshake (w := retryCodec) (k := crypto) (cfg := certConfig)
    serverStart _ (encode (.clientHello clientHello)) _ _ (by rfl)
    (by simp [contentChecks, encode, Tls.handshakeG, Tls.u8, serverStart]) consume
  have record := ReceiveRecord.plain (w := retryCodec) (k := crypto) (cfg := certConfig)
    serverStart _ helloRecord _ (by decide +kernel) (by simp +decide)
    (by rfl) (by simpa [helloRecord] using deliver)
  exact Step.receive serverStart _ (recordBytes helloRecord) helloRecord _
    (by rfl) (by rfl) (by simp [ReadsRecords, OwesFlight, certConfig, serverConfig, serverStart]) (by decide +kernel) record

theorem certShareStep :
    Step retryCodec crypto certConfig certHeard (certInputs 1) certShared (certEffects 1) := by
  have heard : certHeard.failed = false ∧ certHeard.phase = .answerHello := by
    simp [certHeardIs, serverStart]
  exact Step.share certHeard 29 heard.1 (Or.inr (Or.inr heard.2))
    (by simp [certConfig, serverConfig, config])

theorem certReplyStep :
    Step retryCodec crypto certConfig certShared (certInputs 2) certAnswered (certEffects 2) := by
  have shared : certShared.failed = false ∧ certShared.writeClosed = false ∧
      certShared.writeCanceled = false := by
    simp [certSharedIs, serverStart]
  have same : certShared = serverShared := by rw [certSharedIs, sharedIs]
  have checks : Good (handshakeChecks retryCodec crypto certConfig certShared .server
      (.serverHello serverReply)) ∧
      SenderChecks retryCodec crypto certConfig certShared.nowMs certShared .server
        (.serverHello serverReply) := by
    rw [same]; exact replyChecks
  have chunk : SendChunks retryCodec crypto certConfig certShared
      (encode (.serverHello serverReply)) certShared
      [.wire (recordBytes ⟨22, 0x0303, encode (.serverHello serverReply)⟩)] := by
    simpa only [List.append_nil] using
      SendChunks.more certShared certShared certShared (encode (.serverHello serverReply)) []
        (recordBytes ⟨22, 0x0303, encode (.serverHello serverReply)⟩) []
        (by decide +kernel)
        (SendRecord.plain (w := retryCodec) certShared 22 (encode (.serverHello serverReply))
          0x0303 (by simp [certSharedIs, serverStart, certConfig, serverConfig]) (by decide)
          (by decide +kernel)
          (Or.inl rfl) (by simp [SendContentOk, encode, Tls.handshakeG, Tls.u8, Tls.be]))
        (SendChunks.done certShared)
  exact Step.send certShared certShared (.serverHello serverReply) .encryptedExtensions _
    shared.1 shared.2.1 shared.2.2 (by simp +decide)
    checks.1 checks.2 serverReply_encodable chunk chunk.one_record (by simp only [certShared, certHeard, commitMessage_outgoing]; rfl) _ _ (Emit.all _ _)

theorem certAnsweredIs : certAnswered.failed = false ∧ certAnswered.writeClosed = false ∧
    certAnswered.writeCanceled = false ∧ certAnswered.phase = .encryptedExtensions ∧
    certAnswered.hello = some clientHello ∧ certAnswered.suite = 0x1301 ∧
    certAnswered.write.epoch = .handshake ∧ certAnswered.write.sequence = 0 := by
  simp +decide [certAnswered, commitMessage, applyMessage, installHandshake, certSharedIs,
    serverStart, serverReply, append]

theorem certExtensionsStep :
    Step retryCodec crypto certConfig certAnswered (certInputs 3) certExtended (certEffects 3) := by
  obtain ⟨failed, writeClosed, canceled, phase, hello, suite, epoch, sequence⟩ := certAnsweredIs
  have record : SendRecord retryCodec crypto certConfig certAnswered 22
      (encode (.encryptedExtensions serverExtensions)) (bumpWrite certConfig certAnswered 22)
      (handshakeWire (.encryptedExtensions serverExtensions)) := by
    apply SendRecord.encrypted (padding := 0) (info := info)
    all_goals simp +decide [SendContentOk, recordTraffic, writeTraffic, trafficSuite, epoch,
      sequence, suite]
  have chunk : SendChunks retryCodec crypto certConfig certAnswered
      (encode (.encryptedExtensions serverExtensions)) (bumpWrite certConfig certAnswered 22)
      [.wire (handshakeWire (.encryptedExtensions serverExtensions))] := by
    simpa only [List.append_nil] using
      SendChunks.more certAnswered _ _ (encode (.encryptedExtensions serverExtensions)) []
        (handshakeWire (.encryptedExtensions serverExtensions)) []
        (by decide +kernel) record (SendChunks.done _)
  exact Step.send certAnswered _ (.encryptedExtensions serverExtensions) .serverAuth _ failed
    writeClosed
    canceled (by simp [phase, certConfig, serverConfig]) (by simp +decide [eeChecks, hello, serverExtensions])
    (by
      simp +decide [hello, certConfig, serverConfig, serverExtensions]
      refine ⟨?_, fun groups h => ?_⟩
      · unfold Tls.ExtBodyValid
        repeat (first | exact Or.inl ⟨rfl, Or.inr rfl, [23, 29], serverGroupsParses⟩ | apply Or.inr)
      · change some (ExtValue.groups [23, 29]) = some (.groups groups) at h
        cases h
        rfl)
    (by simp +decide [Codec.encodable, Tls.Body.syn, Tls.encryptedExtensionsG, Tls.extsG,
      Tls.listVec, Tls.extensionG, Tls.Bound.Holds, Tls.vec, serverExtensions, Tls.u16, Tls.be])
    chunk chunk.one_record (by simp only [certAnswered, certShared, certHeard, commitMessage_outgoing]; rfl) _ _ (Emit.all _ _)

theorem certExtendedIs : certExtended.failed = false ∧ certExtended.writeClosed = false ∧
    certExtended.writeCanceled = false ∧ certExtended.phase = .serverAuth ∧
    certExtended.hello = some clientHello ∧ certExtended.suite = 0x1301 ∧
    certExtended.selectedPsk = none ∧ certExtended.ownCertificateType = 0 ∧
    certExtended.write.epoch = .handshake ∧ certExtended.write.sequence = 1 := by
  simp +decide [certExtended, certAnswered, commitMessage, applyMessage, installHandshake,
    bumpWrite, certSharedIs, serverStart, serverReply, serverExtensions, append]

theorem certCertificateStep :
    Step retryCodec crypto certConfig certExtended (certInputs 4) certCertified (certEffects 4) := by
  obtain ⟨failed, writeClosed, canceled, phase, hello, suite, psk, kind, epoch, sequence⟩ :=
    certExtendedIs
  have record : SendRecord retryCodec crypto certConfig certExtended 22
      (encode (.certificate certCertificate)) (bumpWrite certConfig certExtended 22)
      (handshakeWire (.certificate certCertificate)) := by
    apply SendRecord.encrypted (padding := 0) (info := info)
    all_goals (try simp +decide [SendContentOk, recordTraffic, writeTraffic, trafficSuite, epoch,
      sequence, suite])
    all_goals decide +kernel
  have chunk : SendChunks retryCodec crypto certConfig certExtended
      (encode (.certificate certCertificate)) (bumpWrite certConfig certExtended 22)
      [.wire (handshakeWire (.certificate certCertificate))] := by
    simpa only [List.append_nil] using
      SendChunks.more certExtended _ _ (encode (.certificate certCertificate)) []
        (handshakeWire (.certificate certCertificate)) []
        (by decide +kernel) record (SendChunks.done _)
  exact Step.send certExtended _ (.certificate certCertificate) .serverVerify _ failed writeClosed
    canceled (by simp [phase, psk, certConfig, serverConfig])
    (by
      simp [certificateChecks, certificateType, certificateFailure, certificateExtensions,
        phase, psk, hello, kind, certConfig, serverConfig, certCertificate]
      exact certLeaf_x509v3)
    (by
      have es : certificateExtensions certExtended certConfig.side certCertificate = clientHello.exts := by
        simp [certificateExtensions, helloOf, hello, certConfig, serverConfig]
      have path : ∀ x ∈ certCredential.chain, crypto.beginsPath x = false → False := by
        intro x _ bp
        simp at bp
      have fits : ChainFits retryCodec crypto clientHello.exts certCredential :=
        ⟨⟨certLeaf, [], rfl, [0x0807], 0x0807, helloSigs, List.mem_singleton_self _,
          List.mem_singleton_self _, rfl⟩, fun _ x hx bp => (path x hx bp).elim⟩
      refine Or.inr ⟨certCredential, List.mem_singleton_self _, rfl,
        by simp [certificateType, kind, certConfig, serverConfig, certCredential], ?_, ?_, ?_⟩
      · intro _ i a b _ hb
        cases i <;> simp [certCredential] at hb
      · dsimp only
        rw [es]
        exact ⟨fun h => (by cases h), fun _ => ⟨certLeaf, [], [0x0807], 0x0807, rfl, helloSigs,
          List.mem_singleton_self _, List.mem_singleton_self _, rfl⟩, fun _ => fits,
          fun _ x hx bp => (path x hx bp).elim, fun _ x hx bp => (path x hx bp).elim,
          fun _ _ _ => ⟨rfl, by simp [certCredential], fun x hx bp => (path x hx bp).elim⟩,
          fun _ _ _ x hx bp => (path x hx bp).elim,
          fun entry mem e emem => by
            simp only [certCertificate, List.mem_singleton] at mem
            subst mem
            cases emem⟩
      · intro leaf rest _
        refine ⟨fun _ => rfl, fun h => by simp [certConfig, serverConfig] at h, ?_⟩
        intro _ fs _ f _ recognized
        simp at recognized)
    (by
      refine ⟨?_, by decide +kernel⟩
      simp [Tls.Body.syn, Tls.certificateG, Tls.listVec, Tls.certificateEntryG, Tls.Bound.Holds,
        Tls.vec, Tls.extsG, Tls.be, Tls.lenWidth, certCertificate, leaf_length])
    chunk (by have fewest := chunk.one_record; simpa only [encode_eq''] using fewest)
    (by simp only [certExtended, bumpWrite_outgoing, certAnswered, certShared, certHeard, commitMessage_outgoing]; rfl) _ _ (Emit.all _ _)

theorem certCertifiedIs : certCertified.failed = false ∧ certCertified.writeClosed = false ∧
    certCertified.writeCanceled = false ∧ certCertified.phase = .serverVerify ∧
    certCertified.hello = some clientHello ∧ certCertified.suite = 0x1301 ∧
    certCertified.ownCertificate = some certCertificate ∧
    certCertified.write.epoch = .handshake ∧ certCertified.write.sequence = 2 := by
  simp +decide [certCertified, certExtended, certAnswered, commitMessage, applyMessage,
    installHandshake, bumpWrite, certSharedIs, serverStart, serverReply, serverExtensions, append,
    certConfig, serverConfig]

theorem certVerifyStep :
    Step retryCodec crypto certConfig certCertified (certInputs 5) certVerified (certEffects 5) := by
  obtain ⟨failed, writeClosed, canceled, phase, hello, suite, own, epoch, sequence⟩ :=
    certCertifiedIs
  have record : SendRecord retryCodec crypto certConfig certCertified 22
      (encode (.certificateVerify certVerify)) (bumpWrite certConfig certCertified 22)
      (handshakeWire (.certificateVerify certVerify)) := by
    apply SendRecord.encrypted (padding := 0) (info := info)
    all_goals simp +decide [SendContentOk, recordTraffic, writeTraffic, trafficSuite, epoch,
      sequence, suite]
  have chunk : SendChunks retryCodec crypto certConfig certCertified
      (encode (.certificateVerify certVerify)) (bumpWrite certConfig certCertified 22)
      [.wire (handshakeWire (.certificateVerify certVerify))] := by
    simpa only [List.append_nil] using
      SendChunks.more certCertified _ _ (encode (.certificateVerify certVerify)) []
        (handshakeWire (.certificateVerify certVerify)) []
        (by decide +kernel) record (SendChunks.done _)
  exact Step.send certCertified _ (.certificateVerify certVerify) .serverFinished _ failed
    writeClosed canceled (by simp [phase, certConfig, serverConfig])
    (by
      simp +decide [cvChecks, authenticationCertificate, authenticationKey, certificateKey,
        own, certConfig, serverConfig, certCertificate, certVerify])
    (by
      have helloIs : helloOf certCertified = clientHello := by simp only [helloOf, hello, Option.getD_some]
      refine ⟨certCredential, List.mem_singleton_self _, certCertificate,
        by simp [authenticationCertificate, phase, own, certConfig, serverConfig], rfl,
        List.mem_singleton_self _, rfl, fun _ => Or.inl ⟨[0x0807], ?_, List.mem_singleton_self _⟩⟩
      rw [helloIs]
      exact helloSigs)
    (by simp +decide [Codec.encodable, Tls.Body.syn, Tls.certificateVerifyG, certVerify,
      Tls.Bound.Holds])
    chunk chunk.one_record (by simp only [certCertified, bumpWrite_outgoing, certExtended, certAnswered, certShared, certHeard, commitMessage_outgoing]; rfl) _ _ (Emit.all _ _)

/-- RFC 8446 section 2, Figure 1, the server's side through its
CertificateVerify, with one X.509 credential; the clock inputs after it
change nothing. -/
def certRun : Run retryCodec crypto certConfig where
  states := certStates
  inputs := certInputs
  effects := certEffects
  supported := certSupported
  initial := rfl
  step n := by
    match n with
    | 0 => exact certReceiveStep
    | 1 => exact certShareStep
    | 2 => exact certReplyStep
    | 3 => exact certExtensionsStep
    | 4 => exact certCertificateStep
    | 5 => exact certVerifyStep
    | n + 6 =>
      have h := Step.tick (w := retryCodec) (k := crypto) (cfg := certConfig) certVerified 0
        (by set_option linter.unusedSimpArgs false in simp [certVerified, certCertified, certExtended, certAnswered, certShared, certHeard, serverStart, serverConfig, config, certConfig, commit_nowMs, bumpWrite_nowMs, sentFlight_nowMs, clockLimit])
      rwa [tick_idle certVerified _ certVerifiedTickets] at h

#print axioms certRun

/-! ## The environment -/

/-- Certificate facts with the credential's chain as the one locally
available chain, valid. -/
def certFacts : Tls.CertFacts := { exampleFacts with
  availableChains := [[certLeaf]]
  validChain := fun _ => True }

/-- The protocol environment of `certRun`: the example base with
`certFacts`, the credential's leaf as the endpoint's own certificate, and
the engine's hash functions and PSK knowledge. -/
def certEnvironment : Tls.HandshakeEnvironment :=
  engineEnvironment retryCodec crypto certConfig certSupported.records
    { exampleBase with facts := certFacts, ownCertificates := fun _ => [certLeaf] }

theorem certEnvironment_agrees : EngineEnvironment retryCodec crypto certConfig certEnvironment :=
  engineEnvironment_agrees _ _ _ _ _

/-- Every contract of `SigningEnvironment` holds in `certEnvironment`, with
one available chain: the example signature `[1]` verifies under ed25519
(RFC 8032 is the service's), every key is compatible, the available chain is
the credential's, and certificate schemes and path starts are read alike. -/
theorem certEnvironment_signing : SigningEnvironment crypto certConfig certEnvironment where
  signs cred mem leaf rest chain s sm _ _ _ content := by
    simp only [certConfig, serverConfig, List.mem_singleton] at mem
    subst mem
    simp only [certCredential, List.mem_singleton] at sm
    subst sm
    have ed : Tls.signatureParameters 0x0807 = some .ed25519 := by rfl
    simp [Tls.TlsSignatureVerifies, ed, certEnvironment, engineEnvironment, exampleBase,
      exampleSignatures]
  keyCompatible _ _ _ := by simp [certEnvironment, engineEnvironment, certFacts, exampleFacts]
  chains chain mem := by
    simp only [certEnvironment, engineEnvironment, certFacts, List.mem_singleton] at mem
    subst mem
    exact ⟨certCredential, by simp [certConfig], rfl, rfl⟩
  sigScheme _ := by simp [certEnvironment, engineEnvironment, certFacts, exampleFacts]
  beginsPath _ := by simp [certEnvironment, engineEnvironment, certFacts, exampleFacts]

theorem _root_.TlsEngine.StepL.verify_events {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {cv : CertificateVerify} {effects : List Effect} {obs : List Obs}
    (step : StepL w k cfg c (.send (.certificateVerify cv)) d effects obs) :
    obsEvents obs = [messageEvent cfg.side (.certificateVerify cv)] := by
  cases step with
  | send => exact committed_events _ _ _ _ _

/-- The hypotheses of `LabeledRun.serverVerifyEventOk` are met, and its
conclusion holds in `certEnvironment`: in a labeling of `certRun`, the log
after step 5 holds the server's CertificateVerify, which step 5 logged. -/
theorem certRun_serverVerifyEventOk :
    ∃ r : LabeledRun retryCodec crypto certConfig, r.toRun = certRun ∧
      ∃ i : Nat, (hist (r.trace 6))[i]? =
          some (⟨true, .certificateVerify certVerify⟩ : Tls.HandshakeEvent) ∧
        (hist (r.trace 5)).length ≤ i ∧ i < (hist (r.trace 6)).length ∧
        ∃ ctx fallback extensions,
          (Tls.HandshakeReceiver.certificateVerify ctx).Bound certEnvironment
            ((hist (r.trace 6)).take i) true ∧
          Tls.HistorySignatureSource true ((hist (r.trace 6)).take i) extensions ∧
          Tls.CertificateVerifyOk true ctx.offered fallback ctx.keyCompatible ctx.sigVerify
            ctx.hash ctx.context certVerify certEnvironment.facts extensions := by
  obtain ⟨r, hr⟩ := certRun.labeled
  have input : r.inputs 5 = .send (.certificateVerify certVerify) :=
    congrArg (fun x => x.inputs 5) hr
  have step := r.labeled 5
  rw [input] at step
  have events := step.verify_events
  have succ : hist (r.trace 6) = hist (r.trace 5) ++ obsEvents (r.labels 5) := by
    rw [r.trace_succ, hist_pushAll]
  have at_ : (hist (r.trace 6))[(hist (r.trace 5)).length]? =
      some ⟨true, .certificateVerify certVerify⟩ := by
    rw [succ, events, List.getElem?_append_right (Nat.le_refl _)]
    simp [messageEvent, certConfig, serverConfig]
  have last : (hist (r.trace 5)).length < (hist (r.trace 6)).length := by
    rw [succ, events]
    simp
  obtain ⟨m, _, le, lt, all⟩ := r.serverVerifyEventOk (by simp [certConfig, serverConfig]) at_
  obtain ⟨ctx, fallback, extensions, bound, source, ok⟩ :=
    all certEnvironment certEnvironment_agrees certEnvironment_signing
  exact ⟨r, hr, _, at_, Nat.le_refl _, last, ctx, fallback, extensions, bound, source, ok⟩

#print axioms certRun_serverVerifyEventOk

end

end HandshakeExample

end TlsEngine
