import TlsEncryptedExtensions
import TlsRetryExample

/-! # A server run that answers with a ServerHello

The hypotheses of `LabeledRun.helloReplyOk` are met by a concrete engine
run: a server accepts the example's ClientHello from a record, generates an
X25519 share, and answers with a ServerHello that selects group 29 and the
client's share for it (RFC 8446 section 2, Figure 1; sections 4.1.3 and
4.2.8). The reply is one `Tls.ServerReplyOk` allows under the engine's
server policy, with the (EC)DHE key exchange.
-/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

@[local simp] theorem encode_eq' (w : Codec) (m : Body) : w.encode m = encode m := rfl

attribute [local simp] config recordTraffic writeTraffic readTraffic trafficSuite helloOf
attribute [local simp] crypto info clientHello Tls.ClientHello.exts Tls.ServerHello.exts Side.peer
attribute [local simp] retryCodec retryExtension extension findExt Has ExtIs sigs certSigs
  offered grouped modes
attribute [local simp] Tls.HashAlg.length Tls.suiteHash
attribute [local simp] goodNil goodCons handshakeChecks messageChecks quicChecks Tls.QuicExt commonHelloChecks
  ServerChecks extChecks extTypes placements interpreted Responses nextPhase SenderChecks
  selectedIndex selectedShare selectedPsk SelectedBinder recordChecks contentChecks
  boundaryMessage

/-- RFC 8446 sections 4.1.3, 4.2.1 and 4.2.8: the server's answer to the
example's ClientHello. Its random is the crypto services' fresh value, and
its share is the public value of the share the server generated. -/
def serverReply : ServerHello :=
  ⟨0x0303, List.replicate 32 0, [], 0x1301, 0, some [
    ⟨43, [3, 4]⟩, ⟨51, [0, 29, 0, 32] ++ publicValue 29⟩]⟩

theorem serverReply_encodable : retryCodec.encodable (.serverHello serverReply) := by
  simp +decide [Codec.encodable, Tls.Body.syn, Tls.serverHelloG, serverReply, publicValue,
    Tls.extsG, Tls.listVec, Tls.extensionG, Tls.Bound.Holds, Tls.vec, Tls.u16, Tls.u8, Tls.be]

theorem shareParses : Tls.keyShareSH.Parses ([0, 29, 0, 32] ++ publicValue 29) ⟨29, publicValue 29⟩ := by
  simp +decide [Tls.keyShareSH, Tls.keyShareEntryG, Tls.Grammar.Parses, Tls.Bound.Holds, Tls.vec,
    Tls.u16, Tls.be, publicValue]

/-- RFC 8446 sections 4.1.3 and 4.2: the ServerHello's two bodies are valid
ServerHello bodies. -/
theorem serverReply_bodies :
    Tls.ExtBodyValid .sh 43 [3, 4] ∧ Tls.ExtBodyValid .sh 51 ([0, 29, 0, 32] ++ publicValue 29) := by
  constructor
  · unfold Tls.ExtBodyValid
    repeat (first | exact Or.inl ⟨rfl, Or.inl rfl, 0x0304, versionParses⟩ | apply Or.inr)
  · unfold Tls.ExtBodyValid
    repeat (first | exact Or.inl ⟨rfl, rfl, ⟨29, publicValue 29⟩, shareParses⟩ | apply Or.inr)

/-- The server after generating its X25519 share. -/
def serverShared : State :=
  { serverHeard with
    localShares := serverHeard.localShares.filter (fun p => p.1 != 29) ++
      [(29, crypto.privateKey 29 (crypto.fresh serverHeard.randomCounter 64))]
    randomCounter := serverHeard.randomCounter + 1 }

theorem heardIs : serverHeard = { serverStart with
    phase := .answerHello, firstHello := some clientHello, hello := some clientHello,
    randomCounter := 2, transcript := encode (.clientHello clientHello) } := by
  simp [serverHeard, serverStart, commitMessage, applyMessage, installEarly, earlyPsk,
    selectedIdentity, append]

theorem sharedIs : serverShared = { serverStart with
    phase := .answerHello, firstHello := some clientHello, hello := some clientHello,
    randomCounter := 3, transcript := encode (.clientHello clientHello),
    localShares := [(29, List.replicate 64 0)] } := by
  simp [serverShared, heardIs, serverStart, crypto, privateKeyLimit]

/-- The server after sending its ServerHello. -/
def serverAnswered : State :=
  commitMessage retryCodec crypto serverConfig serverShared .server (.serverHello serverReply)
    .encryptedExtensions

theorem answeredTickets : serverAnswered.tickets = [] := by
  rw [serverAnswered, commitMessage_proj (fun s => s.tickets) (fun _ _ => rfl) (fun _ _ _ => rfl)]
  simp +decide [applyMessage, sharedIs, serverStart, serverReply]

/-- RFC 8446 sections 4.2.7 and 4.3.1: the server's EncryptedExtensions.
Its preferred group (23) is not the one the client sent a share for, so it
tells the client its supported groups, [23, 29]. -/
def serverExtensions : List Extension := [⟨10, [0, 4, 0, 23, 0, 29]⟩]

/-- The server's EncryptedExtensions record: the first record under its
handshake key (the example's AEAD returns its input). -/
def extensionsWire : Bytes :=
  recordBytes ⟨23, 0x0303, inner 22 (encode (.encryptedExtensions serverExtensions)) 0⟩

/-- The server after sending its EncryptedExtensions. -/
def serverExtended : State :=
  commitMessage retryCodec crypto serverConfig (bumpWrite serverConfig serverAnswered 22) .server
    (.encryptedExtensions serverExtensions) .serverAuth

theorem extendedTickets : serverExtended.tickets = [] := by
  rw [serverExtended,
    commitMessage_proj (fun s => s.tickets) (fun _ _ => rfl) (fun _ _ _ => rfl)]
  simp only [applyMessage, bumpWrite]
  split <;> exact answeredTickets

def helloStates : Nat → State
  | 0 => serverStart | 1 => serverHeard | 2 => serverShared | 3 => serverAnswered
  | _ => serverExtended

def helloInputs : Nat → Input
  | 0 => .record (recordBytes helloRecord)
  | 1 => .prepareShare 29
  | 2 => .send (.serverHello serverReply)
  | 3 => .send (.encryptedExtensions serverExtensions)
  | _ => .tick 0

def helloEffects : Nat → List Effect
  | 0 => serverEffects 0
  | 1 => []
  | 2 => [.wire (recordBytes ⟨22, 0x0303, encode (.serverHello serverReply)⟩)] ++
      compatibilityEffects retryCodec serverConfig serverShared [.serverHello serverReply] ++
      messageEffects retryCodec crypto serverConfig serverShared .server (.serverHello serverReply)
  | 3 => [.wire extensionsWire] ++
      compatibilityEffects retryCodec serverConfig serverAnswered
        [.encryptedExtensions serverExtensions] ++
      messageEffects retryCodec crypto serverConfig serverAnswered .server
        (.encryptedExtensions serverExtensions)
  | _ => []

theorem shareStep :
    Step retryCodec crypto serverConfig serverHeard (helloInputs 1) serverShared (helloEffects 1) := by
  have heard : serverHeard.failed = false ∧ serverHeard.phase = .answerHello := by
    simp [heardIs, serverStart]
  exact Step.share serverHeard 29 heard.1 (Or.inr (Or.inr heard.2)) (by simp [serverConfig, config])

/-- The ServerHello passes every check under the example server configuration
with any one X.509 credential that signs with ed25519, and any ticket and
output limits. -/
theorem replyChecksWith {cred : Credential} {leaf : Bytes} {rest : List Bytes}
    (chain : cred.chain = leaf :: rest) (signs : (0x0807 : UInt16) ∈ cred.schemes)
    (x509 : cred.certificateType = 0) (tickets outputs : Nat) :
    Good (handshakeChecks retryCodec crypto
      { serverConfig with credentials := [cred], ticketLimit := tickets, outputLimit := outputs }
      serverShared .server (.serverHello serverReply)) ∧
    SenderChecks retryCodec crypto
      { serverConfig with credentials := [cred], ticketLimit := tickets, outputLimit := outputs }
      serverShared.nowMs serverShared .server (.serverHello serverReply) := by
  have b43 := serverReply_bodies.1
  have b51 : Tls.ExtBodyValid .sh 51 (0 :: 29 :: 0 :: 32 :: publicValue 29) := by
    simpa only [List.cons_append, List.nil_append] using serverReply_bodies.2
  have usable : UsableCredential retryCodec crypto
      { serverConfig with credentials := [cred], ticketLimit := tickets, outputLimit := outputs }
      serverShared :=
    single_usable rfl chain signs x509 (by simp [serverConfig, config])
      (schemes := [0x0807]) (by simp +decide [sharedIs, serverStart]) (by decide)
  simp +decide [serverConfig, sharedIs, serverStart, SentServerHello, serverReply] at usable ⊢
  refine ⟨⟨[⟨29, publicValue 29⟩], rfl, ⟨29, publicValue 29⟩, List.mem_singleton_self _, rfl⟩,
    ⟨[29], rfl, List.mem_singleton_self _⟩, publicValid, fun ks h => ?_, usable, b43, b51⟩
  change some (ExtValue.shares [⟨29, publicValue 29⟩]) = some (.shares ks) at h
  cases h
  intro e he _
  rw [List.mem_singleton.mp he]
  exact publicValid

theorem replyChecks :
    Good (handshakeChecks retryCodec crypto serverConfig serverShared .server
      (.serverHello serverReply)) ∧
    SenderChecks retryCodec crypto serverConfig serverShared.nowMs serverShared .server
      (.serverHello serverReply) :=
  replyChecksWith (cred := certCredential) rfl (List.mem_singleton_self _) rfl 4 16

theorem replyStep :
    Step retryCodec crypto serverConfig serverShared (helloInputs 2) serverAnswered
      (helloEffects 2) := by
  have shared : serverShared.failed = false ∧ serverShared.writeClosed = false ∧
      serverShared.writeCanceled = false := by
    simp [sharedIs, serverStart]
  have chunk : SendChunks retryCodec crypto serverConfig serverShared
      (encode (.serverHello serverReply)) serverShared
      [.wire (recordBytes ⟨22, 0x0303, encode (.serverHello serverReply)⟩)] := by
    simpa only [List.append_nil] using
      SendChunks.more serverShared serverShared serverShared (encode (.serverHello serverReply)) []
        (recordBytes ⟨22, 0x0303, encode (.serverHello serverReply)⟩) []
        (by decide +kernel)
        (SendRecord.plain (w := retryCodec) serverShared 22 (encode (.serverHello serverReply))
          0x0303 (by simp [sharedIs, serverStart, serverConfig]) (by decide)
          (by decide +kernel)
          (Or.inl rfl) (by simp [SendContentOk, encode, Tls.handshakeG, Tls.u8, Tls.be]))
        (SendChunks.done serverShared)
  exact Step.send serverShared serverShared (.serverHello serverReply) .encryptedExtensions _
    shared.1 shared.2.1 shared.2.2 (by simp +decide)
    replyChecks.1 replyChecks.2 serverReply_encodable chunk chunk.one_record (by simp only [serverShared, serverHeard, commitMessage_outgoing]; rfl) _ _ (Emit.all _ _)

/-- What the EncryptedExtensions is checked against: the state after
the ServerHello waits for it under the handshake key of suite 0x1301. -/
theorem answeredIs : serverAnswered.failed = false ∧ serverAnswered.writeClosed = false ∧
    serverAnswered.writeCanceled = false ∧ serverAnswered.phase = .encryptedExtensions ∧
    serverAnswered.hello = some clientHello ∧ serverAnswered.suite = 0x1301 ∧
    serverAnswered.write.epoch = .handshake ∧ serverAnswered.write.sequence = 0 := by
  simp +decide [serverAnswered, commitMessage, applyMessage, installHandshake, sharedIs, serverStart,
    serverReply, append]

theorem extensionsStep :
    Step retryCodec crypto serverConfig serverAnswered (helloInputs 3) serverExtended
      (helloEffects 3) := by
  obtain ⟨failed, writeClosed, canceled, phase, hello, suite, epoch, sequence⟩ := answeredIs
  have record : SendRecord retryCodec crypto serverConfig serverAnswered 22
      (encode (.encryptedExtensions serverExtensions)) (bumpWrite serverConfig serverAnswered 22)
      extensionsWire := by
    apply SendRecord.encrypted (padding := 0) (info := info)
    all_goals simp +decide [SendContentOk, recordTraffic, writeTraffic, trafficSuite, epoch,
      sequence, suite]
  have chunk : SendChunks retryCodec crypto serverConfig serverAnswered
      (encode (.encryptedExtensions serverExtensions)) (bumpWrite serverConfig serverAnswered 22)
      [.wire extensionsWire] := by
    simpa only [List.append_nil] using
      SendChunks.more serverAnswered _ _ (encode (.encryptedExtensions serverExtensions)) []
        extensionsWire []
        (by decide +kernel) record (SendChunks.done _)
  exact Step.send serverAnswered _ (.encryptedExtensions serverExtensions) .serverAuth _ failed
    writeClosed
    canceled (by simp [phase, serverConfig]) (by simp +decide [eeChecks, hello, serverExtensions])
    (by
      simp +decide [hello, serverConfig, serverExtensions]
      refine ⟨?_, fun groups h => ?_⟩
      · unfold Tls.ExtBodyValid
        repeat (first | exact Or.inl ⟨rfl, Or.inr rfl, [23, 29], serverGroupsParses⟩ | apply Or.inr)
      · change some (ExtValue.groups [23, 29]) = some (.groups groups) at h
        cases h
        rfl)
    (by simp +decide [Codec.encodable, Tls.Body.syn, Tls.encryptedExtensionsG, Tls.extsG,
      Tls.listVec, Tls.extensionG, Tls.Bound.Holds, Tls.vec, serverExtensions, Tls.u16, Tls.be])
    chunk chunk.one_record (by simp only [serverAnswered, serverShared, serverHeard, commitMessage_outgoing]; rfl) _ _ (Emit.all _ _)

/-- RFC 8446 section 2, Figure 1, the server's side up to its
EncryptedExtensions: the server accepts a ClientHello, generates an X25519
share, answers with a ServerHello, and sends an empty EncryptedExtensions;
the clock inputs after it change nothing. -/
def helloRun : Run retryCodec crypto serverConfig where
  states := helloStates
  inputs := helloInputs
  effects := helloEffects
  supported := serverSupported
  initial := rfl
  step n := by
    match n with
    | 0 => exact serverReceiveStep
    | 1 => exact shareStep
    | 2 => exact replyStep
    | 3 => exact extensionsStep
    | n + 4 =>
      have h := Step.tick (w := retryCodec) (k := crypto) (cfg := serverConfig) serverExtended 0
        (by set_option linter.unusedSimpArgs false in simp [serverExtended, serverAnswered, serverShared, serverHeard, serverStart, serverConfig, config, commit_nowMs, bumpWrite_nowMs, sentFlight_nowMs, clockLimit])
      rwa [tick_idle serverExtended _ extendedTickets] at h

#print axioms helloRun

/-- The hypotheses of `LabeledRun.helloReplyOk` are met: in a labeling of
the server run, step 2 sends a ServerHello that is not a HelloRetryRequest
and selects no PSK, and it is a reply `Tls.ServerReplyOk` allows under the
engine's server policy. -/
theorem helloRun_helloReplyOk :
    ∃ r : LabeledRun retryCodec crypto serverConfig,
      r.toRun = helloRun ∧ r.inputs 2 = .send (.serverHello serverReply) ∧
      ∃ ch, (Tls.historyClientHellos (hist (r.trace 2))).getLast? = some ch ∧
        Tls.ServerReplyOk (answerPolicy retryCodec crypto serverConfig serverSupported.records
          (r.states 2) (selectedIndex retryCodec serverReply))
          (Tls.historyRetry (hist (r.trace 2))) ch (.hello serverReply []) := by
  obtain ⟨r, hr⟩ := helloRun.labeled
  have limits : PskLimits serverConfig := fun p m => by simp [serverConfig, config] at m
  have input : r.inputs 2 = .send (.serverHello serverReply) := congrArg (fun x => x.inputs 2) hr
  have noIndex : selectedIndex retryCodec serverReply = none := by
    simp +decide
  have reply := r.helloReplyOk limits (Or.inl input) (by simp +decide)
    (fun i h => by rw [noIndex] at h; cases h)
  have stream : minimalEncryptedExtensions serverConfig = [] := by
    simp [minimalEncryptedExtensions, serverConfig, config]
  rw [stream] at reply
  exact ⟨r, hr, input, reply⟩

#print axioms helloRun_helloReplyOk

/-- The hypotheses of `LabeledRun.encryptedExtensionsReplyOk` are met: in a
labeling of the server run, step 3 sends EncryptedExtensions carrying the
server's supported groups. The theorem then pairs them with the ServerHello
step 2 sent, as a reply `Tls.ServerReplyOk` allows under the engine's
server policy at step 2. -/
theorem helloRun_encryptedExtensionsReplyOk :
    ∃ r : LabeledRun retryCodec crypto serverConfig,
      r.toRun = helloRun ∧ r.inputs 3 = .send (.encryptedExtensions serverExtensions) ∧
      ∃ m sh ch, m < 3 ∧ SendsServerHello (r.inputs m) sh ∧
        (⟨true, .serverHello sh⟩ : Tls.HandshakeEvent) ∈ obsEvents (r.labels m) ∧
        (Tls.historyClientHellos (hist (r.trace m))).getLast? = some ch ∧
        (Tls.historyClientHellos (hist (r.trace 3))).getLast? = some ch ∧
        (Tls.historyServerHellos (hist (r.trace 3))).getLast? = some sh ∧ ¬ sh.IsRetry ∧
        (∀ env, EngineEnvironment retryCodec crypto serverConfig env →
          (answerPolicy retryCodec crypto serverConfig serverSupported.records (r.states m)
            (selectedIndex retryCodec sh)).Bound env (hist (r.trace 3)) ch) ∧
        Tls.ServerReplyOk (answerPolicy retryCodec crypto serverConfig serverSupported.records
          (r.states m) (selectedIndex retryCodec sh))
          (Tls.historyRetry (hist (r.trace 3))) ch (.hello sh serverExtensions) := by
  obtain ⟨r, hr⟩ := helloRun.labeled
  have limits : PskLimits serverConfig := fun p m => by simp [serverConfig, config] at m
  have input : r.inputs 3 = .send (.encryptedExtensions serverExtensions) :=
    congrArg (fun x => x.inputs 3) hr
  exact ⟨r, hr, input, r.encryptedExtensionsReplyOk limits (Or.inl input)⟩

#print axioms helloRun_encryptedExtensionsReplyOk

/-- The hypotheses of `LabeledRun.serverHelloBound` are met: step 2 of a
labeling of the server run sends its ServerHello. -/
theorem helloRun_serverHelloBound :
    ∃ r : LabeledRun retryCodec crypto serverConfig,
      r.toRun = helloRun ∧ SendsServerHello (r.inputs 2) serverReply ∧
      ∃ ch, (Tls.historyClientHellos (hist (r.trace 2))).getLast? = some ch ∧
        ∀ env, EngineEnvironment retryCodec crypto serverConfig env →
          (answerPolicy retryCodec crypto serverConfig serverSupported.records (r.states 2)
            (selectedIndex retryCodec serverReply)).Bound env (hist (r.trace 2)) ch := by
  obtain ⟨r, hr⟩ := helloRun.labeled
  have limits : PskLimits serverConfig := fun p m => by simp [serverConfig, config] at m
  have input : SendsServerHello (r.inputs 2) serverReply :=
    Or.inl (congrArg (fun x => x.inputs 2) hr)
  exact ⟨r, hr, input, r.serverHelloBound limits input _⟩

#print axioms helloRun_serverHelloBound

end

end HandshakeExample

end TlsEngine
