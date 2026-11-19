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

end

end HandshakeExample

end TlsEngine
