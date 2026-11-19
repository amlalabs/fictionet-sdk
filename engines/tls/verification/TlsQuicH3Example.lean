import TlsQuicH3Hello
import TlsTranscript

namespace TlsEngine.QuicExample.H3

open HandshakeExample

noncomputable section

attribute [local simp] h3Alpn

def clientState0 : State := shared

def clientState1 : State :=
  commitMessage h3Codec certCrypto h3ClientConfig clientState0 .client (.clientHello h3Hello)
    .answerHello

def clientState2 : State :=
  commitMessage h3Codec certCrypto h3ClientConfig clientState1 .server (.serverHello serverHello)
    .encryptedExtensions

theorem serverHello_notRetry : serverHello.random ≠ h3Codec.retryRandom :=
  QuicExample.serverHello_notRetry

theorem serverHello_selected : selectedIndex h3Codec serverHello = none :=
  QuicExample.serverHello_selected

theorem h3Hello_syn : Tls.clientHelloG.syn h3Hello := by
  exact h3Encodable.1

theorem h3Hello_short : (Tls.clientHelloG.enc h3Hello).length < 2 ^ 24 := by
  exact h3Encodable.2

theorem h3Hello_unique {ch : ClientHello} (syn : Tls.clientHelloG.syn ch)
    (same : h3Codec.encode (.clientHello ch) = h3Codec.encode (.clientHello h3Hello)) :
    ch = h3Hello := by
  exact Tls.Body.clientHello.inj (encode_inj_encodable ⟨.sha256, syn⟩ h3Encodable same)

theorem h3Hello_noPsk : earlyPsk h3Codec h3ClientConfig h3Hello = none := rfl

theorem clientState2_handshake :
    clientState2.serverHandshakeSecret =
        (installHandshake h3Codec certCrypto h3ClientConfig clientState1 serverHello).serverHandshakeSecret ∧
      clientState2.clientHandshakeSecret =
        (installHandshake h3Codec certCrypto h3ClientConfig clientState1 serverHello).clientHandshakeSecret := by
  have p1 : clientState1.phase = .answerHello := by simp [clientState1, commitMessage]
  simp [clientState2, commitMessage, applyMessage, append, serverHello_notRetry, p1]

theorem clientState2_secrets :
    clientState2.serverHandshakeSecret ≠ [] ∧ clientState2.clientHandshakeSecret ≠ [] := by
  obtain ⟨c, s⟩ := installHandshake_secrets h3Codec certCrypto h3ClientConfig clientState1 serverHello
    { info with hash := .sha256 } serverHello_suite
  rw [clientState2_handshake.1, clientState2_handshake.2, c, s]
  exact ⟨derive_ne h3Records _ _ _ _, derive_ne h3Records _ _ _ _⟩

/-- The client's checks of the example ServerHello hold after `h3Hello`. -/
theorem clientTookChecks :
    Good (handshakeChecks h3Codec certCrypto h3ClientConfig clientState1 .server
      (.serverHello serverHello)) := by
  simp only [clientState1, clientState0, commitMessage, applyMessage, installEarly,
    h3Hello_noPsk, append]
  simp +decide [shared, start, handshakeChecks, messageChecks, goodCons, goodNil,
    commonHelloChecks, ServerChecks, h3ClientConfig, certQuicConfig, quicConfig, config, serverHello, h3Hello,
    clientHello, helloOf, Tls.ClientHello.exts, Tls.ServerHello.exts, h3Codec, retryCodec, codec,
    h3Extension, h3Alpn, retryExtension, extension, findExt, Has, ExtIs, extChecks,
    Responses, selectedIndex, selectedShare, offered, grouped, certCrypto,
    crypto, info, Tls.suiteHash, Tls.HashAlg.length]
  refine ⟨⟨[⟨29, publicValue 29⟩], ?_, ⟨29, publicValue 29⟩, List.mem_singleton_self _, rfl⟩,
    ⟨[29], ?_, List.mem_singleton_self _⟩, publicValid⟩
  · rfl
  · rfl

theorem clientState1_running : clientState1.failed = false := by
  rw [clientState1, commit_failed]
  rfl

def clientState3 : State :=
  commitMessage h3Codec certCrypto h3ClientConfig clientState2 .server
    (.encryptedExtensions h3EE) .serverAuth

def clientState4 : State :=
  commitMessage h3Codec certCrypto h3ClientConfig clientState3 .server
    (.certificate quicCertificate) .serverVerify

def clientState5 : State :=
  commitMessage h3Codec certCrypto h3ClientConfig clientState4 .server
    (.certificateVerify certVerify) .serverFinished

def clientState6 : State :=
  commitMessage h3Codec certCrypto h3ClientConfig clientState5 .server (.finished serverFin)
    .clientStart

def clientState7 : State :=
  commitMessage h3Codec certCrypto h3ClientConfig clientState6 .client (.finished QuicExample.clientFin)
    .connected


theorem clientState2_is : clientState2.phase = .encryptedExtensions ∧
    clientState2.selectedPsk = none ∧ clientState2.earlyWrite = none ∧
    clientState2.earlyRead = none ∧ clientState2.initialRequest = none ∧
    clientState2.clientFinished = false ∧ clientState2.serverFinished = false ∧
    clientState2.failed = false ∧ clientState2.hash = .sha256 ∧
    clientState2.hello = some h3Hello := by
  simp [clientState2, clientState1, clientState0, shared, start, commitMessage, applyMessage,
    installEarly, h3Hello_noPsk, serverHello_notRetry, serverHello_suite, installHandshake, append,
    serverHello_selected]

theorem clientState3_is : clientState3.phase = .serverAuth ∧
    clientState3.selectedPsk = none ∧ clientState3.earlyWrite = none ∧
    clientState3.earlyRead = none ∧ clientState3.initialRequest = none ∧
    clientState3.earlyAccepted = false ∧
    clientState3.clientFinished = false ∧ clientState3.serverFinished = false ∧
    clientState3.failed = false ∧ clientState3.hash = .sha256 ∧
    clientState3.peerCertificateType = 0 ∧ clientState3.hello = some h3Hello := by
  obtain ⟨phase, psk, ew, er, req, cf, sf, failed, hash, hello⟩ := clientState2_is
  simp +decide [clientState3, commitMessage, applyMessage, append, phase, psk, req, cf, sf,
    failed, hash, hello, h3EE, Has, findExt]

theorem clientState4_is : clientState4.phase = .serverVerify ∧
    clientState4.earlyWrite = none ∧
    clientState4.earlyRead = none ∧ clientState4.initialRequest = none ∧
    clientState4.earlyAccepted = false ∧
    clientState4.clientFinished = false ∧ clientState4.serverFinished = false ∧
    clientState4.failed = false ∧ clientState4.hash = .sha256 ∧
    clientState4.peerCertificate = some quicCertificate ∧ clientState4.peerKey.isSome := by
  obtain ⟨phase, _, ew, er, req, ea, cf, sf, failed, hash, type0, _⟩ := clientState3_is
  have own : ¬ (Side.server = h3ClientConfig.side) := by simp [h3ClientConfig, certQuicConfig, quicConfig, config]
  have notConnected : ¬ (clientState3.phase = .connected) := by simp [phase]
  have key : clientState4.peerKey =
      certificateKey certCrypto h3ClientConfig clientState3 .server quicCertificate := by
    unfold clientState4
    rw [commitMessage_proj State.peerKey (fun _ _ => rfl) (fun _ _ _ => rfl)]
    simp only [applyMessage, notConnected, own, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [key]; exact quicKey clientState3 type0⟩ <;>
    simp [clientState4, commitMessage, applyMessage, append, phase, ew, er, req, ea, cf, sf, failed,
      hash, own]

theorem clientState5_is : clientState5.phase = .serverFinished ∧
    clientState5.earlyWrite = none ∧
    clientState5.earlyRead = none ∧ clientState5.initialRequest = none ∧
    clientState5.earlyAccepted = false ∧
    clientState5.clientFinished = false ∧ clientState5.serverFinished = false ∧
    clientState5.failed = false ∧ clientState5.hash = .sha256 := by
  obtain ⟨phase, ew, er, req, ea, cf, sf, failed, hash, _⟩ := clientState4_is
  simp [clientState5, commitMessage, applyMessage, append, phase, ew, er, req, ea, cf, sf, failed,
    hash]

theorem clientState6_is : clientState6.phase = .clientStart ∧
    clientState6.earlyWrite = none ∧
    clientState6.earlyRead = none ∧ clientState6.initialRequest = none ∧
    clientState6.earlyAccepted = false ∧
    clientState6.clientFinished = false ∧ clientState6.serverFinished = true ∧
    clientState6.serverApplicationSecret ≠ [] ∧ clientState6.clientApplicationSecret ≠ [] ∧
    clientState6.failed = false ∧ clientState6.hash = .sha256 := by
  obtain ⟨phase, ew, er, req, ea, cf, sf, failed, hash⟩ := clientState5_is
  simp only [clientState6, commitMessage, applyMessage, append, phase, installApplication,
    setTraffic]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [ew, er, req, ea, cf, failed, hash, h3ClientConfig, certQuicConfig, quicConfig, config,
      derive_ne h3Records]

theorem clientState7_is : clientState7.phase = .connected ∧
    clientState7.earlyWrite = none ∧ clientState7.earlyRead = none ∧
    clientState7.clientFinished = true ∧ clientState7.serverFinished = true ∧
    clientState7.clientApplicationSecret ≠ [] := by
  obtain ⟨phase, _, _, _, _, _, sf, _, ca, _⟩ := clientState6_is
  simp [clientState7, commitMessage, applyMessage, append, phase, sf, ca, setTraffic,
    h3ClientConfig, certQuicConfig, quicConfig, config]

theorem h3_selectedAlpn : clientState3.selectedAlpn = some [0x68, 0x33] := by
  simp [clientState3, commitMessage, applyMessage, append, h3EE, findExt,
    h3Codec, h3Extension, clientState2_is.1]

/-- The transcript retains every new wire encoding before the example hash is applied. -/
theorem h3_transcripts :
    clientState1.transcript = h3Codec.encode (.clientHello h3Hello) ∧
    clientState2.transcript = clientState1.transcript ++ h3Codec.encode (.serverHello serverHello) ∧
    clientState3.transcript = clientState2.transcript ++ h3Codec.encode (.encryptedExtensions h3EE) ∧
    clientState4.transcript = clientState3.transcript ++ h3Codec.encode (.certificate quicCertificate) ∧
    clientState5.transcript = clientState4.transcript ++ h3Codec.encode (.certificateVerify certVerify) ∧
    clientState6.transcript = clientState5.transcript ++ h3Codec.encode (.finished serverFin) ∧
    clientState7.transcript = clientState6.transcript ++ h3Codec.encode (.finished QuicExample.clientFin) := by
  have keep (c : State) (s : Side) (m : Body) (phase : Phase)
      (waiting : c.phase ≠ .connected) (main : ¬ skipsTranscript m)
      (keeps : ¬ resetsTranscript h3Codec m) :
      (commitMessage h3Codec certCrypto h3ClientConfig c s m phase).transcript =
        c.transcript ++ h3Codec.encode m := by
    rw [commitMessage_transcript, applyMessage_transcript _ _ _ _ _ _ keeps]
    simp [waiting, main]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold clientState1
    rw [keep _ _ _ _ (by simp [clientState0, shared, start])
      (by simp [skipsTranscript]) (by simp [resetsTranscript])]
    rfl
  · exact keep _ _ _ _ (by simp [clientState1, commitMessage])
      (by simp [skipsTranscript]) (by simpa [resetsTranscript] using serverHello_notRetry)
  · exact keep _ _ _ _ (by simp [clientState2_is.1])
      (by simp [skipsTranscript]) (by simp [resetsTranscript])
  · exact keep _ _ _ _ (by simp [clientState3_is.1])
      (by simp [skipsTranscript]) (by simp [resetsTranscript])
  · exact keep _ _ _ _ (by simp [clientState4_is.1])
      (by simp [skipsTranscript]) (by simp [resetsTranscript])
  · exact keep _ _ _ _ (by simp [clientState5_is.1])
      (by simp [skipsTranscript]) (by simp [resetsTranscript])
  · exact keep _ _ _ _ (by simp [clientState6_is.1])
      (by simp [skipsTranscript]) (by simp [resetsTranscript])

/-- The example hash deliberately ignores its input, including these changed transcripts. -/
theorem h3_transcript_hashes :
    certCrypto.hash clientState2.hash clientState2.transcript =
      certCrypto.hash QuicExample.clientState2.hash QuicExample.clientState2.transcript ∧
    certCrypto.hash clientState4.hash (authenticationTranscript clientState4) =
      certCrypto.hash QuicExample.clientState4.hash (authenticationTranscript QuicExample.clientState4) ∧
    certCrypto.hash clientState5.hash clientState5.transcript =
      certCrypto.hash QuicExample.clientState5.hash QuicExample.clientState5.transcript ∧
    certCrypto.hash clientState6.hash clientState6.transcript =
      certCrypto.hash QuicExample.clientState6.hash QuicExample.clientState6.transcript := by
  simp [certCrypto, crypto, clientState2_is, clientState4_is, clientState5_is, clientState6_is,
    QuicExample.clientState2_is, QuicExample.clientState4_is, QuicExample.clientState5_is,
    QuicExample.clientState6_is]

theorem h3_certificateVerify (key : Bytes) :
    cvContent certCrypto clientState4 .server = cvContent certCrypto QuicExample.clientState4 .server ∧
    certVerify.signature = certCrypto.sign certVerify.algorithm key (cvContent certCrypto clientState4 .server) ∧
    certCrypto.verify certVerify.algorithm key (cvContent certCrypto clientState4 .server)
      certVerify.signature = true := by
  simp [cvContent, certCrypto, crypto, certVerify, clientState4_is, QuicExample.clientState4_is]

theorem h3_finished_values :
    serverFin = finished h3Codec certCrypto clientState5.hash
      (finishedBase clientState5 .server) (authenticationTranscript clientState5) ∧
    QuicExample.clientFin = finished h3Codec certCrypto clientState6.hash
      (finishedBase clientState6 .client) (authenticationTranscript clientState6) := by
  simp [finished, certCrypto, crypto, serverFin, QuicExample.clientFin,
    clientState5_is, clientState6_is, Tls.HashAlg.length]

/-! ### The client's checks of the server's flight, and of its own Finished -/

theorem tookEEChecks :
    Good (handshakeChecks h3Codec certCrypto h3ClientConfig clientState2 .server
      (.encryptedExtensions h3EE)) := by
  obtain ⟨phase, _, _, _, _, _, _, _, _, hello⟩ := clientState2_is
  simp +decide [handshakeChecks, messageChecks, eeChecks, hello, helloOf, goodCons,
    goodNil, h3EE, serverParams, h3Hello, h3Alpn, clientHello, Tls.ClientHello.exts, extChecks, extTypes,
    Responses, h3Codec, retryCodec, codec, h3Extension, retryExtension, extension, findExt, Has,
    ExtIs, quicChecks, h3ClientConfig, certQuicConfig, quicConfig, config]
  intro ns decoded
  change some (ExtValue.protocols [[0x68, 0x33]]) = some (.protocols ns) at decoded
  have protocols : ns = [[0x68, 0x33]] :=
    (ExtValue.protocols.inj (Option.some.inj decoded)).symm
  exact ⟨[0x68, 0x33], protocols, [[0x68, 0x33]], rfl, by simp⟩


theorem tookCertificateChecks :
    Good (handshakeChecks h3Codec certCrypto h3ClientConfig clientState3 .server
      (.certificate quicCertificate)) := by
  obtain ⟨phase, psk, _, _, _, _, _, _, _, _, type0, _⟩ := clientState3_is
  have accepted : certificateFailure certCrypto h3ClientConfig clientState3 .server
      quicCertificate = none := quicAccepted clientState3 type0
  have leafOk := serverLeaf_syntax
  simp only [handshakeChecks, messageChecks, certificateChecks, accepted]
  simp [goodCons, goodNil, nextPhase, phase, psk, quicCertificate, certificateType, type0,
    h3ClientConfig, certQuicConfig, quicConfig, config, leafOk, extChecks, extTypes, Responses, ExtIs, findExt]

theorem tookVerifyChecks :
    Good (handshakeChecks h3Codec certCrypto h3ClientConfig clientState4 .server
      (.certificateVerify certVerify)) := by
  obtain ⟨phase, _, _, _, _, _, _, _, _, cert, key⟩ := clientState4_is
  obtain ⟨key, hkey⟩ := Option.isSome_iff_exists.mp key
  simp [handshakeChecks, messageChecks, cvChecks, goodCons, goodNil, nextPhase, phase,
    authenticationCertificate, authenticationKey, cert, hkey, certVerify, quicCertificate,
    legacySignature, unallocatedSignature, certCrypto, crypto, h3ClientConfig, certQuicConfig, quicConfig, config]

theorem tookFinishedChecks :
    Good (handshakeChecks h3Codec certCrypto h3ClientConfig clientState5 .server
      (.finished serverFin)) := by
  obtain ⟨phase, _, _, _, _, _, _, _, hash⟩ := clientState5_is
  simp [handshakeChecks, messageChecks, goodCons, goodNil, nextPhase, phase, hash, finished,
    serverFin, certCrypto, crypto, Tls.HashAlg.length]

theorem sentFinishedChecks :
    Good (handshakeChecks h3Codec certCrypto h3ClientConfig clientState6 .client
      (.finished QuicExample.clientFin)) := by
  obtain ⟨phase, _, _, req, ea, _, _, _, _, _, hash⟩ := clientState6_is
  simp [handshakeChecks, messageChecks, goodCons, goodNil, nextPhase, phase, req, ea, hash,
    finished, QuicExample.clientFin, certCrypto, crypto, Tls.HashAlg.length]

def h3Events : List QuicEvent :=
  [QuicEvent.sent .initial (.clientHello h3Hello), QuicEvent.took .initial (.serverHello serverHello),
   QuicEvent.secret .handshake false clientState2.serverHandshakeSecret,
   QuicEvent.secret .handshake true clientState2.clientHandshakeSecret,
   QuicEvent.took .handshake (.encryptedExtensions h3EE),
   QuicEvent.took .handshake (.certificate quicCertificate),
   QuicEvent.took .handshake (.certificateVerify certVerify),
   QuicEvent.took .handshake (.finished serverFin),
   QuicEvent.secret .oneRtt false clientState6.serverApplicationSecret,
   QuicEvent.sent .handshake (.finished QuicExample.clientFin),
   QuicEvent.secret .oneRtt true clientState7.clientApplicationSecret]

def h3States : List State :=
  [clientState0, clientState1, clientState2, clientState2, clientState2, clientState3, clientState4,
   clientState5, clientState6, clientState6, clientState7, clientState7]

theorem h3EE_syn : Tls.encryptedExtensionsG.syn h3EE := by
  simp [Tls.encryptedExtensionsG, h3EE, serverParams, Tls.Bound.Holds, Tls.extsG,
    Tls.listVec, Tls.extensionG, Tls.vec, Tls.u16, Tls.be, Tls.lenWidth]

theorem took_syn (m : Body) (mem : m ∈ [Tls.Body.serverHello serverHello, .encryptedExtensions h3EE,
    .certificate quicCertificate, .certificateVerify certVerify, .finished serverFin]) :
    (∃ h, Tls.Body.syn h m) ∧ m.enc.length < 2 ^ 24 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact QuicExample.took_syn _ (by simp)
  · refine ⟨⟨.sha256, h3EE_syn⟩, ?_⟩
    simp [Tls.Body.enc, Tls.encryptedExtensionsG, h3EE, serverParams, Tls.extsG, Tls.listVec,
      Tls.extensionG, Tls.vec, Tls.u16, Tls.be, Tls.lenWidth]
  · exact QuicExample.took_syn _ (by simp)
  · exact QuicExample.took_syn _ (by simp)
  · exact QuicExample.took_syn _ (by simp)

theorem took_encodable (m : Body) (mem : m ∈ [Tls.Body.serverHello serverHello,
    .encryptedExtensions h3EE, .certificate quicCertificate, .certificateVerify certVerify,
    .finished serverFin]) : h3Codec.encodable m := by
  have short := (took_syn m mem).2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact ⟨serverHello_syn, short⟩
  · exact ⟨h3EE_syn, short⟩
  · exact ⟨quicCertificate_syn, short⟩
  · exact ⟨certVerify_syn, short⟩
  · exact ⟨trivial, short⟩

theorem clientFin_encodable : h3Codec.encodable (.finished QuicExample.clientFin) :=
  QuicExample.clientFin_encodable

/-- The client walk through both Finished messages, as a service. -/
def h3Service : QuicTlsService h3Codec where
  k := certCrypto
  cfg := h3ClientConfig
  states := h3States
  events := h3Events
  walk := by
    refine ⟨rfl, fun i e h => ?_⟩
    match i, h with
    | 0, h =>
      simp only [h3Events, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.sent rfl (by simp [nextPhase, clientState0, shared, start,
        h3ClientConfig, certQuicConfig, quicConfig, config]) h3SendChecks.1 h3SendChecks.2 h3Encodable
        (by simp [stateLevel, messageLevel])
        (by simpa [Tls.Body.enc] using h3Hello_short)⟩
    | 1, h =>
      simp only [h3Events, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.took clientState1_running
        (by decide +kernel)
        clientTookChecks serverHello_encodable (by simp [stateLevel, messageLevel])⟩
    | 2, h =>
      simp only [h3Events, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.secret (by simp [levelSecret, clientState2_secrets.1])⟩
    | 3, h =>
      simp only [h3Events, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.secret (by simp [levelSecret, clientState2_secrets.2])⟩
    | 4, h =>
      simp only [h3Events, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.took clientState2_is.2.2.2.2.2.2.2.1
        (by simp [nextPhase, clientState2_is, h3ClientConfig, certQuicConfig, quicConfig, config, Side.peer])
        tookEEChecks (took_encodable _ (by simp)) (by simp [stateLevel, messageLevel])⟩
    | 5, h =>
      simp only [h3Events, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.took clientState3_is.2.2.2.2.2.2.2.2.1
        (by simp [nextPhase, clientState3_is, h3ClientConfig, certQuicConfig, quicConfig, config, Side.peer])
        tookCertificateChecks (took_encodable _ (by simp))
        (by simp [stateLevel, messageLevel, clientState3_is])⟩
    | 6, h =>
      simp only [h3Events, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.took clientState4_is.2.2.2.2.2.2.2.1
        (by simp [nextPhase, clientState4_is, h3ClientConfig, certQuicConfig, quicConfig, config, Side.peer])
        tookVerifyChecks (took_encodable _ (by simp))
        (by simp [stateLevel, messageLevel, clientState4_is])⟩
    | 7, h =>
      simp only [h3Events, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.took clientState5_is.2.2.2.2.2.2.2.1
        (by simp [nextPhase, clientState5_is, h3ClientConfig, certQuicConfig, quicConfig, config, Side.peer])
        tookFinishedChecks (took_encodable _ (by simp))
        (by simp [stateLevel, messageLevel, clientState5_is])⟩
    | 8, h =>
      simp only [h3Events, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.secret (by simp [levelSecret, clientState6_is.2.2.2.2.2.2.2.1])⟩
    | 9, h =>
      simp only [h3Events, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.sent clientState6_is.2.2.2.2.2.2.2.2.2.1
        (by simp [nextPhase, clientState6_is, h3ClientConfig, certQuicConfig, quicConfig, config])
        sentFinishedChecks trivial clientFin_encodable
        (by simp [stateLevel, messageLevel, clientState6_is])
        (by simp [Tls.Body.enc, QuicExample.clientFin])⟩
    | 10, h =>
      simp only [h3Events, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.secret (by simp [levelSecret, clientState7_is.2.2.2.2.2])⟩
    | i + 11, h => simp [h3Events] at h
  fresh := ⟨clientState0, rfl, .share .start (Step.share start 29 rfl (Or.inl rfl) (by decide)),
    by decide⟩
  completed := true
  keysFirst := by
    intro i level m ne
    constructor <;> intro h <;>
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      simp [h3Events] at h
    · exact absurd h.1.symm ne
    · obtain ⟨rfl, -⟩ := h
      exact ⟨3, clientState2.clientHandshakeSecret, by omega, by simp [h3Events, h3ClientConfig, certQuicConfig,
        quicConfig, config]⟩
    · exact absurd h.1.symm ne
    all_goals
      obtain ⟨rfl, -⟩ := h
      exact ⟨2, clientState2.serverHandshakeSecret, by omega, by simp [h3Events, h3ClientConfig, certQuicConfig,
        quicConfig, config]⟩
  handshakeFirst := by
    intro j fromClient ap h
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp [h3Events] at h
    · obtain ⟨rfl, -⟩ := h
      exact ⟨2, clientState2.serverHandshakeSecret, by omega, by simp [h3Events]⟩
    · obtain ⟨rfl, -⟩ := h
      exact ⟨3, clientState2.clientHandshakeSecret, by omega, by simp [h3Events]⟩
  secretOnce := by
    intro i j level fromClient s s' hi hj
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      simp [h3Events] at hi <;>
      rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;>
      simp [h3Events] at hj <;>
      first | (simp_all; done) | (obtain ⟨rfl, -⟩ := hi; obtain ⟨h1, -⟩ := hj; cases h1)
  zeroRtt := false
  ticketEarlyData := by
    intro l b t mem encoded _
    simp only [eventsSent, h3Events, List.filterMap_cons, List.filterMap_nil,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      have ty := encode_type_eq encoded <;>
      simp [Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.finished,
        Tls.HsType.newSessionTicket] at ty
  noEarlyKeys := by
    intro _ c mem
    simp only [h3States, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact ⟨clientState2_is.2.2.1, clientState2_is.2.2.2.1⟩
      | exact ⟨clientState3_is.2.2.1, clientState3_is.2.2.2.1⟩
      | exact ⟨clientState4_is.2.1, clientState4_is.2.2.1⟩
      | exact ⟨clientState5_is.2.1, clientState5_is.2.2.1⟩
      | exact ⟨clientState6_is.2.1, clientState6_is.2.2.1⟩
      | exact ⟨clientState7_is.2.1, clientState7_is.2.2.1⟩
      | simp [clientState0, clientState1, shared, start, commitMessage, applyMessage, installEarly,
          h3Hello_noPsk, append]
  noCompatibility := by
    intro l b ch mem encoded syn
    simp only [eventsSent, h3Events, List.filterMap_cons, List.filterMap_nil,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h3Hello_unique syn encoded.symm]
      rfl
    · have ty := encode_type_eq encoded
      simp [Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.finished] at ty
  noPostHandshakeAuth := by
    intro level b cr mem encoded
    simp only [eventsSent, h3Events, List.filterMap_cons, List.filterMap_nil,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      have ty := encode_type_eq encoded <;>
      simp [Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.finished,
        Tls.HsType.certificateRequest] at ty
  transportParameters := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l b ch mem encoded syn
      simp only [eventsSent, h3Events, List.filterMap_cons, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [h3Hello_unique syn encoded.symm]
        simp +decide [Has]
      · have ty := encode_type_eq encoded
        simp [Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.finished] at ty
    · intro l b ee mem encoded _
      simp only [eventsSent, h3Events, List.filterMap_cons, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        have ty := encode_type_eq encoded <;>
        simp [Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.finished,
          Tls.HsType.encryptedExtensions] at ty
    · intro l ch mem _ _
      simp only [eventsReceived, h3Events, List.filterMap_cons, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
      rcases mem with ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, same⟩ <;>
        have ty := encode_type_eq same <;>
        simp [Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.serverHello,
          Tls.HsType.encryptedExtensions, Tls.HsType.certificate, Tls.HsType.certificateVerify,
          Tls.HsType.finished] at ty
    · intro l ee mem eesyn missing
      simp only [eventsReceived, h3Events, List.filterMap_cons, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
      rcases mem with ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, same⟩
      · have ty := encode_type_eq same
        simp [Tls.Body.msgType, Tls.HsType.serverHello, Tls.HsType.encryptedExtensions] at ty
      · have := encode_inj (b := .encryptedExtensions ee) ⟨.sha256, eesyn⟩ (took_syn _ (by simp)).1
          (took_syn _ (by simp)).2 same
        simp only [Tls.Body.encryptedExtensions.injEq] at this
        subst this
        exact absurd (by simp +decide [Has]) missing
      all_goals
        have ty := encode_type_eq same
        simp [Tls.Body.msgType, Tls.HsType.encryptedExtensions, Tls.HsType.certificate,
          Tls.HsType.certificateVerify, Tls.HsType.finished] at ty
  complete := by
    simp only [true_iff]
    exact ⟨clientState7, by simp [h3States], clientState7_is.2.2.2.2.1,
      clientState7_is.2.2.2.1⟩

#print axioms h3Service

/-- The walk is not vacuous: it hands QUIC the ClientHello at Initial and
its Finished at Handshake, takes the server's flight at Initial and
Handshake, reports both handshake and both 1-RTT secrets, and reports the
handshake complete. -/
theorem h3Service_nonvacuous :
    h3Service.sent = [(Level.initial, h3Codec.encode (.clientHello h3Hello)),
        (Level.handshake, h3Codec.encode (.finished QuicExample.clientFin))] ∧
      h3Service.received = [(Level.initial, h3Codec.encode (.serverHello serverHello)),
        (Level.handshake, h3Codec.encode (.encryptedExtensions h3EE)),
        (Level.handshake, h3Codec.encode (.certificate quicCertificate)),
        (Level.handshake, h3Codec.encode (.certificateVerify certVerify)),
        (Level.handshake, h3Codec.encode (.finished serverFin))] ∧
      h3Service.secrets = [(.handshake, false, clientState2.serverHandshakeSecret),
        (.handshake, true, clientState2.clientHandshakeSecret),
        (.oneRtt, false, clientState6.serverApplicationSecret),
        (.oneRtt, true, clientState7.clientApplicationSecret)] ∧
      h3Service.completed = true := by
  simp [h3Service, QuicTlsService.sent, QuicTlsService.received, QuicTlsService.secrets,
    eventsSent, eventsReceived, eventsSecrets, h3Events]

/-- RFC 9001 section 4.1.3: both main-handshake Finished messages travel at
Handshake. -/
theorem h3Service_finished_levels :
    (∃ c, h3Service.states[7]? = some c ∧
      stateLevel c (.finished serverFin) = some .handshake) ∧
    (∃ c, h3Service.states[9]? = some c ∧
      stateLevel c (.finished QuicExample.clientFin) = some .handshake) :=
  ⟨h3Service.walk_level_took (i := 7) (by simp [h3Service, h3Events]),
   (h3Service.walk_level_sent (i := 9) (by simp [h3Service, h3Events])).imp
     fun _ h => ⟨h.1, h.2.1⟩⟩

/-- RFC 8446 section 4.4.4 through the walk (`Walk.complete_authentic`): the
handshake is complete only because the client took the server's Finished at
Handshake with the engine's verify_data check holding. -/
theorem h3Service_authentic :
    ∃ (i : Nat) (v : Bytes) (ci : State),
      h3Service.events[i]? = some (QuicEvent.took .handshake (.finished v)) ∧
      h3Service.states[i]? = some ci ∧ ci.phase ≠ .connected ∧
      Good (handshakeChecks h3Codec certCrypto h3ClientConfig ci Side.server (.finished v)) :=
  Walk.complete_authentic h3Service.walk rfl ⟨_, _, _, by decide, rfl⟩
    (c := clientState7) (by simp [h3Service, h3States])
    ⟨clientState7_is.2.2.2.2.1, clientState7_is.2.2.2.1⟩

#print axioms h3Service_nonvacuous
#print axioms h3Service_finished_levels
#print axioms h3Service_authentic

theorem h3Service_hello :
    h3Service.events[0]? = some (.sent .initial (.clientHello h3Hello)) ∧
    findExt h3Hello.exts 16 = some [0, 3, 2, 0x68, 0x33] ∧
    findExt h3Hello.exts 57 = some (quicParams ++ [0x0f, 0x01, 0x01]) :=
  ⟨rfl, h3Hello_extensions⟩

theorem h3Service_encryptedExtensions :
    h3Service.events[4]? = some (.took .handshake (.encryptedExtensions h3EE)) ∧
    findExt h3EE 57 = some (serverParams ++ [0x00, 0x08] ++ List.replicate 8 7 ++
      [0x0f, 0x08] ++ List.replicate 8 9) :=
  ⟨rfl, h3EE_parameters⟩

theorem h3Service_selectedAlpn :
    ∃ c, h3Service.states[5]? = some c ∧ c.selectedAlpn = some [0x68, 0x33] :=
  ⟨clientState3, rfl, h3_selectedAlpn⟩

theorem clientState1_is : clientState1.phase = .answerHello ∧ clientState1.requests = [] ∧
    clientState1.response = none ∧ clientState1.earlyWrite = none ∧
    clientState1.earlyRead = none ∧ clientState1.clientHandshakeSecret = [] ∧
    clientState1.serverHandshakeSecret = [] ∧ clientState1.clientApplicationSecret = [] ∧
    clientState1.serverApplicationSecret = [] ∧ clientState1.serverFinished = false := by
  simp [clientState1, clientState0, shared, start, commitMessage, applyMessage, installEarly,
    h3Hello_noPsk, append]

/-- RFC 8446 section 4.1.2: the fresh client owes its ClientHello. -/
theorem h3Service_not_quiet_zero : ¬ h3Service.Quiet 0 := by
  intro ⟨c, at0, turn, _⟩
  simp only [h3Service, h3States, List.getElem?_cons_zero, Option.some.injEq] at at0
  subst at0
  apply turn (by simp [clientState0, shared, start]) (by simp [clientState0, shared, start])
  simp [LocalTurn, h3Service, clientState0, shared, start, h3ClientConfig, certQuicConfig, quicConfig, config]

/-- After the ClientHello is handed over, the client waits for the server and
holds no secret. -/
theorem h3Service_quiet_one : h3Service.Quiet 1 := by
  obtain ⟨phase, requests, response, ew, er, ch, sh, ca, sa, _⟩ := clientState1_is
  refine ⟨clientState1, by simp [h3Service, h3States], ?_, ?_⟩
  · intro _ _
    simp [LocalTurn, h3Service, phase, requests, response, h3ClientConfig, certQuicConfig, quicConfig, config]
  · intro level fromClient s held
    cases level <;> cases fromClient <;> simp [levelSecret, ew, er, ch, sh, ca, sa] at held

/-! ### The full list of quiet positions

What each state of the walk owes and holds: from the ServerHello to the
server's CertificateVerify the client has no request or response, holds the
two handshake secrets reported at events 2 and 3, and no application
secret. -/

/-- The fields `Quiet` reads, as the walk leaves them from the ServerHello on. -/
def QuietFields (c : State) : Prop :=
  c.requests = [] ∧ c.response = none ∧ c.earlyWrite = none ∧ c.earlyRead = none ∧
    c.clientApplicationSecret = [] ∧ c.serverApplicationSecret = [] ∧
    c.serverHandshakeSecret = clientState2.serverHandshakeSecret ∧
    c.clientHandshakeSecret = clientState2.clientHandshakeSecret

theorem clientState2_fields : QuietFields clientState2 := by
  obtain ⟨_, requests, response, _, _, _, _, ca, sa, _⟩ := clientState1_is
  obtain ⟨_, _, ew, er, _⟩ := clientState2_is
  have p1 : clientState1.phase = .answerHello := clientState1_is.1
  refine ⟨?_, ?_, ew, er, ?_, ?_, rfl, rfl⟩ <;>
    simp [clientState2, commitMessage, applyMessage, append, serverHello_notRetry, p1,
      installHandshake, serverHello_suite, requests, response, ca, sa]

theorem clientState3_fields : QuietFields clientState3 := by
  obtain ⟨requests, response, ew, er, ca, sa, sh, ch⟩ := clientState2_fields
  obtain ⟨phase, _⟩ := clientState2_is
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [clientState3, commitMessage, applyMessage, append, phase, requests, response, ca,
      sa, h3EE, Has, findExt]

theorem clientState4_fields : QuietFields clientState4 := by
  obtain ⟨requests, response, ew, er, ca, sa, sh, ch⟩ := clientState3_fields
  obtain ⟨phase, _⟩ := clientState3_is
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [clientState4, commitMessage, applyMessage, append, phase, requests, response, ew, er, ca,
      sa, sh, ch, h3ClientConfig, certQuicConfig, quicConfig, config]

theorem clientState5_fields : QuietFields clientState5 := by
  obtain ⟨requests, response, ew, er, ca, sa, sh, ch⟩ := clientState4_fields
  obtain ⟨phase, _⟩ := clientState4_is
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [clientState5, commitMessage, applyMessage, append, phase, requests, response, ew, er, ca,
      sa, sh, ch]

/-- After the client's Finished: no handshake secret, the server's
application secret of event 8. -/
theorem clientState7_fields : clientState7.serverHandshakeSecret = [] ∧
    clientState7.clientHandshakeSecret = [] ∧
    clientState7.serverApplicationSecret = clientState6.serverApplicationSecret := by
  obtain ⟨phase, _⟩ := clientState6_is
  have p5 : clientState5.phase = .serverFinished := clientState5_is.1
  refine ⟨?_, ?_, ?_⟩
  · simp [clientState7, clientState6, commitMessage, applyMessage, append, p5,
      installApplication, setTraffic, h3ClientConfig, certQuicConfig, quicConfig, config]
  · simp [clientState7, commitMessage, applyMessage, append, phase, setTraffic, h3ClientConfig, certQuicConfig,
      quicConfig, config]
  · simp [clientState7, commitMessage, applyMessage, append, phase, setTraffic, h3ClientConfig, certQuicConfig,
      quicConfig, config]

/-- A state with `QuietFields` and a phase where the client waits is quiet
once both handshake secrets are reported. -/
theorem quiet_of_fields (p : Nat) (c : State) (at_ : h3States[p]? = some c)
    (fields : QuietFields c) (waits : c.phase = .encryptedExtensions ∨ c.phase = .serverAuth ∨
      c.phase = .serverVerify ∨ c.phase = .serverFinished)
    (reported : 4 ≤ p) : h3Service.Quiet p := by
  obtain ⟨requests, response, ew, er, ca, sa, sh, ch⟩ := fields
  refine ⟨c, by simpa [h3Service] using at_, ?_, ?_⟩
  · intro _ _ turn
    simp only [LocalTurn, h3Service, h3ClientConfig, certQuicConfig, quicConfig, config, requests, response]
      at turn
    rcases waits with h | h | h | h <;> simp [h] at turn
  · intro level fromClient s held
    have two := clientState2_secrets
    have mem : ∀ e, e ∈ h3Events.take 4 → e ∈ h3Events.take p := fun e h =>
      (List.take_prefix_take_left (by omega)).subset h
    cases level <;> cases fromClient <;>
      simp [levelSecret, ew, er, ca, sa, sh, ch, two.1, two.2] at held <;>
      obtain ⟨_, rfl⟩ := held <;> exact mem _ (by simp [h3Events])

/-- RFC 8446 sections 4.1 to 4.4 and RFC 9001 section 4.1.4: the walk owes
QUIC nothing exactly after the ClientHello, after both handshake secrets
until the server's Finished, and at the end. -/
theorem h3Service_quiet (p : Nat) : h3Service.Quiet p ↔ p ∈ [1, 4, 5, 6, 7, 11] := by
  have two := clientState2_secrets
  have six := clientState6_is
  have seven := clientState7_is
  constructor
  · intro quiet
    match p, quiet with
    | 0, q => exact absurd q h3Service_not_quiet_zero
    | 1, _ | 4, _ | 5, _ | 6, _ | 7, _ | 11, _ => simp
    | 2, ⟨_, at_, _, secrets⟩ | 3, ⟨_, at_, _, secrets⟩ =>
      simp only [h3Service, h3States, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at at_
      subst at_
      have held := secrets .handshake true clientState2.clientHandshakeSecret
        (by simp [levelSecret, two.2])
      simp [h3Service, h3Events] at held
    | 8, ⟨_, at_, turn, _⟩ | 9, ⟨_, at_, turn, _⟩ =>
      simp only [h3Service, h3States, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at at_
      subst at_
      exfalso
      apply turn six.2.2.2.2.2.2.2.2.2.1 (by simp [six.1])
      simp [LocalTurn, h3Service, six.1, h3ClientConfig, certQuicConfig, quicConfig, config]
    | 10, ⟨_, at_, _, secrets⟩ =>
      simp only [h3Service, h3States, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at at_
      subst at_
      have held := secrets .oneRtt true clientState7.clientApplicationSecret
        (by simp [levelSecret, seven.2.2.2.2.2])
      simp [h3Service, h3Events] at held
    | n + 12, ⟨_, at_, _, _⟩ => simp [h3Service, h3States] at at_
  · intro mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3Service_quiet_one
    · exact quiet_of_fields 4 clientState2 rfl clientState2_fields
        (Or.inl clientState2_is.1) (by omega)
    · exact quiet_of_fields 5 clientState3 rfl clientState3_fields
        (Or.inr (Or.inl clientState3_is.1)) (by omega)
    · exact quiet_of_fields 6 clientState4 rfl clientState4_fields
        (Or.inr (Or.inr (Or.inl clientState4_is.1))) (by omega)
    · exact quiet_of_fields 7 clientState5 rfl clientState5_fields
        (Or.inr (Or.inr (Or.inr clientState5_is.1))) (by omega)
    · obtain ⟨sh, ch, sa⟩ := clientState7_fields
      refine ⟨clientState7, by simp [h3Service, h3States], ?_, ?_⟩
      · intro _ connected
        exact absurd seven.1 connected
      · intro level fromClient s held
        cases level <;> cases fromClient <;>
          simp [levelSecret, seven.2.1, seven.2.2.1, sh, ch, sa, six.2.2.2.2.2.2.2.1] at held <;>
          obtain ⟨_, rfl⟩ := held <;> simp [h3Service, h3Events]

#print axioms h3Service_quiet
#print axioms h3Service_not_quiet_zero
#print axioms h3Service_quiet_one
#print axioms h3_selectedAlpn
#print axioms h3_transcripts
#print axioms h3_transcript_hashes
#print axioms h3_certificateVerify
#print axioms h3_finished_values
#print axioms h3Service_hello
#print axioms h3Service_encryptedExtensions
#print axioms h3Service_selectedAlpn

end

end TlsEngine.QuicExample.H3
