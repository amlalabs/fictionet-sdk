import TlsQuicHelloExample
import TlsServerCertificateExample
import TlsTicketExample
import TlsQuicInterface

/-! # QUIC services that are walks of the engine (RFC 9001 sections 4.1.3 to 4.1.5, 4.6.1, 8.2)

A client walk: it sends `quicHello` at Initial, takes the example
ServerHello at Initial, and reports the server's and then the client's
handshake secret, each from the state that holds it. A server walk: a
PSK-only server takes a ClientHello at Initial, sends its ServerHello at
Initial, its EncryptedExtensions and Finished at Handshake, and a
NewSessionTicket at 1-RTT. A full client walk (`handshakeService`): the
first client walk, then the server's EncryptedExtensions, Certificate,
CertificateVerify and Finished at Handshake, the server's 1-RTT secret, the
client's Finished at Handshake and its 1-RTT secret, handshake complete.
All three meet every obligation of `QuicTlsService`.

Every `sent` and `took` step passes the engine's own checks, as the stream
engine's `Step.send` and `ReceiveHandshake.accept` make them. So the walks
are real handshakes: the server holds the PSK it selects and the binder
verifies; the client validates the server's X.509 certificate against its
trust store (the X.509 example's server leaf, whose subjectAltName names the
address the client connected to); and both Finished messages carry the
verify_data the engine computes. A Finished with one octet flipped has no
`took` step at that position and is refused with decrypt_error (51)
(`badFinished_not_taken`, `badFinished_refused`, `refusedWalk`).
-/

namespace TlsEngine

namespace QuicExample

open HandshakeExample

noncomputable section

set_option linter.unusedSimpArgs false

/-- A derived secret has its hash's length, so it is never empty. -/
theorem derive_ne {w : Codec} {k : Crypto} (services : RecordServicesOk w k) (h : HashAlg)
    (s : Bytes) (label : String) (t : Bytes) : derive w k h s label t ≠ [] := by
  intro e
  have := congrArg List.length e
  rw [derive, expandLabel, services.expandLength] at this
  cases h <;> simp [Tls.HashAlg.length] at this

/-- A well-formed message with the encoding of a well-formed, short
ServerHello is that ServerHello. -/
theorem encode_serverHello {w : Codec} {b : Body} {sh : ServerHello} {h : Tls.HashAlg}
    (syn : Tls.Body.syn h b) (shSyn : Tls.serverHelloG.syn sh)
    (short : (Tls.serverHelloG.enc sh).length < 2 ^ 24)
    (same : w.encode b = w.encode (.serverHello sh)) : b = .serverHello sh := by
  have same' : Tls.handshakeG.enc ⟨b.msgType, b.enc⟩ =
      Tls.handshakeG.enc ⟨Tls.HsType.serverHello, Tls.serverHelloG.enc sh⟩ := same
  have lengths := congrArg List.length same'
  simp only [Tls.handshakeG, Tls.u8, List.length_append, List.length_singleton,
    Tls.length_be] at lengths
  have short' : b.enc.length < 2 ^ 24 := by omega
  have frame := (Tls.handshakeG_prefixFree ⟨b.msgType, b.enc⟩ ⟨Tls.HsType.serverHello, _⟩
    [] [] short' short (by simpa using same')).1
  simp only [Tls.Handshake.mk.injEq] at frame
  obtain ⟨ty, body⟩ := frame
  cases b <;> simp [Tls.Body.msgType, Tls.HsType.serverHello, Tls.HsType.clientHello,
    Tls.HsType.endOfEarlyData, Tls.HsType.encryptedExtensions, Tls.HsType.certificateRequest,
    Tls.HsType.certificate, Tls.HsType.certificateVerify, Tls.HsType.finished,
    Tls.HsType.newSessionTicket, Tls.HsType.keyUpdate] at ty
  rename_i sh'
  exact congrArg Tls.Body.serverHello (Tls.serverHelloG_inj syn shSyn body)

/-! ## The QUIC client: an X.509 server certificate it can authenticate

RFC 8446 section 4.4.2.4 and RFC 6125: the client connects to the server at
192.0.2.1 and trusts the X.509 example's anchor. The server's Certificate
holds the X.509 example's server leaf, whose subjectAltName names that
address (`X509Spec.Path.Examples.tls_server_leaf_authenticated`). -/

/-- The server leaf, as `cert_data`. -/
def serverLeafDer : Bytes := X509Spec.Path.Examples.serverLeaf.encode

/-- It is an X.509 version 3 certificate (RFC 8446 section 4.4.2.2). -/
theorem serverLeaf_x509v3 : Tls.DerX509v3 serverLeafDer :=
  ⟨X509Spec.Path.Examples.serverLeaf.cert, ⟨X509Spec.Path.Examples.serverLeafSyntax, rfl⟩, rfl⟩

/-- The client's trust store: the example anchor. -/
def quicStore : X509Spec.Path.TlsCertificate.TrustStore := ⟨[X509Spec.Path.Examples.anchor], []⟩

/-- The example services, with path validation under the X.509 example's
policy and `quicStore`. -/
noncomputable def certCrypto : Crypto :=
  { crypto with x509 := x509Service X509Spec.Path.Examples.serverConfig quicStore }

/-- The example QUIC client, connecting to 192.0.2.1, trusting the example
anchor, on the day inside the leaf's validity. -/
def certQuicConfig : Config :=
  { quicConfig with
    serverAddress := some X509Spec.Path.Examples.serverAddress
    x509 := X509Spec.Path.Examples.serverConfig
    trustStore := quicStore
    utc := fun _ => X509Spec.Path.Examples.day 2 }

/-- The server's Certificate: the server leaf alone. -/
def quicCertificate : Certificate := ⟨[], [⟨serverLeafDer, []⟩]⟩

theorem quicAuthenticated :
    ∃ result, X509Spec.Path.TlsCertificate.Authenticated X509Spec.Path.Examples.serverConfig quicStore
      (X509Spec.Path.Examples.day 2) (.serverIp X509Spec.Path.Examples.serverAddress) [serverLeafDer]
      result :=
  X509Spec.Path.Examples.tls_server_leaf_authenticated

/-- The result path validation returns. -/
noncomputable def quicResult : X509Spec.Path.Result := quicAuthenticated.choose

/-- Path validation of the Certificate succeeds, in any state. -/
theorem quicValidation (c : State) :
    x509Validation certCrypto certQuicConfig c .server quicCertificate = .ok quicResult := by
  change x509Service X509Spec.Path.Examples.serverConfig quicStore (X509Spec.Path.Examples.day 2)
    (x509Peer certQuicConfig .server) [serverLeafDer] = .ok quicResult
  have peer : x509Peer certQuicConfig .server = .serverIp X509Spec.Path.Examples.serverAddress := by
    simp [x509Peer, certQuicConfig]
  rw [peer]
  unfold x509Service
  simp only [quicAuthenticated, ↓reduceDIte]
  rfl

/-- Section 4.4.2.4: the Certificate raises no alert when X.509 was
negotiated for it. -/
theorem quicAccepted (c : State) (type0 : c.peerCertificateType = 0) :
    certificateFailure certCrypto certQuicConfig c .server quicCertificate = none := by
  have own : ¬ (Side.server = certQuicConfig.side ∨
      (Side.server = .client ∧ quicCertificate.certificateList = [])) := by
    simp [certQuicConfig, quicConfig, config]
  have ty : certificateType certQuicConfig c .server = 0 := by
    simp [certificateType, certQuicConfig, quicConfig, config, type0]
  unfold certificateFailure
  simp [own, ty, quicValidation]

/-- Section 4.4.2.4: a client that takes the Certificate keeps the key of
the validated path. -/
theorem quicKey (c : State) (type0 : c.peerCertificateType = 0) :
    (certificateKey certCrypto certQuicConfig c .server quicCertificate).isSome := by
  have own : ¬ (Side.server = certQuicConfig.side) := by
    simp [certQuicConfig, quicConfig, config]
  have ty : certificateType certQuicConfig c .server = 0 := by
    simp [certificateType, certQuicConfig, quicConfig, config, type0]
  unfold certificateKey peerKeyOf
  rw [quicValidation]
  simp [own, ty, quicCertificate]

theorem certRecords : RecordServicesOk retryCodec certCrypto :=
  let r := retrySupported.records
  ⟨r.recordBytes, r.header, r.expandLength, r.hashLength, r.hmacLength, r.nonceParameters,
    r.suiteHash⟩

theorem certSendChecks :
    Good (handshakeChecks retryCodec certCrypto certQuicConfig shared .client (.clientHello quicHello)) ∧
    SenderChecks retryCodec certCrypto certQuicConfig shared.nowMs shared .client
      (.clientHello quicHello) :=
  quicSendChecks

/-! ## The client walk -/

def clientState0 : State := shared

def clientState1 : State :=
  commitMessage retryCodec certCrypto certQuicConfig clientState0 .client (.clientHello quicHello)
    .answerHello

def clientState2 : State :=
  commitMessage retryCodec certCrypto certQuicConfig clientState1 .server (.serverHello serverHello)
    .encryptedExtensions

def clientEvents : List QuicEvent :=
  [QuicEvent.sent .initial (.clientHello quicHello), QuicEvent.took .initial (.serverHello serverHello),
   QuicEvent.secret .handshake false clientState2.serverHandshakeSecret,
   QuicEvent.secret .handshake true clientState2.clientHandshakeSecret]

def clientStates : List State :=
  [clientState0, clientState1, clientState2, clientState2, clientState2]

theorem serverHello_syn : Tls.serverHelloG.syn serverHello := by
  simp [Tls.serverHelloG, serverHello, Tls.Bound.Holds, Tls.extsG, Tls.listVec, Tls.extensionG,
    Tls.vec, Tls.u16, Tls.be, Tls.lenWidth, publicValue]

theorem serverHello_short : (Tls.serverHelloG.enc serverHello).length < 2 ^ 24 := by
  simp [Tls.serverHelloG, serverHello, Tls.u16, Tls.u8, Tls.vec, Tls.be, Tls.lenWidth, Tls.extsG,
    Tls.listVec, Tls.extensionG, publicValue]

theorem quicHello_syn : Tls.clientHelloG.syn quicHello := by
  have := quicEncodable
  simpa [Codec.encodable, Tls.Body.syn] using this.1

theorem quicHello_short : (Tls.clientHelloG.enc quicHello).length < 2 ^ 24 := by
  simp [Tls.clientHelloG, quicHello, clientHello, Tls.ClientHello.exts, Tls.u16, Tls.vec, Tls.be,
    Tls.lenWidth, Tls.extsG, Tls.listVec, Tls.extensionG, publicValue, quicParams]

theorem quicHello_unique {ch : ClientHello} (syn : Tls.clientHelloG.syn ch)
    (same : retryCodec.encode (.clientHello ch) = retryCodec.encode (.clientHello quicHello)) :
    ch = quicHello := by
  have same' : Tls.handshakeG.enc ⟨Tls.HsType.clientHello, Tls.clientHelloG.enc ch⟩ =
      Tls.handshakeG.enc ⟨Tls.HsType.clientHello, Tls.clientHelloG.enc quicHello⟩ := same
  have lengths := congrArg List.length same'
  simp only [Tls.handshakeG, Tls.u8, List.length_append, List.length_singleton,
    Tls.length_be] at lengths
  have short : (Tls.clientHelloG.enc ch).length < 2 ^ 24 := by
    have := quicHello_short
    omega
  have body := (Tls.handshakeG_prefixFree ⟨Tls.HsType.clientHello, _⟩ ⟨Tls.HsType.clientHello, _⟩
    [] [] short quicHello_short (by simpa using same')).1
  simp only [Tls.Handshake.mk.injEq, true_and] at body
  exact Tls.clientHelloG_inj syn quicHello_syn body

theorem serverHello_suite :
    certCrypto.suite serverHello.cipherSuite = some { info with hash := .sha256 } := by
  simp +decide [serverHello, certCrypto, crypto, info, Tls.suiteHash, Tls.Suite.aes128GcmSha256]

theorem serverHello_notRetry : serverHello.random ≠ retryCodec.retryRandom := by
  simp +decide [serverHello, retryCodec, codec]

theorem quicHello_noPsk : earlyPsk retryCodec certQuicConfig quicHello = none := by
  simp +decide [earlyPsk, selectedIdentity, findExt, quicHello, clientHello, Tls.ClientHello.exts]

theorem clientState2_handshake :
    clientState2.serverHandshakeSecret =
        (installHandshake retryCodec certCrypto certQuicConfig clientState1 serverHello).serverHandshakeSecret ∧
      clientState2.clientHandshakeSecret =
        (installHandshake retryCodec certCrypto certQuicConfig clientState1 serverHello).clientHandshakeSecret := by
  have p1 : clientState1.phase = .answerHello := by simp [clientState1, commitMessage]
  simp [clientState2, commitMessage, applyMessage, append, serverHello_notRetry, p1]

theorem clientState2_secrets :
    clientState2.serverHandshakeSecret ≠ [] ∧ clientState2.clientHandshakeSecret ≠ [] := by
  obtain ⟨c, s⟩ := installHandshake_secrets retryCodec certCrypto certQuicConfig clientState1 serverHello
    { info with hash := .sha256 } serverHello_suite
  rw [clientState2_handshake.1, clientState2_handshake.2, c, s]
  exact ⟨derive_ne certRecords _ _ _ _, derive_ne certRecords _ _ _ _⟩

theorem serverHello_encodable : retryCodec.encodable (.serverHello serverHello) :=
  ⟨serverHello_syn, serverHello_short⟩

/-- The client's checks of the example ServerHello hold after `quicHello`. -/
theorem clientTookChecks :
    Good (handshakeChecks retryCodec certCrypto certQuicConfig clientState1 .server
      (.serverHello serverHello)) := by
  simp only [clientState1, clientState0, commitMessage, applyMessage, installEarly,
    quicHello_noPsk, append]
  simp +decide [shared, start, handshakeChecks, messageChecks, goodCons, goodNil,
    commonHelloChecks, ServerChecks, certQuicConfig, quicConfig, config, serverHello, quicHello,
    clientHello, helloOf, Tls.ClientHello.exts, Tls.ServerHello.exts, retryCodec, codec,
    retryExtension, extension, findExt, Has, ExtIs, extChecks, extTypes, placements, interpreted,
    Responses, nextPhase, selectedIndex, selectedShare, selectedPsk, offered, grouped, certCrypto,
    crypto, info, Tls.suiteHash, Tls.HashAlg.length, quicChecks, Tls.QuicExt]
  refine ⟨⟨[⟨29, publicValue 29⟩], ?_, ⟨29, publicValue 29⟩, List.mem_singleton_self _, rfl⟩,
    ⟨[29], ?_, List.mem_singleton_self _⟩, publicValid⟩
  · rfl
  · rfl

theorem clientState1_running : clientState1.failed = false := by
  rw [clientState1, commit_failed]
  rfl

/-- The client walk as a service. -/
def clientService : QuicTlsService retryCodec where
  k := certCrypto
  cfg := certQuicConfig
  states := clientStates
  events := clientEvents
  walk := by
    refine ⟨rfl, fun i e h => ?_⟩
    match i, h with
    | 0, h =>
      simp only [clientEvents, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.sent rfl (by simp [nextPhase, clientState0, shared, start,
        certQuicConfig, quicConfig, config]) certSendChecks.1 certSendChecks.2 quicEncodable
        (by simp [stateLevel, messageLevel])
        (by simpa [Tls.Body.enc] using quicHello_short)⟩
    | 1, h =>
      simp only [clientEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.took clientState1_running
        (by simp +decide [nextPhase, clientState1, commitMessage, certQuicConfig, quicConfig,
          config, Side.peer, serverHello, retryCodec, codec])
        clientTookChecks serverHello_encodable (by simp [stateLevel, messageLevel])⟩
    | 2, h =>
      simp only [clientEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.secret (by simp [levelSecret, clientState2_secrets.1])⟩
    | 3, h =>
      simp only [clientEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.secret (by simp [levelSecret, clientState2_secrets.2])⟩
    | i + 4, h => simp [clientEvents] at h
  fresh := ⟨clientState0, rfl, .share .start (Step.share start 29 rfl (Or.inl rfl) (by decide)),
    by decide⟩
  completed := false
  keysFirst := by
    intro i level m ne
    constructor <;> intro h <;>
      rcases i with _ | _ | _ | _ | i <;> simp [clientEvents] at h <;> exact absurd h.1.symm ne
  handshakeFirst := by
    intro j fromClient ap h
    rcases j with _ | _ | _ | _ | j <;> simp [clientEvents] at h
  secretOnce := by
    intro i j level fromClient s s' hi hj
    rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j <;>
      simp [clientEvents] at hi hj <;> simp_all
  zeroRtt := false
  ticketEarlyData := by
    intro l b t mem encoded _
    simp only [eventsSent, clientEvents, List.filterMap_cons, List.filterMap_nil,
      List.mem_singleton, Prod.mk.injEq] at mem
    obtain ⟨rfl, rfl⟩ := mem
    have first := congrArg List.head? encoded
    simp [Codec.encode, Tls.handshakeG, Tls.u8, Tls.Body.msgType, Tls.HsType.clientHello,
      Tls.HsType.newSessionTicket] at first
  noEarlyKeys := by
    intro _ c mem
    simp only [clientStates, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;>
      simp [clientState0, clientState1, clientState2, shared, start, commitMessage, applyMessage,
        installEarly, quicHello_noPsk, serverHello_notRetry, serverHello_suite, installHandshake, append]
  noCompatibility := by
    intro l b ch mem encoded syn
    simp only [eventsSent, clientEvents, List.filterMap_cons, List.filterMap_nil,
      List.mem_singleton, Prod.mk.injEq] at mem
    obtain ⟨rfl, rfl⟩ := mem
    rw [quicHello_unique syn encoded.symm]
    rfl
  noPostHandshakeAuth := by
    intro level b cr mem encoded
    simp only [eventsSent, clientEvents, List.filterMap_cons, List.filterMap_nil,
      List.mem_singleton, Prod.mk.injEq] at mem
    obtain ⟨rfl, rfl⟩ := mem
    have first := congrArg List.head? encoded
    simp [Codec.encode, Tls.handshakeG, Tls.u8, Tls.Body.msgType, Tls.HsType.clientHello,
      Tls.HsType.certificateRequest] at first
  transportParameters := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l b ch mem encoded syn
      simp only [eventsSent, clientEvents, List.filterMap_cons, List.filterMap_nil,
        List.mem_singleton, Prod.mk.injEq] at mem
      obtain ⟨rfl, rfl⟩ := mem
      rw [quicHello_unique syn encoded.symm]
      simp +decide [quicHello, clientHello, Tls.ClientHello.exts, Has, findExt,
        transportParametersType]
    · intro l b ee mem encoded _
      simp only [eventsSent, clientEvents, List.filterMap_cons, List.filterMap_nil,
        List.mem_singleton, Prod.mk.injEq] at mem
      obtain ⟨rfl, rfl⟩ := mem
      have first := congrArg List.head? encoded
      simp [Codec.encode, Tls.handshakeG, Tls.u8, Tls.Body.msgType, Tls.HsType.clientHello,
        Tls.HsType.encryptedExtensions] at first
    · intro l ch mem _ _
      simp only [eventsReceived, clientEvents, List.filterMap_cons, List.filterMap_nil,
        List.mem_singleton, Prod.mk.injEq] at mem
      have first := congrArg List.head? mem.2
      simp [Codec.encode, Tls.handshakeG, Tls.u8, Tls.Body.msgType, Tls.HsType.clientHello,
        Tls.HsType.serverHello] at first
    · intro l ee mem _ _
      simp only [eventsReceived, clientEvents, List.filterMap_cons, List.filterMap_nil,
        List.mem_singleton, Prod.mk.injEq] at mem
      have first := congrArg List.head? mem.2
      simp [Codec.encode, Tls.handshakeG, Tls.u8, Tls.Body.msgType, Tls.HsType.encryptedExtensions,
        Tls.HsType.serverHello] at first
  complete := by
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro c mem
    simp only [clientStates, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;>
      simp [clientState0, clientState1, clientState2, shared, start, commitMessage, applyMessage,
        installEarly, quicHello_noPsk, serverHello_notRetry, serverHello_suite, installHandshake, append]

#print axioms clientService

/-- The service's obligations are not vacuous: it hands QUIC `quicHello`
at Initial, takes the ServerHello at Initial, and reports both handshake
secrets in order. -/
theorem service_nonvacuous :
    clientService.sent = [(Level.initial, retryCodec.encode (.clientHello quicHello))] ∧
      clientService.received = [(Level.initial, retryCodec.encode (.serverHello serverHello))] ∧
      clientService.secrets.length = 2 := by
  simp [clientService, QuicTlsService.sent, QuicTlsService.received, QuicTlsService.secrets,
    eventsSent, eventsReceived, eventsSecrets, clientEvents]

/-- The two handshake secrets, server's first, then client's. -/
theorem service_secrets :
    clientService.secrets[0]? = some (.handshake, false, clientState2.serverHandshakeSecret) ∧
      clientService.secrets[1]? = some (.handshake, true, clientState2.clientHandshakeSecret) := by
  simp [clientService, QuicTlsService.secrets, eventsSecrets, clientEvents]

/-- RFC 9001 section 4.1.3: the ServerHello was taken at Initial in a state
whose level for it is Initial. -/
theorem clientService_level :
    ∃ c, clientService.states[1]? = some c ∧ stateLevel c (.serverHello serverHello) = some .initial :=
  clientService.walk_level_took (i := 1) (by simp [clientService, clientEvents])

#print axioms service_nonvacuous
#print axioms service_secrets
#print axioms clientService_level

/-! ## A server walk that issues a ticket (RFC 9001 section 4.6.1) -/

/-- A PSK-only ClientHello over QUIC: supported_versions, psk_key_exchange_modes,
quic_transport_parameters, and the offered PSK last, with the binder the
example's crypto services compute. -/
def pskQuicHello : ClientHello :=
  ⟨0x0303, List.replicate 32 0, [], [0x1301], [0], some [
    ⟨43, [2, 3, 4]⟩, ⟨45, [1, 0]⟩, ⟨57, quicParams⟩, ⟨41, offeredBytes⟩]⟩

/-- The example PSK server (`pskConfig`, with the external PSK) over QUIC.
It keeps ticket material for two hours, so its tickets may carry a lifetime
of 7200 seconds (RFC 8446 section 4.6.1). -/
def quicPskConfig : Config :=
  { pskConfig with transport := .quic, quicCapable := true, ticketMaterialLifetime := 7200000 }

/-- The server's EncryptedExtensions over QUIC. -/
def serverEE : List Extension := [⟨57, serverParams⟩]

/-- The server's Finished verify_data: under the example's crypto services
every HMAC is 32 zero octets. -/
def serverFin : Bytes := List.replicate 32 0

def serverState0 : State := { nowMs := quicPskConfig.startTimeMs }

def serverState1 : State :=
  commitMessage ticketCodec crypto quicPskConfig serverState0 .client (.clientHello pskQuicHello)
    .answerHello

def serverState2 : State :=
  commitMessage ticketCodec crypto quicPskConfig serverState1 .server (.serverHello pskReply)
    .encryptedExtensions

def serverState3 : State :=
  commitMessage ticketCodec crypto quicPskConfig serverState2 .server (.encryptedExtensions serverEE)
    .serverAuth

def serverState4 : State :=
  commitMessage ticketCodec crypto quicPskConfig serverState3 .server (.finished serverFin)
    .clientStart

def serverState5 (t : NewSessionTicket) : State :=
  commitMessage ticketCodec crypto quicPskConfig serverState4 .server (.newSessionTicket t)
    serverState4.phase

def serverEvents (t : NewSessionTicket) : List QuicEvent :=
  [QuicEvent.took .initial (.clientHello pskQuicHello),
   QuicEvent.sent .initial (.serverHello pskReply),
   QuicEvent.secret .handshake false serverState2.serverHandshakeSecret,
   QuicEvent.sent .handshake (.encryptedExtensions serverEE),
   QuicEvent.sent .handshake (.finished serverFin),
   QuicEvent.secret .oneRtt false serverState4.serverApplicationSecret,
   QuicEvent.sent .oneRtt (.newSessionTicket t)]

def serverStates (t : NewSessionTicket) : List State :=
  [serverState0, serverState1, serverState2, serverState2, serverState3, serverState4,
   serverState4, serverState5 t]

theorem pskReply_notRetry : pskReply.random ≠ ticketCodec.retryRandom := by
  simp +decide [pskReply, ticketCodec, pskCodec, retryCodec, codec]

theorem pskReply_suite : crypto.suite pskReply.cipherSuite = some { info with hash := .sha256 } := by
  simp +decide [pskReply, crypto, info, Tls.suiteHash, Tls.Suite.aes128GcmSha256]

theorem pskReply_selected : selectedIndex ticketCodec pskReply = some 0 := by
  simp +decide [selectedIndex, findExt, pskReply, ticketCodec, ticketExtension]

theorem serverPhases :
    serverState1.phase = .answerHello ∧ serverState2.phase = .encryptedExtensions ∧
      serverState3.phase = .serverAuth ∧ serverState4.phase = .clientStart := by
  simp [serverState1, serverState2, serverState3, serverState4, commitMessage]

theorem pskQuicHello_encodable : ticketCodec.encodable (.clientHello pskQuicHello) := by
  simp +decide [Codec.encodable, Tls.Body.syn, Tls.clientHelloG, Tls.extsG, Tls.listVec,
    Tls.extensionG, Tls.Bound.Holds, Tls.vec, pskQuicHello, offeredBytes, quicParams]

section ServerChecks

attribute [local simp] pskCodec pskExtension pskConfig externalPsk offered offeredBytes
  ticketCodec ticketExtension pskReply quicPskConfig pskQuicHello quicParams serverEE serverParams
  serverFin
attribute [local simp] crypto info Tls.ClientHello.exts Tls.ServerHello.exts retryCodec
  retryExtension extension findExt Has ExtIs grouped modes helloOf Tls.HashAlg.length
  Tls.suiteHash Side.peer
attribute [local simp] placeVersions placeGroups placeSchemes placeShares placeCertificateTypes
  placeVersion placeShare placeCertificateType placeOffered placeModes placeSelected
attribute [local simp] goodNil goodCons handshakeChecks messageChecks quicChecks Tls.QuicExt
  helloChecks commonHelloChecks ServerChecks extChecks extTypes placements interpreted Responses
  nextPhase SenderChecks selectedIndex selectedShare selectedPsk selectedIdentity SelectedBinder

/-- The server's checks of `pskQuicHello` hold in its fresh state. -/
theorem serverTookChecks :
    Good (handshakeChecks ticketCodec crypto quicPskConfig serverState0 .client
      (.clientHello pskQuicHello)) := by
  simp +decide [serverState0, serverConfig, config]

theorem serverState1Is : serverState1.failed = false ∧ serverState1.phase = .answerHello ∧
    serverState1.hello = some pskQuicHello ∧ serverState1.firstHello = some pskQuicHello ∧
    serverState1.retry = none ∧ serverState1.localShares = [] ∧ serverState1.nowMs = 0 ∧
    serverState1.earlyRead = none ∧ serverState1.earlyWrite = none ∧
    serverState1.clientFinished = false := by
  simp +decide [serverState1, serverState0, commitMessage, applyMessage, installEarly, earlyPsk,
    serverConfig, config, append, pskByIdentity]

/-- The server's checks and sender rules hold for `pskReply`: the PSK it
selects is configured and the binder is the one the example's services
compute. -/
theorem serverReplyChecks :
    Good (handshakeChecks ticketCodec crypto quicPskConfig serverState1 .server
      (.serverHello pskReply)) ∧
    SenderChecks ticketCodec crypto quicPskConfig serverState1.nowMs serverState1 .server
      (.serverHello pskReply) := by
  obtain ⟨_, _, hello, first, retry, shares, now, _⟩ := serverState1Is
  have b43 := pskReply_bodies.1
  have b41 := pskReply_bodies.2
  simp +decide [hello, first, retry, shares, now, serverConfig, config, SentServerHello,
    pskByIdentity, binder, binderTranscript, finished]
  exact ⟨b43, b41⟩

theorem serverState2Is : serverState2.failed = false ∧ serverState2.phase = .encryptedExtensions ∧
    serverState2.hello = some pskQuicHello ∧ serverState2.selectedPsk = some 0 ∧
    serverState2.hash = .sha256 ∧ serverState2.nowMs = 0 ∧ serverState2.earlyRead = none ∧
    serverState2.earlyWrite = none ∧ serverState2.clientFinished = false ∧
    serverState2.initialRequest = none ∧ serverState2.ticketNonces = [] := by
  obtain ⟨failed, _, hello, first, retry, shares, now, early, early', _⟩ := serverState1Is
  simp +decide [serverState2, serverState1, serverState0, commitMessage, applyMessage,
    installHandshake, installEarly, earlyPsk, append, failed, hello, first, retry, shares, now,
    early, early', serverConfig, config, pskByIdentity]

theorem serverEEChecks :
    Good (handshakeChecks ticketCodec crypto quicPskConfig serverState2 .server
      (.encryptedExtensions serverEE)) ∧
    SenderChecks ticketCodec crypto quicPskConfig serverState2.nowMs serverState2 .server
      (.encryptedExtensions serverEE) := by
  obtain ⟨_, phase, hello, _⟩ := serverState2Is
  simp +decide [eeChecks, phase, hello, serverConfig, config]

theorem serverState3Is : serverState3.failed = false ∧ serverState3.phase = .serverAuth ∧
    serverState3.selectedPsk = some 0 ∧ serverState3.hash = .sha256 ∧
    serverState3.earlyRead = none ∧ serverState3.earlyWrite = none ∧
    serverState3.clientFinished = false ∧ serverState3.initialRequest = none ∧
    serverState3.ticketNonces = [] ∧ serverState3.nowMs = 0 := by
  obtain ⟨failed, phase, _, psk, hash, now, early, early', client, req, nonces⟩ := serverState2Is
  simp +decide [serverState3, commitMessage, applyMessage, append, failed, phase, psk, hash, early,
    early', client, req, nonces, now]

theorem serverFinChecks :
    Good (handshakeChecks ticketCodec crypto quicPskConfig serverState3 .server
      (.finished serverFin)) := by
  obtain ⟨_, phase, psk, hash, _⟩ := serverState3Is
  simp +decide [phase, psk, hash, finished]

end ServerChecks

theorem serverState2_secret : serverState2.serverHandshakeSecret ≠ [] := by
  have eq : serverState2.serverHandshakeSecret =
      (installHandshake ticketCodec crypto quicPskConfig serverState1 pskReply).serverHandshakeSecret := by
    simp [serverState2, commitMessage, applyMessage, append, pskReply_notRetry, serverPhases.1]
  obtain ⟨_, s⟩ := installHandshake_secrets ticketCodec crypto quicPskConfig serverState1 pskReply
    { info with hash := .sha256 } pskReply_suite
  rw [eq, s]
  exact derive_ne ticketSupported.records _ _ _ _

theorem serverState4Is : serverState4.failed = false ∧ serverState4.phase = .clientStart ∧
    serverState4.serverFinished = true ∧ serverState4.clientFinished = false ∧
    serverState4.initialRequest = none ∧ serverState4.serverApplicationSecret ≠ [] ∧
    serverState4.ticketNonces = [] ∧ serverState4.nowMs = 0 := by
  obtain ⟨failed, phase, _, hash, _, _, client, req, nonces, now⟩ := serverState3Is
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [serverState4, commitMessage, applyMessage, phase, installApplication, setTraffic, append,
      failed, client, req, nonces, now, hash, quicPskConfig, pskConfig, serverConfig, config,
      derive_ne ticketSupported.records]

section TicketChecks

attribute [local simp] pskCodec pskExtension pskConfig externalPsk offered offeredBytes
  ticketCodec ticketExtension pskReply quicPskConfig pskQuicHello quicParams serverEE serverParams
  serverFin
attribute [local simp] crypto info Tls.ClientHello.exts Tls.ServerHello.exts retryCodec
  retryExtension extension findExt Has ExtIs grouped modes helloOf Tls.HashAlg.length
  Tls.suiteHash Side.peer
attribute [local simp] placeVersions placeGroups placeSchemes placeShares placeCertificateTypes
  placeVersion placeShare placeCertificateType placeOffered placeModes placeSelected
attribute [local simp] goodNil goodCons handshakeChecks messageChecks quicChecks Tls.QuicExt
  helloChecks commonHelloChecks ServerChecks extChecks extTypes placements interpreted Responses
  nextPhase SenderChecks selectedIndex selectedShare selectedPsk selectedIdentity SelectedBinder

/-- RFC 8446 section 4.2.10 with RFC 9001 section 4.6.1: the sentinel
early_data body is a valid NewSessionTicket body. -/
theorem sentinelBody : Tls.ExtBodyValid .nst 42 [0xff, 0xff, 0xff, 0xff] := by
  unfold Tls.ExtBodyValid
  repeat (first | exact Or.inl ⟨rfl, rfl, 0xffffffff, sentinelParses⟩ | apply Or.inr)

/-- The server's checks and sender rules hold for both example tickets. -/
theorem serverTicketChecks (t : NewSessionTicket) (h : t = plainTicket ∨ t = sentinelTicket) :
    Good (handshakeChecks ticketCodec crypto quicPskConfig serverState4 .server
      (.newSessionTicket t)) ∧
    SenderChecks ticketCodec crypto quicPskConfig serverState4.nowMs serverState4 .server
      (.newSessionTicket t) := by
  obtain ⟨_, phase, fin, client, req, _, nonces, now⟩ := serverState4Is
  rcases h with rfl | rfl <;>
    simp +decide [phase, fin, client, req, nonces, now, plainTicket, sentinelTicket, sentinelBody]

end TicketChecks

theorem serverEnc_short (t : NewSessionTicket) (short : (Tls.newSessionTicketG.enc t).length < 2 ^ 24) :
    ∀ m ∈ [Tls.Body.serverHello pskReply, .encryptedExtensions serverEE, .finished serverFin,
      .newSessionTicket t], m.enc.length < 2 ^ 24 := by
  intro m mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · simp [Tls.Body.enc, Tls.serverHelloG, pskReply, Tls.u16, Tls.u8, Tls.vec, Tls.be, Tls.lenWidth,
      Tls.extsG, Tls.listVec, Tls.extensionG]
  · simp [Tls.Body.enc, Tls.encryptedExtensionsG, serverEE, serverParams, Tls.vec, Tls.be,
      Tls.lenWidth, Tls.extsG, Tls.listVec, Tls.extensionG, Tls.u16]
  · simp [Tls.Body.enc, serverFin]
  · exact short

theorem serverEE_encodable : ticketCodec.encodable (.encryptedExtensions serverEE) := by
  simp +decide [Codec.encodable, Tls.Body.syn, Tls.encryptedExtensionsG, Tls.extsG, Tls.listVec,
    Tls.Bound.Holds, Tls.vec, Tls.extensionG, serverEE, serverParams]

theorem serverFin_encodable : ticketCodec.encodable (.finished serverFin) := by
  simp +decide [Codec.encodable, Tls.Body.syn, Tls.finishedG, serverFin, Tls.HashAlg.length]

theorem serverSent (t : NewSessionTicket) {l : Level} {bytes : Bytes}
    (mem : (l, bytes) ∈ eventsSent ticketCodec (serverEvents t)) :
    ∃ m ∈ [Tls.Body.serverHello pskReply, .encryptedExtensions serverEE, .finished serverFin,
      .newSessionTicket t], bytes = ticketCodec.encode m := by
  simp only [eventsSent, serverEvents, List.filterMap_cons, List.filterMap_nil, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

/-- A server over QUIC that took `pskQuicHello`, answered with a PSK-only
ServerHello, sent its EncryptedExtensions and Finished, and issued the
ticket `t` (one of the two example tickets), for a mode with (`zero`) or
without 0-RTT. -/
def ticketService (zero : Bool) (t : NewSessionTicket) (which : t = plainTicket ∨ t = sentinelTicket)
    (ok : TicketEarlyDataOk zero t) : QuicTlsService ticketCodec where
  k := crypto
  cfg := quicPskConfig
  states := serverStates t
  events := serverEvents t
  walk := by
    obtain ⟨p1, p2, p3, p4⟩ := serverPhases
    obtain ⟨f4, _, fin, _, req, app, _⟩ := serverState4Is
    have syn := ticket_syn t which
    have short := ticket_short t which
    refine ⟨rfl, fun i e h => ?_⟩
    match i, h with
    | 0, h =>
      simp only [serverEvents, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.took rfl (by simp [nextPhase, serverState0, Side.peer,
        quicPskConfig, pskConfig, serverConfig, config]) serverTookChecks pskQuicHello_encodable
        (by simp [stateLevel, messageLevel])⟩
    | 1, h =>
      simp only [serverEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.sent serverState1Is.1 (by simp [nextPhase, p1,
        pskReply_notRetry, quicPskConfig, pskConfig, serverConfig, config]) serverReplyChecks.1
        serverReplyChecks.2 pskReply_encodable (by simp [stateLevel, messageLevel])
        (serverEnc_short t short _ (by simp))⟩
    | 2, h =>
      simp only [serverEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.secret (by simp [levelSecret, serverState2_secret])⟩
    | 3, h =>
      simp only [serverEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.sent serverState2Is.1 (by simp [nextPhase, p2,
        quicPskConfig, pskConfig, serverConfig, config]) serverEEChecks.1 serverEEChecks.2
        serverEE_encodable (by simp [stateLevel, messageLevel])
        (serverEnc_short t short _ (by simp))⟩
    | 4, h =>
      simp only [serverEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.sent serverState3Is.1 (by simp [nextPhase, p3,
        serverState3Is.2.2.1, quicPskConfig, pskConfig, serverConfig, config]) serverFinChecks
        trivial serverFin_encodable (by simp [stateLevel, messageLevel, p3])
        (serverEnc_short t short _ (by simp))⟩
    | 5, h =>
      simp only [serverEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.secret (by simp [levelSecret, app])⟩
    | 6, h =>
      simp only [serverEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.sent f4 (by simp [nextPhase, p4, fin, req, quicPskConfig,
        pskConfig, serverConfig, config]) (serverTicketChecks t which).1
        (serverTicketChecks t which).2 ⟨syn, short⟩ (by simp [stateLevel, messageLevel])
        (serverEnc_short t short _ (by simp))⟩
    | i + 7, h => simp [serverEvents] at h
  fresh := ⟨serverState0, rfl, .start, by decide⟩
  completed := false
  keysFirst := by
    intro i level m ne
    constructor <;> intro hm
    · rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp [serverEvents] at hm
      · exact absurd hm.1.symm ne
      · exact ⟨2, serverState2.serverHandshakeSecret, by omega, by obtain ⟨rfl, _⟩ := hm; simp [serverEvents, quicPskConfig,
          pskConfig, serverConfig, config]⟩
      · exact ⟨2, serverState2.serverHandshakeSecret, by omega, by obtain ⟨rfl, _⟩ := hm; simp [serverEvents, quicPskConfig,
          pskConfig, serverConfig, config]⟩
      · exact ⟨5, serverState4.serverApplicationSecret, by omega, by obtain ⟨rfl, _⟩ := hm; simp [serverEvents, quicPskConfig,
          pskConfig, serverConfig, config]⟩
    · rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp [serverEvents] at hm
      exact absurd hm.1.symm ne
  handshakeFirst := by
    intro j fromClient ap hj
    rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> simp [serverEvents] at hj
    obtain ⟨rfl, _⟩ := hj
    exact ⟨2, serverState2.serverHandshakeSecret, by omega, by simp [serverEvents]⟩
  secretOnce := by
    intro i j level fromClient s s' hi hj
    rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | _ | _ | _ | j <;>
      simp [serverEvents] at hi hj <;>
      first
      | omega
      | (obtain ⟨h1, _⟩ := hi; obtain ⟨h2, _⟩ := hj; rw [← h1] at h2; cases h2)
  zeroRtt := zero
  ticketEarlyData := by
    have syn := ticket_syn t which
    have short := ticket_short t which
    intro l b t' mem encoded syn'
    obtain ⟨m, mm, rfl⟩ := serverSent t mem
    have frame := encode_frame (serverEnc_short t short m mm) encoded.symm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mm
    rcases mm with rfl | rfl | rfl | rfl <;>
      simp [Tls.Body.msgType, Tls.HsType.serverHello, Tls.HsType.encryptedExtensions,
        Tls.HsType.finished, Tls.HsType.newSessionTicket] at frame
    rw [Tls.newSessionTicketG_inj syn' syn frame]
    exact ok
  noEarlyKeys := by
    intro _ c mem
    obtain ⟨_, _, _, _, _, _, _, e1, e1', _⟩ := serverState1Is
    obtain ⟨_, _, _, _, _, _, e2, e2', _⟩ := serverState2Is
    obtain ⟨_, p3, _, _, e3, e3', _⟩ := serverState3Is
    have e4 : serverState4.earlyWrite = none ∧ serverState4.earlyRead = none := by
      simp [serverState4, commitMessage, applyMessage, installApplication, setTraffic, append,
        p3, e3, e3', quicPskConfig, pskConfig, serverConfig, config]
    simp only [serverStates, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨e1', e1⟩
    · exact ⟨e2', e2⟩
    · exact ⟨e2', e2⟩
    · exact ⟨e3', e3⟩
    · exact e4
    · exact e4
    · by_cases room : serverState4.ticketNonces.length < quicPskConfig.ticketLimit <;>
        simp [serverState5, commitMessage, applyMessage, room, e4.1, e4.2]
  noCompatibility := by
    have short := ticket_short t which
    intro l b ch mem encoded _
    obtain ⟨m, mm, rfl⟩ := serverSent t mem
    have frame := encode_frame (serverEnc_short t short m mm) encoded.symm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mm
    rcases mm with rfl | rfl | rfl | rfl <;>
      simp [Tls.Body.msgType, Tls.HsType.serverHello, Tls.HsType.encryptedExtensions,
        Tls.HsType.finished, Tls.HsType.newSessionTicket, Tls.HsType.clientHello] at frame
  noPostHandshakeAuth := by
    have short := ticket_short t which
    intro level b cr mem encoded
    obtain ⟨m, mm, rfl⟩ := serverSent t mem
    have frame := encode_frame (serverEnc_short t short m mm) encoded.symm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mm
    rcases mm with rfl | rfl | rfl | rfl <;>
      simp [Tls.Body.msgType, Tls.HsType.serverHello, Tls.HsType.encryptedExtensions,
        Tls.HsType.finished, Tls.HsType.newSessionTicket, Tls.HsType.certificateRequest] at frame
  transportParameters := by
    have short := ticket_short t which
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l b ch mem encoded _
      obtain ⟨m, mm, rfl⟩ := serverSent t mem
      have frame := encode_frame (serverEnc_short t short m mm) encoded.symm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mm
      rcases mm with rfl | rfl | rfl | rfl <;>
        simp [Tls.Body.msgType, Tls.HsType.serverHello, Tls.HsType.encryptedExtensions,
          Tls.HsType.finished, Tls.HsType.newSessionTicket, Tls.HsType.clientHello] at frame
    · intro l b ee mem encoded eesyn
      obtain ⟨m, mm, rfl⟩ := serverSent t mem
      have frame := encode_frame (serverEnc_short t short m mm) encoded.symm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mm
      rcases mm with rfl | rfl | rfl | rfl <;>
        simp [Tls.Body.msgType, Tls.HsType.serverHello, Tls.HsType.encryptedExtensions,
          Tls.HsType.finished, Tls.HsType.newSessionTicket] at frame
      have serverSyn : Tls.encryptedExtensionsG.syn serverEE := by
        simp [Tls.encryptedExtensionsG, serverEE, serverParams, Tls.Bound.Holds, Tls.extsG,
          Tls.listVec, Tls.extensionG, Tls.vec, Tls.u16, Tls.be, Tls.lenWidth]
      have same := (Tls.extsG_prefixFree ee serverEE [] [] eesyn serverSyn
        (by simpa [Tls.Body.enc, Tls.encryptedExtensionsG] using frame)).1
      subst same
      simp +decide [serverEE, Has, findExt, transportParametersType]
    · intro l ch mem chsyn missing
      simp only [eventsReceived, serverEvents, List.filterMap_cons, List.filterMap_nil,
        List.mem_singleton, Prod.mk.injEq] at mem
      have frame := encode_frame (b' := .clientHello pskQuicHello) (by
        simp [Tls.Body.enc, Tls.clientHelloG, pskQuicHello, Tls.u16, Tls.vec, Tls.be, Tls.lenWidth,
          Tls.extsG, Tls.listVec, Tls.extensionG, quicParams, offeredBytes]) mem.2
      have hsyn : Tls.clientHelloG.syn pskQuicHello := by
        simp [Tls.clientHelloG, pskQuicHello, Tls.Bound.Holds, Tls.extsG, Tls.listVec,
          Tls.extensionG, Tls.vec, Tls.u16, Tls.be, Tls.lenWidth, quicParams, offeredBytes]
      rw [Tls.clientHelloG_inj chsyn hsyn frame.2] at missing
      exact absurd (by simp +decide [pskQuicHello, Has, findExt, transportParametersType]) missing
    · intro l ee mem _ _
      simp only [eventsReceived, serverEvents, List.filterMap_cons, List.filterMap_nil,
        List.mem_singleton, Prod.mk.injEq] at mem
      have frame := encode_frame (b' := .clientHello pskQuicHello) (by
        simp [Tls.Body.enc, Tls.clientHelloG, pskQuicHello, Tls.u16, Tls.vec, Tls.be, Tls.lenWidth,
          Tls.extsG, Tls.listVec, Tls.extensionG, quicParams, offeredBytes]) mem.2
      simp [Tls.Body.msgType, Tls.HsType.encryptedExtensions, Tls.HsType.clientHello] at frame
  complete := by
    obtain ⟨_, _, _, client4, _⟩ := serverState4Is
    have c1 := serverState1Is.2.2.2.2.2.2.2.2.2
    have c2 := serverState2Is.2.2.2.2.2.2.2.2.1
    have c3 := serverState3Is.2.2.2.2.2.2.1
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro c mem _
    simp only [serverStates, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [serverState0]
    · simp [c1]
    · simp [c2]
    · simp [c2]
    · simp [c3]
    · simp [client4]
    · simp [client4]
    · by_cases room : serverState4.ticketNonces.length < quicPskConfig.ticketLimit <;>
        simp [serverState5, commitMessage, applyMessage, room, client4]

/-- Witness 1: without 0-RTT, a ticket with no early_data. -/
def plainService : QuicTlsService ticketCodec :=
  ticketService false plainTicket (Or.inl rfl)
    ⟨fun _ => by simp [plainTicket, Has, findExt],
     fun _ ⟨_, found, _⟩ => by simp [plainTicket, Tls.findExt] at found⟩

/-- Witness 2: with 0-RTT, a ticket carrying early_data 0xffffffff. -/
def sentinelService : QuicTlsService ticketCodec :=
  ticketService true sentinelTicket (Or.inr rfl) ⟨fun h => (by cases h), fun _ h => sentinel_limit h⟩

theorem ticketServices_send :
    (Level.oneRtt, ticketCodec.encode (.newSessionTicket plainTicket)) ∈ plainService.sent ∧
      plainService.zeroRtt = false ∧
      (Level.oneRtt, ticketCodec.encode (.newSessionTicket sentinelTicket)) ∈ sentinelService.sent ∧
      sentinelService.zeroRtt = true := by
  simp [plainService, sentinelService, ticketService, QuicTlsService.sent, eventsSent, serverEvents]

#print axioms plainService
#print axioms sentinelService
#print axioms ticketServices_send


/-! ## A ClientHello without quic_transport_parameters (RFC 9001 section 8.2)

The QUIC PSK server refuses, from its fresh state, a ClientHello that
carries no quic_transport_parameters. When that is the hello's only fault
the alert is missing_extension (109); when the hello also lacks
supported_versions, the engine's first failing check is supported_versions
and the alert is protocol_version (70) (RFC 8446 section 4.2.1). Both are
services. -/

/-- A server walk that refuses one ClientHello's bytes at Initial. -/
def refusalService (ch : ClientHello) (a : UInt8)
    (refused : RefusedWith ticketCodec crypto quicPskConfig serverState0 .initial
      (ticketCodec.encode (.clientHello ch)) a) : QuicTlsService ticketCodec where
  k := crypto
  cfg := quicPskConfig
  states := [serverState0, erase serverState0]
  events := [.refused .initial (ticketCodec.encode (.clientHello ch)) a]
  walk := by
    refine ⟨rfl, fun i e h => ?_⟩
    match i, h with
    | 0, h =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.refused rfl refused⟩
    | i + 1, h => simp at h
  fresh := ⟨serverState0, rfl, .start, by decide⟩
  completed := false
  keysFirst := by
    intro i level m _
    constructor <;> intro h <;> rcases i with _ | i <;> simp at h
  handshakeFirst := by
    intro j _ _ h
    rcases j with _ | j <;> simp at h
  secretOnce := by
    intro i j _ _ _ _ hi
    rcases i with _ | i <;> simp at hi
  zeroRtt := false
  ticketEarlyData := by
    intro l b t mem
    simp [eventsSent] at mem
  noEarlyKeys := by
    intro _ c mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp [serverState0, erase]
  noCompatibility := by
    intro l b ch' mem
    simp [eventsSent] at mem
  noPostHandshakeAuth := by
    intro _ _ _ mem
    simp [eventsSent] at mem
  transportParameters := by
    refine ⟨fun _ _ _ mem => by simp [eventsSent] at mem,
      fun _ _ _ mem => by simp [eventsSent] at mem, ?_, ?_⟩
    · intro l ch' mem _ _
      simp only [eventsReceived, List.filterMap_cons, List.filterMap_nil, List.mem_singleton,
        Prod.mk.injEq] at mem
      obtain ⟨rfl, same⟩ := mem
      exact ⟨a, by simp [eventsRejects, same]⟩
    · intro l ee mem _ _
      simp only [eventsReceived, List.filterMap_cons, List.filterMap_nil, List.mem_singleton,
        Prod.mk.injEq] at mem
      have ty := encode_type_eq mem.2
      simp [Tls.Body.msgType, Tls.HsType.encryptedExtensions, Tls.HsType.clientHello] at ty
  complete := by
    simp [serverState0, erase]

/-- `pskQuicHello` without quic_transport_parameters: missing only 57. -/
def bareHello : ClientHello :=
  ⟨0x0303, List.replicate 32 0, [], [0x1301], [0], some [
    ⟨43, [2, 3, 4]⟩, ⟨45, [1, 0]⟩, ⟨41, offeredBytes⟩]⟩

/-- `bareHello` without supported_versions too: missing 43 and 57. -/
def versionlessHello : ClientHello :=
  ⟨0x0303, List.replicate 32 0, [], [0x1301], [0], some [⟨45, [1, 0]⟩, ⟨41, offeredBytes⟩]⟩

section BareChecks

attribute [local simp] pskCodec pskExtension pskConfig externalPsk offered offeredBytes
  ticketCodec ticketExtension quicPskConfig bareHello versionlessHello
attribute [local simp] crypto info Tls.ClientHello.exts retryCodec
  retryExtension extension findExt Has ExtIs grouped modes helloOf Tls.HashAlg.length
  Tls.suiteHash Side.peer
attribute [local simp] placeVersions placeGroups placeSchemes placeShares placeCertificateTypes
  placeVersion placeShare placeCertificateType placeOffered placeModes
attribute [local simp] goodNil goodCons handshakeChecks messageChecks quicChecks Tls.QuicExt
  helloChecks extChecks extTypes placements interpreted Responses nextPhase

/-- Missing only quic_transport_parameters: missing_extension (109), by
`missingTransport_fault`. -/
theorem bareHello_refused :
    RefusedWith ticketCodec crypto quicPskConfig serverState0 .initial
      (ticketCodec.encode (.clientHello bareHello)) 109 := by
  refine Or.inr ⟨.clientHello bareHello, rfl, Or.inr ⟨by simp [stateLevel, messageLevel], ?_⟩⟩
  apply missingTransport_fault rfl (by simp)
  simp +decide [serverState0, serverConfig, config]

/-- Missing supported_versions as well: the engine checks the hello first,
so the alert is protocol_version (70). -/
theorem versionlessHello_refused :
    RefusedWith ticketCodec crypto quicPskConfig serverState0 .initial
      (ticketCodec.encode (.clientHello versionlessHello)) 70 := by
  refine Or.inr ⟨.clientHello versionlessHello, rfl,
    Or.inr ⟨by simp [stateLevel, messageLevel], ?_⟩⟩
  simp +decide [fault, serverState0, serverConfig, config]

end BareChecks

/-- Witness 1: the ClientHello missing only quic_transport_parameters is
refused with missing_extension (109). -/
def bareService : QuicTlsService ticketCodec :=
  refusalService bareHello 109 bareHello_refused

/-- Witness 2: the ClientHello missing supported_versions too is refused,
with protocol_version (70). -/
def versionlessService : QuicTlsService ticketCodec :=
  refusalService versionlessHello 70 versionlessHello_refused

theorem bareServices_reject :
    eventsRejects bareService.events .initial (ticketCodec.encode (.clientHello bareHello)) =
        some 109 ∧
      eventsRejects versionlessService.events .initial
        (ticketCodec.encode (.clientHello versionlessHello)) = some 70 := by
  simp [bareService, versionlessService, refusalService, eventsRejects]

#print axioms bareService
#print axioms versionlessService
#print axioms bareServices_reject

/-! ## The client walk through both Finished messages (RFC 9001 sections 4.1.1 to 4.1.4)

The client walk above, continued: it takes the server's EncryptedExtensions
(with quic_transport_parameters), its Certificate (the X.509 server leaf,
which path validation authenticates), CertificateVerify and Finished at
Handshake, reports the server's 1-RTT secret, sends its own Finished at
Handshake, reports its 1-RTT secret, and reports the handshake complete.
Every message passes the engine's own checks: both Finished messages carry
the verify_data the engine computes. -/

/-- The client's Finished: the engine's verify_data (every HMAC of the
example's services is 32 zero octets). -/
def clientFin : Bytes := List.replicate 32 0

def clientState3 : State :=
  commitMessage retryCodec certCrypto certQuicConfig clientState2 .server
    (.encryptedExtensions quicEE) .serverAuth

def clientState4 : State :=
  commitMessage retryCodec certCrypto certQuicConfig clientState3 .server
    (.certificate quicCertificate) .serverVerify

def clientState5 : State :=
  commitMessage retryCodec certCrypto certQuicConfig clientState4 .server
    (.certificateVerify certVerify) .serverFinished

def clientState6 : State :=
  commitMessage retryCodec certCrypto certQuicConfig clientState5 .server (.finished serverFin)
    .clientStart

def clientState7 : State :=
  commitMessage retryCodec certCrypto certQuicConfig clientState6 .client (.finished clientFin)
    .connected

theorem serverHello_selected : selectedIndex retryCodec serverHello = none := by
  simp +decide [selectedIndex, findExt, serverHello]

theorem clientState2_is : clientState2.phase = .encryptedExtensions ∧
    clientState2.selectedPsk = none ∧ clientState2.earlyWrite = none ∧
    clientState2.earlyRead = none ∧ clientState2.initialRequest = none ∧
    clientState2.clientFinished = false ∧ clientState2.serverFinished = false ∧
    clientState2.failed = false ∧ clientState2.hash = .sha256 ∧
    clientState2.hello = some quicHello := by
  simp [clientState2, clientState1, clientState0, shared, start, commitMessage, applyMessage,
    installEarly, quicHello_noPsk, serverHello_notRetry, serverHello_suite, installHandshake, append,
    serverHello_selected]

theorem clientState3_is : clientState3.phase = .serverAuth ∧
    clientState3.selectedPsk = none ∧ clientState3.earlyWrite = none ∧
    clientState3.earlyRead = none ∧ clientState3.initialRequest = none ∧
    clientState3.earlyAccepted = false ∧
    clientState3.clientFinished = false ∧ clientState3.serverFinished = false ∧
    clientState3.failed = false ∧ clientState3.hash = .sha256 ∧
    clientState3.peerCertificateType = 0 ∧ clientState3.hello = some quicHello := by
  obtain ⟨phase, psk, ew, er, req, cf, sf, failed, hash, hello⟩ := clientState2_is
  simp +decide [clientState3, commitMessage, applyMessage, append, phase, psk, ew, er, req, cf, sf,
    failed, hash, hello, quicEE, Has, findExt, certQuicConfig, quicConfig, config]

theorem clientState4_is : clientState4.phase = .serverVerify ∧
    clientState4.earlyWrite = none ∧
    clientState4.earlyRead = none ∧ clientState4.initialRequest = none ∧
    clientState4.earlyAccepted = false ∧
    clientState4.clientFinished = false ∧ clientState4.serverFinished = false ∧
    clientState4.failed = false ∧ clientState4.hash = .sha256 ∧
    clientState4.peerCertificate = some quicCertificate ∧ clientState4.peerKey.isSome := by
  obtain ⟨phase, _, ew, er, req, ea, cf, sf, failed, hash, type0, _⟩ := clientState3_is
  have own : ¬ (Side.server = certQuicConfig.side) := by simp [certQuicConfig, quicConfig, config]
  have notConnected : ¬ (clientState3.phase = .connected) := by simp [phase]
  have key : clientState4.peerKey =
      certificateKey certCrypto certQuicConfig clientState3 .server quicCertificate := by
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
    simp [ew, er, req, ea, cf, sf, failed, hash, certQuicConfig, quicConfig, config,
      derive_ne certRecords]

theorem clientState7_is : clientState7.phase = .connected ∧
    clientState7.earlyWrite = none ∧ clientState7.earlyRead = none ∧
    clientState7.clientFinished = true ∧ clientState7.serverFinished = true ∧
    clientState7.clientApplicationSecret ≠ [] := by
  obtain ⟨phase, _, _, _, _, _, sf, _, ca, _⟩ := clientState6_is
  simp [clientState7, commitMessage, applyMessage, append, phase, sf, ca, setTraffic,
    certQuicConfig, quicConfig, config]

/-! ### The client's checks of the server's flight, and of its own Finished -/

theorem tookEEChecks :
    Good (handshakeChecks retryCodec certCrypto certQuicConfig clientState2 .server
      (.encryptedExtensions quicEE)) := by
  obtain ⟨phase, _, _, _, _, _, _, _, _, hello⟩ := clientState2_is
  simp +decide [handshakeChecks, messageChecks, eeChecks, nextPhase, phase, hello, helloOf, goodCons,
    goodNil, quicEE, serverParams, quicHello, clientHello, Tls.ClientHello.exts, extChecks, extTypes,
    placements, interpreted, Responses, retryCodec, codec, retryExtension, extension, findExt, Has,
    ExtIs, quicChecks, Tls.QuicExt, certQuicConfig, quicConfig, config]

theorem serverLeaf_syntax : certCrypto.certificateSyntax 0 serverLeafDer = true := by
  simp only [certCrypto, crypto, ↓reduceIte]
  simp [serverLeaf_x509v3]

theorem tookCertificateChecks :
    Good (handshakeChecks retryCodec certCrypto certQuicConfig clientState3 .server
      (.certificate quicCertificate)) := by
  obtain ⟨phase, psk, _, _, _, _, _, _, _, _, type0, _⟩ := clientState3_is
  have accepted := quicAccepted clientState3 type0
  have leafOk := serverLeaf_syntax
  simp only [handshakeChecks, messageChecks, certificateChecks, accepted]
  simp [goodCons, goodNil, nextPhase, phase, psk, quicCertificate, certificateType, type0,
    certQuicConfig, quicConfig, config, leafOk, extChecks, extTypes, Responses, ExtIs, findExt]

theorem tookVerifyChecks :
    Good (handshakeChecks retryCodec certCrypto certQuicConfig clientState4 .server
      (.certificateVerify certVerify)) := by
  obtain ⟨phase, _, _, _, _, _, _, _, _, cert, key⟩ := clientState4_is
  obtain ⟨key, hkey⟩ := Option.isSome_iff_exists.mp key
  simp [handshakeChecks, messageChecks, cvChecks, goodCons, goodNil, nextPhase, phase,
    authenticationCertificate, authenticationKey, cert, hkey, certVerify, quicCertificate,
    legacySignature, unallocatedSignature, certCrypto, crypto, certQuicConfig, quicConfig, config]

theorem tookFinishedChecks :
    Good (handshakeChecks retryCodec certCrypto certQuicConfig clientState5 .server
      (.finished serverFin)) := by
  obtain ⟨phase, _, _, _, _, _, _, _, hash⟩ := clientState5_is
  simp [handshakeChecks, messageChecks, goodCons, goodNil, nextPhase, phase, hash, finished,
    serverFin, certCrypto, crypto, Tls.HashAlg.length]

theorem sentFinishedChecks :
    Good (handshakeChecks retryCodec certCrypto certQuicConfig clientState6 .client
      (.finished clientFin)) := by
  obtain ⟨phase, _, _, req, ea, _, _, _, _, _, hash⟩ := clientState6_is
  simp [handshakeChecks, messageChecks, goodCons, goodNil, nextPhase, phase, req, ea, hash,
    finished, clientFin, certCrypto, crypto, Tls.HashAlg.length, certQuicConfig, quicConfig, config]

def handshakeEvents : List QuicEvent :=
  [QuicEvent.sent .initial (.clientHello quicHello), QuicEvent.took .initial (.serverHello serverHello),
   QuicEvent.secret .handshake false clientState2.serverHandshakeSecret,
   QuicEvent.secret .handshake true clientState2.clientHandshakeSecret,
   QuicEvent.took .handshake (.encryptedExtensions quicEE),
   QuicEvent.took .handshake (.certificate quicCertificate),
   QuicEvent.took .handshake (.certificateVerify certVerify),
   QuicEvent.took .handshake (.finished serverFin),
   QuicEvent.secret .oneRtt false clientState6.serverApplicationSecret,
   QuicEvent.sent .handshake (.finished clientFin),
   QuicEvent.secret .oneRtt true clientState7.clientApplicationSecret]

def handshakeStates : List State :=
  [clientState0, clientState1, clientState2, clientState2, clientState2, clientState3, clientState4,
   clientState5, clientState6, clientState6, clientState7, clientState7]

theorem quicEE_syn : Tls.encryptedExtensionsG.syn quicEE := by
  simp [Tls.encryptedExtensionsG, quicEE, serverParams, Tls.Bound.Holds, Tls.extsG,
    Tls.listVec, Tls.extensionG, Tls.vec, Tls.u16, Tls.be, Tls.lenWidth]

/-- The leaf's DER: a SEQUENCE of 136 content octets, with the two-octet long
length form (X.690 8.1.3.5). -/
theorem serverLeafDer_length : serverLeafDer.length = 139 := by
  have content : (X509Spec.Der.encodeAll [X509Spec.Path.Examples.serverLeaf.cert.tbsCertificate.der,
      X509Spec.Path.Examples.serverLeaf.cert.signatureAlgorithm.der,
      X509Spec.bitsDer X509Spec.Path.Examples.serverLeaf.cert.signatureValue]).length = 136 := by
    decide +kernel
  have octets : X509Spec.lengthOctets 136 = [0x81, 136] := by
    unfold X509Spec.lengthOctets
    rw [X509Spec.be256]
    simp
  change (X509Spec.tlv (X509Spec.tU 16) true (X509Spec.Der.encodeAll
    [X509Spec.Path.Examples.serverLeaf.cert.tbsCertificate.der,
      X509Spec.Path.Examples.serverLeaf.cert.signatureAlgorithm.der,
      X509Spec.bitsDer X509Spec.Path.Examples.serverLeaf.cert.signatureValue])).length = 139
  simp only [X509Spec.tlv, List.length_append, List.length_map, content, octets]
  rfl

theorem quicCertificate_syn : Tls.certificateG.syn quicCertificate := by
  simp [Tls.certificateG, quicCertificate, Tls.Bound.Holds, Tls.listVec, Tls.certificateEntryG,
    Tls.extsG, Tls.extensionG, Tls.vec, Tls.be, Tls.lenWidth, serverLeafDer_length]

theorem certVerify_syn : Tls.certificateVerifyG.syn certVerify := by
  simp [Tls.certificateVerifyG, certVerify, Tls.Bound.Holds]

/-- Every message the walk takes is well-formed and short. -/
theorem took_syn (m : Body) (mem : m ∈ [Tls.Body.serverHello serverHello, .encryptedExtensions quicEE,
    .certificate quicCertificate, .certificateVerify certVerify, .finished serverFin]) :
    (∃ h, Tls.Body.syn h m) ∧ m.enc.length < 2 ^ 24 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨.sha256, serverHello_syn⟩, serverHello_short⟩
  · refine ⟨⟨.sha256, quicEE_syn⟩, ?_⟩
    simp [Tls.Body.enc, Tls.encryptedExtensionsG, quicEE, serverParams, Tls.extsG, Tls.listVec,
      Tls.extensionG, Tls.vec, Tls.u16, Tls.be, Tls.lenWidth]
  · refine ⟨⟨.sha256, quicCertificate_syn⟩, ?_⟩
    simp [Tls.Body.enc, Tls.certificateG, quicCertificate, Tls.listVec, Tls.certificateEntryG,
      Tls.extsG, Tls.extensionG, Tls.vec, Tls.be, Tls.lenWidth, serverLeafDer_length]
  · refine ⟨⟨.sha256, certVerify_syn⟩, ?_⟩
    simp [Tls.Body.enc, Tls.certificateVerifyG, certVerify, Tls.u16, Tls.vec, Tls.be, Tls.lenWidth]
  · exact ⟨⟨.sha256, by simp [Tls.Body.syn, Tls.finishedG, serverFin, Tls.HashAlg.length]⟩,
      by simp [Tls.Body.enc, serverFin]⟩

theorem took_encodable (m : Body) (mem : m ∈ [Tls.Body.serverHello serverHello,
    .encryptedExtensions quicEE, .certificate quicCertificate, .certificateVerify certVerify,
    .finished serverFin]) : retryCodec.encodable m := by
  have short := (took_syn m mem).2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact ⟨serverHello_syn, short⟩
  · exact ⟨quicEE_syn, short⟩
  · exact ⟨quicCertificate_syn, short⟩
  · exact ⟨certVerify_syn, short⟩
  · exact ⟨trivial, short⟩

theorem clientFin_encodable : retryCodec.encodable (.finished clientFin) :=
  ⟨trivial, by simp [Tls.Body.enc, clientFin]⟩

/-- The client walk through both Finished messages, as a service. -/
def handshakeService : QuicTlsService retryCodec where
  k := certCrypto
  cfg := certQuicConfig
  states := handshakeStates
  events := handshakeEvents
  walk := by
    refine ⟨rfl, fun i e h => ?_⟩
    match i, h with
    | 0, h =>
      simp only [handshakeEvents, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.sent rfl (by simp [nextPhase, clientState0, shared, start,
        certQuicConfig, quicConfig, config]) certSendChecks.1 certSendChecks.2 quicEncodable
        (by simp [stateLevel, messageLevel])
        (by simpa [Tls.Body.enc] using quicHello_short)⟩
    | 1, h =>
      simp only [handshakeEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.took clientState1_running
        (by simp +decide [nextPhase, clientState1, commitMessage, certQuicConfig, quicConfig,
          config, Side.peer, serverHello, retryCodec, codec])
        clientTookChecks serverHello_encodable (by simp [stateLevel, messageLevel])⟩
    | 2, h =>
      simp only [handshakeEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.secret (by simp [levelSecret, clientState2_secrets.1])⟩
    | 3, h =>
      simp only [handshakeEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.secret (by simp [levelSecret, clientState2_secrets.2])⟩
    | 4, h =>
      simp only [handshakeEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.took clientState2_is.2.2.2.2.2.2.2.1
        (by simp [nextPhase, clientState2_is, certQuicConfig, quicConfig, config, Side.peer])
        tookEEChecks (took_encodable _ (by simp)) (by simp [stateLevel, messageLevel])⟩
    | 5, h =>
      simp only [handshakeEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.took clientState3_is.2.2.2.2.2.2.2.2.1
        (by simp [nextPhase, clientState3_is, certQuicConfig, quicConfig, config, Side.peer])
        tookCertificateChecks (took_encodable _ (by simp))
        (by simp [stateLevel, messageLevel, clientState3_is])⟩
    | 6, h =>
      simp only [handshakeEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.took clientState4_is.2.2.2.2.2.2.2.1
        (by simp [nextPhase, clientState4_is, certQuicConfig, quicConfig, config, Side.peer])
        tookVerifyChecks (took_encodable _ (by simp))
        (by simp [stateLevel, messageLevel, clientState4_is])⟩
    | 7, h =>
      simp only [handshakeEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.took clientState5_is.2.2.2.2.2.2.2.1
        (by simp [nextPhase, clientState5_is, certQuicConfig, quicConfig, config, Side.peer])
        tookFinishedChecks (took_encodable _ (by simp))
        (by simp [stateLevel, messageLevel, clientState5_is])⟩
    | 8, h =>
      simp only [handshakeEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.secret (by simp [levelSecret, clientState6_is.2.2.2.2.2.2.2.1])⟩
    | 9, h =>
      simp only [handshakeEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.sent clientState6_is.2.2.2.2.2.2.2.2.2.1
        (by simp [nextPhase, clientState6_is, certQuicConfig, quicConfig, config])
        sentFinishedChecks trivial clientFin_encodable
        (by simp [stateLevel, messageLevel, clientState6_is])
        (by simp [Tls.Body.enc, clientFin])⟩
    | 10, h =>
      simp only [handshakeEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.secret (by simp [levelSecret, clientState7_is.2.2.2.2.2])⟩
    | i + 11, h => simp [handshakeEvents] at h
  fresh := ⟨clientState0, rfl, .share .start (Step.share start 29 rfl (Or.inl rfl) (by decide)),
    by decide⟩
  completed := true
  keysFirst := by
    intro i level m ne
    constructor <;> intro h <;>
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      simp [handshakeEvents] at h
    · exact absurd h.1.symm ne
    · obtain ⟨rfl, -⟩ := h
      exact ⟨3, clientState2.clientHandshakeSecret, by omega, by simp [handshakeEvents, certQuicConfig,
        quicConfig, config]⟩
    · exact absurd h.1.symm ne
    all_goals
      obtain ⟨rfl, -⟩ := h
      exact ⟨2, clientState2.serverHandshakeSecret, by omega, by simp [handshakeEvents, certQuicConfig,
        quicConfig, config]⟩
  handshakeFirst := by
    intro j fromClient ap h
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp [handshakeEvents] at h
    · obtain ⟨rfl, -⟩ := h
      exact ⟨2, clientState2.serverHandshakeSecret, by omega, by simp [handshakeEvents]⟩
    · obtain ⟨rfl, -⟩ := h
      exact ⟨3, clientState2.clientHandshakeSecret, by omega, by simp [handshakeEvents]⟩
  secretOnce := by
    intro i j level fromClient s s' hi hj
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      simp [handshakeEvents] at hi <;>
      rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;>
      simp [handshakeEvents] at hj <;>
      first | (simp_all; done) | (obtain ⟨rfl, -⟩ := hi; obtain ⟨h1, -⟩ := hj; cases h1)
  zeroRtt := false
  ticketEarlyData := by
    intro l b t mem encoded _
    simp only [eventsSent, handshakeEvents, List.filterMap_cons, List.filterMap_nil,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      have ty := encode_type_eq encoded <;>
      simp [Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.finished,
        Tls.HsType.newSessionTicket] at ty
  noEarlyKeys := by
    intro _ c mem
    simp only [handshakeStates, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact ⟨clientState2_is.2.2.1, clientState2_is.2.2.2.1⟩
      | exact ⟨clientState3_is.2.2.1, clientState3_is.2.2.2.1⟩
      | exact ⟨clientState4_is.2.1, clientState4_is.2.2.1⟩
      | exact ⟨clientState5_is.2.1, clientState5_is.2.2.1⟩
      | exact ⟨clientState6_is.2.1, clientState6_is.2.2.1⟩
      | exact ⟨clientState7_is.2.1, clientState7_is.2.2.1⟩
      | simp [clientState0, clientState1, shared, start, commitMessage, applyMessage, installEarly,
          quicHello_noPsk, append]
  noCompatibility := by
    intro l b ch mem encoded syn
    simp only [eventsSent, handshakeEvents, List.filterMap_cons, List.filterMap_nil,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [quicHello_unique syn encoded.symm]
      rfl
    · have ty := encode_type_eq encoded
      simp [Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.finished] at ty
  noPostHandshakeAuth := by
    intro level b cr mem encoded
    simp only [eventsSent, handshakeEvents, List.filterMap_cons, List.filterMap_nil,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      have ty := encode_type_eq encoded <;>
      simp [Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.finished,
        Tls.HsType.certificateRequest] at ty
  transportParameters := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l b ch mem encoded syn
      simp only [eventsSent, handshakeEvents, List.filterMap_cons, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [quicHello_unique syn encoded.symm]
        simp +decide [quicHello, clientHello, Tls.ClientHello.exts, Has, findExt,
          transportParametersType]
      · have ty := encode_type_eq encoded
        simp [Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.finished] at ty
    · intro l b ee mem encoded _
      simp only [eventsSent, handshakeEvents, List.filterMap_cons, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        have ty := encode_type_eq encoded <;>
        simp [Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.finished,
          Tls.HsType.encryptedExtensions] at ty
    · intro l ch mem _ _
      simp only [eventsReceived, handshakeEvents, List.filterMap_cons, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
      rcases mem with ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, same⟩ <;>
        have ty := encode_type_eq same <;>
        simp [Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.serverHello,
          Tls.HsType.encryptedExtensions, Tls.HsType.certificate, Tls.HsType.certificateVerify,
          Tls.HsType.finished] at ty
    · intro l ee mem eesyn missing
      simp only [eventsReceived, handshakeEvents, List.filterMap_cons, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
      rcases mem with ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, same⟩
      · have ty := encode_type_eq same
        simp [Tls.Body.msgType, Tls.HsType.serverHello, Tls.HsType.encryptedExtensions] at ty
      · have := encode_inj (b := .encryptedExtensions ee) ⟨.sha256, eesyn⟩ (took_syn _ (by simp)).1
          (took_syn _ (by simp)).2 same
        simp only [Tls.Body.encryptedExtensions.injEq] at this
        subst this
        exact absurd (by simp +decide [quicEE, Has, findExt, transportParametersType]) missing
      all_goals
        have ty := encode_type_eq same
        simp [Tls.Body.msgType, Tls.HsType.encryptedExtensions, Tls.HsType.certificate,
          Tls.HsType.certificateVerify, Tls.HsType.finished] at ty
  complete := by
    simp only [true_iff]
    exact ⟨clientState7, by simp [handshakeStates], clientState7_is.2.2.2.2.1,
      clientState7_is.2.2.2.1⟩

#print axioms handshakeService

/-- The walk is not vacuous: it hands QUIC the ClientHello at Initial and
its Finished at Handshake, takes the server's flight at Initial and
Handshake, reports both handshake and both 1-RTT secrets, and reports the
handshake complete. -/
theorem handshakeService_nonvacuous :
    handshakeService.sent = [(Level.initial, retryCodec.encode (.clientHello quicHello)),
        (Level.handshake, retryCodec.encode (.finished clientFin))] ∧
      handshakeService.received = [(Level.initial, retryCodec.encode (.serverHello serverHello)),
        (Level.handshake, retryCodec.encode (.encryptedExtensions quicEE)),
        (Level.handshake, retryCodec.encode (.certificate quicCertificate)),
        (Level.handshake, retryCodec.encode (.certificateVerify certVerify)),
        (Level.handshake, retryCodec.encode (.finished serverFin))] ∧
      handshakeService.secrets = [(.handshake, false, clientState2.serverHandshakeSecret),
        (.handshake, true, clientState2.clientHandshakeSecret),
        (.oneRtt, false, clientState6.serverApplicationSecret),
        (.oneRtt, true, clientState7.clientApplicationSecret)] ∧
      handshakeService.completed = true := by
  simp [handshakeService, QuicTlsService.sent, QuicTlsService.received, QuicTlsService.secrets,
    eventsSent, eventsReceived, eventsSecrets, handshakeEvents]

/-- RFC 9001 section 4.1.3: both main-handshake Finished messages travel at
Handshake. -/
theorem handshakeService_finished_levels :
    (∃ c, handshakeService.states[7]? = some c ∧
      stateLevel c (.finished serverFin) = some .handshake) ∧
    (∃ c, handshakeService.states[9]? = some c ∧
      stateLevel c (.finished clientFin) = some .handshake) :=
  ⟨handshakeService.walk_level_took (i := 7) (by simp [handshakeService, handshakeEvents]),
   (handshakeService.walk_level_sent (i := 9) (by simp [handshakeService, handshakeEvents])).imp
     fun _ h => ⟨h.1, h.2.1⟩⟩

/-- RFC 8446 section 4.4.4 through the walk (`Walk.complete_authentic`): the
handshake is complete only because the client took the server's Finished at
Handshake with the engine's verify_data check holding. -/
theorem handshakeService_authentic :
    ∃ (i : Nat) (v : Bytes) (ci : State),
      handshakeService.events[i]? = some (QuicEvent.took .handshake (.finished v)) ∧
      handshakeService.states[i]? = some ci ∧ ci.phase ≠ .connected ∧
      Good (handshakeChecks retryCodec certCrypto certQuicConfig ci Side.server (.finished v)) :=
  Walk.complete_authentic handshakeService.walk rfl ⟨_, _, _, by decide, rfl⟩
    (c := clientState7) (by simp [handshakeService, handshakeStates])
    ⟨clientState7_is.2.2.2.2.1, clientState7_is.2.2.2.1⟩

#print axioms handshakeService_nonvacuous
#print axioms handshakeService_finished_levels
#print axioms handshakeService_authentic

/-! ## The negative example: a Finished with one flipped octet (RFC 8446 sections 4.4.4 and 6.2)

At the position where the walk took the server's Finished, the same message
with its last octet flipped has no `took` step, and TLS refuses its bytes
with decrypt_error (51): "Recipients of Finished messages MUST verify that
the contents are correct and if incorrect MUST terminate the connection
with a "decrypt_error" alert" (section 4.4.4). -/

/-- The server's Finished with its last octet flipped. -/
def badFin : Bytes := List.replicate 31 0 ++ [1]

/-- The walk cannot take it, at any level, from the state that waits for the
server's Finished. -/
theorem badFinished_not_taken (level : Level) (d : State) :
    ¬ EventStep retryCodec certCrypto certQuicConfig clientState5 (.took level (.finished badFin)) d := by
  obtain ⟨_, _, _, _, _, _, _, _, hash⟩ := clientState5_is
  intro step
  cases step with
  | took _ _ checked _ _ =>
    simp only [handshakeChecks, messageChecks, List.singleton_append, goodCons, goodNil] at checked
    obtain ⟨_, _, wrong, _⟩ := checked
    simp [finished, hash, certCrypto, crypto, Tls.HashAlg.length, badFin] at wrong

/-- TLS refuses its bytes at Handshake with decrypt_error (51). -/
theorem badFinished_refused :
    RefusedWith retryCodec certCrypto certQuicConfig clientState5 .handshake
      (retryCodec.encode (.finished badFin)) 51 := by
  obtain ⟨phase, _, _, _, _, _, _, _, hash⟩ := clientState5_is
  refine Or.inr ⟨.finished badFin, rfl, Or.inr ⟨by simp [stateLevel, messageLevel, phase], ?_⟩⟩
  simp [handshakeChecks, messageChecks, fault, nextPhase, phase, hash, finished, certCrypto, crypto,
    Tls.HashAlg.length, badFin, certQuicConfig, quicConfig, config, Side.peer]

/-- The refusal is a step of the walk: QUIC delivers the bad Finished at
Handshake where the good one was, and the connection fails. -/
def refusedEvents : List QuicEvent :=
  handshakeEvents.take 7 ++ [.refused .handshake (retryCodec.encode (.finished badFin)) 51]

def refusedStates : List State := handshakeStates.take 8 ++ [erase clientState5]

theorem refusedWalk : Walk retryCodec certCrypto certQuicConfig refusedStates refusedEvents := by
  refine ⟨rfl, fun i e h => ?_⟩
  match i, h with
  | 7, h =>
    simp only [refusedEvents, handshakeEvents, List.take, List.cons_append, List.nil_append,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨clientState5, erase clientState5, rfl, rfl,
      EventStep.refused clientState5_is.2.2.2.2.2.2.2.1 badFinished_refused⟩
  | i + 8, h => simp [refusedEvents, handshakeEvents] at h
  | 0, h => exact handshakeService.walk.2 0 e (by simpa [refusedEvents, handshakeEvents, handshakeService] using h)
  | 1, h => exact handshakeService.walk.2 1 e (by simpa [refusedEvents, handshakeEvents, handshakeService] using h)
  | 2, h => exact handshakeService.walk.2 2 e (by simpa [refusedEvents, handshakeEvents, handshakeService] using h)
  | 3, h => exact handshakeService.walk.2 3 e (by simpa [refusedEvents, handshakeEvents, handshakeService] using h)
  | 4, h => exact handshakeService.walk.2 4 e (by simpa [refusedEvents, handshakeEvents, handshakeService] using h)
  | 5, h => exact handshakeService.walk.2 5 e (by simpa [refusedEvents, handshakeEvents, handshakeService] using h)
  | 6, h => exact handshakeService.walk.2 6 e (by simpa [refusedEvents, handshakeEvents, handshakeService] using h)

#print axioms badFinished_not_taken
#print axioms badFinished_refused
#print axioms refusedWalk

end

/-! ## Quiet positions (moved from the QUIC lane's QuicTlsQuiet.lean, unchanged) -/

section Quiet

open HandshakeExample

set_option linter.unusedSimpArgs false

theorem clientState1_is : clientState1.phase = .answerHello ∧ clientState1.requests = [] ∧
    clientState1.response = none ∧ clientState1.earlyWrite = none ∧
    clientState1.earlyRead = none ∧ clientState1.clientHandshakeSecret = [] ∧
    clientState1.serverHandshakeSecret = [] ∧ clientState1.clientApplicationSecret = [] ∧
    clientState1.serverApplicationSecret = [] ∧ clientState1.serverFinished = false := by
  simp [clientState1, clientState0, shared, start, commitMessage, applyMessage, installEarly,
    quicHello_noPsk, append]

/-- RFC 8446 section 4.1.2: the fresh client owes its ClientHello. -/
theorem handshakeService_not_quiet_zero : ¬ handshakeService.Quiet 0 := by
  intro ⟨c, at0, turn, _⟩
  simp only [handshakeService, handshakeStates, List.getElem?_cons_zero, Option.some.injEq] at at0
  subst at0
  apply turn (by simp [clientState0, shared, start]) (by simp [clientState0, shared, start])
  simp [LocalTurn, handshakeService, clientState0, shared, start, certQuicConfig, quicConfig, config]

/-- After the ClientHello is handed over, the client waits for the server and
holds no secret. -/
theorem handshakeService_quiet_one : handshakeService.Quiet 1 := by
  obtain ⟨phase, requests, response, ew, er, ch, sh, ca, sa, _⟩ := clientState1_is
  refine ⟨clientState1, by simp [handshakeService, handshakeStates], ?_, ?_⟩
  · intro _ _
    simp [LocalTurn, handshakeService, phase, requests, response, certQuicConfig, quicConfig, config]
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
    simp [clientState3, commitMessage, applyMessage, append, phase, requests, response, ew, er, ca,
      sa, sh, ch, quicEE, Has, findExt]

theorem clientState4_fields : QuietFields clientState4 := by
  obtain ⟨requests, response, ew, er, ca, sa, sh, ch⟩ := clientState3_fields
  obtain ⟨phase, _⟩ := clientState3_is
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [clientState4, commitMessage, applyMessage, append, phase, requests, response, ew, er, ca,
      sa, sh, ch, certQuicConfig, quicConfig, config]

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
  · simp [clientState7, clientState6, commitMessage, applyMessage, append, phase, p5,
      installApplication, setTraffic, certQuicConfig, quicConfig, config]
  · simp [clientState7, commitMessage, applyMessage, append, phase, setTraffic, certQuicConfig,
      quicConfig, config]
  · simp [clientState7, commitMessage, applyMessage, append, phase, setTraffic, certQuicConfig,
      quicConfig, config]

/-- A state with `QuietFields` and a phase where the client waits is quiet
once both handshake secrets are reported. -/
theorem quiet_of_fields (p : Nat) (c : State) (at_ : handshakeStates[p]? = some c)
    (fields : QuietFields c) (waits : c.phase = .encryptedExtensions ∨ c.phase = .serverAuth ∨
      c.phase = .serverVerify ∨ c.phase = .serverFinished)
    (reported : 4 ≤ p) : handshakeService.Quiet p := by
  obtain ⟨requests, response, ew, er, ca, sa, sh, ch⟩ := fields
  refine ⟨c, by simpa [handshakeService] using at_, ?_, ?_⟩
  · intro _ _ turn
    simp only [LocalTurn, handshakeService, certQuicConfig, quicConfig, config, requests, response]
      at turn
    rcases waits with h | h | h | h <;> simp [h] at turn
  · intro level fromClient s held
    have two := clientState2_secrets
    have mem : ∀ e, e ∈ handshakeEvents.take 4 → e ∈ handshakeEvents.take p := fun e h =>
      (List.take_prefix_take_left (by omega)).subset h
    cases level <;> cases fromClient <;>
      simp [levelSecret, ew, er, ca, sa, sh, ch, two.1, two.2] at held <;>
      obtain ⟨_, rfl⟩ := held <;> exact mem _ (by simp [handshakeEvents])

/-- RFC 8446 sections 4.1 to 4.4 and RFC 9001 section 4.1.4: the walk owes
QUIC nothing exactly after the ClientHello, after both handshake secrets
until the server's Finished, and at the end. -/
theorem handshakeService_quiet (p : Nat) : handshakeService.Quiet p ↔ p ∈ [1, 4, 5, 6, 7, 11] := by
  have two := clientState2_secrets
  have six := clientState6_is
  have seven := clientState7_is
  constructor
  · intro quiet
    match p, quiet with
    | 0, q => exact absurd q handshakeService_not_quiet_zero
    | 1, _ | 4, _ | 5, _ | 6, _ | 7, _ | 11, _ => simp
    | 2, ⟨_, at_, _, secrets⟩ | 3, ⟨_, at_, _, secrets⟩ =>
      simp only [handshakeService, handshakeStates, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at at_
      subst at_
      have held := secrets .handshake true clientState2.clientHandshakeSecret
        (by simp [levelSecret, two.2])
      simp [handshakeService, handshakeEvents] at held
    | 8, ⟨_, at_, turn, _⟩ | 9, ⟨_, at_, turn, _⟩ =>
      simp only [handshakeService, handshakeStates, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at at_
      subst at_
      exfalso
      apply turn six.2.2.2.2.2.2.2.2.2.1 (by simp [six.1])
      simp [LocalTurn, handshakeService, six.1, certQuicConfig, quicConfig, config]
    | 10, ⟨_, at_, _, secrets⟩ =>
      simp only [handshakeService, handshakeStates, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at at_
      subst at_
      have held := secrets .oneRtt true clientState7.clientApplicationSecret
        (by simp [levelSecret, seven.2.2.2.2.2])
      simp [handshakeService, handshakeEvents] at held
    | n + 12, ⟨_, at_, _, _⟩ => simp [handshakeService, handshakeStates] at at_
  · intro mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact handshakeService_quiet_one
    · exact quiet_of_fields 4 clientState2 rfl clientState2_fields
        (Or.inl clientState2_is.1) (by omega)
    · exact quiet_of_fields 5 clientState3 rfl clientState3_fields
        (Or.inr (Or.inl clientState3_is.1)) (by omega)
    · exact quiet_of_fields 6 clientState4 rfl clientState4_fields
        (Or.inr (Or.inr (Or.inl clientState4_is.1))) (by omega)
    · exact quiet_of_fields 7 clientState5 rfl clientState5_fields
        (Or.inr (Or.inr (Or.inr clientState5_is.1))) (by omega)
    · obtain ⟨sh, ch, sa⟩ := clientState7_fields
      refine ⟨clientState7, by simp [handshakeService, handshakeStates], ?_, ?_⟩
      · intro _ connected
        exact absurd seven.1 connected
      · intro level fromClient s held
        cases level <;> cases fromClient <;>
          simp [levelSecret, seven.2.1, seven.2.2.1, sh, ch, sa, six.2.2.2.2.2.2.2.1] at held <;>
          obtain ⟨_, rfl⟩ := held <;> simp [handshakeService, handshakeEvents]

#print axioms handshakeService_quiet

end Quiet

end QuicExample

end TlsEngine
