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

/-! ## The client walk -/

def clientState0 : State := shared

def clientState1 : State :=
  commitMessage retryCodec crypto quicConfig clientState0 .client (.clientHello quicHello) .answerHello

def clientState2 : State :=
  commitMessage retryCodec crypto quicConfig clientState1 .server (.serverHello serverHello)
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
    crypto.suite serverHello.cipherSuite = some { info with hash := .sha256 } := by
  simp +decide [serverHello, crypto, info, Tls.suiteHash, Tls.Suite.aes128GcmSha256]

theorem clientState2_handshake :
    clientState2.serverHandshakeSecret =
        (installHandshake retryCodec crypto quicConfig clientState1 serverHello).serverHandshakeSecret ∧
      clientState2.clientHandshakeSecret =
        (installHandshake retryCodec crypto quicConfig clientState1 serverHello).clientHandshakeSecret := by
  have notRetry : serverHello.random ≠ retryCodec.retryRandom := by
    simp +decide [serverHello, retryCodec, codec]
  have p1 : clientState1.phase = .answerHello := by simp [clientState1, commitMessage]
  simp [clientState2, commitMessage, applyMessage, append, notRetry, p1]

theorem clientState2_secrets :
    clientState2.serverHandshakeSecret ≠ [] ∧ clientState2.clientHandshakeSecret ≠ [] := by
  obtain ⟨c, s⟩ := installHandshake_secrets retryCodec crypto quicConfig clientState1 serverHello
    { info with hash := .sha256 } serverHello_suite
  rw [clientState2_handshake.1, clientState2_handshake.2, c, s]
  exact ⟨derive_ne retrySupported.records _ _ _ _, derive_ne retrySupported.records _ _ _ _⟩

theorem serverHello_notRetry : serverHello.random ≠ retryCodec.retryRandom := by
  simp +decide [serverHello, retryCodec, codec]

theorem quicHello_noPsk : earlyPsk retryCodec quicConfig quicHello = none := by
  simp +decide [earlyPsk, selectedIdentity, findExt, quicHello, clientHello, Tls.ClientHello.exts]

/-- The client walk as a service. -/
def clientService : QuicTlsService retryCodec where
  k := crypto
  cfg := quicConfig
  states := clientStates
  events := clientEvents
  walk := by
    refine ⟨rfl, fun i e h => ?_⟩
    match i, h with
    | 0, h =>
      simp only [clientEvents, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.sent (by simp [nextPhase, clientState0, shared, start,
        quicConfig, config]) (by simp [stateLevel, messageLevel])
        (by simpa [Tls.Body.enc] using quicHello_short)⟩
    | 1, h =>
      simp only [clientEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.took (by simp +decide [nextPhase, clientState1,
        commitMessage, quicConfig, config, Side.peer, serverHello, retryCodec, codec])
        (by simp [stateLevel, messageLevel])⟩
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
  fresh := ⟨clientState0, rfl, by simp [clientState0, shared, start]⟩
  completed := false
  receiveLevel := by
    intro level b ⟨h, syn⟩ mem notTook
    simp only [eventsReceived, clientEvents, List.filterMap_cons, List.filterMap_nil,
      Option.some.injEq, List.mem_singleton, Prod.mk.injEq] at mem
    obtain ⟨rfl, same⟩ := mem
    rw [encode_serverHello syn serverHello_syn serverHello_short same] at notTook
    exact absurd (by simp [clientEvents]) notTook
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

/-- Two handshake encodings agree only with the same type and body. -/
theorem encode_frame {w : Codec} {b b' : Body} (short : b'.enc.length < 2 ^ 24)
    (same : w.encode b = w.encode b') : b.msgType = b'.msgType ∧ b.enc = b'.enc := by
  have same' : Tls.handshakeG.enc ⟨b.msgType, b.enc⟩ = Tls.handshakeG.enc ⟨b'.msgType, b'.enc⟩ :=
    same
  have lengths := congrArg List.length same'
  simp only [Tls.handshakeG, Tls.u8, List.length_append, List.length_singleton,
    Tls.length_be] at lengths
  have short' : b.enc.length < 2 ^ 24 := by omega
  have frame := (Tls.handshakeG_prefixFree ⟨b.msgType, b.enc⟩ ⟨b'.msgType, b'.enc⟩
    [] [] short' short (by simpa using same')).1
  simpa using frame

/-- A PSK-only ClientHello over QUIC: supported_versions, psk_key_exchange_modes,
quic_transport_parameters, and the offered PSK last. -/
def pskQuicHello : ClientHello :=
  ⟨0x0303, List.replicate 32 0, [], [0x1301], [0], some [
    ⟨43, [2, 3, 4]⟩, ⟨45, [1, 0]⟩, ⟨57, quicParams⟩, ⟨41, offeredBytes⟩]⟩

/-- The server's EncryptedExtensions over QUIC. -/
def serverEE : List Extension := [⟨57, serverParams⟩]

/-- The server's Finished verify_data (the walk does not check it). -/
def serverFin : Bytes := List.replicate 32 0

def serverState0 : State := { nowMs := quicServerConfig.startTimeMs }

def serverState1 : State :=
  commitMessage ticketCodec crypto quicServerConfig serverState0 .client (.clientHello pskQuicHello)
    .answerHello

def serverState2 : State :=
  commitMessage ticketCodec crypto quicServerConfig serverState1 .server (.serverHello pskReply)
    .encryptedExtensions

def serverState3 : State :=
  commitMessage ticketCodec crypto quicServerConfig serverState2 .server (.encryptedExtensions serverEE)
    .serverAuth

def serverState4 : State :=
  commitMessage ticketCodec crypto quicServerConfig serverState3 .server (.finished serverFin)
    .clientStart

def serverState5 (t : NewSessionTicket) : State :=
  commitMessage ticketCodec crypto quicServerConfig serverState4 .server (.newSessionTicket t)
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
  simp +decide [pskReply, ticketCodec, retryCodec, codec]

theorem pskReply_suite : crypto.suite pskReply.cipherSuite = some { info with hash := .sha256 } := by
  simp +decide [pskReply, crypto, info, Tls.suiteHash, Tls.Suite.aes128GcmSha256]

theorem pskQuicHello_noEarly : earlyPsk ticketCodec quicServerConfig pskQuicHello = none := by
  simp [earlyPsk, pskByIdentity, quicServerConfig, serverConfig, config]

theorem pskReply_selected : selectedIndex ticketCodec pskReply = some 0 := by
  simp +decide [selectedIndex, findExt, pskReply, ticketCodec, ticketExtension]

theorem serverPhases :
    serverState1.phase = .answerHello ∧ serverState2.phase = .encryptedExtensions ∧
      serverState3.phase = .serverAuth ∧ serverState4.phase = .clientStart := by
  simp [serverState1, serverState2, serverState3, serverState4, commitMessage]

theorem serverState3_selected : serverState3.selectedPsk = some 0 := by
  simp [serverState3, serverState2, commitMessage, applyMessage, append, pskReply_notRetry,
    installHandshake, pskReply_suite, pskReply_selected, serverPhases.1, serverPhases.2.1]

theorem serverState2_secret : serverState2.serverHandshakeSecret ≠ [] := by
  have eq : serverState2.serverHandshakeSecret =
      (installHandshake ticketCodec crypto quicServerConfig serverState1 pskReply).serverHandshakeSecret := by
    simp [serverState2, commitMessage, applyMessage, append, pskReply_notRetry, serverPhases.1]
  obtain ⟨_, s⟩ := installHandshake_secrets ticketCodec crypto quicServerConfig serverState1 pskReply
    { info with hash := .sha256 } pskReply_suite
  rw [eq, s]
  exact derive_ne ticketSupported.records _ _ _ _

theorem serverState4_facts :
    serverState4.serverApplicationSecret ≠ [] ∧ serverState4.serverFinished = true ∧
      serverState4.initialRequest = none ∧ serverState4.clientFinished = false := by
  have p3 := serverPhases.2.2.1
  simp only [serverState4, commitMessage, applyMessage, p3, installApplication, setTraffic,
    append, quicServerConfig, serverConfig, config]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (try split) <;>
    simp [derive_ne ticketSupported.records, serverState3, serverState2, serverState1, serverState0,
      commitMessage, applyMessage, append, installHandshake, pskReply_suite, pskReply_notRetry,
      installEarly, pskQuicHello_noEarly]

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

theorem serverSent (t : NewSessionTicket) {l : Level} {bytes : Bytes}
    (mem : (l, bytes) ∈ eventsSent ticketCodec (serverEvents t)) :
    ∃ m ∈ [Tls.Body.serverHello pskReply, .encryptedExtensions serverEE, .finished serverFin,
      .newSessionTicket t], bytes = ticketCodec.encode m := by
  simp only [eventsSent, serverEvents, List.filterMap_cons, List.filterMap_nil, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

/-- A server over QUIC that took `pskQuicHello`, answered with a PSK-only
ServerHello, sent its EncryptedExtensions and Finished, and issued the
ticket `t`, for a mode with (`zero`) or without 0-RTT. -/
def ticketService (zero : Bool) (t : NewSessionTicket) (syn : Tls.newSessionTicketG.syn t)
    (short : (Tls.newSessionTicketG.enc t).length < 2 ^ 24) (ok : TicketEarlyDataOk zero t) :
    QuicTlsService ticketCodec where
  k := crypto
  cfg := quicServerConfig
  states := serverStates t
  events := serverEvents t
  walk := by
    obtain ⟨p1, p2, p3, p4⟩ := serverPhases
    obtain ⟨app, fin, req, _⟩ := serverState4_facts
    refine ⟨rfl, fun i e h => ?_⟩
    match i, h with
    | 0, h =>
      simp only [serverEvents, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.took (by simp [nextPhase, serverState0, quicServerConfig,
        serverConfig, Side.peer]) (by simp [stateLevel, messageLevel])⟩
    | 1, h =>
      simp only [serverEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.sent (by simp [nextPhase, p1, pskReply_notRetry,
        quicServerConfig, serverConfig]) (by simp [stateLevel, messageLevel])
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
      exact ⟨_, _, rfl, rfl, EventStep.sent (by simp [nextPhase, p2, quicServerConfig,
        serverConfig]) (by simp [stateLevel, messageLevel]) (serverEnc_short t short _ (by simp))⟩
    | 4, h =>
      simp only [serverEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.sent (by simp [nextPhase, p3, serverState3_selected,
        quicServerConfig, serverConfig]) (by simp [stateLevel, messageLevel, p3])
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
      exact ⟨_, _, rfl, rfl, EventStep.sent (by simp [nextPhase, p4, fin, req, quicServerConfig,
        serverConfig]) (by simp [stateLevel, messageLevel]) (serverEnc_short t short _ (by simp))⟩
    | i + 7, h => simp [serverEvents] at h
  fresh := ⟨serverState0, rfl, by simp [serverState0]⟩
  completed := false
  receiveLevel := by
    intro level b ⟨h, bsyn⟩ mem notTook
    simp only [eventsReceived, serverEvents, List.filterMap_cons, List.filterMap_nil,
      List.mem_singleton, Prod.mk.injEq] at mem
    obtain ⟨rfl, same⟩ := mem
    have frame := encode_frame (b' := .clientHello pskQuicHello) (by
      simp [Tls.Body.enc, Tls.clientHelloG, pskQuicHello, Tls.u16, Tls.vec, Tls.be, Tls.lenWidth,
        Tls.extsG, Tls.listVec, Tls.extensionG, quicParams, offeredBytes]) same
    cases b <;> simp [Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.serverHello,
      Tls.HsType.endOfEarlyData, Tls.HsType.encryptedExtensions, Tls.HsType.certificateRequest,
      Tls.HsType.certificate, Tls.HsType.certificateVerify, Tls.HsType.finished,
      Tls.HsType.newSessionTicket, Tls.HsType.keyUpdate] at frame
    rename_i ch
    have hsyn : Tls.clientHelloG.syn pskQuicHello := by
      simp [Tls.clientHelloG, pskQuicHello, Tls.Bound.Holds, Tls.extsG, Tls.listVec,
        Tls.extensionG, Tls.vec, Tls.u16, Tls.be, Tls.lenWidth, quicParams, offeredBytes]
    rw [Tls.clientHelloG_inj bsyn hsyn frame] at notTook
    exact absurd (by simp [serverEvents]) notTook
  keysFirst := by
    intro i level m ne
    constructor <;> intro hm
    · rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp [serverEvents] at hm
      · exact absurd hm.1.symm ne
      · exact ⟨2, serverState2.serverHandshakeSecret, by omega, by obtain ⟨rfl, _⟩ := hm; simp [serverEvents, quicServerConfig,
          serverConfig, config]⟩
      · exact ⟨2, serverState2.serverHandshakeSecret, by omega, by obtain ⟨rfl, _⟩ := hm; simp [serverEvents, quicServerConfig,
          serverConfig, config]⟩
      · exact ⟨5, serverState4.serverApplicationSecret, by omega, by obtain ⟨rfl, _⟩ := hm; simp [serverEvents, quicServerConfig,
          serverConfig, config]⟩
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
    simp only [serverStates, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [serverState0, serverState1, serverState2, serverState3, serverState4, serverState5,
        commitMessage, applyMessage, installEarly, pskQuicHello_noEarly, pskReply_notRetry,
        pskReply_suite, installHandshake, installApplication, setTraffic, append, serverPhases,
        quicServerConfig, serverConfig, config, earlyPsk, pskByIdentity, Has, findExt, serverEE]
  noCompatibility := by
    intro l b ch mem encoded _
    obtain ⟨m, mm, rfl⟩ := serverSent t mem
    have frame := encode_frame (serverEnc_short t short m mm) encoded.symm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mm
    rcases mm with rfl | rfl | rfl | rfl <;>
      simp [Tls.Body.msgType, Tls.HsType.serverHello, Tls.HsType.encryptedExtensions,
        Tls.HsType.finished, Tls.HsType.newSessionTicket, Tls.HsType.clientHello] at frame
  noPostHandshakeAuth := by
    intro level b cr mem encoded
    obtain ⟨m, mm, rfl⟩ := serverSent t mem
    have frame := encode_frame (serverEnc_short t short m mm) encoded.symm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mm
    rcases mm with rfl | rfl | rfl | rfl <;>
      simp [Tls.Body.msgType, Tls.HsType.serverHello, Tls.HsType.encryptedExtensions,
        Tls.HsType.finished, Tls.HsType.newSessionTicket, Tls.HsType.certificateRequest] at frame
  transportParameters := by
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
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro c mem _
    simp only [serverStates, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [serverState0, serverState1, serverState2, serverState3, serverState4, serverState5,
        commitMessage, applyMessage, installEarly, pskQuicHello_noEarly, pskReply_notRetry,
        pskReply_suite, installHandshake, installApplication, setTraffic, append, serverPhases,
        quicServerConfig, serverConfig, config, earlyPsk, pskByIdentity, Has, findExt, serverEE]

/-- Witness 1: without 0-RTT, a ticket with no early_data. -/
def plainService : QuicTlsService ticketCodec :=
  ticketService false plainTicket (ticket_syn _ (Or.inl rfl)) (ticket_short _ (Or.inl rfl))
    ⟨fun _ => by simp [plainTicket, Has, findExt],
     fun _ ⟨_, found, _⟩ => by simp [plainTicket, Tls.findExt] at found⟩

/-- Witness 2: with 0-RTT, a ticket carrying early_data 0xffffffff. -/
def sentinelService : QuicTlsService ticketCodec :=
  ticketService true sentinelTicket (ticket_syn _ (Or.inr rfl)) (ticket_short _ (Or.inr rfl))
    ⟨fun h => (by cases h), fun _ h => sentinel_limit h⟩

theorem ticketServices_send :
    (Level.oneRtt, ticketCodec.encode (.newSessionTicket plainTicket)) ∈ plainService.sent ∧
      plainService.zeroRtt = false ∧
      (Level.oneRtt, ticketCodec.encode (.newSessionTicket sentinelTicket)) ∈ sentinelService.sent ∧
      sentinelService.zeroRtt = true := by
  simp [plainService, sentinelService, ticketService, QuicTlsService.sent, eventsSent, serverEvents]

#print axioms plainService
#print axioms sentinelService
#print axioms ticketServices_send

/-! ## The client walk through both Finished messages (RFC 9001 sections 4.1.1 to 4.1.4)

The client walk above, continued: it takes the server's EncryptedExtensions
(with quic_transport_parameters), Certificate, CertificateVerify and
Finished at Handshake, reports the server's 1-RTT secret, sends its own
Finished at Handshake, reports its 1-RTT secret, and reports the handshake
complete. -/

/-- Two encodings of well-formed messages, the second short, agree only for
the same message. -/
theorem encode_inj {w : Codec} {b m : Body} (hb : ∃ h, Tls.Body.syn h b)
    (hm : ∃ h, Tls.Body.syn h m) (short : m.enc.length < 2 ^ 24)
    (same : w.encode b = w.encode m) : b = m := by
  obtain ⟨h, hb⟩ := hb
  obtain ⟨h', hm⟩ := hm
  obtain ⟨ty, enc⟩ := encode_frame short same
  exact Tls.body_inj hb hm ty enc

/-- Two encodings agree only for messages of the same type. -/
theorem encode_type {w : Codec} {b m : Body} (same : w.encode b = w.encode m) :
    b.msgType = m.msgType := by
  have first := congrArg List.head? same
  simpa [Codec.encode, encode, Tls.handshakeG, Tls.u8] using first

/-- The client's Finished. -/
def clientFin : Bytes := List.replicate 32 1

def clientState3 : State :=
  commitMessage retryCodec crypto quicConfig clientState2 .server (.encryptedExtensions quicEE)
    .serverAuth

def clientState4 : State :=
  commitMessage retryCodec crypto quicConfig clientState3 .server (.certificate certCertificate)
    .serverVerify

def clientState5 : State :=
  commitMessage retryCodec crypto quicConfig clientState4 .server (.certificateVerify certVerify)
    .serverFinished

def clientState6 : State :=
  commitMessage retryCodec crypto quicConfig clientState5 .server (.finished serverFin) .clientStart

def clientState7 : State :=
  commitMessage retryCodec crypto quicConfig clientState6 .client (.finished clientFin) .connected

theorem serverHello_selected : selectedIndex retryCodec serverHello = none := by
  simp +decide [selectedIndex, findExt, serverHello]

theorem clientState2_is : clientState2.phase = .encryptedExtensions ∧
    clientState2.selectedPsk = none ∧ clientState2.earlyWrite = none ∧
    clientState2.earlyRead = none ∧ clientState2.initialRequest = none ∧
    clientState2.clientFinished = false ∧ clientState2.serverFinished = false := by
  simp [clientState2, clientState1, clientState0, shared, start, commitMessage, applyMessage,
    installEarly, quicHello_noPsk, serverHello_notRetry, serverHello_suite, installHandshake, append,
    serverHello_selected]

theorem clientState3_is : clientState3.phase = .serverAuth ∧
    clientState3.selectedPsk = none ∧ clientState3.earlyWrite = none ∧
    clientState3.earlyRead = none ∧ clientState3.initialRequest = none ∧
    clientState3.earlyAccepted = false ∧
    clientState3.clientFinished = false ∧ clientState3.serverFinished = false := by
  simp +decide [clientState3, commitMessage, applyMessage, append, clientState2_is, quicEE, Has,
    findExt]

theorem clientState4_is : clientState4.phase = .serverVerify ∧
    clientState4.earlyWrite = none ∧
    clientState4.earlyRead = none ∧ clientState4.initialRequest = none ∧
    clientState4.earlyAccepted = false ∧
    clientState4.clientFinished = false ∧ clientState4.serverFinished = false := by
  simp [clientState4, commitMessage, applyMessage, append, clientState3_is, quicConfig, config]

theorem clientState5_is : clientState5.phase = .serverFinished ∧
    clientState5.earlyWrite = none ∧
    clientState5.earlyRead = none ∧ clientState5.initialRequest = none ∧
    clientState5.earlyAccepted = false ∧
    clientState5.clientFinished = false ∧ clientState5.serverFinished = false := by
  simp [clientState5, commitMessage, applyMessage, append, clientState4_is]

theorem clientState6_is : clientState6.phase = .clientStart ∧
    clientState6.earlyWrite = none ∧
    clientState6.earlyRead = none ∧ clientState6.initialRequest = none ∧
    clientState6.earlyAccepted = false ∧
    clientState6.clientFinished = false ∧ clientState6.serverFinished = true ∧
    clientState6.serverApplicationSecret ≠ [] ∧ clientState6.clientApplicationSecret ≠ [] := by
  simp only [clientState6, commitMessage, applyMessage, append, clientState5_is, installApplication,
    setTraffic]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [clientState5_is, quicConfig, config, derive_ne retrySupported.records]

theorem clientState7_is : clientState7.phase = .connected ∧
    clientState7.earlyWrite = none ∧ clientState7.earlyRead = none ∧
    clientState7.clientFinished = true ∧ clientState7.serverFinished = true ∧
    clientState7.clientApplicationSecret ≠ [] := by
  simp [clientState7, commitMessage, applyMessage, append, clientState6_is, setTraffic, quicConfig,
    config]

def handshakeEvents : List QuicEvent :=
  [QuicEvent.sent .initial (.clientHello quicHello), QuicEvent.took .initial (.serverHello serverHello),
   QuicEvent.secret .handshake false clientState2.serverHandshakeSecret,
   QuicEvent.secret .handshake true clientState2.clientHandshakeSecret,
   QuicEvent.took .handshake (.encryptedExtensions quicEE),
   QuicEvent.took .handshake (.certificate certCertificate),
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

theorem certCertificate_syn : Tls.certificateG.syn certCertificate := by
  simp [Tls.certificateG, certCertificate, Tls.Bound.Holds, Tls.listVec, Tls.certificateEntryG,
    Tls.extsG, Tls.extensionG, Tls.vec, Tls.be, Tls.lenWidth, leaf_length]

theorem certVerify_syn : Tls.certificateVerifyG.syn certVerify := by
  simp [Tls.certificateVerifyG, certVerify, Tls.Bound.Holds]

/-- Every message the walk takes is well-formed and short. -/
theorem took_syn (m : Body) (mem : m ∈ [Tls.Body.serverHello serverHello, .encryptedExtensions quicEE,
    .certificate certCertificate, .certificateVerify certVerify, .finished serverFin]) :
    (∃ h, Tls.Body.syn h m) ∧ m.enc.length < 2 ^ 24 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨.sha256, serverHello_syn⟩, serverHello_short⟩
  · refine ⟨⟨.sha256, quicEE_syn⟩, ?_⟩
    simp [Tls.Body.enc, Tls.encryptedExtensionsG, quicEE, serverParams, Tls.extsG, Tls.listVec,
      Tls.extensionG, Tls.vec, Tls.u16, Tls.be, Tls.lenWidth]
  · refine ⟨⟨.sha256, certCertificate_syn⟩, ?_⟩
    simp [Tls.Body.enc, Tls.certificateG, certCertificate, Tls.listVec, Tls.certificateEntryG,
      Tls.extsG, Tls.extensionG, Tls.vec, Tls.be, Tls.lenWidth, leaf_length]
  · refine ⟨⟨.sha256, certVerify_syn⟩, ?_⟩
    simp [Tls.Body.enc, Tls.certificateVerifyG, certVerify, Tls.u16, Tls.vec, Tls.be, Tls.lenWidth]
  · exact ⟨⟨.sha256, by simp [Tls.Body.syn, Tls.finishedG, serverFin, Tls.HashAlg.length]⟩,
      by simp [Tls.Body.enc, serverFin]⟩

/-- The client walk through both Finished messages, as a service. -/
def handshakeService : QuicTlsService retryCodec where
  k := crypto
  cfg := quicConfig
  states := handshakeStates
  events := handshakeEvents
  walk := by
    refine ⟨rfl, fun i e h => ?_⟩
    match i, h with
    | 0, h =>
      simp only [handshakeEvents, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.sent (by simp [nextPhase, clientState0, shared, start,
        quicConfig, config]) (by simp [stateLevel, messageLevel])
        (by simpa [Tls.Body.enc] using quicHello_short)⟩
    | 1, h =>
      simp only [handshakeEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.took (by simp +decide [nextPhase, clientState1,
        commitMessage, quicConfig, config, Side.peer, serverHello, retryCodec, codec])
        (by simp [stateLevel, messageLevel])⟩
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
      exact ⟨_, _, rfl, rfl, EventStep.took (by simp [nextPhase, clientState2_is, quicConfig,
        config, Side.peer]) (by simp [stateLevel, messageLevel])⟩
    | 5, h =>
      simp only [handshakeEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.took (by simp [nextPhase, clientState3_is, quicConfig,
        config, Side.peer]) (by simp [stateLevel, messageLevel, clientState3_is])⟩
    | 6, h =>
      simp only [handshakeEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.took (by simp [nextPhase, clientState4_is, quicConfig,
        config, Side.peer]) (by simp [stateLevel, messageLevel, clientState4_is])⟩
    | 7, h =>
      simp only [handshakeEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.took (by simp [nextPhase, clientState5_is, quicConfig,
        config, Side.peer]) (by simp [stateLevel, messageLevel, clientState5_is])⟩
    | 8, h =>
      simp only [handshakeEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.secret (by simp [levelSecret, clientState6_is.2.2.2.2.2.2.2.1])⟩
    | 9, h =>
      simp only [handshakeEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.sent (by simp [nextPhase, clientState6_is, quicConfig,
        config]) (by simp [stateLevel, messageLevel, clientState6_is])
        (by simp [Tls.Body.enc, clientFin])⟩
    | 10, h =>
      simp only [handshakeEvents, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, EventStep.secret (by simp [levelSecret, clientState7_is.2.2.2.2.2])⟩
    | i + 11, h => simp [handshakeEvents] at h
  fresh := ⟨clientState0, rfl, by simp [clientState0, shared, start]⟩
  completed := true
  receiveLevel := by
    intro level b syn mem notTook
    exfalso
    apply notTook
    simp only [eventsReceived, handshakeEvents, List.filterMap_cons, List.filterMap_nil,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl, same⟩ | ⟨rfl, same⟩ | ⟨rfl, same⟩ | ⟨rfl, same⟩ | ⟨rfl, same⟩ <;>
    · rw [encode_inj syn (took_syn _ (by simp)).1 (took_syn _ (by simp)).2 same]
      simp [handshakeEvents]
  keysFirst := by
    intro i level m ne
    constructor <;> intro h <;>
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      simp [handshakeEvents] at h
    · exact absurd h.1.symm ne
    · obtain ⟨rfl, -⟩ := h
      exact ⟨3, clientState2.clientHandshakeSecret, by omega, by simp [handshakeEvents, quicConfig,
        config]⟩
    · exact absurd h.1.symm ne
    all_goals
      obtain ⟨rfl, -⟩ := h
      exact ⟨2, clientState2.serverHandshakeSecret, by omega, by simp [handshakeEvents, quicConfig,
        config]⟩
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
      have ty := encode_type encoded <;>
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
    · have ty := encode_type encoded
      simp [Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.finished] at ty
  noPostHandshakeAuth := by
    intro level b cr mem encoded
    simp only [eventsSent, handshakeEvents, List.filterMap_cons, List.filterMap_nil,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      have ty := encode_type encoded <;>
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
      · have ty := encode_type encoded
        simp [Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.finished] at ty
    · intro l b ee mem encoded _
      simp only [eventsSent, handshakeEvents, List.filterMap_cons, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        have ty := encode_type encoded <;>
        simp [Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.finished,
          Tls.HsType.encryptedExtensions] at ty
    · intro l ch mem _ _
      simp only [eventsReceived, handshakeEvents, List.filterMap_cons, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
      rcases mem with ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, same⟩ <;>
        have ty := encode_type same <;>
        simp [Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.serverHello,
          Tls.HsType.encryptedExtensions, Tls.HsType.certificate, Tls.HsType.certificateVerify,
          Tls.HsType.finished] at ty
    · intro l ee mem eesyn missing
      simp only [eventsReceived, handshakeEvents, List.filterMap_cons, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
      rcases mem with ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, same⟩
      · have ty := encode_type same
        simp [Tls.Body.msgType, Tls.HsType.serverHello, Tls.HsType.encryptedExtensions] at ty
      · have := encode_inj (b := .encryptedExtensions ee) ⟨.sha256, eesyn⟩ (took_syn _ (by simp)).1 (took_syn _ (by simp)).2 same
        simp only [Tls.Body.encryptedExtensions.injEq] at this
        subst this
        exact absurd (by simp +decide [quicEE, Has, findExt, transportParametersType]) missing
      all_goals
        have ty := encode_type same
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
        (Level.handshake, retryCodec.encode (.certificate certCertificate)),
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

#print axioms handshakeService_nonvacuous
#print axioms handshakeService_finished_levels

end

end QuicExample

end TlsEngine
