import TlsInvariant
import TlsGrammarPrefix
import TlsRuntime

/-! # What TLS provides to QUIC (RFC 9001)

QUIC does not use the TLS record layer. It carries the handshake bytes
itself, in CRYPTO frames at four encryption levels, and protects packets
with keys derived from secrets TLS hands it per level and direction
(RFC 9001 sections 4 and 5). This file states that interface over this
engine's state and messages, for the QUIC engine to import. It does not
build a QUIC mode of the engine; the obligations a QUIC mode must meet are
the fields of `QuicTlsService`.

| RFC 9001 | Requirement | Definition |
| --- | --- | --- |
| 4.1.3 | Handshake bytes are sent and received per encryption level, in order; a message at the wrong level is rejected. Each fits its 24-bit length. | `messageLevel`, `stateLevel`, `EventStep`, `QuicTlsService.sendLevel`, `QuicTlsService.receiveLevel`, `QuicTlsService.main_finished_level`, `QuicTlsService.sentFits` |
| 4.1.4 | Keys become available per level and direction as the handshake advances, handshake before 1-RTT; no early keys while the mode has no 0-RTT. | `levelSecret`, `QuicEvent`, `EventStep`, `Walk`, `QuicTlsService.keysFirst`, `QuicTlsService.handshakeFirst`, `QuicTlsService.secretOnce`, `QuicTlsService.secretsAgree`, `QuicTlsService.secretsOrdered`, `QuicTlsService.noEarlyKeys` |
| 4.4 | A server MUST NOT use post-handshake client authentication. | `QuicTlsService.noPostHandshakeAuth` |
| 5.2 | Initial keys come from the client's Destination Connection ID, not from TLS. | `levelSecret` (initial is none) |
| 4.6.1, 8.3 | 0-RTT uses the early traffic secret; clients MUST NOT send EndOfEarlyData; a ticket omits early_data without 0-RTT and carries 0xffffffff with it. | `messageLevel` (none), `levelSecret`, `QuicTlsService.zeroRtt`, `QuicTlsService.ticketEarlyData` |
| 6 | QUIC does its own key update; endpoints MUST NOT send a TLS KeyUpdate. | `messageLevel` (none) |
| 8.4 | Middlebox compatibility mode (CCS, nonempty legacy_session_id) MUST NOT be used. | `NoCompatibilitySent`, `QuicTlsService.noCompatibility` |
| 8.2 | quic_transport_parameters (0x39) is carried in ClientHello and EncryptedExtensions. | `QuicTlsService.transportParameters` |
| 4.1.1 | Handshake complete is reported to QUIC when both Finished messages are done. | `QuicTlsService.complete` |
-/

namespace TlsEngine

/-- RFC 9001 section 4: the four encryption levels. -/
inductive Level where
  | initial | zeroRtt | handshake | oneRtt
  deriving DecidableEq, Repr

/-- RFC 9001 section 4.1.3: the level each handshake message is carried at.
Post-handshake authentication and tickets use 1-RTT. EndOfEarlyData and
KeyUpdate are never sent over QUIC (sections 8.3 and 6). -/
def messageLevel (connected : Bool) : Body → Option Level
  | .clientHello _ | .serverHello _ => some .initial
  | .encryptedExtensions _ => some .handshake
  | .certificateRequest _ | .certificate _ | .certificateVerify _ | .finished _ =>
      some (if connected then .oneRtt else .handshake)
  | .newSessionTicket _ => some .oneRtt
  | .endOfEarlyData | .keyUpdate _ => none

/-- The stream engine's record epochs, read as QUIC levels: the same keys
protect the same messages. -/
def epochLevel : Epoch → Level
  | .plaintext => .initial
  | .early => .zeroRtt
  | .handshake => .handshake
  | .application _ => .oneRtt

/-- RFC 9001 section 4.1.4: the secret TLS provides for a level and
direction. Initial secrets come from QUIC itself (section 5.2). The 0-RTT
secret exists only from client to server. -/
def levelSecret (c : State) (level : Level) (fromClient : Bool) : Option Bytes :=
  match level with
  | .initial => none
  | .zeroRtt => if fromClient then (c.earlyWrite.or c.earlyRead).map Traffic.secret else none
  | .handshake =>
      let s := if fromClient then c.clientHandshakeSecret else c.serverHandshakeSecret
      if s = [] then none else some s
  | .oneRtt =>
      let s := if fromClient then c.clientApplicationSecret else c.serverApplicationSecret
      if s = [] then none else some s

/-- RFC 9001 section 8.4 ("A client MUST NOT request the use of the TLS 1.3
compatibility mode") and RFC 8446 Appendix D.4 (compatibility mode is
requested with a nonempty legacy_session_id): every well-formed ClientHello
handed to QUIC has an empty legacy_session_id. -/
def NoCompatibilitySent (w : Codec) (sent : List (Level × Bytes)) : Prop :=
  ∀ l bytes ch, (l, bytes) ∈ sent → bytes = w.encode (.clientHello ch) →
    Tls.clientHelloG.syn ch → ch.legacySessionId = []

/-- RFC 9001 section 8.2: the quic_transport_parameters extension. -/
def transportParametersType : UInt16 := 0x39

/-! ## The service as a walk of the engine's own transitions

RFC 9001 sections 4.1.3 to 4.1.5: QUIC carries the handshake messages TLS
sends and delivers the ones it receives, each at an encryption level, and
installs the keys TLS hands it. A QUIC mode of this engine is a walk of the
engine's message transition (`nextPhase`, `commitMessage`): the level of a
message is fixed by the state it is sent or taken in, and a secret is
reported from the state that holds it. What QUIC consumes (`sent`,
`received`, `secrets`, `rejects`) are projections of the walk. -/

/-- One step of a QUIC mode, as QUIC sees it. -/
inductive QuicEvent where
  /-- TLS hands QUIC a handshake message to send at a level. -/
  | sent (level : Level) (m : Body)
  /-- TLS takes a handshake message QUIC delivered at a level. -/
  | took (level : Level) (m : Body)
  /-- TLS refuses handshake bytes QUIC delivered at a level, with an alert. -/
  | refused (level : Level) (bytes : Bytes) (alert : UInt8)
  /-- TLS hands QUIC a secret for a level and direction. -/
  | secret (level : Level) (fromClient : Bool) (secret : Bytes)
  /-- TLS aborts the handshake on its own, with an alert (RFC 9001 section
  4.8; RFC 8446 section 4.1.1). -/
  | aborted (alert : UInt8)

/-- RFC 9001 section 4.1.3: the level of message `m` in state `c`. -/
def stateLevel (c : State) (m : Body) : Option Level :=
  messageLevel (decide (c.phase = .connected)) m

/-- RFC 9001 sections 4.1.3 and 6, RFC 8446 sections 4.4.4 and 6.2: why
TLS refuses handshake bytes QUIC delivered at `level` in state `c`, and the
alert it raises. Bytes that are no grammar message are decode_error (50). A
message at a level other than its own in this state, or one with no level
(EndOfEarlyData, KeyUpdate), is unexpected_message (10). A message at its
level that fails the engine's own checks gets the alert of the first check
that fails: a Finished with the wrong verify_data is decrypt_error (51). -/
def RefusedWith (w : Codec) (k : Crypto) (cfg : Config) (c : State) (level : Level)
    (bytes : Bytes) (alert : UInt8) : Prop :=
  (¬ (∃ m, bytes = w.encode m ∧ ∃ h, Tls.Body.syn h m) ∧ alert = 50) ∨
  ∃ m, bytes = w.encode m ∧
    ((stateLevel c m ≠ some level ∧ alert = 10) ∨
     (stateLevel c m = some level ∧
        fault (handshakeChecks w k cfg c cfg.side.peer m) = some alert))

/-- RFC 9001 sections 4.1.3 and 4.1.4: one event of a QUIC mode, in the
state before it and the state after it. A message is sent or taken only by
the engine's own transition with every check the stream engine makes
(`Step.send`, `ReceiveHandshake.accept`), at the level of the state it is
sent or taken in. A refusal is fatal: the state is erased, as `Abort`
erases it. A secret is one the state holds. -/
inductive EventStep (w : Codec) (k : Crypto) (cfg : Config) : State → QuicEvent → State → Prop
  | sent {c : State} {m : Body} {p : Phase} {level : Level} :
      c.failed = false → nextPhase w c cfg.side m = some p →
      Good (handshakeChecks w k cfg c cfg.side m) → SenderChecks w k cfg c.nowMs c cfg.side m →
      w.encodable m → stateLevel c m = some level → m.enc.length < 2 ^ 24 →
      EventStep w k cfg c (.sent level m) (commitMessage w k cfg c cfg.side m p)
  | took {c : State} {m : Body} {p : Phase} {level : Level} :
      c.failed = false → nextPhase w c cfg.side.peer m = some p →
      Good (handshakeChecks w k cfg c cfg.side.peer m) → w.encodable m →
      stateLevel c m = some level →
      EventStep w k cfg c (.took level m) (commitMessage w k cfg c cfg.side.peer m p)
  | refused {c : State} {level : Level} {bytes : Bytes} {alert : UInt8} :
      c.failed = false → RefusedWith w k cfg c level bytes alert →
      EventStep w k cfg c (.refused level bytes alert) (erase c)
  | secret {c : State} {level : Level} {fromClient : Bool} {s : Bytes} :
      levelSecret c level fromClient = some s →
      EventStep w k cfg c (.secret level fromClient s) c
  /-- RFC 9001 section 4.8, RFC 8446 section 4.1.1: TLS aborts a negotiation
  it cannot complete, with the alert `LocalAbortAllowed` allows; QUIC sends
  it as CONNECTION_CLOSE 0x0100 + alert. The state is erased, as `Abort`
  erases it (`Step.abortNegotiation`). -/
  | aborted {c : State} {alert : UInt8} :
      c.failed = false → LocalAbortAllowed w k cfg c alert →
      EventStep w k cfg c (.aborted alert) (erase c)

/-- A walk: each event steps from the state before it to the state after. -/
def Walk (w : Codec) (k : Crypto) (cfg : Config) (states : List State)
    (events : List QuicEvent) : Prop :=
  states.length = events.length + 1 ∧
  ∀ i e, events[i]? = some e → ∃ c d, states[i]? = some c ∧ states[i + 1]? = some d ∧
    EventStep w k cfg c e d

/-- The handshake bytes handed to QUIC, with their level. -/
def eventsSent (w : Codec) (events : List QuicEvent) : List (Level × Bytes) :=
  events.filterMap fun
    | .sent l m => some (l, w.encode m)
    | _ => none

/-- The handshake bytes QUIC delivered, with the level of the packet. -/
def eventsReceived (w : Codec) (events : List QuicEvent) : List (Level × Bytes) :=
  events.filterMap fun
    | .took l m => some (l, w.encode m)
    | .refused l b _ => some (l, b)
    | _ => none

/-- The secrets handed to QUIC: level, direction from the client, secret. -/
def eventsSecrets (events : List QuicEvent) : List (Level × Bool × Bytes) :=
  events.filterMap fun
    | .secret l f s => some (l, f, s)
    | _ => none

/-- The alert TLS raised for bytes delivered at a level, if it refused them. -/
def eventsRejects (events : List QuicEvent) (level : Level) (bytes : Bytes) : Option UInt8 :=
  events.findSome? fun
    | .refused l b a => if l = level ∧ b = bytes then some a else none
    | _ => none

/-- The alert TLS aborted the handshake with, if it did. -/
def eventsAborted (events : List QuicEvent) : Option UInt8 :=
  events.findSome? fun
    | .aborted a => some a
    | _ => none

/-- A state a QUIC mode starts from: the engine's initial state after key
shares and clock time only (`Step.share`, `Step.tick`). No message has been
sent or taken, no traffic secret exists, and neither Finished is done. -/
def FreshState (c : State) : Prop :=
  ∃ now shares counter, now < clockLimit ∧
    c = { nowMs := now, localShares := shares, randomCounter := counter }

/-- Review 1907: where a QUIC mode's first state comes from. It is the
engine's initial state after `.prepareShare` and `.tick` inputs only, each
taken by the engine's own `Step` with no effect. So every key share is one
the engine generated for a configured group (RFC 8446 section 4.2.8), which
`FreshState` alone does not say. -/
inductive Prepared (w : Codec) (k : Crypto) (cfg : Config) : State → Prop
  | start : Prepared w k cfg (initial cfg).connection
  | share {c d : State} {group : UInt16} : Prepared w k cfg c →
      Step w k cfg c (.prepareShare group) d [] → Prepared w k cfg d
  | tick {c d : State} {elapsed : Nat} : Prepared w k cfg c →
      Step w k cfg c (.tick elapsed) d [] → Prepared w k cfg d

/-- A prepared state with its clock below the limit is fresh. -/
theorem Prepared.freshState {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    (prepared : Prepared w k cfg c) (fits : c.nowMs < clockLimit) : FreshState c := by
  induction prepared with
  | start => exact ⟨cfg.startTimeMs, [], 0, fits, rfl⟩
  | share _ step ih =>
    cases step with
    | share _ _ _ _ =>
      obtain ⟨now, shares, counter, _, rfl⟩ := ih fits
      exact ⟨now, _, _, fits, rfl⟩
  | tick _ step ih =>
    cases step with
    | tick _ lt =>
      obtain ⟨now, shares, counter, _, rfl⟩ := ih (by omega)
      exact ⟨_, shares, counter, fits, by simp⟩

/-- RFC 9001: what a QUIC mode of this engine must provide: a walk of the
engine (crypto `k`, configuration `cfg`) from a fresh state, and the
obligations below on it. `completed` is whether it reported the handshake
complete. -/
structure QuicTlsService (w : Codec) where
  k : Crypto
  cfg : Config
  states : List State
  events : List QuicEvent
  walk : Walk w k cfg states events
  /-- The walk starts in a prepared state: the engine's initial state after
  its own key-share and clock steps only, so no message, no traffic secret
  and no Finished (section 4.1.4: keys become available as the handshake
  advances), and every share generated for a configured group. The clock
  is below the engine's limit. -/
  fresh : ∃ c, states[0]? = some c ∧ Prepared w k cfg c ∧ c.nowMs < clockLimit
  completed : Bool
  /-- Section 4.1.4: a level's key is reported before a message uses it. -/
  keysFirst : ∀ (i : Nat) (level : Level) (m : Body), level ≠ .initial →
    (events[i]? = some (QuicEvent.sent level m) → ∃ (j : Nat) (s : Bytes), j < i ∧
       events[j]? = some (QuicEvent.secret level (decide (cfg.side = .client)) s)) ∧
    (events[i]? = some (QuicEvent.took level m) → ∃ (j : Nat) (s : Bytes), j < i ∧
       events[j]? = some (QuicEvent.secret level (decide (cfg.side = .server)) s))
  /-- Section 4.1.4: a 1-RTT secret is reported only after the handshake
  secret of its direction. -/
  handshakeFirst : ∀ (j : Nat) (fromClient : Bool) (ap : Bytes), events[j]? = some (QuicEvent.secret .oneRtt fromClient ap) →
    ∃ (i : Nat) (hs : Bytes), i < j ∧ events[i]? = some (QuicEvent.secret .handshake fromClient hs)
  /-- Section 4.1.4: each level's secret is handed over once per direction. -/
  secretOnce : ∀ (i j : Nat) (level : Level) (fromClient : Bool) (s s' : Bytes), events[i]? = some (QuicEvent.secret level fromClient s) →
    events[j]? = some (QuicEvent.secret level fromClient s') → i = j
  /-- Whether this mode offers QUIC 0-RTT. -/
  zeroRtt : Bool
  /-- Section 4.6.1: a NewSessionTicket handed to QUIC omits early_data when
  the mode offers no 0-RTT, and otherwise carries the sentinel 0xffffffff
  ("Servers MUST NOT send the early_data extension with a
  max_early_data_size field set to any value other than 0xffffffff"). -/
  ticketEarlyData : ∀ l bytes t, (l, bytes) ∈ eventsSent w events →
    bytes = w.encode (.newSessionTicket t) → Tls.newSessionTicketG.syn t →
    (zeroRtt = false → ¬ Has t.extensions 42) ∧
    ∀ limit, Tls.ExtIs t.extensions Tls.ExtType.earlyData Tls.earlyDataNST limit →
      limit = 0xffffffff
  /-- Sections 4.6.1 and 4.9.3: no early traffic keys while the mode offers
  no 0-RTT, so no 0-RTT secret is reported. -/
  noEarlyKeys : zeroRtt = false → ∀ c ∈ states, c.earlyWrite = none ∧ c.earlyRead = none
  /-- Section 8.4: no compatibility mode. -/
  noCompatibility : NoCompatibilitySent w (eventsSent w events)
  /-- Section 4.4: "A server MUST NOT use post-handshake client
  authentication": no CertificateRequest is handed to QUIC at 1-RTT. -/
  noPostHandshakeAuth : ∀ level bytes cr, (level, bytes) ∈ eventsSent w events →
    bytes = w.encode (.certificateRequest cr) → level ≠ .oneRtt
  /-- Section 8.2: every ClientHello and EncryptedExtensions sent carries
  quic_transport_parameters, and one received without it is rejected. A
  ClientHello is refused with the alert of the first check it fails
  (`EventStep.refused`): missing_extension (109) when the missing extension
  is its only fault (`missingTransport_fault`; "MUST close the connection
  with an error of type 0x016d (equivalent to a fatal TLS missing_extension
  alert"). -/
  transportParameters :
    (∀ l bytes ch, (l, bytes) ∈ eventsSent w events → bytes = w.encode (.clientHello ch) →
      Tls.clientHelloG.syn ch → Has ch.exts transportParametersType) ∧
    (∀ l bytes ee, (l, bytes) ∈ eventsSent w events → bytes = w.encode (.encryptedExtensions ee) →
      Tls.encryptedExtensionsG.syn ee → Has ee transportParametersType) ∧
    (∀ l ch, (l, w.encode (.clientHello ch)) ∈ eventsReceived w events → Tls.clientHelloG.syn ch →
      ¬ Has ch.exts transportParametersType →
      ∃ a, eventsRejects events l (w.encode (.clientHello ch)) = some a) ∧
    (∀ l ee, (l, w.encode (.encryptedExtensions ee)) ∈ eventsReceived w events →
      Tls.encryptedExtensionsG.syn ee → ¬ Has ee transportParametersType →
      eventsRejects events l (w.encode (.encryptedExtensions ee)) = some 109)
  /-- Section 4.1.1: "the TLS handshake is considered complete when the TLS
  stack has reported that the handshake is complete. This happens when the
  TLS stack has both sent a Finished message and verified the peer's
  Finished message." Confirmation (section 4.1.2) is QUIC's. -/
  complete : completed = true ↔ ∃ c ∈ states, c.serverFinished = true ∧ c.clientFinished = true

namespace QuicTlsService

variable {w : Codec} (svc : QuicTlsService w)

/-- The handshake bytes handed to QUIC, with their level. -/
def sent : List (Level × Bytes) := eventsSent w svc.events
/-- Handshake bytes QUIC delivered, with the level of the packet. -/
def received : List (Level × Bytes) := eventsReceived w svc.events
/-- The secrets handed to QUIC (level, direction from the client, secret). -/
def secrets : List (Level × Bool × Bytes) := eventsSecrets svc.events
/-- The alert TLS raises for bytes QUIC delivered at a level, if any. -/
def rejects (level : Level) (bytes : Bytes) : Option UInt8 := eventsRejects svc.events level bytes

end QuicTlsService

theorem mem_filterMap_index {α β : Type} (g : α → Option β) :
    ∀ (l : List α) {x : β}, x ∈ l.filterMap g → ∃ (i : Nat) (a : α), l[i]? = some a ∧ g a = some x
  | [], _, h => by simp at h
  | a :: l, x, h => by
    rw [List.filterMap_cons] at h
    cases ga : g a with
    | none =>
      rw [ga] at h
      obtain ⟨i, b, hi, gb⟩ := mem_filterMap_index g l h
      exact ⟨i + 1, b, by simpa using hi, gb⟩
    | some y =>
      rw [ga] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨0, a, rfl, ga⟩
      · obtain ⟨i, b, hi, gb⟩ := mem_filterMap_index g l h
        exact ⟨i + 1, b, by simpa using hi, gb⟩

/-- An entry of a filtered list comes from an element at some index, with as
many kept elements before it as its own index. -/
theorem getElem_filterMap_index {α β : Type} (g : α → Option β) :
    ∀ (l : List α) (n : Nat) {x : β}, (l.filterMap g)[n]? = some x →
      ∃ (i : Nat) (a : α), l[i]? = some a ∧ g a = some x ∧ ((l.take i).filterMap g).length = n
  | [], _, _, h => by simp at h
  | a :: l, n, x, h => by
    rw [List.filterMap_cons] at h
    cases ga : g a with
    | none =>
      rw [ga] at h
      obtain ⟨i, b, hi, gb, len⟩ := getElem_filterMap_index g l n h
      exact ⟨i + 1, b, by simpa using hi, gb, by simp [ga, len]⟩
    | some y =>
      rw [ga] at h
      cases n with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        exact ⟨0, a, rfl, ga, by simp⟩
      | succ n =>
        simp only [List.getElem?_cons_succ] at h
        obtain ⟨i, b, hi, gb, len⟩ := getElem_filterMap_index g l n h
        exact ⟨i + 1, b, by simpa using hi, gb, by simp [ga, len]⟩

theorem filterMap_take_mono {α β : Type} (g : α → Option β) (l : List α) {i j : Nat}
    (le : i ≤ j) : ((l.take i).filterMap g).length ≤ ((l.take j).filterMap g).length :=
  ((List.take_prefix_take_left le).filterMap g).length_le

namespace QuicTlsService

variable {w : Codec} (svc : QuicTlsService w)

/-- Each event of the walk steps from the state at its index. -/
theorem event_step {i : Nat} {e : QuicEvent} (at_ : svc.events[i]? = some e) :
    ∃ c d, svc.states[i]? = some c ∧ svc.states[i + 1]? = some d ∧ EventStep w svc.k svc.cfg c e d :=
  svc.walk.2 i e at_

/-- RFC 9001 section 4.1.3: a message taken at a level was taken in a state
whose level for it is that level. -/
theorem walk_level_took {i : Nat} {level : Level} {m : Body}
    (at_ : svc.events[i]? = some (.took level m)) :
    ∃ c, svc.states[i]? = some c ∧ stateLevel c m = some level := by
  obtain ⟨c, _, hc, _, step⟩ := svc.event_step at_
  cases step with
  | took _ _ _ _ lvl => exact ⟨c, hc, lvl⟩

/-- RFC 9001 section 4.1.3: the same for a message sent. -/
theorem walk_level_sent {i : Nat} {level : Level} {m : Body}
    (at_ : svc.events[i]? = some (.sent level m)) :
    ∃ c, svc.states[i]? = some c ∧ stateLevel c m = some level ∧ m.enc.length < 2 ^ 24 := by
  obtain ⟨c, _, hc, _, step⟩ := svc.event_step at_
  cases step with
  | sent _ _ _ _ _ lvl short => exact ⟨c, hc, lvl, short⟩

/-- RFC 9001 section 4.1.3: a Finished of the main handshake (taken in a
state before connected) is taken at the Handshake level, never at 1-RTT. -/
theorem main_finished_level {i : Nat} {level : Level} {v : Bytes} {c : State}
    (at_ : svc.events[i]? = some (.took level (.finished v))) (c_ : svc.states[i]? = some c)
    (main : c.phase ≠ .connected) : level = .handshake := by
  obtain ⟨c', hc', lvl⟩ := svc.walk_level_took at_
  rw [c_] at hc'
  cases hc'
  simp [stateLevel, messageLevel, main] at lvl
  exact lvl.symm

/-- The same for a Finished the walk sends. -/
theorem main_finished_level_sent {i : Nat} {level : Level} {v : Bytes} {c : State}
    (at_ : svc.events[i]? = some (.sent level (.finished v))) (c_ : svc.states[i]? = some c)
    (main : c.phase ≠ .connected) : level = .handshake := by
  obtain ⟨c', hc', lvl, _⟩ := svc.walk_level_sent at_
  rw [c_] at hc'
  cases hc'
  simp [stateLevel, messageLevel, main] at lvl
  exact lvl.symm

/-- Section 4.1.3: every message sent is the exact encoding, at its level,
and fits the 24-bit length field of its header (RFC 8446 section 4). -/
theorem sendLevel : ∀ level bytes, (level, bytes) ∈ svc.sent →
    ∃ connected m, bytes = w.encode m ∧ messageLevel connected m = some level ∧
      m.enc.length < 2 ^ 24 := by
  intro level bytes mem
  obtain ⟨i, e, hi, ge⟩ := mem_filterMap_index _ svc.events mem
  cases e with
  | sent l m =>
    simp only [Option.some.injEq, Prod.mk.injEq] at ge
    obtain ⟨rfl, rfl⟩ := ge
    obtain ⟨c, _, lvl, short⟩ := svc.walk_level_sent hi
    exact ⟨_, m, rfl, lvl, short⟩
  | _ => simp at ge

/-- Section 4.1.4: each secret handed to QUIC is the one a state of the
mode holds for that level and direction. -/
theorem secretsAgree : ∀ level fromClient secret, (level, fromClient, secret) ∈ svc.secrets →
    ∃ c ∈ svc.states, levelSecret c level fromClient = some secret := by
  intro level fromClient secret mem
  obtain ⟨i, e, hi, ge⟩ := mem_filterMap_index _ svc.events mem
  cases e with
  | secret l f s =>
    simp only [Option.some.injEq, Prod.mk.injEq] at ge
    obtain ⟨rfl, rfl, rfl⟩ := ge
    obtain ⟨c, _, hc, _, step⟩ := svc.event_step hi
    cases step with
    | secret held => exact ⟨c, List.mem_of_getElem? hc, held⟩
  | _ => simp at ge

/-- Section 4.1.4, the former field: in each direction the handshake secret
is handed to QUIC before the 1-RTT secret. It follows from
`handshakeFirst` and `secretOnce`. -/
theorem secretsOrdered : ∀ (i j : Nat) fromClient hs ap,
    svc.secrets[i]? = some (.handshake, fromClient, hs) →
    svc.secrets[j]? = some (.oneRtt, fromClient, ap) → i < j := by
  intro i j fromClient hs ap hi hj
  obtain ⟨a, ea, ha, ga, la⟩ := getElem_filterMap_index _ svc.events i hi
  obtain ⟨b, eb, hb, gb, lb⟩ := getElem_filterMap_index _ svc.events j hj
  cases ea with
  | secret l f s =>
    cases eb with
    | secret l' f' s' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at ga gb
      obtain ⟨rfl, rfl, rfl⟩ := ga
      obtain ⟨rfl, rfl, rfl⟩ := gb
      obtain ⟨c, hs', lt, hc⟩ := svc.handshakeFirst b _ _ hb
      have same : c = a := svc.secretOnce c a _ _ _ _ hc ha
      subst same
      have := filterMap_take_mono (fun
          | .secret l f s => some (l, f, s)
          | _ => none) svc.events (Nat.le_of_lt lt)
      have ne : i ≠ j := by
        rintro rfl
        rw [hi] at hj
        cases hj
      omega
    | _ => simp at gb
  | _ => simp at ga

/-- RFC 8446 section 4: every entry handed to QUIC fits a handshake header
and a 24-bit body. -/
theorem sentFits : ∀ l bytes, (l, bytes) ∈ svc.sent → bytes.length < 2 ^ 24 + 4 := by
  intro l bytes mem
  obtain ⟨_, m, rfl, _, short⟩ := svc.sendLevel l bytes mem
  simp only [Codec.encode, Tls.handshakeG, Tls.u8, List.length_append, List.length_singleton,
    Tls.length_be]
  omega

/-- RFC 9001 section 4.1.4: a QUIC-mode TLS without 0-RTT reports no 0-RTT
secret. -/
theorem noZeroRtt (off : svc.zeroRtt = false) (c : State) (mem : c ∈ svc.states)
    (fromClient : Bool) : levelSecret c .zeroRtt fromClient = none := by
  obtain ⟨write, read⟩ := svc.noEarlyKeys off c mem
  simp [levelSecret, write, read]

end QuicTlsService

/-- RFC 9001 section 4.1.3: no step of any walk takes a Finished at 1-RTT in
a state before connected (the main handshake's Finished). -/
theorem EventStep.no_oneRtt_finished {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {v : Bytes} (main : c.phase ≠ .connected) : ¬ EventStep w k cfg c (.took .oneRtt (.finished v)) d := by
  intro step
  cases step with
  | took _ _ _ _ lvl => simp [stateLevel, messageLevel, main] at lvl

theorem messageLevel_endOfEarlyData (connected : Bool) :
    messageLevel connected .endOfEarlyData = none := rfl

theorem messageLevel_keyUpdate (connected : Bool) (r : UInt8) :
    messageLevel connected (.keyUpdate r) = none := rfl

/-- Every message QUIC carries has a level, and only EndOfEarlyData and
KeyUpdate lack one. -/
theorem messageLevel_isSome (connected : Bool) (m : Body) :
    (messageLevel connected m).isSome ↔ (m ≠ .endOfEarlyData ∧ ∀ r, m ≠ .keyUpdate r) := by
  cases m <;> simp [messageLevel]

/-- RFC 9001 section 4.1.4 for this engine: once a ServerHello has been
committed, both handshake secrets are the RFC 8446 section 7.1 derivations
from the transcript through ServerHello. -/
theorem installHandshake_secrets (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (sh : ServerHello) (info : SuiteInfo) (suite : k.suite sh.cipherSuite = some info) :
    let d := installHandshake w k cfg c sh
    let h := info.hash
    let psk := selectedPsk w cfg (helloOf c) sh
    let early := extract k h (zeros h) ((psk.map Psk.secret).getD (zeros h))
    let shared := (agreement w k cfg c sh).getD (zeros h)
    let hs := extract k h (derive w k h early "derived" []) shared
    let transcript := c.transcript ++ w.encode (.serverHello sh)
    d.clientHandshakeSecret = derive w k h hs "c hs traffic" transcript ∧
    d.serverHandshakeSecret = derive w k h hs "s hs traffic" transcript := by
  simp [installHandshake, suite]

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
theorem encode_type_eq {w : Codec} {b m : Body} (same : w.encode b = w.encode m) :
    b.msgType = m.msgType := by
  have first := congrArg List.head? same
  simpa [Codec.encode, Tls.handshakeG, Tls.u8] using first

/-! ## What the checked walk gives (RFC 9001 sections 4.1 and 6, RFC 8446 sections 4.4.4 and 6) -/

/-- An erased state holds no secret for QUIC. -/
theorem levelSecret_erase (c : State) (level : Level) (fromClient : Bool) :
    levelSecret (erase c) level fromClient = none := by
  cases level <;> cases fromClient <;> rfl

/-- An erased state takes no event of any kind: it sends, takes, refuses and
aborts nothing, and holds no secret. -/
theorem EventStep.not_erase {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {e : QuicEvent} : ¬ EventStep w k cfg (erase c) e d := by
  intro step
  cases step with
  | sent failed => cases failed
  | took failed => cases failed
  | refused failed => cases failed
  | secret held => rw [levelSecret_erase] at held; cases held
  | aborted failed => cases failed

/-- No event follows an event that erases the state. -/
theorem Walk.erased_last {w : Codec} {k : Crypto} {cfg : Config} {states : List State}
    {events : List QuicEvent} (walk : Walk w k cfg states events) {i : Nat} {c : State}
    (hd : states[i + 1]? = some (erase c)) : ∀ j, i < j → events[j]? = none := by
  have next : events[i + 1]? = none := by
    cases h : events[i + 1]? with
    | none => rfl
    | some e =>
      obtain ⟨c', d', hc', _, step'⟩ := walk.2 (i + 1) e h
      rw [hd] at hc'
      cases hc'
      exact absurd step' EventStep.not_erase
  intro j lt
  have len : events.length ≤ i + 1 := by
    rw [List.getElem?_eq_none_iff] at next
    exact next
  rw [List.getElem?_eq_none_iff]
  omega

/-- RFC 8446 section 6.2: a refusal is fatal. No event of any kind follows
it: the erased state sends, takes and refuses nothing, and holds no secret. -/
theorem Walk.refused_last {w : Codec} {k : Crypto} {cfg : Config} {states : List State}
    {events : List QuicEvent} (walk : Walk w k cfg states events) {i : Nat} {level : Level}
    {bytes : Bytes} {alert : UInt8} (at_ : events[i]? = some (.refused level bytes alert)) :
    ∀ j, i < j → events[j]? = none := by
  obtain ⟨c, d, _, hd, step⟩ := walk.2 i _ at_
  cases step
  exact walk.erased_last hd

/-- RFC 8446 sections 4.1.1 and 6.2: an abort is fatal. No event of any kind
follows it. -/
theorem Walk.aborted_last {w : Codec} {k : Crypto} {cfg : Config} {states : List State}
    {events : List QuicEvent} (walk : Walk w k cfg states events) {i : Nat} {alert : UInt8}
    (at_ : events[i]? = some (.aborted alert)) : ∀ j, i < j → events[j]? = none := by
  obtain ⟨c, d, _, hd, step⟩ := walk.2 i _ at_
  cases step
  exact walk.erased_last hd

/-- Committing its own message leaves the peer's Finished flag alone. -/
theorem peerFinished_commit_own (w : Codec) (k : Crypto) (cfg : Config) (c : State) (m : Body)
    (p : Phase) : peerFinished cfg (commitMessage w k cfg c cfg.side m p) = peerFinished cfg c := by
  unfold peerFinished
  split
  · rename_i h
    rw [commit_clientFinished]
    cases m <;> simp [h]
  · rename_i h
    rw [commit_serverFinished]
    cases m <;> simp [h]

/-- Only a Finished taken before connected sets the peer's Finished flag. -/
theorem peerFinished_commit_other (w : Codec) (k : Crypto) (cfg : Config) (c : State) (s : Side)
    (m : Body) (p : Phase) (other : (∀ v, m ≠ .finished v) ∨ c.phase = .connected) :
    peerFinished cfg (commitMessage w k cfg c s m p) = peerFinished cfg c := by
  unfold peerFinished
  rw [commit_serverFinished, commit_clientFinished]
  rcases other with notFin | conn
  · cases m <;> simp_all
  · cases m <;> simp [conn]

/-- RFC 8446 section 4.4.4 and RFC 9001 section 4.1.1: in a walk from a
fresh state, once the peer's Finished is done some event took the peer's
Finished, in a state before connected, and the engine's Finished check
(the verify_data over the transcript) held there. -/
theorem Walk.peerFinished_taken {w : Codec} {k : Crypto} {cfg : Config} {states : List State}
    {events : List QuicEvent} (walk : Walk w k cfg states events) {c0 : State}
    (start : states[0]? = some c0) (fresh : FreshState c0) :
    ∀ n c, states[n]? = some c → peerFinished cfg c = true →
      ∃ (i : Nat) (level : Level) (v : Bytes) (ci : State), i < n ∧
        events[i]? = some (QuicEvent.took level (.finished v)) ∧
        states[i]? = some ci ∧ ci.phase ≠ .connected ∧ level = .handshake ∧
        Good (handshakeChecks w k cfg ci cfg.side.peer (.finished v)) := by
  intro n
  induction n with
  | zero =>
    intro c hc done
    rw [start] at hc
    cases hc
    obtain ⟨_, _, _, _, rfl⟩ := fresh
    simp [peerFinished] at done
  | succ n ih =>
    intro d hd done
    have hn : n < events.length := by
      have := walk.1
      have : n + 1 < states.length := (List.getElem?_eq_some_iff.mp hd).1
      omega
    obtain ⟨e, he⟩ : ∃ e, events[n]? = some e := ⟨_, List.getElem?_eq_getElem hn⟩
    obtain ⟨c, d', hc, hd', step⟩ := walk.2 n e he
    rw [hd] at hd'
    cases hd'
    by_cases before : peerFinished cfg c = true
    · obtain ⟨i, level, v, ci, lt, hi, hci, conn, lvl, good⟩ := ih c hc before
      exact ⟨i, level, v, ci, Nat.lt_succ_of_lt lt, hi, hci, conn, lvl, good⟩
    · cases step with
      | sent =>
        rw [peerFinished_commit_own] at done
        exact absurd done before
      | @took m p level running order checked enc lvl =>
        by_cases fin : ∃ v, m = .finished v ∧ c.phase ≠ .connected
        · obtain ⟨v, rfl, conn⟩ := fin
          refine ⟨n, level, v, c, Nat.lt_succ_self n, he, hc, conn, ?_, checked⟩
          simp [stateLevel, messageLevel, conn] at lvl
          exact lvl.symm
        · have other : (∀ v, m ≠ .finished v) ∨ c.phase = .connected := by
            by_cases conn : c.phase = .connected
            · exact Or.inr conn
            · exact Or.inl fun v h => fin ⟨v, h, conn⟩
          rw [peerFinished_commit_other _ _ _ _ _ _ _ other] at done
          exact absurd done before
      | refused =>
        simp [peerFinished, TlsEngine.erase] at done
      | aborted =>
        simp [peerFinished, TlsEngine.erase] at done
      | secret => exact absurd done before

/-- Spec done check 3 for QUIC (TLS-D1): a walk from a fresh state reports
the handshake complete only after it took the peer's Finished at the
Handshake level in a state where the engine's Finished check held. -/
theorem Walk.complete_authentic {w : Codec} {k : Crypto} {cfg : Config} {states : List State}
    {events : List QuicEvent} (walk : Walk w k cfg states events) {c0 : State}
    (start : states[0]? = some c0) (fresh : FreshState c0) {c : State} (mem : c ∈ states)
    (done : c.serverFinished = true ∧ c.clientFinished = true) :
    ∃ (i : Nat) (v : Bytes) (ci : State),
      events[i]? = some (QuicEvent.took .handshake (.finished v)) ∧ states[i]? = some ci ∧
      ci.phase ≠ .connected ∧ Good (handshakeChecks w k cfg ci cfg.side.peer (.finished v)) := by
  obtain ⟨n, hn⟩ := List.getElem?_of_mem mem
  have peer : peerFinished cfg c = true := by
    unfold peerFinished; split <;> simp [done.1, done.2]
  obtain ⟨i, level, v, ci, _, hi, hci, conn, rfl, good⟩ :=
    Walk.peerFinished_taken walk start fresh n c hn peer
  exact ⟨i, v, ci, hi, hci, conn, good⟩

/-- RFC 9001 section 6: "TLS KeyUpdate messages MUST NOT be sent", and a
received one is unexpected_message (10). A well-formed KeyUpdate QUIC
delivers is refused with 10 and nothing else. -/
theorem RefusedWith.keyUpdate {w : Codec} {k : Crypto} {cfg : Config} {c : State} {level : Level}
    {r : UInt8} {alert : UInt8} (syn : ∃ h, Tls.Body.syn h (.keyUpdate r))
    (refused : RefusedWith w k cfg c level (w.encode (.keyUpdate r)) alert) : alert = 10 := by
  rcases refused with ⟨none_, _⟩ | ⟨m, same, ⟨_, ten⟩ | ⟨lvl, _⟩⟩
  · exact absurd ⟨_, rfl, syn⟩ none_
  · exact ten
  · exfalso
    have ty := encode_type_eq same
    cases m <;> simp only [Tls.Body.msgType] at ty <;>
      first | exact absurd ty (by decide) | simp [stateLevel, messageLevel] at lvl

/-- RFC 9001 section 8.2 with RFC 8446 section 6.2: over QUIC, a ClientHello
without quic_transport_parameters that passes every check before the
transport check is refused with missing_extension (109). When it fails an
earlier check too (for example supported_versions, RFC 8446 section 4.2.1),
the alert is that check's: both are MUSTs, and the engine checks the hello
first. -/
theorem missingTransport_fault {w : Codec} {k : Crypto} {cfg : Config} {c : State} {s : Side}
    {ch : ClientHello} (quic : cfg.transport = .quic) (missing : ¬ Has ch.exts 57)
    (others : Good ([(((nextPhase w c s (.clientHello ch)).isSome : Prop), (10 : UInt8))] ++
      helloChecks w ch ++
      (match c.firstHello, c.retry with
       | some first, some retry => [(RetryHello w k cfg first retry ch ∧ RetryOrder first ch, 47)]
       | _, _ => []))) :
    fault (handshakeChecks w k cfg c s (.clientHello ch)) = some 109 := by
  have split : handshakeChecks w k cfg c s (.clientHello ch) =
      ([(((nextPhase w c s (.clientHello ch)).isSome : Prop), (10 : UInt8))] ++
        helloChecks w ch ++
        (match c.firstHello, c.retry with
         | some first, some retry => [(RetryHello w k cfg first retry ch ∧ RetryOrder first ch, 47)]
         | _, _ => [])) ++ quicChecks cfg ch.exts := by
    simp only [handshakeChecks, messageChecks, List.append_assoc]
    rfl
  rw [split, fault_append_good others]
  simp [quicChecks, fault, quic, missing]

/-- A message TLS takes or sends over QUIC is identified by its encoding,
among the messages that are well formed or are a Finished. -/
theorem encode_inj_encodable {w : Codec} {b m : Body} (hb : ∃ h, Tls.Body.syn h b)
    (hm : w.encodable m) (same : w.encode b = w.encode m) : b = m := by
  obtain ⟨ty, enc⟩ := encode_frame hm.2 same
  cases m with
  | finished v =>
    cases b with
    | finished v' =>
      simp only [Tls.Body.enc] at enc
      rw [enc]
    | _ =>
      simp only [Tls.Body.msgType] at ty
      exact absurd ty (by decide)
  | _ =>
    obtain ⟨h, hb⟩ := hb
    exact Tls.body_inj hb hm.1 ty enc

theorem findSome?_isSome_of_mem {α β : Type} {f : α → Option β} {x : α} {y : β} :
    ∀ {l : List α}, x ∈ l → f x = some y → (l.findSome? f).isSome
  | a :: rest, mem, fx => by
    rw [List.findSome?_cons]
    cases fa : f a with
    | some _ => rfl
    | none =>
      rcases List.mem_cons.mp mem with rfl | mem
      · rw [fx] at fa; cases fa
      · exact findSome?_isSome_of_mem mem fx

namespace QuicTlsService

variable {w : Codec} (svc : QuicTlsService w)

/-- RFC 9001 section 4.1.3, formerly a field: a well-formed message QUIC
delivered at a level that the walk did not take there was refused, with an
alert. -/
theorem receiveLevel : ∀ level b, (∃ h, Tls.Body.syn h b) → (level, w.encode b) ∈ svc.received →
    QuicEvent.took level b ∉ svc.events → (svc.rejects level (w.encode b)).isSome := by
  intro level b syn mem notTook
  obtain ⟨i, e, hi, ge⟩ := mem_filterMap_index _ svc.events mem
  cases e with
  | took l m =>
    simp only [Option.some.injEq, Prod.mk.injEq] at ge
    obtain ⟨rfl, same⟩ := ge
    obtain ⟨c, d, _, _, step⟩ := svc.event_step hi
    cases step with
    | took _ _ _ enc =>
      have := encode_inj_encodable syn enc same.symm
      subst this
      exact absurd (List.mem_of_getElem? hi) notTook
  | refused l bytes a =>
    simp only [Option.some.injEq, Prod.mk.injEq] at ge
    obtain ⟨rfl, rfl⟩ := ge
    exact findSome?_isSome_of_mem (y := a) (List.mem_of_getElem? hi) (by simp)
  | _ => simp at ge

end QuicTlsService

/-! ## The walk is the stream engine's message transition -/

/-- Every `.sent` step is the message part of the stream engine's
`Step.send` on the same state: with any record chunking of the message in
the fewest records, from a state that can write and holds nothing, the
stream engine takes the same send to the same committed state. -/
theorem EventStep.sent_step {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {level : Level}
    {m : Body} (step : EventStep w k cfg c (.sent level m) d) :
    ∃ p, d = commitMessage w k cfg c cfg.side m p ∧
      ∀ sent effects, c.writeClosed = false → c.writeCanceled = false → c.outgoing = [] →
        SendChunks w k cfg c (w.encode m) sent effects →
        effects.length ≤ ((w.encode m).length + 16383) / 16384 →
        Step w k cfg c (.send m) (commitMessage w k cfg sent cfg.side m p)
          (effects ++ compatibilityEffects w cfg c [m] ++ messageEffects w k cfg c cfg.side m) := by
  cases step with
  | sent running order checked senderOk enc _ _ =>
    exact ⟨_, rfl, fun sent effects open_ live quiet chunks fewest =>
      Step.send c sent m _ effects running open_ live order checked senderOk enc chunks fewest
        quiet _ _ (Emit.all _ _)⟩

/-- Every `.took` step is the stream engine's `ReceiveHandshake.accept` of
the same message in the same state, ending a record. -/
theorem EventStep.took_receive {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {level : Level} {m : Body} (step : EventStep w k cfg c (.took level m) d) :
    ReceiveHandshake w k cfg c m [] d (messageEffects w k cfg c cfg.side.peer m) := by
  cases step with
  | took _ order checked _ _ => exact ReceiveHandshake.accept c m [] _ order checked (fun _ => rfl)

/-! ## Nothing owed to QUIC (moved from the QUIC lane's QuicTlsQuiet.lean,
unchanged, crm/ideas/quic-handshakerun-decision-fable-20261118.md) -/

namespace QuicTlsService

variable {w : Codec} (svc : QuicTlsService w)

/-- After `p` events TLS has nothing for QUIC. RFC 8446 sections 4.1 to 4.4
(flights, `LocalTurn`): no handshake message is due from this side; section
4.6.1: "At any time after the server has received the client Finished
message, it MAY send a NewSessionTicket message", so none is owed once
connected. RFC 9001 section 4.1.4: "As keys at a given encryption level become
available to TLS, TLS indicates to QUIC that reading or writing keys at that
encryption level are available", so every secret the state holds is among the
first `p` events. -/
def Quiet (p : Nat) : Prop :=
  ∃ c, svc.states[p]? = some c ∧
    (c.failed = false → c.phase ≠ .connected → ¬ LocalTurn svc.cfg c) ∧
    ∀ level fromClient s, levelSecret c level fromClient = some s →
      QuicEvent.secret level fromClient s ∈ svc.events.take p

end QuicTlsService

/-! ## A service that meets every obligation -/

namespace QuicExample

/-- A ClientHello with an empty legacy_session_id and an empty
quic_transport_parameters extension. -/
def hello : ClientHello :=
  ⟨0x0303, List.replicate 32 0, [], [0x1301], [0], some [⟨0x39, []⟩]⟩

def bytes : Bytes := HandshakeExample.codec.encode (.clientHello hello)

theorem hello_syn : Tls.clientHelloG.syn hello := by
  simp [Tls.clientHelloG, hello, Tls.Bound.Holds, Tls.u16, Tls.length_be, Tls.extsG, Tls.listVec,
    Tls.lenWidth, Tls.extensionG, Tls.vec]

theorem hello_short : (Tls.clientHelloG.enc hello).length < 2 ^ 24 := by
  simp [Tls.clientHelloG, hello, Tls.u16, Tls.vec, Tls.be, Tls.lenWidth, Tls.extsG, Tls.listVec,
    Tls.extensionG]

/-- A well-formed ClientHello with the same encoding is `hello`. -/
theorem hello_unique {ch : ClientHello} (syn : Tls.clientHelloG.syn ch)
    (same : bytes = HandshakeExample.codec.encode (.clientHello ch)) : ch = hello := by
  have frame : Tls.handshakeG.enc ⟨Tls.HsType.clientHello, Tls.clientHelloG.enc hello⟩ =
      Tls.handshakeG.enc ⟨Tls.HsType.clientHello, Tls.clientHelloG.enc ch⟩ := same
  have lengths := congrArg List.length frame
  simp only [Tls.handshakeG, Tls.u8, List.length_append, List.length_singleton, Tls.length_be]
    at lengths
  have short : (Tls.clientHelloG.enc ch).length < 2 ^ 24 := by
    have := hello_short
    omega
  have body := (Tls.handshakeG_prefixFree ⟨Tls.HsType.clientHello, _⟩ ⟨Tls.HsType.clientHello, _⟩
    [] [] hello_short short (by simpa using frame)).1
  simp only [Tls.Handshake.mk.injEq, true_and] at body
  exact (Tls.clientHelloG_inj hello_syn syn body).symm

/-! ## What a walk rules out (RFC 9001 sections 4.1.3 and 4.1.4) -/

/-- Committing a ClientHello leaves the handshake traffic secrets alone. -/
theorem commit_clientHello_secrets (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (s : Side) (ch : ClientHello) (p : Phase) :
    (commitMessage w k cfg c s (.clientHello ch) p).clientHandshakeSecret = c.clientHandshakeSecret ∧
    (commitMessage w k cfg c s (.clientHello ch) p).serverHandshakeSecret =
      c.serverHandshakeSecret := by
  simp only [commitMessage, applyMessage, append]
  constructor <;> split <;> split <;> simp_all [installEarly] <;> split <;> simp

/-- The events of the former example service: a ClientHello at Initial,
then the client handshake secret and the client 1-RTT secret. -/
def oldEvents : List QuicEvent :=
  [.sent .initial (.clientHello hello), .secret .handshake true [1], .secret .oneRtt true [2]]

/-- Failure case: no walk from a fresh state has the former example's
events, since after only a ClientHello the client holds no handshake
secret. -/
theorem oldEvents_noWalk (k : Crypto) (cfg : Config) (states : List State)
    (walk : Walk HandshakeExample.codec k cfg states oldEvents) (c0 : State)
    (h0 : states[0]? = some c0) (empty : c0.clientHandshakeSecret = []) : False := by
  obtain ⟨a, b, ha, hb, s0⟩ := walk.2 0 _ rfl
  obtain ⟨b', d, hb', _, s1⟩ := walk.2 1 _ rfl
  rw [h0] at ha
  cases ha
  rw [hb] at hb'
  cases hb'
  cases s0 with
  | sent =>
    cases s1 with
    | secret held =>
      rw [levelSecret, (commit_clientHello_secrets _ _ _ _ _ _ _).1, empty] at held
      simp at held

/-- Failure case: a 1-RTT secret reported with no handshake secret before it
breaks `handshakeFirst`. -/
theorem oneRtt_alone :
    ¬ ∀ (j : Nat) (fromClient : Bool) (ap : Bytes),
      [QuicEvent.secret .oneRtt true [2]][j]? = some (QuicEvent.secret .oneRtt fromClient ap) →
      ∃ (i : Nat) (hs : Bytes), i < j ∧
        [QuicEvent.secret .oneRtt true [2]][i]? = some (QuicEvent.secret .handshake fromClient hs) := by
  intro first
  obtain ⟨i, _, lt, _⟩ := first 0 true [2] rfl
  omega

#print axioms oldEvents_noWalk
#print axioms oneRtt_alone

/-! ## early_data in a NewSessionTicket (RFC 9001 section 4.6.1) -/

/-- Two well-formed tickets with the same handshake encoding are the same
ticket. -/
theorem ticket_unique {w : Codec} {t t' : NewSessionTicket} (syn : Tls.newSessionTicketG.syn t)
    (syn' : Tls.newSessionTicketG.syn t') (short : (Tls.newSessionTicketG.enc t).length < 2 ^ 24)
    (same : w.encode (.newSessionTicket t') = w.encode (.newSessionTicket t)) : t' = t := by
  have frame : Tls.handshakeG.enc ⟨Tls.HsType.newSessionTicket, Tls.newSessionTicketG.enc t'⟩ =
      Tls.handshakeG.enc ⟨Tls.HsType.newSessionTicket, Tls.newSessionTicketG.enc t⟩ := same
  have lengths := congrArg List.length frame
  simp only [Tls.handshakeG, Tls.u8, List.length_append, List.length_singleton, Tls.length_be]
    at lengths
  have short' : (Tls.newSessionTicketG.enc t').length < 2 ^ 24 := by omega
  have body := (Tls.handshakeG_prefixFree ⟨Tls.HsType.newSessionTicket, _⟩
    ⟨Tls.HsType.newSessionTicket, _⟩ [] [] short' short (by simpa using frame)).1
  simp only [Tls.Handshake.mk.injEq, true_and] at body
  exact Tls.newSessionTicketG_inj syn' syn body

/-- RFC 9001 section 4.6.1: what a ticket's early_data must be for a mode
with or without 0-RTT. -/
def TicketEarlyDataOk (zero : Bool) (t : NewSessionTicket) : Prop :=
  (zero = false → ¬ Has t.extensions 42) ∧
    ∀ limit, Tls.ExtIs t.extensions Tls.ExtType.earlyData Tls.earlyDataNST limit →
      limit = 0xffffffff

/-- A ticket with no extensions. -/
def plainTicket : NewSessionTicket := ⟨7200, 0, [], [1], []⟩

/-- A ticket offering 0-RTT with QUIC's sentinel early-data size. -/
def sentinelTicket : NewSessionTicket := ⟨7200, 0, [], [1], [⟨42, [0xff, 0xff, 0xff, 0xff]⟩]⟩

/-- A ticket advertising a TLS early-data size of one octet. -/
def limitTicket : NewSessionTicket := ⟨7200, 0, [], [1], [⟨42, [0, 0, 0, 1]⟩]⟩

theorem ticket_syn (t : NewSessionTicket) (h : t = plainTicket ∨ t = sentinelTicket) :
    Tls.newSessionTicketG.syn t := by
  rcases h with rfl | rfl <;>
    simp [Tls.newSessionTicketG, plainTicket, sentinelTicket, Tls.Bound.Holds, Tls.extsG,
      Tls.listVec, Tls.extensionG, Tls.vec, Tls.u16, Tls.be, Tls.lenWidth]

theorem ticket_short (t : NewSessionTicket) (h : t = plainTicket ∨ t = sentinelTicket) :
    (Tls.newSessionTicketG.enc t).length < 2 ^ 24 := by
  rcases h with rfl | rfl <;>
    simp [Tls.newSessionTicketG, plainTicket, sentinelTicket, Tls.u32, Tls.vec, Tls.be,
      Tls.lenWidth, Tls.extsG, Tls.listVec, Tls.extensionG, Tls.u16]

/-- The sentinel ticket's early_data reads 0xffffffff. -/
theorem sentinel_limit {limit : UInt32}
    (h : Tls.ExtIs sentinelTicket.extensions Tls.ExtType.earlyData Tls.earlyDataNST limit) :
    limit = 0xffffffff := by
  obtain ⟨d, found, _, enc⟩ := h
  simp [sentinelTicket, Tls.findExt, Tls.ExtType.earlyData] at found
  subst found
  have e : Tls.u32 limit ++ [] = Tls.u32 0xffffffff ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact enc.trans (by decide)
  exact (Tls.u32_prefix e).1

/-- Failure case: a ticket advertising an early-data size of 1 is in no
service's sent messages (QUIC requires 0xffffffff). -/
theorem limitTicket_never_sent (svc : QuicTlsService HandshakeExample.codec) (l : Level) :
    (l, HandshakeExample.codec.encode (.newSessionTicket limitTicket)) ∉ svc.sent := by
  intro mem
  have syn : Tls.newSessionTicketG.syn limitTicket := by
    simp [Tls.newSessionTicketG, limitTicket, Tls.Bound.Holds, Tls.extsG, Tls.listVec,
      Tls.extensionG, Tls.vec, Tls.u16, Tls.be, Tls.lenWidth]
  have bad := (svc.ticketEarlyData l _ limitTicket mem rfl syn).2 1
    ⟨[0, 0, 0, 1], by simp [limitTicket, Tls.findExt, Tls.ExtType.earlyData],
      trivial, by decide⟩
  exact absurd bad (by decide)

/-- Failure case: a service without 0-RTT cannot send the sentinel ticket. -/
theorem sentinel_needs_zeroRtt (svc : QuicTlsService HandshakeExample.codec)
    (off : svc.zeroRtt = false) (l : Level) :
    (l, HandshakeExample.codec.encode (.newSessionTicket sentinelTicket)) ∉ svc.sent := by
  intro mem
  exact (svc.ticketEarlyData l _ sentinelTicket mem rfl (ticket_syn _ (Or.inr rfl))).1 off
    (by simp [sentinelTicket, Has, findExt])

#print axioms limitTicket_never_sent
#print axioms sentinel_needs_zeroRtt

end QuicExample

end TlsEngine
