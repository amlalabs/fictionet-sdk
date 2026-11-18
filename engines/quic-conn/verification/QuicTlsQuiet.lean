import QuicTlsFit
import QuicConnDuties
import QuicConnTrackedWitness

/-!
# TLS has nothing for QUIC when the clock moves (RFC 9001 sections 4.1.3, 4.1.4)

The fit predicates of `QuicTlsFit` (`WritesFrom`, `ReadsInto`, `SecretsFrom`,
`CompletesFrom`) say that each thing the connection takes from TLS is a member
of TLS's walk. They cannot say that nothing more is owed, because membership
has no position. This file states the position.

* `StageAt svc tr n p`: before step `n` the connection and TLS have exchanged
  exactly the first `p` events of the walk: the bytes TLS handed over, the
  complete messages TLS took or refused, and the secrets, in order. The trace
  fixes `p`; it is not chosen.
* `TlsEngine.QuicTlsService.Quiet p`: after `p` events TLS owes no handshake
  message and every secret its state holds has been reported.
* `TlsQuiet svc tr`: at every step that moves the clock forward on a live
  connection, the trace stands at a quiet position, and a completed TLS
  handshake has been reported to the connection. Engine choice (RFC 9001
  section 4.1.4).

Witnesses on TLS's full client walk (`handshakeService`):
* `hello_tls_quiet`: a client that writes the ClientHello, sends it in a
  padded Initial, flushes it and lets the clock move meets `TlsQuiet` at
  position 1.
* `unsent_hello_not_quiet`: a client that lets the clock move before it takes
  the ClientHello from TLS breaks it. An idle TLS stack fails.
-/

/-! ## Moves to TLS

`Quiet` and its position lemmas belong in `TlsQuicInterface.lean` and
`TlsQuicServiceExample.lean`. They sit here, unchanged from the decision note
(`crm/ideas/quic-handshakerun-decision-fable-20261118.md`), until the TLS lane
moves them. -/

namespace TlsEngine.QuicTlsService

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

end TlsEngine.QuicTlsService

namespace TlsEngine.QuicExample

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

end TlsEngine.QuicExample

namespace QuicConnSpec.TlsFit

open QuicSpec
open TlsEngine (Codec QuicTlsService)

/-! ## The stage of the walk -/

/-- The secret a connection event installs, as TLS's level and direction.
The directions are `SecretsFrom`'s. -/
def secretOf (s : Machine) : Event → Option (TlsEngine.Level × Bool)
  | .readSecret space => some (levelOf space, decide (s.role = .server))
  | .writeSecret space => some (levelOf space, decide (s.role = .client))
  | _ => none

/-- The secrets installed in the steps before `n`, in order. -/
def Secrets (tr : Trace) : Nat → List (TlsEngine.Level × Bool)
  | 0 => []
  | n + 1 => Secrets tr n ++ (secretOf (tr.state n) (tr.event n)).toList

/-- RFC 9001 sections 4.1.3 and 4.1.4: before step `n` the connection and TLS
have exchanged exactly the first `p` events of the walk. -/
structure StageAt {w : Codec} (svc : QuicTlsService w) (tr : Trace) (n p : Nat) : Prop where
  within : p ≤ svc.events.length
  /-- RFC 9001 section 4.1.3: the bytes TLS handed over are the bytes the
  connection was given. -/
  written : ∀ space, TlsSent tr.run space n =
    LevelBytes (levelOf space) (TlsEngine.eventsSent w (svc.events.take p))
  /-- RFC 9001 section 4.1.3: TLS has taken or refused every complete message
  delivered. What is left holds no complete message. -/
  taken : ∀ space, ∃ pending,
    TlsReceived tr.run space n =
      LevelBytes (levelOf space) (TlsEngine.eventsReceived w (svc.events.take p)) ++ pending ∧
    ¬ ∃ m rest, Tls.handshakeG.syn m ∧ pending = Tls.handshakeG.enc m ++ rest
  /-- RFC 9001 section 4.1.4: the secrets TLS reported are the ones installed,
  in order. -/
  secrets : Secrets tr n = (TlsEngine.eventsSecrets (svc.events.take p)).map fun x => (x.1, x.2.1)

/-- Engine choice. RFC 9001 section 4.1.4 allows a stack to wait: "However, a
TLS implementation could perform some of its processing asynchronously". This
engine's TLS does not: `EventStep` has no step that waits. Section 4.1.3:
"Each time that TLS is provided with new data, new handshake bytes are
requested from TLS." So when the clock moves forward on a live connection,
the connection holds everything TLS produced, TLS owes nothing, and a
completed handshake has been reported (section 4.1.1). -/
def TlsQuiet {w : Codec} (svc : QuicTlsService w) (tr : Trace) : Prop :=
  ∀ k, Advances tr k → Live (tr.state k).phase →
    ∃ p, StageAt svc tr k p ∧ svc.Quiet p ∧
      ((∃ c, svc.states[p]? = some c ∧ c.serverFinished = true ∧ c.clientFinished = true) →
        Completed (tr.state k).phase)


/-! ## Witnesses on TLS's full client walk

The service is TLS's `handshakeService`: the client walk through both
Finished messages. Its ClientHello is the 128-byte `exampleBytes`. -/

open TlsEngine.QuicExample (handshakeService)
open QuicConnSpec.TrackedWitness (pad flushed sendOut atMost_empty)

theorem exampleBytes_len : exampleBytes.length = 128 := by decide +kernel

theorem exampleBytes_ne : exampleBytes ≠ [] := by
  intro empty
  have := exampleBytes_len
  rw [empty] at this
  simp at this

/-- The client's first Initial: its 8-byte Destination Connection ID, its
1-byte Source Connection ID, no token, a one-byte packet number. -/
def helloHdr : Header :=
  { address := exampleAddress, destinationId := List.replicate 8 7, sourceId := [1], token := [],
    bits := 8, truncated := 0, keyPhase := false }

/-- RFC 9000 sections 14.1 and 19.6: the ClientHello in a CRYPTO frame (132
bytes), padded to a 1200-byte Initial packet (frames take 1164 bytes with
this header, `PacketBytes`). -/
def helloFrames : List Frame := [.crypto 0 exampleBytes] ++ pad 1032

def h1 : Machine := exampleWritten
def h2 : Machine := recordSend h1 .initial 0 1200 helloHdr helloFrames
def h3 : Machine := flushed h2 1200 exampleAddress
def h4 : Machine := { expirePaths h3 (max h3.now 1) with now := max h3.now 1 }

/-- The state after a clock step to 1 straight from the start. -/
def u1 : Machine := { expirePaths exampleStart (max exampleStart.now 1) with
  now := max exampleStart.now 1 }

set_option linter.unusedSimpArgs false in
/-- Evaluates the premises of a step on this section's concrete states. -/
macro "hsimp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp [-List.reduceReplicate,
  h1, h2, h3, h4, u1, exampleWritten, exampleStart, exampleConfig, exampleAddress, helloHdr,
  helloFrames, exampleBytes_len, exampleBytes_ne, initial,
  List.foldl_append, frames_bytes_append, FrameBytes,
  PacketBytes, TagBytes, SampleRoom, VarintBytes,
  recordSend, flushed, expirePaths, CurrentBytes, OutstandingBytes,
  FlightBytes, SpaceFlight, Live, Retiring, KeysSpent, Unusable, SendFrame, FrameAllowed,
  WellFormedFrame, OldLevelFrame, UsableDestination, ActivePeer, PeerCid, NumberEncoding,
  IdOnPath, Probing, ProbingFrame, SendPermit, InFlight, CountsInFlight,
  Eliciting, CloseFrame, ExceedsConfidentiality, SpaceAead, InitialWindow, Error.code,
  Error.Transport, SentHeld, setAt, usableCid, IdleDue, EffectiveIdle, sendFrameState, Tracked,
  Space.rank, List.range_succ, List.range_zero] $[$loc]?)

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem helloWrite : Step exampleStart (.write .initial exampleBytes) [] h1 :=
  .write (by simp [Live, exampleStart, initial]) rfl (by simp [exampleStart, initial])
    (by simp [exampleStart, initial]) (by simp [exampleStart, initial]; exact exampleBytes_length)

theorem helloSend : Step h1 (.send .initial 0 1200 helloHdr helloFrames)
    (sendOut h1 .initial 0 1200 helloHdr helloFrames) h2 := by
  refine .send (after := 1) ?_ ?_ (.next (by hsimp) (by decide) (fun _ => rfl)) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ => atMost_empty _ (by hsimp))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (.inl (by refine ⟨?_, ?_, ⟨exampleAddress, ?_, ?_⟩, ?_, ?_⟩ <;> hsimp))
  all_goals hsimp

theorem helloFlush : Step h2 (.flush 1200) [.datagram 1200 exampleAddress] h3 := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals hsimp

theorem helloClock : Step h3 (.clock 1) [] h4 := by
  have out : (if (h3.recoveryDeadline.isSome && decide (h3.recoveryDeadline.getD 0 ≤ max h3.now 1))
      then [Effect.recoveryTime] else []) = [] := by hsimp
  rw [← out]
  exact .clock (by hsimp) (by hsimp) (by simp only [IdleDue, EffectiveIdle]; hsimp)

/-- Fable's open point: `Step.clock` takes `.clock 1` straight after `initial`. -/
theorem unsentClock : Step exampleStart (.clock 1) [] u1 := by
  have out : (if (exampleStart.recoveryDeadline.isSome &&
      decide (exampleStart.recoveryDeadline.getD 0 ≤ max exampleStart.now 1))
      then [Effect.recoveryTime] else []) = [] := by hsimp
  rw [← out]
  exact .clock (by hsimp) (by hsimp) (by simp only [IdleDue, EffectiveIdle]; hsimp)

theorem example_start_ok : ∃ role aead config localId original peer token address validatedToken,
    (InitialChoice role localId original peer ∧ LocalValid config ∧
      (role = .client → config.originalVersion ∈ config.versions ∧
        config.compatibleVersions.Sublist config.versions ∧ InitialTokenFits localId token)) ∧
    exampleStart = initial role aead config localId original peer token address validatedToken :=
  ⟨.client, .aes128Gcm, exampleConfig, [1], List.replicate 8 7, List.replicate 8 7, [],
    exampleAddress, false,
    ⟨by simp [InitialChoice], by simp [LocalValid, KnownVersion, exampleConfig],
      fun _ => ⟨by simp [exampleConfig], by simp [exampleConfig],
        (initial_token_fits_iff _ _).mpr (by simp [VarintBytes])⟩⟩, rfl⟩

def helloState : Nat → Machine
  | 0 => exampleStart | 1 => h1 | 2 => h2 | 3 => h3 | _ => h4

def helloEvent : Nat → Event
  | 0 => .write .initial exampleBytes
  | 1 => .send .initial 0 1200 helloHdr helloFrames
  | 2 => .flush 1200
  | _ => .clock 1

def helloOutput : Nat → List Effect
  | 0 => []
  | 1 => sendOut h1 .initial 0 1200 helloHdr helloFrames
  | 2 => [.datagram 1200 exampleAddress]
  | _ => []

/-- A client that takes its ClientHello from TLS, sends it in a padded
Initial packet, flushes the datagram, and then lets the clock move to 1. -/
def helloTrace : Trace where
  steps := 4
  state := helloState
  event := helloEvent
  output := helloOutput
  start := example_start_ok
  valid n lt := by
    match n, lt with
    | 0, _ => exact helloWrite
    | 1, _ => exact helloSend
    | 2, _ => exact helloFlush
    | 3, _ => exact helloClock

/-- The client that lets the clock move before it takes the ClientHello. -/
def unsentHelloTrace : Trace where
  steps := 1
  state n := if n = 0 then exampleStart else u1
  event _ := .clock 1
  output _ := []
  start := example_start_ok
  valid n lt := by
    match n, lt with
    | 0, _ => exact unsentClock

theorem example_start_now : exampleStart.now = 0 := by hsimp

/-- Step 3 of `helloTrace` moves the clock forward, so `TlsQuiet` is applied
there and is not empty. -/
theorem hello_advances : Advances helloTrace 3 :=
  ⟨by decide, 1, rfl, by show h3.now < 1; hsimp⟩

theorem hello_only_advance (adv : Advances helloTrace k) : k = 3 := by
  obtain ⟨lt, now, event, _⟩ := adv
  match k, lt with
  | 0, _ => simp [helloTrace, helloEvent] at event
  | 1, _ => simp [helloTrace, helloEvent] at event
  | 2, _ => simp [helloTrace, helloEvent] at event
  | 3, _ => rfl

theorem handshake_events_one :
    handshakeService.events.take 1 =
      [TlsEngine.QuicEvent.sent .initial (.clientHello TlsEngine.HandshakeExample.quicHello)] := by
  simp [handshakeService, TlsEngine.QuicExample.handshakeEvents]

/-- No byte string that is empty starts with a handshake message: the message
type and length come first (RFC 8446 section 4). -/
theorem no_message_in_empty : ¬ ∃ m rest, Tls.handshakeG.syn m ∧
    ([] : List UInt8) = Tls.handshakeG.enc m ++ rest := by
  rintro ⟨m, rest, _, bad⟩
  simp [Tls.handshakeG, Tls.u8] at bad

theorem clientState1_unfinished : TlsEngine.QuicExample.clientState1.serverFinished = false :=
  TlsEngine.QuicExample.clientState1_is.2.2.2.2.2.2.2.2.2

/-- The walk's position at `helloTrace`'s clock step is 1. -/
theorem hello_stage : StageAt handshakeService helloTrace 3 1 := by
  refine ⟨by simp [handshakeService, TlsEngine.QuicExample.handshakeEvents], ?_, ?_, ?_⟩
  · intro space
    rw [handshake_events_one]
    cases space <;>
      simp [TlsSent, Trace.run, helloTrace, helloEvent, TlsEngine.eventsSent, LevelBytes, levelOf,
        exampleBytes, exampleCodec]
  · intro space
    refine ⟨[], ?_, no_message_in_empty⟩
    rw [handshake_events_one]
    simp [TlsReceived, Trace.run, helloTrace, helloOutput, sendOut, DeliveredData,
      TlsEngine.eventsReceived, LevelBytes]
  · rw [handshake_events_one]
    simp [Secrets, secretOf, helloTrace, helloEvent, TlsEngine.eventsSecrets]

/-- RFC 9001 sections 4.1.3 and 4.1.4: the client that sends its ClientHello
before the clock moves meets `TlsQuiet` on TLS's full walk, at position 1. -/
theorem hello_tls_quiet : TlsQuiet handshakeService helloTrace := by
  intro k adv _
  obtain rfl := hello_only_advance adv
  refine ⟨1, hello_stage, TlsEngine.QuicExample.handshakeService_quiet_one, ?_⟩
  rintro ⟨c, at1, server, _⟩
  simp [handshakeService, TlsEngine.QuicExample.handshakeStates] at at1
  subst at1
  rw [clientState1_unfinished] at server
  cases server

/-- RFC 9001 section 4.1.3: a client that lets the clock move before it takes
the ClientHello TLS has for it breaks `TlsQuiet`. Position 0 owes the
ClientHello; every later position has handed it over, but the connection was
given nothing. -/
theorem unsent_hello_not_quiet : ¬ TlsQuiet handshakeService unsentHelloTrace := by
  intro quiet
  have adv : Advances unsentHelloTrace 0 :=
    ⟨by decide, 1, rfl, by show exampleStart.now < 1; rw [example_start_now]; decide⟩
  have live : Live (unsentHelloTrace.state 0).phase := by
    show Live exampleStart.phase; hsimp
  obtain ⟨p, stage, q, _⟩ := quiet 0 adv live
  match p, stage, q with
  | 0, _, q => exact TlsEngine.QuicExample.handshakeService_not_quiet_zero q
  | p + 1, stage, _ =>
    have written := stage.written .initial
    have first : handshakeService.events.take (p + 1) =
        TlsEngine.QuicEvent.sent .initial (.clientHello TlsEngine.HandshakeExample.quicHello) ::
          (handshakeService.events.drop 1).take p := by
      simp [handshakeService, TlsEngine.QuicExample.handshakeEvents]
    have nothing : TlsSent unsentHelloTrace.run .initial 0 = [] := rfl
    have ne : TlsEngine.Codec.encode exampleCodec
        (.clientHello TlsEngine.HandshakeExample.quicHello) ≠ [] := exampleBytes_ne
    rw [nothing, first] at written
    simp [TlsEngine.eventsSent, LevelBytes, levelOf, ne] at written

#print axioms TlsEngine.QuicExample.handshakeService_not_quiet_zero
#print axioms TlsEngine.QuicExample.handshakeService_quiet_one
#print axioms helloSend
#print axioms unsentClock
#print axioms hello_advances
#print axioms hello_stage
#print axioms hello_tls_quiet
#print axioms unsent_hello_not_quiet

end QuicConnSpec.TlsFit
