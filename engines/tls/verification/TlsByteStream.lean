import ByteStream.Service
import TlsProgress

/-!
RFC 8446 section 6.1: transport EOF does not authenticate TLS closure.
The read direction can end while TLS continues writing. Losing the write
direction or the whole transport must instead terminate TLS without trying
to send an alert through the broken direction.

This module connects the common stream's terminal events to actual TLS
steps. TlsIngress supplies bounded record framing and ordered read ends
for owned ranges. The application-data provider projection is separate.
-/

namespace TlsEngine.ByteStream

open _root_.ByteStream.Service

/-- Data belongs to the record framer. Local write completion and disposal
are not peer close_notify and do not manufacture a TLS receive end. -/
def controlInput : Event → Option Input
  | .data _ => none
  | .ended _ => some .transportEnd
  | .readFailed _ => some .transportEnd
  | .writeFailed _ => some .transportFailure
  | .failed _ => some .transportFailure
  | .writeFinished => none
  | .closed => none

theorem control_arrives {event : Event} {input : Input}
    (mapped : controlInput event = some input) : Arrives input := by
  cases event <;> simp only [controlInput, Option.some.injEq] at mapped
  all_goals cases mapped
  all_goals constructor

/-- The endpoint's real admission relation handles each mapped event.
Its existing descriptor reserve suffices; no data-buffer grant is needed. -/
theorem control_taken {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) {e : Endpoint} (reach : Reachable w k cfg e)
    {event : Event} {input : Input} (mapped : controlInput event = some input)
    (room : e.output.length + (cfg.ticketLimit + 6) ≤ cfg.outputLimit) :
    ∃ next, Transition w k cfg e (.input input) .silent next :=
  reachable_takes_arrival supported reach (control_arrives mapped) (by
    cases event <;> simp only [controlInput, Option.some.injEq, reduceCtorEq] at mapped
    all_goals cases mapped
    all_goals trivial) room
    (fun elapsed tick => by
      cases event <;> simp only [controlInput, Option.some.injEq, reduceCtorEq] at mapped <;>
        (subst mapped; cases tick))

/-- A transport's normal end and its truncation have the same TLS input.
Only a previously processed close_notify can establish clean TLS EOF. -/
theorem transport_end_is_not_authenticated {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {effects : List Effect}
    (step : Step w k cfg c .transportEnd d effects) : .cleanEnd ∉ effects := by
  cases step <;> simp

/-- RFC 8446 section 6.1: a transport that ends before the peer's
close_notify was processed is truncation. The step reports `truncatedEnd`,
fails the connection (no alert can follow the peer's end), and closes the
write side; it never reports a clean end. -/
theorem transport_end_truncated {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {effects : List Effect}
    (step : Step w k cfg c .transportEnd d effects) (open_ : c.readClosed = false) :
    effects = [.truncatedEnd, .failed 80, .closeWrite] ∧ d = erase c ∧ d.failed = true := by
  cases step with
  | cleanEnd closed => simp [open_] at closed
  | truncatedEnd => exact ⟨rfl, rfl, rfl⟩

/-- The step exists in a live state: the trace-check capture's case (a
connected client whose peer closes its write side after application data,
with no close_notify) has a truncation step and no other. -/
theorem connected_transport_end_truncated :
    Step HandshakeExample.codec HandshakeExample.crypto HandshakeExample.config
        HandshakeExample.connected .transportEnd (erase HandshakeExample.connected)
        [.truncatedEnd, .failed 80, .closeWrite] ∧
      HandshakeExample.connected.phase = .connected ∧
      ∀ d effects, Step HandshakeExample.codec HandshakeExample.crypto HandshakeExample.config
        HandshakeExample.connected .transportEnd d effects →
        effects = [.truncatedEnd, .failed 80, .closeWrite] := by
  have open_ : HandshakeExample.connected.readClosed = false := by
    simp [HandshakeExample.connected, HandshakeExample.afterFinished]
    rfl
  refine ⟨.truncatedEnd _ open_ ?_, rfl, fun d effects step =>
    (transport_end_truncated step open_).1⟩
  simp [HandshakeExample.connected, HandshakeExample.afterFinished]
  rfl

theorem read_failure_preserves_closed_read {w : Codec} {k : Crypto} {cfg : Config}
    (c : State) (closed : c.readClosed = true) (cause : Failure) :
    controlInput (.readFailed cause) = some .transportEnd ∧
      Step w k cfg c .transportEnd c [] :=
  ⟨rfl, .cleanEnd c closed⟩

/-- A write failure cannot be mistaken for read EOF after close_notify,
which would leave a live TLS sender attached to an unusable transport. -/
theorem write_failure_terminates (w : Codec) (k : Crypto) (cfg : Config)
    (c : State) (cause : Failure) :
    controlInput (.writeFailed cause) = some .transportFailure ∧
      ∃ effects, Step w k cfg c .transportFailure (erase c) effects ∧
        (erase c).failed = true ∧ (erase c).writeClosed = true ∧
        ∀ bytes, .wire bytes ∉ effects := by
  refine ⟨rfl, _, .transportFailure c, rfl, rfl, ?_⟩
  intro bytes
  cases c.failed <;> cases c.readClosed <;> simp

/-- Later write failure does not revoke an authenticated read end. -/
theorem authenticated_end_not_revoked {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {effects : List Effect} (closed : c.readClosed = true)
    (step : Step w k cfg c .transportFailure d effects) :
    .truncatedEnd ∉ effects := by
  cases step
  simp [closed]

theorem local_completion_is_not_eof :
    controlInput .writeFinished = none ∧ controlInput .closed = none := ⟨rfl, rfl⟩

#print axioms control_taken
#print axioms transport_end_is_not_authenticated
#print axioms write_failure_terminates
#print axioms authenticated_end_not_revoked
#print axioms transport_end_truncated
#print axioms connected_transport_end_truncated

end TlsEngine.ByteStream
