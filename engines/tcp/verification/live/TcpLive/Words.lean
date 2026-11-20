import TcpLive.Course

/-!
# The words of the TCP liveness statements

Liveness design, section 4: the vocabulary the statements use, as facts about
one state of `TcpSpec.shell` or about two states of one course. Definitions
only.

Three words differ from the design's sketch:

- `Told` compares two states. In the sketch's form, a notice given before the
  moment a statement starts from counts, so one earlier reset of the machine
  would satisfy every later statement and they would say nothing.
- What the writer wrote is read off the TCB by sequence position (`Holds`),
  not off the write commands in the trace. A write the engine refused
  (`stepCore` answers `.error .resources` or `.error .closing`) is in the trace
  but was never taken into the stream, and RFC 9293 section 3.10.2 does not
  ask TCP to deliver it. In the sketch's form `read_prefix` is false.
- `WorkLeft` asks for a state that holds sequence space. In the sketch's form
  it holds in LISTEN with queued text, and `SilenceTimesOut` is false there.
-/

namespace TcpSpec.Live

open Machines Aeneas.Std

/-! ## What the application was given -/

/-- Every notice for the application so far, in order: those it has pulled
(`trace.up`), then those the engine still holds (`userQueue`). A pull moves
the head of the queue to the end of the trace, and a step appends to the
queue, so along a course this list only grows at its end. -/
def notices (s : Shell) : List Effect := s.trace.up ++ s.engine.userQueue

/-- The notices given between two states: those of `s'` past the ones `s`
already had. -/
def noticesSince (s s' : Shell) : List Effect := (notices s').drop (notices s).length

/-- A notice that the connection failed. RFC 9293 section 3.8.3 (c) closes
the connection when R2 is reached, and section 3.10.8 then signals "error:
connection aborted due to user timeout" (`.error .timeout`). A reset, from the
peer or from the engine, is signalled "connection reset" (sections 3.10.5, 3.10.7.3
and 3.10.7.4, `.reset`); the spec gives `.reset` with every failure, the
timeout included (`poll`, `receiveReset`, `receiveIcmp`, `abort`). -/
def Failure (u : Effect) : Prop := u = .reset ∨ u = .error .timeout

/-- The application was told the connection failed, after `s` and by `s'`. -/
def Told (s s' : Shell) : Prop := ∃ u ∈ noticesSince s s', Failure u

/-- The application was told the connection closed, after `s` and by `s'`.
`.closed` is given when the TCB is deleted at the end of a normal close: our
FIN acknowledged in LAST-ACK (RFC 9293 section 3.10.7.4, `receiveAck`), the
end of TIME-WAIT (section 3.10.8, `poll`), and a reset in TIME-WAIT
(`receiveReset`). The application's own ABORT in CLOSING, LAST-ACK or
TIME-WAIT (section 3.10.5) and its CLOSE in LISTEN or SYN-SENT (section
3.10.4) give it too. -/
def ClosedTold (s s' : Shell) : Prop := Effect.closed ∈ noticesSince s s'

/-- The application was given the end of the peer's stream: "connection
closing" (RFC 9293 sections 3.6 and 3.10.7.4, eighth step; `.endOfStream`). -/
def EndGiven (s : Shell) : Prop := Effect.endOfStream ∈ s.trace.up

/-- The octets the application was given, in order: the text of every
`.data` notice it pulled (RFC 9293 sections 3.9.1.3 and 3.10.3). Text still
in the engine's queue is not yet given. -/
def read (s : Shell) : List UInt8 :=
  s.trace.up.flatMap fun
    | .data span => span.bytes
    | _ => []

/-! ## The connection's states -/

/-- The connection is opening: SYN-SENT or SYN-RECEIVED (RFC 9293 section
3.3.2), or held for the application's admission (`pending`, the spec's
SEND-in-LISTEN of section 3.10.2, ended by `pendingUntil`). -/
def Opening (s : Shell) : Prop :=
  s.engine.tcb.state = .synSent ∨ s.engine.tcb.state = .synReceived ∨
    s.engine.tcb.state = .pending

/-- The connection is ESTABLISHED or in a later state: a synchronized state
(RFC 9293 section 3.3.2) other than SYN-RECEIVED. -/
def PastOpening (s : Shell) : Prop :=
  synchronized s.engine.tcb.state = true ∧ s.engine.tcb.state ≠ .synReceived

/-- The connection holds no sequence space: CLOSED, LISTEN or `pending`
(RFC 9293 section 3.3.2; `holdsSequence`). -/
def Ended (s : Shell) : Prop := holdsSequence s.engine.tcb.state = false

/-- The application has called CLOSE and the engine took it (RFC 9293
section 3.10.4: queued in SYN-RECEIVED, ESTABLISHED and CLOSE-WAIT). -/
def CloseTaken (s : Shell) : Prop := s.engine.tcb.closeQueued = true

/-- Our FIN is acknowledged: SND.UNA is past it (RFC 9293 section 3.10.7.4,
fifth step, FIN-WAIT-1, CLOSING and LAST-ACK; `ackFin` tests the same). A FIN
acknowledged in LAST-ACK deletes the TCB at once and gives `.closed`, so the
statements say `FinAcked ∨ ClosedTold`. -/
def FinAcked (s : Shell) : Prop :=
  ∃ f, s.engine.tcb.finSeq = some f ∧ f < s.engine.tcb.sndUna

/-- Work is left for the sender: sequence space is outstanding, or text or a
FIN waits to be sent, on a connection that holds sequence space. RFC 6298
(5.1) to (5.3) keep the retransmission timer running while anything is
outstanding; RFC 9293 section 3.9.1.2 does not let data wait indefinitely;
section 3.10.4 sends the FIN after the queued text.

The design's sketch has no state clause. Without it the word holds in
LISTEN, where `returnToListen` keeps queued text for a later connection
(section 3.10.7.4) and nothing is sent or timed until a SYN comes. -/
def WorkLeft (s : Shell) : Prop :=
  holdsSequence s.engine.tcb.state = true ∧
    (s.engine.tcb.sndUna < s.engine.tcb.sndNext ∨ s.engine.tcb.unsent ≠ [] ∨
      (s.engine.tcb.closeQueued = true ∧ s.engine.tcb.finSeq = none))

/-- The machine is out of its 64-bit domain: a counter or position is within
a cycle of its limit (`Engine.Spent`), or a deadline is at or past the
clock's last value (`horizon`, `2 ^ 62 - 2 ^ 34` milliseconds). The wake is
`none` for such a deadline (`TcpSpec.wake`), so a fair clock owes nothing.
Owner's decision 1 of the design (2026-11-19): no spec change; every
statement carries this case, since the statements are about the real 64-bit
machine. -/
def Exhausted (s : Shell) : Prop :=
  s.engine.Spent ∨ ∃ d ∈ deadlines s.engine.tcb, horizon ≤ d

/-! ## The writer's stream -/

/-- The octet at offset `k` of the writer's stream is `x` in this state: it
is held in the retransmission queue or in the unsent text, at sequence
position ISS + 1 + `k`, on a connection that is ESTABLISHED or later.

RFC 9293 section 3.4: every octet sent has a sequence number, and the first
data octet follows the SYN ("the SYN is considered to occur before the first
actual data octet", same section), which occupies ISS. A queue entry
keeps its octets from `start`, after its SYN if it carries one (sections
3.3.1 and 3.10.8, `Sent`); unsent text follows SND.NXT. Only states past the
opening count: text the application wrote in SYN-SENT and that a CLOSE then
deleted (section 3.10.4: "return 'error: closing' responses to any queued
SENDs") was never the stream's, and text written while opening is held again
once the connection is established, before any of it is sent (`sending`). -/
def Holds (s : Shell) (k : Nat) (x : UInt8) : Prop :=
  PastOpening s ∧
    ((∃ e ∈ s.engine.tcb.outstanding, ∃ n : Nat, e.data[n]? = some x ∧
        e.start + (if e.syn then 1 else 0) + (n : Int) = s.engine.tcb.iss + 1 + (k : Int)) ∨
      (∃ n : Nat, s.engine.tcb.unsent[n]? = some x ∧
        s.engine.tcb.sndNext + (n : Int) = s.engine.tcb.iss + 1 + (k : Int)))

/-- The octets the writer's TCP took into its stream by moment `i`: offset
`k` held `x` at some moment up to `i`. RFC 9293 section 3.6: "A TCP
implementation will reliably deliver all buffers SENT before the connection
was CLOSED". An accepted write is held in the next state (`step_write_taken`
in `TcpEngineSpec/ByteStream.lean` is the TCB step). -/
def Course.WroteAt {src : IssSource} {k : Reserve} {start : Shell}
    (c : Course src k start) (i : Nat) (off : Nat) (x : UInt8) : Prop :=
  ∃ n, n ≤ i ∧ Holds (c.state n) off x

/-- The sequence units the receiver has taken in order from the peer since
its SYN: the text it delivered, the text ready to deliver, and the peer's
FIN once taken (RFC 9293 section 3.10.7.4, seventh and eighth steps). This is
RCV.NXT less the peer's ISS and its SYN, counted without wrap. -/
def units (s : Shell) : Nat :=
  s.engine.tcb.delivered + s.engine.tcb.ready.length + (if s.engine.tcb.peerFin then 1 else 0)

/-! ## What crosses IP -/

/-- The segments the machine gave IP, in order (RFC 9293 section 3.9.2). -/
def sentSegments (s : Shell) : List Segment :=
  s.trace.down.filterMap fun
    | .send o => some o.segment
    | _ => none

/-- The segments the machine still holds for IP. -/
def queuedSegments (s : Shell) : List Segment :=
  s.engine.ipQueue.filterMap fun
    | .send o => some o.segment
    | _ => none

/-- The segments the machine took from IP, in order. -/
def takenSegments (s : Shell) : List Segment :=
  s.trace.below.filterMap fun
    | .segment a => some a.segment
    | _ => none

/-- RFC 9293 section 3.4.2: "For this specification the MSL is taken to be 2
minutes". TIME-WAIT is twice this (`enterTimeWait`, `seconds 240`). -/
def msl : Tick := seconds 120

end TcpSpec.Live
