import TcpLive.Words

/-!
# The one-endpoint statements

Liveness design, section 4.1. Each is about one connection machine. The peer
may be anything and the network may lose everything. The only hypothesis on
the run is `Course.Fair`: this machine's own driver reaches its wakes and
pulls its outputs. Each statement is a `Prop`; unit T3 proves them. The
section 4.3 table:

| Statement | Own steps fair | Finite R2 |
|---|---|---|
| `OpeningEnds`, `OpeningExit` | yes | always (the SYN's R2) |
| `SilenceTimesOut` | yes | yes |
| `TimeWaitEnds` | yes | no |
| `KeepAliveEnds` | yes | no |
-/

namespace TcpSpec.Live

open Machines Aeneas.Std

variable (src : IssSource) (k : Reserve) (start : Shell)

/-- (A) An opening connection becomes established or fails.

RFC 9293 section 3.8.3: "SYN retransmissions MUST be handled in the general
way just described for data retransmissions", and "R2 for a SYN segment MUST
be set large enough to provide retransmission of the segment for at least 3
minutes (MUST-23)". The SYN's R2 is `Tcb.r2Syn`, always finite (`r2For`).
RFC 6298 (5.4) to (5.6) retransmit the SYN on each expiry. The admission
state `pending` ends at `pendingUntil` (`poll`).

The ways out: the connection leaves the opening states (`OpeningExit` says
where to), the application restarted R2 itself (`Course.Restarted`), or the
machine left its 64-bit domain. Segments from the peer are no way out: none
of them restarts the SYN's R2 (`finalize`, `advanced` needs SND.UNA to move,
which ends the opening). -/
def OpeningEnds : Prop :=
  ∀ c : Course src k start, c.Fair → ∀ i, Opening (c.state i) →
    ∃ j, i ≤ j ∧ (¬ Opening (c.state j) ∨ c.Restarted i j ∨ Exhausted (c.state j))

/-- (A) Where an opening connection goes when it leaves the opening states in
one move: ESTABLISHED or later, or the application was told it failed or
closed, or a passive connection is back in LISTEN.

- ESTABLISHED: RFC 9293 section 3.10.7.3 (SYN-SENT, the SYN,ACK) and section
  3.10.7.4 (SYN-RECEIVED, fifth step). CLOSE in SYN-RECEIVED enters
  FIN-WAIT-1 (section 3.10.4). One move may take several segments, so the
  state after it may be any state past ESTABLISHED.
- Told: a reset in SYN-SENT or an active SYN-RECEIVED (sections 3.10.7.3 and
  3.10.7.4, "connection refused" with `.reset`), the SYN's R2 (section 3.8.3,
  `.error .timeout`), a hard ICMP error (section 3.9.2.2), ABORT (section
  3.10.5), a refused or timed-out admission.
- Closed: the application's CLOSE in SYN-SENT (section 3.10.4: "Delete the
  TCB"), which the spec answers `.error .closing, .closed`.
- LISTEN: a reset of a passive SYN-RECEIVED connection returns it to LISTEN,
  and "The user need not be informed" (section 3.10.7.4, first step). -/
def OpeningExit : Prop :=
  ∀ (c : Course src k start) n, Opening (c.state n) → ¬ Opening (c.state (n + 1)) →
    PastOpening (c.state (n + 1)) ∨ Told (c.state n) (c.state (n + 1)) ∨
      ClosedTold (c.state n) (c.state (n + 1)) ∨ (c.state (n + 1)).engine.tcb.state = .listen

/-- (B) Silence ends in a timeout: with work left for the sender and no input
at all, the work is done or the application is told.

RFC 6298 (5.1) to (5.6): the retransmission timer runs while data is
outstanding, and each expiry sends the earliest unacknowledged segment again
and doubles the RTO. RFC 9293 section 3.8.3 (c): when the transmissions of
one segment reach R2, close the connection; section 3.10.8 signals the
user. Text waiting on a shut window is probed (section 3.8.6.1, MUST-36), and
the probe octet is outstanding, so the same timer covers it. Text waiting on
the sender's SWS rule is sent when the override timer fires (section
3.8.6.2.1).

`finite` is needed: section 3.8.3 (d) lets the application set R2 to
"infinity" (`setThresholds _ none`). `c.Took i j` is any input between `i`
and `j`: silence is the absence of it.

Check against the spec: a FIN that waits behind a shut window with no text
left is probed by `zeroWindowProbe` with a bare ACK, which holds no sequence
space, so no retransmission and no R2 follow it. That case ends only in
`Exhausted`, when the doubling probe interval reaches the limit. RFC 9293
section 3.8.6.1 asks for probes but sets no limit on them. -/
def SilenceTimesOut : Prop :=
  ∀ c : Course src k start, c.Fair → (∀ n, (c.state n).engine.tcb.r2 ≠ none) →
    ∀ i, WorkLeft (c.state i) →
      ∃ j, i ≤ j ∧ (¬ WorkLeft (c.state j) ∨ Told (c.state i) (c.state j) ∨ c.Took i j ∨
        Exhausted (c.state j))

/-- (C) TIME-WAIT ends: with no input, a connection in TIME-WAIT is deleted
and the application told `.closed`.

RFC 9293 section 3.6: TIME-WAIT lasts twice the MSL (MUST-13;
`enterTimeWait` arms `timeWaitUntil` 240 seconds on). Section 3.10.8: "If the
time-wait timeout expires on a connection, delete the TCB, enter the CLOSED
state, and return". A segment that arrives restarts the 2 MSL timeout
(section 3.10.7.4), so an input is a way out. A user timeout the application
set (`setUserTimeout`, section 3.9.1.1) may expire first, and that is a
failure the application is told of. -/
def TimeWaitEnds : Prop :=
  ∀ c : Course src k start, c.Fair → ∀ i, (c.state i).engine.tcb.state = .timeWait →
    ∃ j, i ≤ j ∧ (ClosedTold (c.state i) (c.state j) ∨ Told (c.state i) (c.state j) ∨
      c.Took i j ∨ Exhausted (c.state j))

/-- (D) A keep-alive that is never answered ends the connection, when
keep-alives are on.

RFC 9293 section 3.8.4: keep-alives are optional (MAY-5), off by default
(MUST-25), and sent only when nothing is outstanding and nothing was received
for an interval (MUST-26). "It MUST NOT interpret failure to respond to any
specific probe as a dead connection (MUST-29)". RFC 1122 section 4.2.3.6
says the same. Neither RFC says when to give up; the spec gives up after
`keepLimit` unanswered probes (`sendKeepAlive`), at least 2 (`ValidConfig`,
`setKeepAlive`), so one failed probe never ends the connection. Any segment
that arrives resets the count (`stepCore`, `.segment`), so an input is a way
out. So is the connection leaving the idle state by its own step, for
example a queued FIN going out at the next settle: `SilenceTimesOut` covers
the connection from there. -/
def KeepAliveEnds : Prop :=
  ∀ c : Course src k start, c.Fair → ∀ i, keepAliveEligible (c.state i).engine.tcb = true →
    ∃ j, i ≤ j ∧ (Told (c.state i) (c.state j) ∨ c.Took i j ∨
      keepAliveEligible (c.state j).engine.tcb = false ∨ Exhausted (c.state j))

end TcpSpec.Live
