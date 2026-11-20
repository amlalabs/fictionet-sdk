import TcpLive.One

/-!
# The pair statements

Liveness design, sections 3.4 and 4.2. Two connection machines at the
moments of one run, and the two one-way paths between them. The hypothesis
on runs is `Pair.Fair`: both ends are scheduled fairly, and each path loses
only finitely often (owner's decision 2 of the design, 2026-11-19: finite
loss, not the classic fair channel). The reader reads (`Course.Reads` with
`Fair.up`).

`Pair.Inv` and `ReadPrefix` are the two-ended safety the liveness proofs
rest on (unit T4, owner's decision 5: its own unit, its statement reviewed
first). They are stated here for that review; see the open question on
`Flow.Inv`.

| Statement | Peer's steps fair | Reader reads | Finite loss | Peer closes |
|---|---|---|---|---|
| `WrittenDelivered` | yes | yes | yes | no |
| `FinAcknowledged` | yes | yes | yes | no |
| `CloseFinishes` | yes | yes | yes | yes |
| `BothEstablished` | yes | no | yes | no |
-/

namespace TcpSpec.Live

open Machines Aeneas.Std

/-- A one-way path between two machines of one run: what the first has given
by each moment, and what the second has taken (design, section 3.4). TCP's
proofs use this and nothing below it; the stack theorem proves its
hypotheses of the real path (seam, IP, network, IP, seam). -/
structure Path (α : Type) where
  sent : Nat → List α
  got : Nat → List α

namespace Path

variable {α : Type}

/-- `x` was given in the move at moment `i`. -/
def GivenAt (p : Path α) (i : Nat) (x : α) : Prop := x ∈ (p.sent (i + 1)).drop (p.sent i).length

/-- `x` was taken in the move at moment `j`. -/
def TakenAt (p : Path α) (j : Nat) (x : α) : Prop := x ∈ (p.got (j + 1)).drop (p.got j).length

/-- After the last loss, everything given is taken. RFC 791 section 1.2 gives
IP no end-to-end reliability, and RFC 9293 section 3.8 expects segments to be
lost and duplicated. Finite loss asks only that the losses stop. A run in
which the path loses forever has no `FiniteLoss`, and with a finite R2 TCP
still ends it by `SilenceTimesOut`. -/
def FiniteLoss (p : Path α) : Prop :=
  ∃ n₀, ∀ i, n₀ ≤ i → ∀ x, p.GivenAt i x → ∃ j, i ≤ j ∧ p.TakenAt j x

/-- Nothing arrives that was not sent: every item taken was given at the same
moment or before. Duplicates are allowed. -/
def Carries (p : Path α) : Prop := ∀ j x, p.TakenAt j x → ∃ n, n ≤ j ∧ p.GivenAt n x

/-- Nothing arrives later than `life` after it was given, by the two
machines' clocks. -/
def Within (p : Path α) (sentClock gotClock : Nat → Tick) (life : Tick) : Prop :=
  ∀ j x, p.TakenAt j x → ∃ n, n ≤ j ∧ p.GivenAt n x ∧ gotClock (j + 1) ≤ sentClock (n + 1) + life

end Path

variable {srcW srcR srcA srcB : IssSource} {k : Reserve} {startW startR startA startB : Shell}

/-- The path from writer `w` to reader `r`: the segments `w` gave IP, and the
segments `r` took from IP. -/
def path (w : Course srcW k startW) (r : Course srcR k startR) : Path Segment :=
  ⟨fun i => sentSegments (w.state i), fun i => takenSegments (r.state i)⟩

/-- Two connections and the paths between them, at the moments of one run
(design, section 4.2).

- `carried`: every segment an end takes was sent by the other end. Segments
  from elsewhere (old duplicates of another connection, an attacker) are a
  different statement.
- `fresh`: nothing arrives later than the MSL after it was sent. RFC 9293
  section 3.4.1 rests the uniqueness of sequence numbers on the MSL, and
  section 3.4.2 takes it to be 2 minutes.
- `once`: each end is one life (`Course.OneLife`). -/
structure Pair (srcA srcB : IssSource) (k : Reserve) (startA startB : Shell) where
  a : Course srcA k startA
  b : Course srcB k startB
  carried : (path a b).Carries ∧ (path b a).Carries
  fresh : (path a b).Within a.clock b.clock msl ∧ (path b a).Within b.clock a.clock msl
  once : a.OneLife ∧ b.OneLife

/-- The hypothesis on runs: both ends are scheduled fairly, and both paths
lose only finitely often (design, section 3; owner's decision 2). -/
structure Pair.Fair (p : Pair srcA srcB k startA startB) : Prop where
  a : p.a.Fair
  b : p.b.Fair
  ab : (path p.a p.b).FiniteLoss
  ba : (path p.b p.a).FiniteLoss

/-! ## The two-ended invariant, for review -/

/-- A segment the writer may still deliver to the reader at moment `i`: one
it holds for IP, or one it gave IP less than an MSL ago by the reader's
clock. Older segments cannot arrive (`Pair.fresh`). -/
def Recent (w : Course srcW k startW) (r : Course srcR k startR) (i : Nat) (p : Segment) :
    Prop :=
  p ∈ queuedSegments (w.state i) ∨
    ∃ n, n < i ∧ (path w r).GivenAt n p ∧ r.clock i ≤ w.clock (n + 1) + msl

/-- The stream offset of a segment's first data octet, as the reader would
place it: its sequence number taken nearest to the reader's next expected
position (RFC 9293 section 3.4 and RFC 1982 serial arithmetic, `liftSeq`),
less the writer's ISS and SYN. -/
def readOffset (w r : Shell) (p : Segment) : Int :=
  liftSeq (w.engine.tcb.iss + 1 + (units r : Int)) p.seq + (if p.syn then 1 else 0) -
    (w.engine.tcb.iss + 1)

/-- The invariant of one direction, writer `w` to reader `r`, at moment `i`
(design, section 5.2, `Pair.Inv`).

- `given`: what `r`'s application was given is the writer's stream, in
  order. This is `ReadPrefix`.
- `window`: SND.UNA =< RCV.NXT =< SND.NXT, counted from the writer's ISS + 1
  (RFC 9293 section 3.3.1, Figures 3 and 4: the receiver has at most what was
  sent and at least what is acknowledged).
- `slices`: every octet of a recent segment that the reader would place at or
  past its next expected position is the writer's octet there (section 3.4:
  every octet has a sequence number).
- `acks`: every recent acknowledgment from the reader is at or below the
  reader's RCV.NXT (section 3.4: an acknowledgment of X means every octet
  before X was received). RSTs are left out: a RST's ACK field answers the
  segment it resets (section 3.10.7.1), not the stream.

Open question for the review: `slices` and `acks` place a segment by its
32-bit sequence number. They hold only if the writer does not move more than
half the sequence space within an MSL. RFC 9293 section 3.4.1 notes that a
connection at a high data rate can "overlap sequence numbers within the MSL"
and recommends the Timestamp Option there. RFC 7323 section 5 (PAWS) is that
mechanism. A proof needs either a rate bound as a hypothesis of `Pair` or
PAWS in the invariant. -/
structure Flow.Inv (w : Course srcW k startW) (r : Course srcR k startR) (i : Nat) : Prop where
  given : ∀ (n : Nat) x, (read (r.state i))[n]? = some x → w.WroteAt i n x
  window : holdsSequence (w.state i).engine.tcb.state = true →
    holdsSequence (r.state i).engine.tcb.state = true →
    (w.state i).engine.tcb.sndUna - ((w.state i).engine.tcb.iss + 1) ≤ (units (r.state i) : Int) ∧
      (units (r.state i) : Int) ≤ (w.state i).engine.tcb.sndNext - ((w.state i).engine.tcb.iss + 1)
  slices : ∀ p, Recent w r i p → ∀ (n : Nat) x, p.data[n]? = some x →
    (units (r.state i) : Int) ≤ readOffset (w.state i) (r.state i) p + n →
    w.WroteAt i (readOffset (w.state i) (r.state i) p + n).toNat x
  acks : ∀ p, Recent r w i p → p.rst = false → ∀ ack, p.ack = some ack →
    holdsSequence (w.state i).engine.tcb.state = true →
    liftSeq (w.state i).engine.tcb.sndUna ack - ((w.state i).engine.tcb.iss + 1) ≤
      (units (r.state i) : Int)

/-- The two-ended invariant: both directions, at moment `i`. -/
def Pair.Inv (p : Pair srcA srcB k startA startB) (i : Nat) : Prop :=
  Flow.Inv p.a p.b i ∧ Flow.Inv p.b p.a i

/-- Safety: what `b`'s application was given is a prefix of the stream
`a`'s TCP took (design, section 4.2, `read_prefix`; owner's decision 5). The
offsets line up because `read` is in order from offset 0 and every given
octet is `a`'s octet at its offset. RFC 9293 section 3.6: "A TCP
implementation will reliably deliver all buffers SENT"; section 3.4: in
order by sequence number. It needs `Pair.fresh` (section 3.4.1). The
direction from `b` to `a` is the same statement for the pair with its ends
swapped. -/
def ReadPrefix (srcA srcB : IssSource) (k : Reserve) (startA startB : Shell) : Prop :=
  ∀ (p : Pair srcA srcB k startA startB) i (n : Nat) x,
    (read (p.b.state i))[n]? = some x → p.a.WroteAt i n x

/-- The invariant holds at every moment of every pair. `ReadPrefix` is its
`given` clause. -/
def InvHolds (srcA srcB : IssSource) (k : Reserve) (startA startB : Shell) : Prop :=
  ∀ (p : Pair srcA srcB k startA startB) i, p.Inv i

/-! ## The liveness statements -/

/-- (E) Every octet written is delivered in order, or an end is told.

RFC 9293 section 3.6: "A TCP implementation will reliably deliver all
buffers SENT before the connection was CLOSED". Section 3.8.1 and RFC 6298
section 5 retransmit what is not acknowledged; with finite loss a
retransmission arrives, and the receiver acknowledges it (section 3.8.6.3,
within half a second, MUST-40) and delivers it (section 3.9.1.3). The reader
must let the window open (`Course.Reads`): section 3.8.6.1 keeps a sender
connected to a peer that holds its window shut and answers probes (MUST-37).

`b` being told is a way out: `b`'s application may ABORT, which discards
text not yet delivered (section 3.10.5), and `a` may have closed by then.
-/
def WrittenDelivered (srcA srcB : IssSource) (k : Reserve) (startA startB : Shell) : Prop :=
  ∀ p : Pair srcA srcB k startA startB, p.Fair → p.b.Reads → ∀ i,
    ∃ j, i ≤ j ∧ ((∀ (n : Nat) x, p.a.WroteAt i n x → (read (p.b.state j))[n]? = some x) ∨
      Told (p.a.state i) (p.a.state j) ∨ Told (p.b.state i) (p.b.state j) ∨
      Exhausted (p.a.state j) ∨ Exhausted (p.b.state j))

/-- (F) Our FIN is acknowledged, or `a` is told.

RFC 9293 section 3.10.4: CLOSE queues a FIN after the text queued before it;
section 3.6: the FIN is retransmitted until acknowledged, like text; section
3.10.7.4, fifth step: its acknowledgment moves FIN-WAIT-1 to FIN-WAIT-2,
CLOSING to TIME-WAIT, and LAST-ACK to CLOSED (`ackFin`), the last with
`.closed` (`ClosedTold`). `.closed` also answers `a`'s own ABORT in CLOSING
or LAST-ACK (section 3.10.5). -/
def FinAcknowledged (srcA srcB : IssSource) (k : Reserve) (startA startB : Shell) : Prop :=
  ∀ p : Pair srcA srcB k startA startB, p.Fair → p.b.Reads → ∀ i, CloseTaken (p.a.state i) →
    ∃ j, i ≤ j ∧ (FinAcked (p.a.state j) ∨ ClosedTold (p.a.state i) (p.a.state j) ∨
      Told (p.a.state i) (p.a.state j) ∨ Exhausted (p.a.state j) ∨ Exhausted (p.b.state j))

/-- (F) The close finishes at both ends, when `b`'s application closes once it
is given the end of `a`'s stream.

RFC 9293 section 3.6 treats CLOSE as simplex: "The user who CLOSEs may
continue to RECEIVE until the TCP receiver is told that the remote peer has
CLOSED also", and a connection may stay half-closed for good (section
3.6.1), so `answers` is needed. With it, `b` sends its FIN, `a` acknowledges
it, `b` leaves LAST-ACK (section 3.10.7.4) and `a` leaves TIME-WAIT after
2 MSL (section 3.6, `TimeWaitEnds`). `Ended` is CLOSED or LISTEN; with
`Pair.once` an end that has ended stays so. In `answers`, an end that is
already CLOSED owes no CLOSE. -/
def CloseFinishes (srcA srcB : IssSource) (k : Reserve) (startA startB : Shell) : Prop :=
  ∀ p : Pair srcA srcB k startA startB, p.Fair → p.b.Reads →
    (∀ n, EndGiven (p.b.state n) →
      ∃ m, n ≤ m ∧ (CloseTaken (p.b.state m) ∨ Ended (p.b.state m))) →
    ∀ i, CloseTaken (p.a.state i) →
      ∃ j, i ≤ j ∧ ((Ended (p.a.state j) ∧ Ended (p.b.state j)) ∨
        Told (p.a.state i) (p.a.state j) ∨ Told (p.b.state i) (p.b.state j) ∨
        Exhausted (p.a.state j) ∨ Exhausted (p.b.state j))

/-- (G) Both ends become established: once `a` is ESTABLISHED, `b` is
ESTABLISHED or later, or an end is told, or `b` is back in LISTEN.

`OpeningEnds` gives "established or failed" at each end; this is the
agreement. RFC 9293 section 3.5 (Figure 6, the three-way handshake): `a`
enters ESTABLISHED on the SYN,ACK and sends the ACK of `b`'s SYN; if that
ACK is lost, `b` retransmits its SYN,ACK (section 3.8.1) and `a` answers it
again (section 3.10.7.4, first step: an unacceptable segment gets an ACK).
A passive `b` that `a` resets returns to LISTEN without telling its user
(section 3.10.7.4); `a` is told of its own ABORT. -/
def BothEstablished (srcA srcB : IssSource) (k : Reserve) (startA startB : Shell) : Prop :=
  ∀ p : Pair srcA srcB k startA startB, p.Fair → ∀ i, PastOpening (p.a.state i) →
    ∃ j, i ≤ j ∧ (PastOpening (p.b.state j) ∨ Told (p.a.state i) (p.a.state j) ∨
      Told (p.b.state i) (p.b.state j) ∨ (p.b.state j).engine.tcb.state = .listen ∨
      Exhausted (p.a.state j) ∨ Exhausted (p.b.state j))

end TcpSpec.Live
