import Std
import Init.Data.Rat

/-!
TCP requirements, independently of an implementation.

RFC 9293 sections 3.3 through 3.10 define the connection below. Sequence
positions in the TCB are lifted integers; segments carry residues modulo
the sequence space. A connection incarnation is one run, with no reuse of
its name. The ISS comes from an `IssSource` (section 3.4.1, `IssDrawn`).
The IP layer supplies demultiplexed segments with the header fields parsed,
the result of checksum verification over the pseudoheader (section 3.1),
whether the destination is broadcast or multicast, whether the source
address is valid (section 3.9.2.3, MUST-57 and MUST-63), and whether further
segments of this connection are queued behind this one (MUST-59); options
are parsed here.

Pending is application admission before LISTEN processes the retained SYN;
it is not an additional TCP wire state. Request, Accept and Reject name the
engine's realization of passive OPEN (section 3.9.1.1). Credit implements
queued RECEIVE calls (section 3.9.1.3). Output lists are ordered observations.

Choices the RFCs leave open are choices here. `Step` is a relation: a run
picks a `Choice` at every step, and `Allowed` admits the choices the RFCs
permit: a delayed ACK of less than half a second (section 3.8.6.3), reset or
discard on an illegal option length (section 3.1), and the congestion values
RFC 5681 gives only as upper bounds (IW, ssthresh on loss, the loss window,
the restart window, the per-ACK cwnd increase, slow start or congestion
avoidance when cwnd equals ssthresh), any retransmission timer schedule that
never retransmits a segment less than one RTO after its previous
transmission (RFC 6298 section 5; rules 5.1 to 5.3 are the default), and
clearing SRTT and RTTVAR after repeated backoff (RFC 6298 section 5, MAY).
Settings the RFCs leave to the
application or administrator are TCB fields with the ranges the RFCs give
(`ValidConfig`): Nagle on or off (section 3.7.4), the SWS override timeout
and Fs (section 3.8.6.2.1), Fr (section 3.8.6.2.2), R1 and R2 (section 3.8.3),
the challenge ACK limit and interval (RFC 5961 section 7, cited by section
3.10.7.4), byte counting or equation (3) in congestion avoidance (RFC 5681
section 3.1), the receive window scale, the buffer sizes and the receive MSS
limit MMS_R from the IP layer (section 3.7.1). The engine's dispatch event
picks how many octets to send, within the windows and the SWS and Nagle rules.

Every event carries the time it happens, and the TCB clock is set to it
before the event is processed, so every deadline and RTT sample is measured
from the event that sets it. A timer is a deadline in the TCB, serviced by a
poll event. `finalize` runs after every event and keeps the retransmission
timer, the R2 deadline, the persist timer, the SWS override timer and the
delayed ACK state consistent with the TCB (RFC 6298 section 5, RFC 9293
sections 3.8.3, 3.8.6.1, 3.8.6.2.1 and 3.8.6.3).

Every incarnation starts fresh: a new SYN (`startSyn`) resets the RTT
estimator to RFC 6298 section 2.1, the congestion state to RFC 5681 section
3.1, and the lost-SYN mark of RFC 6298 rule 5.7, so nothing learned by an
earlier incarnation in the same TCB carries over.

ACKs are aggregated (MUST-58): while the IP layer reports further segments
of this connection queued behind the one being processed, a bare ACK the
segment calls for is not sent but becomes an ACK due at once (`holdAcks`),
which the next segment's ACK or a data segment settles, and the engine
processes the queued segments one after another (`QueuedTogether`), so the
whole series is processed before any ACK goes (MUST-59).

Conformance (`Conforms`) is a `Run` of `Step` together with the engine's own
duties: every ISS comes from the clock-driven source (`IssDrawn`, MUST-8),
queued data and the FIN leave the queue whenever the windows allow
(`DispatchFair`, MUST-60), a deliverable TCB answers the user's RECEIVE
(`DeliveryPrompt`), queued segments are processed together
(`QueuedTogether`, MUST-59), and every deadline is serviced within the timer slack
(`TimersOnTime`, which with the slack setting gives MUST-40's half second).
Assumptions about the environment (the clock advances, the peer's segments
arrive, the application issues RECEIVEs) appear only as hypotheses of the
progress theorems.

Scope: RFC 9293 sections 3.1 to 3.10, with RFC 6298 sections 2 to 5, RFC
5681 sections 2 to 4.2 and RFC 7323 section 2. Where RFC 9293 gives an RFC
5961 mitigation as optional, this file takes it (exact RST sequence, challenge
ACKs on SYN, throttling). Left out, with reasons:
- Crash recovery and quiet time (sections 3.4.2 and 3.4.3): the engine keeps
  no state across a crash; the ISS source (`IssSource`) covers section 3.4.1.
- Path MTU discovery (sections 3.7.2 and 3.7.3) and jumbograms (section
  3.7.5): the path MTU is a TCB setting supplied by the IP layer.
- Sending keep-alives (section 3.8.4): optional (MAY-5), and when offered
  they MUST default to off (MUST-25). A peer's keep-alive (SEQ = RCV.NXT - 1,
  zero or one octet) is unacceptable and gets the ACK of section 3.10.7.4,
  which is the reply section 3.8.4 expects.
- ICMP input (section 3.9.2.2, ICMP parts of 3.8.3): ICMP belongs to the IP
  engine; this TCB sees only TCP segments.
- STATUS (section 3.10.6) and security compartments (appendix A.1): no
  engine interface uses them.
- Reopening from TIME-WAIT on a new SYN (MAY-2) and the timestamp-based
  TIME-WAIT rule (SHLD-4, RFC 6191): optional, and the second needs timestamps.
- ECN (SHLD-8, RFC 3168), timestamps, PAWS and RTTM (RFC 7323 sections 3
  to 5), SACK (RFC 2018): separate RFCs, outside the four named here. The
  emitted SYNs offer only MSS and Window Scale, so a peer never uses these
  options on a connection specified here (RFC 7323 section 3.2, RFC 2018
  section 2, RFC 3168 section 6.1.1 all need both SYNs to negotiate them).
- PUSH flags on SEND (MAY-15): not offered, so every SEND is treated as
  pushed and MUST-60 and MUST-61 apply.
- The RFC 5961 ACK value check (MAY-12): optional.
- Limiting fast recovery inflation to the outstanding segments (RFC 5681
  section 3.2 step 4, a MAY): not taken; every further duplicate ACK inflates.
- Connection records and multiplexing (MUST-41, MUST-42): this file is one
  connection; creating records, and LISTEN beside another block in SYN-SENT
  or SYN-RECEIVED, belong to the endpoint that holds many TCBs.
- Local address selection (MUST-43, MUST-44, MUST-45): the socket pair is
  fixed when the endpoint creates the TCB (the IP layer selects the source
  address before the first SYN), and every segment of the connection is sent
  and matched (`pairMatches`) with that pair.
- The Diffserv field, the TTL and source routes (MUST-48, MUST-49, MUST-51 to
  MUST-53) and IP options (MUST-50): IP header fields and IP options, set and
  read by the IP engine; the TCB passes no IP header to it.
- ERROR_REPORT (MUST-47): reports ICMP errors, which belong to the IP engine.
-/
namespace TcpSpec

/-- RFC 9293 section 3.3.2, with application admission before passive OPEN. -/
inductive State
  | closed | pending | listen | synSent | synReceived | established
  | finWaitOne | finWaitTwo | closeWait | closing | lastAck | timeWait
  deriving DecidableEq, Repr

/-- RFC 9293 section 3.4: all wire sequence arithmetic is modulo this size. -/
def modulus : Nat := 2 ^ 32

/-- RFC 9293 section 3.4 and appendix A.2: serial comparisons use half a cycle. -/
def halfSpace : Nat := 2 ^ 31

/-- RFC 9293 section 3.1: sequence fields have exactly thirty two bits. -/
abbrev Seq := Fin (2 ^ 32)

/-- RFC 9293 section 3.4: projection of a lifted position to the wire. -/
def wireSeq (n : Int) : Seq := ⟨(n % (modulus : Int)).toNat, by
  have h := Int.emod_lt_of_pos n (show (0 : Int) < modulus by decide)
  have h' := Int.emod_nonneg n (show (modulus : Int) ≠ 0 by decide)
  change (n % (modulus : Int)).toNat < 2 ^ 32
  simp only [modulus] at *
  omega⟩

/-- RFC 9293 section 3.4: lift the residue nearest a known position.
    Values exactly half a cycle away are ambiguous and cannot be accepted. -/
def liftSeq (base : Int) (s : Seq) : Int :=
  let d := ((s.val : Int) - base) % (modulus : Int)
  base + if d < (halfSpace : Int) then d else d - (modulus : Int)

/-- RFC 9293 section 3.1: segment fields after header parsing. `urgent` is the
    urgent pointer field when URG is set. `options` are the raw option octets.
    The IP layer supplies the checksum result over the pseudoheader, whether the
    data offset is legal, whether the socket pair matches this connection,
    whether the destination address is broadcast or multicast (MUST-57),
    whether the source address is valid (MUST-63, section 3.9.2.3), and
    whether further segments of this connection are queued behind this one
    (`more`, section 3.10.7.4, MUST-59). -/
structure Segment where
  seq : Seq
  ack : Option Seq := none
  syn : Bool := false
  fin : Bool := false
  rst : Bool := false
  psh : Bool := false
  urgent : Option Nat := none
  bytes : List UInt8 := []
  window : Nat := 0
  options : List UInt8 := []
  checksumValid : Bool := true
  headerValid : Bool := true
  pairMatches : Bool := true
  broadcastDestination : Bool := false
  sourceValid : Bool := true
  more : Bool := false
  deriving DecidableEq

/-- RFC 9293 section 3.4: SYN precedes text and FIN follows text in sequence space. -/
def segmentLength (p : Segment) : Nat :=
  p.bytes.length + (if p.syn then 1 else 0) + (if p.fin then 1 else 0)

/-- RFC 9293 sections 3.1 and 3.2 and RFC 7323 section 2.2: the options this file acts on. -/
structure Options where
  mss : Option Nat := none
  windowScale : Option Nat := none
  deriving DecidableEq

/-- RFC 9293 section 3.1: options are read in any segment (MUST-5) and at any
    alignment (MUST-64). EOL ends the list; NOP has no length. Every other
    option has a length field (MUST-68), and an unknown option is skipped
    without error (MUST-6). A length below two or past the end of the options
    is illegal (MUST-7): the result is `none`. The MSS option (section 3.2,
    kind 2, length 4) and the Window Scale option (RFC 7323 section 2.2, kind 3,
    length 3) count only in a SYN; a Window Scale option in a segment without
    SYN MUST be ignored, and a known option with another length is not acted on. -/
def parseOptions (syn : Bool) (bytes : List UInt8) (acc : Options) : Option Options :=
  match bytes with
  | [] => some acc
  | kind :: rest =>
    if kind.toNat = 0 then some acc
    else if kind.toNat = 1 then parseOptions syn rest acc
    else match rest with
      | [] => none
      | len :: body =>
        if len.toNat < 2 ∨ body.length < len.toNat - 2 then none else
        let value := body.take (len.toNat - 2)
        let next : Options := match kind.toNat, value with
          | 2, [high, low] =>
            if syn ∧ acc.mss.isNone then { acc with mss := some (high.toNat * 256 + low.toNat) }
            else acc
          | 3, [shift] =>
            if syn ∧ acc.windowScale.isNone then { acc with windowScale := some shift.toNat }
            else acc
          | _, _ => acc
        parseOptions syn (body.drop (len.toNat - 2)) next
termination_by bytes.length
decreasing_by
  all_goals simp only [List.length_cons, List.length_drop]
  all_goals omega

/-- RFC 9293 section 3.1 (MUST-7): whether the option list has legal lengths. -/
def Segment.optionsLegal (p : Segment) : Bool := (parseOptions p.syn p.options {}).isSome

/-- RFC 9293 section 3.2: the peer's MSS option, from a SYN. -/
def Segment.mss (p : Segment) : Option Nat := (parseOptions p.syn p.options {}).bind (·.mss)

/-- RFC 7323 section 2.2: the peer's Window Scale option, from a SYN. -/
def Segment.windowScale (p : Segment) : Option Nat :=
  (parseOptions p.syn p.options {}).bind (·.windowScale)

/-- RFC 9293 sections 3.1, 3.2 and 3.7.1 (MUST-14, MUST-65, MUST-69) and RFC 7323
    section 2.2: a SYN carries the MSS option and, when offered, a NOP and the
    Window Scale option, four octets each, so no padding is needed. Other
    segments carry no options. -/
def encodeOptions (mss : Nat) (scale : Option Nat) : List UInt8 :=
  [2, 4, UInt8.ofNat (mss / 256), UInt8.ofNat (mss % 256)] ++
    match scale with
    | some shift => [1, 3, 3, UInt8.ofNat shift]
    | none => []

/-- RFC 9293 section 3.1: network-order checksum words, with zero padding for an odd octet. -/
def checksumSum : List UInt8 → Nat
  | [] => 0
  | [high] => high.toNat * 256
  | high :: low :: rest => high.toNat * 256 + low.toNat + checksumSum rest

/-- RFC 9293 section 3.1: end-around carry must yield all ones, including the
    received checksum word. A zero sum is not the one's-complement negative zero. -/
def checksumValid (pseudoHeader tcpIncludingChecksum : List UInt8) : Bool :=
  let sum := checksumSum (pseudoHeader ++ tcpIncludingChecksum)
  decide (0 < sum ∧ (sum - 1) % 65535 = 65534)

/-- RFC 6298 sections 2 and 3: exact rational seconds avoid rounding artifacts. -/
structure Rtt where
  measured : Bool := false
  srtt : Rat := 0
  variation : Rat := 0
  rto : Rat := 1
  granularity : Rat := 1 / 1000
  ceiling : Rat := 60

/-- RFC 6298 sections 2.4 and 2.5: one second floor, optional cap at least sixty seconds. -/
def boundRto (r : Rtt) (x : Rat) : Rat := min (max 60 r.ceiling) (max 1 x)

/-- RFC 6298 sections 2.2 and 2.3: variation uses the old smoothed RTT. -/
def sampleRtt (r : Rtt) (sample : Rat) : Rtt :=
  let v := if r.measured then (3 * r.variation + max (r.srtt - sample) (sample - r.srtt)) / 4
    else sample / 2
  let s := if r.measured then (7 * r.srtt + sample) / 8 else sample
  { r with
    measured := true, srtt := s, variation := v,
    rto := boundRto r (s + max r.granularity (4 * v)) }

/-- RFC 7323 section 2.3: the largest window a peer can advertise, 65535 shifted by 14. -/
def largestWindow : Nat := 65535 * 2 ^ 14

/-- Choices the RFCs leave to the implementation, made afresh at every step.
    `ackDelay = some d` delays the ACK of in-order data by d (RFC 9293 section
    3.8.6.3); `none` sends it at once. `illegalOptionReset` resets a
    synchronized connection on an illegal option length instead of discarding
    the segment (section 3.1, MUST-7). The congestion fields pick values RFC
    5681 bounds only from above; `none` takes the bound itself (see `pick`):
    `initialWindow` is IW (section 3.1), `lossThreshold` is ssthresh on a
    timeout or the third duplicate ACK (sections 3.1 and 3.2, "no more than"
    equation (4)), `oneSegment` is cwnd after a timeout ("no more than the loss
    window") or after a lost SYN ("one segment consisting of at most SMSS
    bytes"), `restartWindow` is cwnd after an idle period (section 4.1, "no
    more than RW"), `growth` is the increase on one ACK in slow start ("at
    most SMSS bytes") or on reaching cwnd under byte counting ("up to SMSS
    bytes"), and `slowStartAtThreshold` picks slow start when cwnd equals
    ssthresh ("the sender may use either"). RFC 6298 section 5 requires only
    that a segment is "never retransmitted too early, i.e., less than one RTO
    after the previous transmission of that segment"; rules 5.1 to 5.3 are
    "the RECOMMENDED algorithm". `retransmitDeadline = some d` sets the
    running retransmission timer to d instead of the rule 5.1 to 5.3 value
    when d is at least one RTO after the last transmission of the earliest
    entry (the only one the timer resends) and no later than the timer rules
    5.1 to 5.3 would set now (see `finalize`). `clearRtt` takes the MAY of
    RFC 6298 section 5: after the timer has backed off more than once, SRTT
    and RTTVAR are cleared and the next sample initializes them per (2.2). -/
structure Choice where
  ackDelay : Option Rat := none
  illegalOptionReset : Bool := false
  retransmitDeadline : Option Rat := none
  clearRtt : Bool := false
  initialWindow : Option Nat := none
  lossThreshold : Option Nat := none
  oneSegment : Option Nat := none
  restartWindow : Option Nat := none
  growth : Option Nat := none
  slowStartAtThreshold : Bool := false
  deriving DecidableEq

/-- A value chosen within `[low, high]`; `none` is the bound `high` itself.
    RFC 5681 sets each of these values with "no more than" (or "at most", "up
    to") its bound. The floor `low` is one octet for windows and thresholds:
    a congestion window of zero with nothing in flight would hold queued data
    forever, which RFC 9293 section 3.9.1.2 forbids (MUST-60). -/
def pick (choice : Option Nat) (low high : Nat) : Nat :=
  match choice with
  | none => high
  | some x => min high (max low x)

/-- RFC 5681 sections 2 and 3: congestion state in octets. The initial
    ssthresh is the largest possible advertised window (section 3.1).
    `initial` is the IW this connection chose (section 4.1 uses it in RW),
    `limitedSent` the octets sent by limited transmit in this episode (section
    3.2 steps 1 and 2) and `bytesAcked` the byte counter for congestion
    avoidance (section 3.1). -/
structure Congestion where
  cwnd : Nat := 2 * 536
  ssthresh : Nat := largestWindow
  mss : Nat := 536
  initial : Nat := 2 * 536
  duplicateAcks : Nat := 0
  fastRecovery : Bool := false
  timeoutRecovery : Bool := false
  limitedSent : Nat := 0
  bytesAcked : Nat := 0

/-- RFC 5681 section 3.1: upper bound for the initial congestion window. -/
def initialWindow (mss : Nat) : Nat :=
  (if mss > 2190 then 2 else if mss > 1095 then 3 else 4) * mss

/-- RFC 5681 section 3.1, equation (4): the bound on ssthresh after a loss. -/
def lossThreshold (flight mss : Nat) : Nat := max (flight / 2) (2 * mss)

/-- RFC 5681 section 3.1: the threshold chosen on a loss, no more than equation (4). -/
def chosenThreshold (choice : Choice) (flight mss : Nat) : Nat :=
  pick choice.lossThreshold 1 (lossThreshold flight mss)

/-- RFC 5681 sections 3.1 and 3.2: an ACK of new data. In fast recovery cwnd
    deflates to ssthresh (section 3.2 step 6). Slow start (cwnd < ssthresh, or
    by choice cwnd = ssthresh) adds at most SMSS, equation (2) by default.
    Congestion avoidance adds equation (3), rounded up to one octet and never
    more than SMSS ("MUST NOT increment cwnd by more than SMSS bytes"), or,
    with byte counting, up to SMSS each time the octets acknowledged reach cwnd. -/
def newAck (c : Congestion) (choice : Choice) (byteCounting : Bool) (bytes : Nat) : Congestion :=
  if bytes = 0 then c else
  let reset := { c with
    duplicateAcks := 0, timeoutRecovery := false, fastRecovery := false, limitedSent := 0 }
  if c.fastRecovery then { reset with cwnd := c.ssthresh, bytesAcked := 0 }
  else if c.cwnd < c.ssthresh ∨ (c.cwnd = c.ssthresh ∧ choice.slowStartAtThreshold) then
    { reset with cwnd := c.cwnd + pick choice.growth 0 (min bytes c.mss), bytesAcked := 0 }
  else if byteCounting then
    if c.cwnd ≤ c.bytesAcked + bytes then
      { reset with
        cwnd := c.cwnd + pick choice.growth 0 c.mss,
        bytesAcked := c.bytesAcked + bytes - c.cwnd }
    else { reset with bytesAcked := c.bytesAcked + bytes }
  else { reset with cwnd := c.cwnd + min c.mss (max 1 (c.mss * c.mss / c.cwnd)) }

/-- RFC 5681 section 3.2: duplicate ACKs. The third enters fast recovery with
    ssthresh no more than equation (4), computed over the flight without the
    octets sent by limited transmit (step 2), and cwnd = ssthresh + 3*SMSS
    (step 3). Each further one inflates cwnd by SMSS (step 4). -/
def duplicateAck (c : Congestion) (choice : Choice) (flight : Nat) : Congestion :=
  let count := c.duplicateAcks + 1
  if c.fastRecovery then { c with duplicateAcks := count, cwnd := c.cwnd + c.mss }
  else if count = 3 then
    let threshold := chosenThreshold choice (flight - c.limitedSent) c.mss
    { c with
      duplicateAcks := count, fastRecovery := true, bytesAcked := 0,
      ssthresh := threshold, cwnd := threshold + 3 * c.mss }
  else { c with duplicateAcks := count }

/-- RFC 5681 section 3.2 step 1: on the first and second duplicate ACKs, unsent
    data may go out while the flight stays within cwnd plus 2*SMSS; cwnd itself
    does not change. -/
def limitedTransmit (c : Congestion) : Nat :=
  if c.fastRecovery then 0 else min c.duplicateAcks 2 * c.mss

/-- RFC 5681 section 3.1: a timeout sets cwnd to no more than one segment and
    ssthresh to no more than equation (4); repeated timeouts of the same loss
    hold ssthresh constant. -/
def congestionTimeout (c : Congestion) (choice : Choice) (flight : Nat) : Congestion :=
  { c with
    cwnd := pick choice.oneSegment 1 c.mss, fastRecovery := false, duplicateAcks := 0,
    timeoutRecovery := true, limitedSent := 0, bytesAcked := 0,
    ssthresh := if c.timeoutRecovery then c.ssthresh else chosenThreshold choice flight c.mss }

/-- RFC 9293 sections 3.3.1 and 3.10.8: one entry of the retransmission queue.
    It keeps what was sent, when it was first sent and when it was last sent
    (RFC 6298 section 5), and counts transmissions for Karn's rule (RFC 6298
    section 3) and for R1 and R2 (section 3.8.3). Retransmissions are rebuilt
    from it with current ACK and window fields. -/
structure Sent where
  start : Int
  syn : Bool := false
  fin : Bool := false
  psh : Bool := false
  bytes : List UInt8 := []
  firstSentAt : Rat := 0
  sentAt : Rat := 0
  transmissions : Nat := 1
  deriving DecidableEq

/-- RFC 9293 section 3.4: sequence positions a queue entry occupies. -/
def Sent.length (s : Sent) : Nat :=
  s.bytes.length + (if s.syn then 1 else 0) + (if s.fin then 1 else 0)

/-- RFC 6298 section 3: the segment being timed for an RTT sample. -/
structure Timed where
  start : Int
  stop : Int
  sentAt : Rat
  deriving DecidableEq

/-- RFC 9293 sections 3.3.1, 3.6 and 3.9: connection variables and queues.
    Time is in rational seconds; deadline absence means that timer is off.
    The retransmission queue covers the interval from sndUna to sndNext.
    Unsent text and FIN are separately queued so CLOSE never passes SEND.
    The fields from `nagle` on are settings (see `ValidConfig`): `mmsR` is
    MMS_R from the IP layer (section 3.7.1), `sendFraction` is Fs (section
    3.8.6.2.1), `receiveFraction` is Fr (section 3.8.6.2.2), `byteCounting`
    picks the RECOMMENDED byte counting over equation (3) (RFC 5681 section
    3.1), and `timerSlack` is how late after its deadline the engine services
    a timer (`TimersOnTime`). -/
structure Tcb where
  state : State := .closed
  passive : Bool := false
  iss : Int := 0
  synRetransmitted : Bool := false
  sndUna : Int := 0
  sndNext : Int := 0
  sndWindow : Nat := 0
  scaling : Bool := false
  sendScale : Nat := 0
  receiveScale : Nat := 0
  sndWl1 : Int := 0
  sndWl2 : Int := 0
  maxWindow : Nat := 0
  sndUp : Option Int := none
  rcvNext : Int := 0
  rcvWindow : Nat := 65535
  rcvUp : Option Int := none
  unsent : List UInt8 := []
  outstanding : List Sent := []
  held : List (Int × UInt8) := []
  heldFin : Option Int := none
  ready : List UInt8 := []
  delivered : List UInt8 := []
  readCredit : Nat := 0
  finSeq : Option Int := none
  peerFin : Bool := false
  endSent : Bool := false
  closeQueued : Bool := false
  retainedSyn : Option Segment := none
  now : Rat := 0
  lastSentAt : Rat := 0
  userDeadline : Option Rat := none
  retransmitAt : Option Rat := none
  timeWaitUntil : Option Rat := none
  pendingUntil : Option Rat := none
  probeAt : Option Rat := none
  overrideAt : Option Rat := none
  ackDue : Option Rat := none
  unackedBytes : Nat := 0
  timing : Option Timed := none
  challengeStart : Rat := 0
  challengeCount : Nat := 0
  rtt : Rtt := {}
  congestion : Congestion := {}
  nagle : Bool := true
  overrideTimeout : Rat := 1 / 5
  r1 : Nat := 3
  r2 : Option Rat := some 300
  r2Syn : Rat := 300
  reportDelivery : Bool := true
  challengeLimit : Nat := 10
  challengeInterval : Rat := 5
  offeredScale : Nat := 7
  sendCapacity : Nat := 65535
  receiveCapacity : Nat := 65535
  localMss : Nat := 1460
  mmsR : Nat := 1480
  byteCounting : Bool := false
  sendFraction : Rat := 1 / 2
  receiveFraction : Rat := 1 / 2
  timerSlack : Rat := 1 / 10
  ipv6 : Bool := false
  pathMtu : Nat := 1500
  ipOptionBytes : Nat := 0
  tcpOptionBytes : Nat := 0

/-- RFC 9293 sections 3.9.1 and 3.10: responses to application calls.
    `unspecified` is "error: remote socket unspecified" (section 3.10.2);
    `badRemote` rejects an OPEN to a broadcast or multicast remote address
    (section 3.9.1.1, MUST-46). -/
inductive Error
  | nonexistent | exists | closing | resources | refused | reset | timeout | invalid
  | unspecified | badRemote
  deriving DecidableEq

/-- RFC 9293 sections 3.9 and 3.10: wire output and engine application events.
    A reset or error applies to every outstanding call; flush clears all queues.
    `urgent n` reports urgent data with n octets of it still unread (MUST-32,
    MUST-33). `deliveryProblem` is the R1 report to the application (SHLD-9);
    `negativeAdvice` is the R1 advice to the IP layer (section 3.8.3 (b)). -/
inductive Effect
  | segment (p : Segment)
  | request
  | established
  | writable (more : Nat)
  | data (bytes : List UInt8)
  | urgent (remaining : Nat)
  | endOfStream
  | reset
  | closed
  | error (reason : Error)
  | queued
  | ok
  | deliveryProblem
  | negativeAdvice
  deriving DecidableEq

/-- RFC 9293 sections 3.9 and 3.10: application, wire and clock events.
    Dispatch selects how many queued octets to send; read grants credit,
    delivery consumes it. Request carries the retained SYN and how long application
    admission may take. ActiveOpen from LISTEN is the OPEN of section 3.10.1
    with a remote socket; `broadcastRemote` is the IP layer's report that the
    remote address is broadcast or multicast (MUST-46). SetNagle is the
    per-connection switch of MUST-17. SetThresholds sets R1 and R2 (MUST-21);
    `none` is an infinite R2. Poll services due timers; the time of every
    event is given beside it (`step`). -/
inductive Event
  | activeOpen (iss : Int) (broadcastRemote : Bool)
  | passiveOpen
  | request (syn : Segment) (wait : Rat)
  | accept (iss : Int)
  | reject
  | write (bytes : List UInt8) (urgent : Bool)
  | read (more : Nat)
  | deliver
  | close
  | reset
  | segment (p : Segment) (iss : Int)
  | dispatch (count : Nat)
  | poll
  | setNagle (on : Bool)
  | setThresholds (r1 : Nat) (r2 : Option Rat)
  deriving DecidableEq

/-- RFC 9293 section 3.8.6.3 (MUST-40): a delayed ACK waits less than half a
    second, counting the engine's timer slack (`TimersOnTime`). The congestion
    choices are within their bounds by construction (`pick`). -/
def Allowed (t : Tcb) (c : Choice) : Prop :=
  ∀ d, c.ackDelay = some d → 0 < d ∧ d + t.timerSlack < 1 / 2

/-- Settings within the ranges the RFCs give them. RFC 9293 section 3.8.3:
    R1 is at least 3 retransmissions (SHLD-10), R2 at least 100 seconds
    (SHLD-11) and, for a SYN, at least 3 minutes (MUST-23); R2 exceeds R1,
    converted at the largest backed-off RTO (items (a) and (c)). Section
    3.8.6.2.1: the override timeout is 0.1 to 1.0 seconds. RFC 5961 section 7:
    the challenge ACK limit and interval are positive. RFC 7323 section 2.3:
    the scale is at most 14. Section 3.7.1: the MSS fits the option field.
    RFC 6298 sections 2.4 and 2.5: the RTO is at least one second and a cap,
    if used, at least 60 seconds. The path MTU leaves room for the headers, so
    the MMS_S term of Eff.snd.MSS exceeds the option bytes (section 3.7.1);
    Eff.snd.MSS is positive exactly when SendMSS does too
    (`effective_mss_positive`), and `negotiate` says what a smaller SendMSS
    gives. The MSS sent is at
    most MMS_R - 20 (section 3.7.1, MUST-67). Fs and Fr are fractions (sections
    3.8.6.2.1 and 3.8.6.2.2). The timer slack leaves part of the half second
    of MUST-40 for the delayed ACK itself. -/
def ValidConfig (t : Tcb) : Prop :=
  3 ≤ t.r1 ∧ (∀ r2, t.r2 = some r2 → 100 ≤ r2 ∧ (t.r1 : Rat) * max 60 t.rtt.ceiling < r2) ∧
  180 ≤ t.r2Syn ∧ (t.r1 : Rat) * max 60 t.rtt.ceiling < t.r2Syn ∧
  1 / 10 ≤ t.overrideTimeout ∧ t.overrideTimeout ≤ 1 ∧
  0 < t.challengeLimit ∧ 0 < t.challengeInterval ∧
  t.offeredScale ≤ 14 ∧ 0 < t.localMss ∧ t.localMss ≤ 65535 ∧ t.localMss + 20 ≤ t.mmsR ∧
  0 < t.sendFraction ∧ t.sendFraction ≤ 1 ∧ 0 < t.receiveFraction ∧ t.receiveFraction ≤ 1 ∧
  0 ≤ t.timerSlack ∧ t.timerSlack < 1 / 2 ∧
  t.ipOptionBytes + t.tcpOptionBytes + 60 < t.pathMtu ∧
  t.rtt.granularity > 0 ∧ t.rtt.rto ≥ 1 ∧ t.rtt.ceiling ≥ 60

/-- RFC 9293 sections 3.3.2 and 3.10.7.4: states with sequence validation. -/
def synchronized : State → Bool
  | .synReceived | .established | .finWaitOne | .finWaitTwo | .closeWait
  | .closing | .lastAck | .timeWait => true
  | _ => false

/-- RFC 9293 section 3.10.2: states accepting new application text. -/
def writable : State → Bool
  | .synSent | .synReceived | .established | .closeWait => true
  | _ => false

/-- RFC 9293 section 3.10.7.4: only these states accept new peer text. -/
def readable : State → Bool
  | .established | .finWaitOne | .finWaitTwo => true
  | _ => false

/-- RFC 9293 section 3.10.7.4: the half-open interval of acceptable positions. -/
abbrev inWindow (next : Int) (window : Nat) (position : Int) : Prop :=
  next ≤ position ∧ position < next + (window : Int)

/-- RFC 9293 section 3.10.7.4, table six: all four segment acceptability cases. -/
abbrev acceptable (t : Tcb) (p : Segment) : Prop :=
  let pos := liftSeq t.rcvNext p.seq
  if segmentLength p = 0 then
    if t.rcvWindow = 0 then pos = t.rcvNext else inWindow t.rcvNext t.rcvWindow pos
  else t.rcvWindow > 0 ∧
    (inWindow t.rcvNext t.rcvWindow pos ∨
     inWindow t.rcvNext t.rcvWindow (pos + segmentLength p - 1))

/-- RFC 9293 sections 3.1, 3.7.1 and 3.9.2.3: a segment with a bad checksum,
    header or socket pair is silently discarded, and so is a SYN addressed to a
    broadcast or multicast address (MUST-57) or from an invalid source address
    (MUST-63). Sixteen-bit fields stay in range. -/
def validEnvelope (p : Segment) : Bool :=
  p.checksumValid && p.headerValid && p.pairMatches && decide (p.window ≤ 65535) &&
    p.urgent.all (fun up => decide (up ≤ 65535)) &&
    decide (segmentLength p < halfSpace) && !(p.syn && p.broadcastDestination) &&
    !(p.syn && !p.sourceValid)

/-- RFC 9293 sections 3.5.2 and 3.10.7.1: never answer RST with RST. -/
def resetReply (p : Segment) : List Effect :=
  if p.rst then [] else
  match p.ack with
  | some ack => [.segment { seq := ack, rst := true }]
  | none => [.segment {
      seq := wireSeq 0, ack := some (wireSeq (p.seq.val + segmentLength p)),
      rst := true }]

/-- RFC 7323 section 2.3: the receive window as sent, right-shifted, within sixteen bits. -/
def advertised (t : Tcb) : Nat := min 65535 (t.rcvWindow / 2 ^ t.receiveScale)

/-- RFC 7323 section 2.3: the largest receive window this connection can advertise.
    With a shift of at most 14 it is below 2^30, as the old/new test needs. -/
def windowCap (t : Tcb) : Nat := 65535 * 2 ^ t.receiveScale

/-- RFC 9293 section 3.10.7.4: every ordinary ACK names SND.NXT and RCV.NXT. -/
def acknowledgment (t : Tcb) : Effect :=
  .segment { seq := wireSeq t.sndNext, ack := some (wireSeq t.rcvNext), window := advertised t }

/-- RFC 9293 section 3.8.5 (MUST-62): URG marks the segments that start before
    the urgent pointer, which points at the octet after the urgent data. The
    field is the pointer's offset from the segment's sequence number; a pointer
    further than sixteen bits can reach is sent as far as the field reaches,
    and later segments carry the rest (MUST-31). -/
def urgentField (t : Tcb) (start : Int) : Option Nat :=
  t.sndUp.bind (fun up => if start < up then some (min 65535 (up - start).toNat) else none)

/-- RFC 9293 sections 3.8 and 3.10.7.4: a queue entry as sent now. Once
    synchronized, every segment carries the current ACK and window ("all
    segments must carry current acknowledgment information"), so the right
    edge a retransmission advertises never moves left (SHLD-14). A SYN's window
    is never scaled (RFC 7323 section 2.2). A SYN carries the MSS option
    (MUST-14), and Window Scale in an initial SYN or in reply to a SYN that
    offered it (RFC 7323 sections 2.2 and 2.3). -/
def render (t : Tcb) (s : Sent) : Segment :=
  { seq := wireSeq s.start, syn := s.syn, fin := s.fin, psh := s.psh, bytes := s.bytes,
    ack := if t.state = .synSent then none else some (wireSeq t.rcvNext),
    window := if s.syn then min 65535 t.rcvWindow else advertised t,
    urgent := if s.syn then none else urgentField t s.start,
    options := if s.syn then
      encodeOptions t.localMss
        (if t.state = .synSent ∨ t.scaling then some t.offeredScale else none)
      else [] }

/-- RFC 9293 section 3.2.1 and RFC 7323 section 2.3: SYN windows are never scaled. -/
def offeredWindow (t : Tcb) (p : Segment) : Nat :=
  p.window * 2 ^ (if p.syn then 0 else min 14 t.sendScale)

/-- RFC 9293 sections 3.5.3, 3.10.5 and 3.10.8: termination flushes all pending work. -/
def flush (t : Tcb) (state : State := .closed) : Tcb :=
  { t with
    state, unsent := [], outstanding := [], held := [], heldFin := none, ready := [],
    readCredit := 0, retainedSyn := none, closeQueued := false, finSeq := none,
    peerFin := false, endSent := false, sndUp := none, rcvUp := none,
    userDeadline := none, retransmitAt := none, timeWaitUntil := none,
    pendingUntil := none, probeAt := none, overrideAt := none, ackDue := none,
    unackedBytes := 0, timing := none }

/-- RFC 9293 section 3.10.7.4, second and fourth steps, SYN-RECEIVED: a
    passive connection returns to LISTEN, "The user need not be informed",
    and "the retransmission queue should be flushed". Only the incarnation
    goes: its retransmission queue, the peer's retained SYN, and the timers
    and delayed ACK tied to it. The user's calls stay as they are: SEND data
    not yet sent and a CLOSE queued behind it stay queued (section 3.10.2
    lets LISTEN queue SEND data, and it goes out once a later connection is
    ESTABLISHED), and queued RECEIVEs stay queued. In SYN-RECEIVED no peer
    text has been accepted and our FIN has not been sent (it would have
    entered FIN-WAIT-1), so no other queue holds anything of this
    incarnation. The send urgent pointer of queued urgent data stays, and
    the next SYN moves it with the queued data into the new sequence space
    (`startSyn`). -/
def returnToListen (t : Tcb) : Tcb :=
  { t with
    state := .listen, outstanding := [], held := [], heldFin := none, retainedSyn := none,
    finSeq := none, rcvUp := none,
    userDeadline := none, retransmitAt := none, timeWaitUntil := none,
    pendingUntil := none, probeAt := none, overrideAt := none, ackDue := none,
    unackedBytes := 0, timing := none }

/-- RFC 9293 sections 3.6 (MUST-13), 3.3.1 and 3.10.8: TIME-WAIT holds the
    incarnation for twice MSL, two minutes each, and turns the other timers off. -/
def enterTimeWait (t : Tcb) : Tcb :=
  { t with
    state := .timeWait, timeWaitUntil := some (t.now + 240),
    retransmitAt := none, userDeadline := none, probeAt := none, overrideAt := none,
    ackDue := none }

/-- RFC 9293 sections 3.10.1 and 3.10.7.2: the initial SYN or SYN-ACK consumes
    one position and is timed for an RTT sample (RFC 6298 section 3). An active
    open offers the whole receive buffer that its scale can advertise.
    The SYN starts a new incarnation, so nothing an earlier one in this TCB
    learned carries over: RTO is one second with SRTT and RTTVAR unset (RFC
    6298 section 2.1), ssthresh is the largest possible window and no loss
    or recovery is in progress (RFC 5681 section 3.1), and no SYN of this
    connection has been retransmitted (RFC 6298 rule 5.7). The send MSS, cwnd
    and IW are those `negotiate` sets from the peer's SYN (passive open); an
    active open sets them again on the SYN,ACK, and sends no text before.
    SEND data queued before the SYN (in LISTEN, section 3.10.2) follows the
    SYN, so a send urgent pointer into it keeps its offset from SND.NXT. -/
def startSyn (t : Tcb) (iss : Int) (passive : Bool) : Tcb × List Effect :=
  let s : Sent := { start := iss, syn := true, firstSentAt := t.now, sentAt := t.now }
  let u := { t with
    state := if passive then .synReceived else .synSent, passive,
    rcvWindow := if passive then t.rcvWindow
      else min t.receiveCapacity (65535 * 2 ^ min 14 t.offeredScale),
    iss, sndUna := iss, sndNext := iss + 1, outstanding := [s], lastSentAt := t.now,
    timing := some ⟨iss, iss + 1, t.now⟩, synRetransmitted := false,
    sndUp := t.sndUp.map (fun up => up - t.sndNext + (iss + 1)),
    rtt := { t.rtt with measured := false, srtt := 0, variation := 0, rto := 1 },
    congestion := { t.congestion with
      ssthresh := largestWindow, duplicateAcks := 0, fastRecovery := false,
      timeoutRecovery := false, limitedSent := 0, bytesAcked := 0 } }
  (u, [.segment (render u s)])

/-- RFC 9293 section 3.7.1: default peer MSS is family dependent and excludes headers. -/
def effectiveMss (peer : Option Nat) (ipv6 : Bool) (pathMtu ipOptions tcpOptions : Nat) : Nat :=
  min (peer.getD (if ipv6 then 1220 else 536))
    (pathMtu - (if ipv6 then 60 else 40)) - ipOptions - tcpOptions

/-- RFC 9293 sections 3.2 and 3.7.1 and RFC 7323 section 2.3: negotiate a send
    MSS and the window shifts once, from SYN options. Both shifts are zero
    unless the peer's SYN offered Window Scale; a shift above 14 is used as 14.
    SendMSS is the MSS option received, whatever its value, and the default
    only when the SYN carried no MSS option (MUST-15). A SendMSS (the
    peer's, zero included, or the default) no larger than the option bytes
    leaves Eff.snd.MSS at zero: MUST-16 then admits no text
    segment, so text stays queued and the FIN waits behind it (section 3.10.4)
    until ABORT or a reset; IW and cwnd are zero, and MUST-60
    has no send to require (`zero_mss_sends_no_text`). The RFC gives the
    effective send MSS no floor. The receive window is capped
    at what the shift can advertise. RFC 5681 section 3.1: IW is chosen no
    larger than the bound for this SMSS. -/
def negotiate (t : Tcb) (c : Choice) (p : Segment) : Tcb :=
  let mss := effectiveMss p.mss t.ipv6 t.pathMtu t.ipOptionBytes t.tcpOptionBytes
  let scaling := p.windowScale.isSome
  let receiveScale := if scaling then min 14 t.offeredScale else 0
  let iw := pick c.initialWindow 1 (initialWindow mss)
  { t with
    scaling, receiveScale,
    sendScale := if scaling then min 14 (p.windowScale.getD 0) else 0,
    rcvWindow := min t.receiveCapacity (65535 * 2 ^ receiveScale),
    congestion := { t.congestion with mss, cwnd := iw, initial := iw } }

/-- RFC 9293 section 3.10.7.4: discard duplicate overlap and retain old bytes on conflict. -/
def retainByte (next : Int) (window capacity : Nat) (held : List (Int × UInt8))
    (position : Int) (byte : UInt8) : List (Int × UInt8) :=
  if inWindow next window position ∧ held.length < capacity ∧
      ¬held.any (fun e => e.1 == position) then held ++ [(position, byte)] else held

/-- RFC 9293 sections 3.8 and 3.10.7.4 (SHLD-31): bounded reassembly holds
    in-window text, including text above a gap, for later processing. -/
def retainText (t : Tcb) (p : Segment) : List (Int × UInt8) :=
  p.bytes.zipIdx.foldl (fun held entry =>
    retainByte t.rcvNext t.rcvWindow (t.receiveCapacity - t.ready.length) held
      (liftSeq t.rcvNext p.seq + (if p.syn then 1 else 0) + entry.2) entry.1) t.held

/-- RFC 9293 section 3.10.7.4: drain only contiguous text, removing each position once. -/
def drain : Nat → Int → List (Int × UInt8) → List UInt8 × Int × List (Int × UInt8)
  | 0, next, held => ([], next, held)
  | fuel + 1, next, held =>
    match held.find? (fun e => e.1 == next) with
    | none => ([], next, held)
    | some entry =>
      let (bytes, after, rest) := drain fuel (next + 1) (held.filter (fun e => e.1 != next))
      (entry.2 :: bytes, after, rest)

/-- RFC 9293 section 3.8.6.3 and RFC 5681 section 4.2: how soon a received
    segment must be acknowledged. -/
inductive AckNeed
  | none | delayable | immediate
  deriving DecidableEq

/-- The more urgent of two needs. -/
def AckNeed.join : AckNeed → AckNeed → AckNeed
  | .immediate, _ => .immediate
  | _, .immediate => .immediate
  | .delayable, _ => .delayable
  | _, .delayable => .delayable
  | .none, .none => .none

/-- RFC 9293 section 3.10.7.4, seventh step: ACK text only after taking
    responsibility for it; RCV.NXT plus RCV.WND does not move left. RFC 5681
    section 4.2 and RFC 9293 section 3.8.6.3: a segment that is out of order,
    above a gap or fills a gap is acknowledged at once, and so is every second
    full-sized segment (2*RMSS octets, SHLD-19); other in-order text may wait. -/
def receiveText (t : Tcb) (p : Segment) : Tcb × AckNeed :=
  if !readable t.state || p.bytes.isEmpty then (t, .none) else
  let start := liftSeq t.rcvNext p.seq + (if p.syn then 1 else 0)
  let held := retainText t p
  let drained := drain held.length t.rcvNext held
  let bytes := drained.1
  let rest := drained.2.2
  let u := { t with
    held := rest, ready := t.ready ++ bytes, rcvNext := drained.2.1,
    rcvWindow := t.rcvWindow - bytes.length, unackedBytes := t.unackedBytes + bytes.length }
  let need := if start ≠ t.rcvNext ∨ ¬t.held.isEmpty ∨ ¬rest.isEmpty then AckNeed.immediate
    else if 2 * t.localMss ≤ u.unackedBytes then .immediate else .delayable
  (u, need)

/-- RFC 9293 section 3.10.7.4, eighth step: taking the peer's FIN advances
    RCV.NXT over it; ESTABLISHED goes to CLOSE-WAIT, FIN-WAIT-1 to CLOSING and
    FIN-WAIT-2 to TIME-WAIT, which starts its 2*MSL timer. -/
def settleFin (u : Tcb) : Tcb := if u.state = .timeWait then enterTimeWait u else u

/-- RFC 9293 section 3.10.7.4, eighth step: the peer's FIN taken in sequence. -/
def takeFin (t : Tcb) : Tcb :=
  settleFin { t with
    peerFin := true, heldFin := none, rcvNext := t.rcvNext + 1,
    rcvWindow := t.rcvWindow - 1,
    state := match t.state with
      | .established => .closeWait
      | .finWaitOne => .closing
      | .finWaitTwo => .timeWait
      | state => state }

/-- RFC 9293 section 3.10.7.4, eighth step: the FIN is processed in sequence,
    after ACK and text. A FIN above a gap is held for later processing with
    its segment (SHLD-31) and taken once the gap fills. Taking the FIN signals
    "connection closing" (end of stream) at once when no text waits for the
    user, and after that text otherwise; the FIN is acknowledged at once. -/
def receiveFin (t : Tcb) (p : Segment) : Tcb × List Effect × AckNeed :=
  let position := liftSeq t.rcvNext p.seq + (if p.syn then 1 else 0) + p.bytes.length
  let fresh := p.fin && readable t.state && !t.peerFin &&
    decide (inWindow t.rcvNext t.rcvWindow position)
  let finAt := if fresh then some position else t.heldFin
  if readable t.state && !t.peerFin && finAt == some t.rcvNext && decide (t.rcvWindow > 0) then
    let v := takeFin t
    if t.ready.isEmpty && !t.endSent then
      ({ v with endSent := true }, [.endOfStream], .immediate)
    else (v, [], .immediate)
  else if fresh then ({ t with heldFin := finAt }, [], .immediate)
  else if p.fin && t.state == .timeWait then (enterTimeWait t, [], .immediate)
  else (t, [], .none)

/-- RFC 9293 sections 3.8.5 and 3.10.7.4, sixth step: RCV.UP takes the larger
    pointer. The user is told whenever the pointer advances past the data it
    has consumed (MUST-32), with the amount of urgent data left (MUST-33).
    After the peer's FIN the URG bit is ignored. -/
def receiveUrgent (t : Tcb) (p : Segment) : Tcb × List Effect :=
  match p.urgent with
  | none => (t, [])
  | some up =>
    if !readable t.state then (t, []) else
    let pointer := liftSeq t.rcvNext p.seq + up
    let consumed := t.rcvNext - t.ready.length
    if t.rcvUp.all (fun old => decide (old < pointer)) && decide (consumed < pointer) then
      ({ t with rcvUp := some pointer }, [.urgent (pointer - consumed).toNat])
    else ({ t with rcvUp := some (max pointer (t.rcvUp.getD pointer)) }, [])

/-- RFC 9293 section 3.10.7.4: urgent pointer, then text, then FIN. -/
def receiveData (t : Tcb) (p : Segment) : Tcb × List Effect × AckNeed :=
  let u := receiveUrgent t p
  let v := receiveText u.1 p
  let w := receiveFin v.1 p
  (w.1, u.2 ++ w.2.1, v.2.join w.2.2)

/-- RFC 9293 section 3.8.6.3: an immediate need sends the ACK; a delayable one
    sends it or, by choice, sets a deadline less than half a second away
    (MUST-40). An earlier pending deadline is kept. -/
def acknowledge (t : Tcb) (c : Choice) : AckNeed → Tcb × List Effect
  | .none => (t, [])
  | .immediate => (t, [acknowledgment t])
  | .delayable =>
    match c.ackDelay with
    | some d => ({ t with ackDue := t.ackDue.or (some (t.now + d)) }, [])
    | none => (t, [acknowledgment t])

/-- RFC 5961 section 7, cited by RFC 9293 section 3.10.7.4: at most
    `challengeLimit` challenge ACKs in each `challengeInterval`, kept per
    connection with a timestamp and a counter. -/
def challenge (t : Tcb) : Tcb × List Effect :=
  let fresh := decide (t.challengeStart + t.challengeInterval ≤ t.now)
  let start := if fresh then t.now else t.challengeStart
  let count := if fresh then 0 else t.challengeCount
  if count < t.challengeLimit then
    ({ t with challengeStart := start, challengeCount := count + 1 }, [acknowledgment t])
  else ({ t with challengeStart := start, challengeCount := count }, [])

/-- RFC 9293 section 3.10.7.4: window updates must not use stale sequence/ACK pairs. -/
abbrev freshWindow (t : Tcb) (seq ack : Int) : Prop :=
  t.sndWl1 < seq ∨ (t.sndWl1 = seq ∧ t.sndWl2 ≤ ack)

/-- RFC 5681 section 2: duplicate ACK excludes data, SYN, FIN and window changes. -/
def isDuplicateAck (t : Tcb) (p : Segment) (ack : Int) : Bool :=
  t.outstanding.any (fun segment => !segment.bytes.isEmpty) &&
    decide (t.sndUna < t.sndNext) && p.bytes.isEmpty && !p.syn && !p.fin &&
    decide (ack = t.sndUna) && decide (offeredWindow t p = t.sndWindow)

/-- RFC 6298 section 3 (MUST-18): an ACK covering the timed segment gives one
    RTT sample. Timing a segment whenever none is timed gives at least one
    sample per RTT; a retransmission of the timed segment cancels it (Karn). -/
def takeSample (t : Tcb) (ack : Int) : Tcb :=
  match t.timing with
  | some m =>
    if m.stop ≤ ack then { t with rtt := sampleRtt t.rtt (t.now - m.sentAt), timing := none }
    else t
  | none => t

/-- RFC 9293 section 3.10.8 and RFC 6298 rule 5.4: send the earliest
    unacknowledged entry again, rebuilt with current fields, and count the
    transmission. Timing of any segment it overlaps is cancelled (Karn). -/
def retransmitHead (t : Tcb) : Tcb × List Effect :=
  match t.outstanding with
  | [] => (t, [])
  | s :: rest =>
    let u := { t with
      outstanding := { s with transmissions := s.transmissions + 1, sentAt := t.now } :: rest,
      timing := t.timing.filter (fun m => decide (s.start + s.length ≤ m.start)),
      lastSentAt := t.now }
    (u, [.segment (render u s)])

/-- RFC 9293 section 3.10.7.4, fifth step: text octets (not SYN or FIN) newly acknowledged. -/
def ackedText (t : Tcb) (ack : Int) : Nat :=
  (min ack (t.finSeq.getD ack) - max t.sndUna (t.iss + 1)).toNat

/-- RFC 9293 section 3.10.7.4, fifth step, and RFC 5681 section 3: if SND.UNA <
    SEG.ACK =< SND.NXT, set SND.UNA to SEG.ACK and remove entries entirely
    acknowledged; new ACKs grow cwnd and duplicate ACKs are counted. -/
def ackAdvance (t : Tcb) (choice : Choice) (p : Segment) (ack : Int) : Tcb :=
  let advanced := t.sndUna < ack ∧ ack ≤ t.sndNext
  let c := if advanced then newAck t.congestion choice t.byteCounting (ackedText t ack)
    else if isDuplicateAck t p ack then
      duplicateAck t.congestion choice (t.sndNext - t.sndUna).toNat
    else t.congestion
  if advanced then
    takeSample { t with
      sndUna := ack, congestion := c,
      outstanding := t.outstanding.filter (fun s => decide (ack < s.start + s.length)),
      sndUp := t.sndUp.filter (fun up => decide (ack < up)) } ack
  else { t with congestion := c }

/-- RFC 9293 section 3.10.7.4, fifth step: if SND.UNA =< SEG.ACK =< SND.NXT and
    the segment is not stale, update the send window. The persist timer of
    section 3.8.6.1 follows the window in `finalize`. -/
def ackWindow (t : Tcb) (p : Segment) (ack : Int) (u : Tcb) : Tcb :=
  if t.sndUna ≤ ack ∧ ack ≤ t.sndNext ∧ freshWindow t (liftSeq t.rcvNext p.seq) ack then
    { u with
      sndWindow := offeredWindow t p, maxWindow := max t.maxWindow (offeredWindow t p),
      sndWl1 := liftSeq t.rcvNext p.seq, sndWl2 := ack } else u

/-- RFC 9293 section 3.10.7.4, fifth step: once our FIN is acknowledged,
    FIN-WAIT-1 goes to FIN-WAIT-2, CLOSING to TIME-WAIT, LAST-ACK to CLOSED. -/
def ackFin (t : Tcb) (ack : Int) (u : Tcb) : Tcb :=
  if t.finSeq.any (fun f => decide (f < ack)) then
    match t.state with
    | .finWaitOne => { u with state := .finWaitTwo }
    | .closing => enterTimeWait u
    | .lastAck => flush u
    | _ => u
  else u

/-- RFC 9293 section 3.10.7.4, fifth step: SND.UNA, window and FIN states in
    that order. Fully acknowledged SENDs are reported (the "ok" for SEND
    buffers) in every state that does the ESTABLISHED processing, including
    after CLOSE (FIN-WAIT-1, FIN-WAIT-2, CLOSING) and in LAST-ACK for text sent
    before the CLOSE; a LAST-ACK whose FIN is acknowledged then reports the
    normal close. RFC 5681 section 3.2: the third duplicate ACK retransmits. -/
def receiveAck (t : Tcb) (c : Choice) (p : Segment) (ack : Int) : Tcb × List Effect :=
  let advanced := ackAdvance t c p ack
  let u := ackFin t ack (ackWindow t p ack advanced)
  let effects :=
    (if ackedText t ack > 0 ∧ t.sndUna < ack ∧ ack ≤ t.sndNext then
      [Effect.writable (ackedText t ack)] else []) ++
    (if u.state = .closed then [Effect.closed] else [])
  if advanced.congestion.duplicateAcks = 3 ∧ ¬t.congestion.fastRecovery then
    ((retransmitHead u).1, effects ++ (retransmitHead u).2)
  else (u, effects)

/-- RFC 6298 rule 5.7 and RFC 5681 section 3.1: after a lost SYN or SYN-ACK,
    an RTO below three seconds becomes three seconds when data transmission
    begins, and the initial congestion window is "one segment consisting of
    at most SMSS bytes". -/
def finishHandshake (t : Tcb) (c : Choice) : Tcb :=
  if t.synRetransmitted then
    { t with
      rtt := { t.rtt with rto := max 3 t.rtt.rto },
      congestion := { t.congestion with cwnd := pick c.oneSegment 1 t.congestion.mss } }
  else t

/-- RFC 9293 sections 3.5.3 and 3.10.7.4: passive SYN-RECEIVED resets return to
    LISTEN without informing the user (`returnToListen`); an active one is "connection refused"; ESTABLISHED through
    FIN-WAIT-2 and CLOSE-WAIT are reset. In CLOSING and LAST-ACK our FIN is
    not yet acknowledged, so the RST aborts the close and the user is told so
    with the reset signal; in TIME-WAIT both FINs were exchanged and
    acknowledged, so the close was normal (section 3.6, MUST-12). -/
def receiveReset (t : Tcb) : Tcb × List Effect :=
  if t.state = .synReceived ∧ t.passive then (returnToListen t, [])
  else if t.state = .synReceived then (flush t, [.error .refused, .reset])
  else if t.state = .closing ∨ t.state = .lastAck then (flush t, [.reset])
  else if t.state = .timeWait then (flush t, [.closed])
  else (flush t, [.error .reset, .reset])

/-- Outcome without an R2 restart. -/
def quiet (r : Tcb × List Effect) : Tcb × List Effect × Bool := (r.1, r.2, false)

/-- RFC 9293 sections 3.10.4 and 3.10.7.4: our SYN is not yet acknowledged.
    Besides SYN-RECEIVED this holds in FIN-WAIT-1, and in CLOSING after the
    peer's FIN, when CLOSE came in SYN-RECEIVED. -/
abbrev synAwaited (t : Tcb) : Prop :=
  t.state = .synReceived ∨ ((t.state = .finWaitOne ∨ t.state = .closing) ∧ t.sndUna = t.iss)

/-- RFC 9293 section 3.10.7.4, fifth step: this acceptable ACK acknowledges our
    SYN, which completes the handshake. -/
abbrev completes (t : Tcb) (ack : Int) : Prop := synAwaited t ∧ t.sndUna < ack

/-- RFC 9293 section 3.10.7.4, first step: a SYN before the window is trimmed off. -/
def trimSyn (t : Tcb) (p : Segment) : Segment :=
  if p.syn then { p with syn := false, seq := wireSeq (liftSeq t.rcvNext p.seq + 1) } else p

/-- RFC 9293 section 3.10.7.4, fifth step: SYN-RECEIVED becomes ESTABLISHED, and
    RFC 6298 rule 5.7 applies when the handshake completes. A CLOSE queued in
    SYN-RECEIVED behind pending data is processed on entering ESTABLISHED
    (section 3.10.4, SYN-RECEIVED), and CLOSE in ESTABLISHED enters FIN-WAIT-1
    "in any case": the connection goes straight to FIN-WAIT-1, and the FIN
    still waits until the queued text is segmentized (`finReady`). -/
def ackStart (t : Tcb) (c : Choice) (ack : Int) : Tcb :=
  let initial := if t.state = .synReceived then
      { t with state := if t.closeQueued then .finWaitOne else .established }
    else t
  if completes t ack then finishHandshake initial c else initial

/-- RFC 9293 sections 3.10.7.2 and 3.10.7.3: text and FIN that came with the
    peer's SYN are processed once the handshake completes. -/
def retainedData (t : Tcb) (ack : Int) (u : Tcb) : Tcb × List Effect × AckNeed :=
  if completes t ack then
    match t.retainedSyn with
    | none => (u, [], AckNeed.none)
    | some syn => receiveData { u with retainedSyn := none } syn
  else (u, [], AckNeed.none)

/-- RFC 9293 section 3.10.7.4, fifth to eighth steps for an acceptable ACK:
    ACK, retained SYN data, urgent pointer, text and FIN, then one cumulative
    acknowledgment. The Bool is true when the peer answered while outstanding
    data lies beyond its offered window (MUST-37, SHLD-17). -/
def completeAck (t : Tcb) (c : Choice) (p : Segment) (ack : Int) : Tcb × List Effect × Bool :=
  let u := receiveAck (ackStart t c ack) c p ack
  let retained := retainedData t ack u.1
  let v := receiveData retained.1 p
  let w := acknowledge v.1 c (retained.2.2.join v.2.2)
  (w.1, (if completes t ack then [.established] else []) ++ u.2 ++ retained.2.1 ++ v.2.1 ++ w.2,
    decide (u.1.sndUna + (u.1.sndWindow : Int) < u.1.sndNext))

/-- RFC 9293 section 3.10.7.4, fifth step: without ACK the segment is dropped.
    In SYN-RECEIVED an ACK outside SND.UNA < SEG.ACK =< SND.NXT gets
    <SEQ=SEG.ACK><CTL=RST>. Every other state does the ESTABLISHED processing,
    FIN-WAIT-1 and CLOSING included even before our SYN is acknowledged: an
    ACK of something not yet sent gets an ACK and the segment is dropped, and
    a duplicate ACK (SEG.ACK =< SND.UNA) is ignored while the rest of the
    segment is processed. -/
def receiveAccepted (t : Tcb) (c : Choice) (p : Segment) : Tcb × List Effect × Bool :=
  match p.ack with
  | none => (t, [], false)
  | some a =>
    if t.state = .synReceived ∧
        ¬(t.sndUna < liftSeq t.sndUna a ∧ liftSeq t.sndUna a ≤ t.sndNext) then
      (t, resetReply p, false)
    else if liftSeq t.sndUna a > t.sndNext then (t, [acknowledgment t], false)
    else completeAck t c p (liftSeq t.sndUna a)

/-- RFC 9293 section 3.10.7.4: sequence check, RST, SYN, ACK, then urgent
    pointer, text and FIN, in that order. An unacceptable segment gets an ACK
    and is dropped. An in-window RST that is not exact, and any SYN in a
    synchronized state other than a passive SYN-RECEIVED, get a throttled
    challenge ACK (RFC 5961 sections 3 and 4). In a passive SYN-RECEIVED an
    acceptable segment whose SYN lies in the window returns the connection to
    LISTEN; a SYN before the window is trimmed off and the rest is processed. -/
def receiveSynchronized (t : Tcb) (c : Choice) (p : Segment) : Tcb × List Effect × Bool :=
  if p.rst then
    if liftSeq t.rcvNext p.seq = t.rcvNext then quiet (receiveReset t)
    else if inWindow t.rcvNext t.rcvWindow (liftSeq t.rcvNext p.seq) then quiet (challenge t)
    else (t, [], false)
  else if t.state = .timeWait ∧ p.fin ∧ liftSeq t.rcvNext p.seq + segmentLength p = t.rcvNext then
    (enterTimeWait t, [acknowledgment (enterTimeWait t)], false)
  else if ¬acceptable t p ∧
      ¬(t.rcvWindow = 0 ∧ liftSeq t.rcvNext p.seq = t.rcvNext ∧ p.ack.isSome) then
    (t, [acknowledgment t], false)
  else if p.syn ∧ ¬(t.state = .synReceived ∧ t.passive) then quiet (challenge t)
  else if p.syn ∧ inWindow t.rcvNext t.rcvWindow (liftSeq t.rcvNext p.seq) then
    (returnToListen t, [], false)
  else receiveAccepted t c (trimSyn t p)

/-- RFC 9293 section 3.9.1.1: refusal of application admission returns RST. -/
def reject (t : Tcb) : Tcb × List Effect :=
  (flush t, (t.retainedSyn.toList.flatMap resetReply) ++ [.error .refused, .reset])

/-- RFC 9293 section 3.10.5: ABORT. Synchronized states send <SEQ=SND.NXT><CTL=RST>;
    CLOSING, LAST-ACK and TIME-WAIT answer "ok". -/
def abort (t : Tcb) : Tcb × List Effect :=
  match t.state with
  | .closed => (t, [.error .nonexistent])
  | .pending => reject t
  | .listen | .synSent => (flush t, [.error .reset, .reset])
  | .closing | .lastAck | .timeWait => (flush t, [.ok, .closed])
  | _ => (flush t, [.segment { seq := wireSeq t.sndNext, rst := true }, .error .reset, .reset])

/-- RFC 9293 sections 3.10.7.1 through 3.10.7.4: complete segment dispatch.
    SYN text is queued until the handshake completes. Simultaneous OPEN sends
    SYN-ACK. An illegal option length (MUST-7) discards the segment or, by
    choice, resets a synchronized connection. -/
def receiveSegment (t : Tcb) (c : Choice) (p : Segment) (iss : Int) : Tcb × List Effect × Bool :=
  if !validEnvelope p then (t, [], false)
  else if !p.optionsLegal then
    if c.illegalOptionReset && synchronized t.state then quiet (abort t) else (t, [], false)
  else
  match t.state with
  | .closed => quiet (t, resetReply p)
  | .pending => (t, [], false)
  | .listen =>
    if p.rst then (t, [], false)
    else if p.ack.isSome then quiet (t, resetReply p)
    else if p.syn then
      let u := { (negotiate t c p) with
        rcvNext := (p.seq.val : Int) + 1,
        sndWindow := p.window, maxWindow := p.window, sndWl1 := p.seq.val,
        retainedSyn := some p }
      quiet (startSyn u iss true)
    else (t, [], false)
  | .synSent =>
    let ack := p.ack.map (liftSeq t.sndUna)
    if ack.any (fun a => decide (a ≤ t.iss ∨ t.sndNext < a)) then quiet (t, resetReply p)
    else if p.rst then
      if ack.isSome then quiet (flush t, [.error .reset, .reset]) else (t, [], false)
    else if p.syn then
      let u := { (negotiate t c p) with
        rcvNext := (p.seq.val : Int) + 1, sndWindow := p.window,
        maxWindow := p.window, sndWl1 := p.seq.val, retainedSyn := some p }
      match ack with
      | none => quiet (retransmitHead { u with state := .synReceived, passive := false })
      | some a =>
        if t.sndUna < a then
          let v := finishHandshake (takeSample { u with
            state := .established, sndUna := a, sndWl2 := a, retainedSyn := none,
            outstanding := u.outstanding.filter (fun s => decide (a < s.start + s.length)) } a) c
          let w := receiveData v p
          (w.1, [.established] ++ w.2.1 ++ [acknowledgment w.1], false)
        else (t, [], false)
    else (t, [], false)
  | _ => receiveSynchronized t c p

/-- RFC 9293 section 3.10.8 and RFC 6298 section 5: due timer predicate. -/
def due (now : Rat) (deadline : Option Rat) : Bool := deadline.any (fun time => decide (time ≤ now))

/-- RFC 9293 sections 3.7.4 and 3.8.6.2.1: when queued data may be sent.
    Every SEND is pushed (no PUSH flags, MAY-15), so MUST-60 lets all queued
    data go once it fits. U is the usable window, from the send window and
    cwnd, plus limited transmit (RFC 5681 section 3.2). The SWS rules are
    (1) a full segment, (2) all queued data, (3) at least a fraction Fs of the
    largest window seen, or (4) the override timeout. The Nagle algorithm, when
    on, adds SND.NXT = SND.UNA to rules (2) and (3); MUST-17 lets the
    application turn it off. -/
abbrev mayDispatch (t : Tcb) (count : Nat) : Prop :=
  count > 0 ∧ count ≤ t.unsent.length ∧ count ≤ t.congestion.mss ∧
  t.sndNext + count ≤
    t.sndUna + (min t.sndWindow (t.congestion.cwnd + limitedTransmit t.congestion) : Nat) ∧
  (count = t.congestion.mss ∨
    ((t.nagle = false ∨ t.sndNext = t.sndUna) ∧
      (count = t.unsent.length ∨ (count : Rat) ≥ t.sendFraction * t.maxWindow)) ∨
    due t.now t.overrideAt = true)

/-- RFC 9293 sections 3.10.2 and 3.10.4: states that send queued text before the FIN. -/
def sending (t : Tcb) : Bool :=
  t.state == .established || t.state == .closeWait ||
    ((t.state == .finWaitOne || t.state == .lastAck || t.state == .closing) && t.finSeq.isNone)

/-- RFC 9293 section 3.10.4: a CLOSE is queued, every preceding SEND has been
    segmentized, and the FIN has not been sent. In SYN-RECEIVED this is "no
    SENDs have been issued and there is no pending data to send". -/
def finReady (t : Tcb) : Bool :=
  t.closeQueued && t.unsent.isEmpty && t.finSeq.isNone &&
    (t.state == .established || t.state == .closeWait || t.state == .synReceived ||
      t.state == .finWaitOne || t.state == .lastAck || t.state == .closing)

/-- RFC 9293 sections 3.6 and 3.10.4: FIN follows all queued text and is emitted once. -/
def sendFin (t : Tcb) : Tcb × List Effect :=
  if finReady t then
    let s : Sent := { start := t.sndNext, fin := true, firstSentAt := t.now, sentAt := t.now }
    let u := { t with
      finSeq := some t.sndNext, sndNext := t.sndNext + 1, lastSentAt := t.now,
      state := if t.state = .closeWait ∨ t.state = .lastAck then .lastAck
        else if t.state = .closing then .closing else .finWaitOne,
      outstanding := t.outstanding ++ [s] }
    (u, [.segment (render u s)])
  else (t, [])

/-- RFC 5681 section 4.1: after an idle RTO, cwnd is set to no more than
    RW = min(IW, cwnd) before sending a new burst. -/
def idleRestart (c : Congestion) (choice : Choice) (idleFor rto : Rat) : Congestion :=
  if idleFor > rto then { c with cwnd := pick choice.restartWindow 1 (min c.initial c.cwnd) }
  else c

/-- RFC 5681 section 3.2 steps 1 and 2: the octets of a send of `count` that
    lie beyond cwnd, which only limited transmit allows. -/
def beyondCwnd (t : Tcb) (count : Nat) : Nat :=
  count - (t.sndUna + (t.congestion.cwnd : Int) - t.sndNext).toNat

/-- RFC 9293 sections 3.8.6.2.1 and 3.9.1.2 and RFC 5681 sections 3.1, 3.2 and
    4.1: dispatch respects both windows, reduces the burst allowance after an
    idle period, counts what limited transmit sent, and sets PSH on the
    segment that empties the queue (MUST-61). New data is timed for an RTT
    sample when no segment is being timed. -/
def dispatch (t : Tcb) (c : Choice) (count : Nat) : Tcb × List Effect :=
  let t' := { t with congestion := idleRestart t.congestion c (t.now - t.lastSentAt) t.rtt.rto }
  if sending t' ∧ mayDispatch t' count then
    let s : Sent := {
      start := t'.sndNext, bytes := t'.unsent.take count,
      psh := decide (count = t'.unsent.length), firstSentAt := t'.now, sentAt := t'.now }
    let u := { t' with
      sndNext := t'.sndNext + count, unsent := t'.unsent.drop count, lastSentAt := t'.now,
      outstanding := t'.outstanding ++ [s],
      congestion := { t'.congestion with
        limitedSent := t'.congestion.limitedSent + beyondCwnd t' count },
      timing := t'.timing.or (some ⟨t'.sndNext, t'.sndNext + count, t'.now⟩) }
    let v := sendFin u
    (v.1, .segment (render u s) :: v.2)
  else sendFin t

/-- RFC 9293 sections 3.8.6.2.2, 3.8.5 and 3.10.3: credited delivery is ordered
    and consumes once. The receiver SWS rule advances the right edge only when
    the reduction reaches min(Fr * RCV.BUFF, Eff.snd.MSS), within what the
    shift can advertise. The user is told when urgent data lies beyond what
    was passed to it. -/
def deliver (t : Tcb) : Tcb × List Effect :=
  let count := min t.readCredit t.ready.length
  if count = 0 then
    if t.peerFin && t.ready.isEmpty && !t.endSent then
      ({ t with endSent := true }, [.endOfStream]) else (t, [])
  else
    let bytes := t.ready.take count
    let rest := t.ready.drop count
    let free := min (t.receiveCapacity - rest.length - t.held.length) (windowCap t)
    let window := if (free : Rat) ≥ t.rcvWindow +
        max 1 (min (t.receiveFraction * t.receiveCapacity) t.congestion.mss)
      then free else t.rcvWindow
    let u := { t with
      ready := rest, delivered := t.delivered ++ bytes,
      readCredit := t.readCredit - count, rcvWindow := window }
    let passed := t.rcvNext - rest.length
    let urgent := match t.rcvUp with
      | some up => if passed < up then [Effect.urgent (up - passed).toNat] else []
      | none => []
    (u, [.data bytes] ++ urgent ++ if window > t.rcvWindow then [acknowledgment u] else [])

/-- RFC 9293 section 3.8.6.1: a probe carries one new octet even when the
    window is zero (MUST-36). It is then outstanding, so RFC 6298 backoff
    retransmits it at doubling intervals (SHLD-30). -/
def zeroWindowProbe (t : Tcb) : Tcb × List Effect :=
  let s : Sent := {
    start := t.sndNext, bytes := t.unsent.take 1, psh := decide (t.unsent.length ≤ 1),
    firstSentAt := t.now, sentAt := t.now }
  let u := { t with
    sndNext := t.sndNext + s.bytes.length, unsent := t.unsent.drop 1,
    outstanding := t.outstanding ++ [s], lastSentAt := t.now, probeAt := none }
  (u, [.segment (render u s)])

/-- RFC 9293 section 3.8.6.1 (SHLD-29): the persist timer runs while queued
    data waits on a zero send window with nothing outstanding to clock it. -/
def persisting (t : Tcb) : Bool :=
  sending t && decide (t.sndWindow = 0) && decide (t.sndUna = t.sndNext) && !t.unsent.isEmpty

/-- RFC 9293 sections 3.8.3 and 3.10.8 and RFC 6298 section 5: poll services,
    at the event's time, in order, the admission deadline, the user timeout
    (R2), TIME-WAIT, the retransmission timer, the delayed ACK and the persist
    timer. A retransmission doubles the RTO (rule 5.5), restarts the timer
    (rule 5.6), and collapses cwnd (RFC 5681 section 3.1). When this timeout
    backs the timer off again (an earlier timeout found no new ACK since),
    the engine may clear SRTT and RTTVAR (`clearRtt`, RFC 6298 section 5, MAY);
    the backed-off RTO stays until the next sample, which initializes them
    per (2.2). Once the earliest
    entry has been retransmitted R1 times, each retransmission passes negative
    advice to IP (section 3.8.3 (b)), and the R1-th tells the application
    (SHLD-9). -/
def poll (t : Tcb) (c : Choice) : Tcb × List Effect :=
  if t.state = .pending ∧ due t.now t.pendingUntil then (flush t, [.error .timeout, .reset])
  else if due t.now t.userDeadline then (flush t, [.error .timeout, .reset])
  else if t.state = .timeWait ∧ due t.now t.timeWaitUntil then (flush t, [.closed])
  else if due t.now t.retransmitAt ∧ t.sndUna < t.sndNext then
    let backedOff := { t.rtt with rto := boundRto t.rtt (2 * t.rtt.rto) }
    let repeated := t.congestion.timeoutRecovery
    let r := if c.clearRtt ∧ repeated then
        { backedOff with measured := false, srtt := 0, variation := 0 } else backedOff
    let v := { t with
      rtt := r, retransmitAt := some (t.now + r.rto),
      synRetransmitted := t.synRetransmitted || t.outstanding.head?.any (fun s : Sent => s.syn),
      congestion := congestionTimeout t.congestion c (t.sndNext - t.sndUna).toNat }
    let w := retransmitHead v
    let count := match w.1.outstanding.head? with
      | some s => s.transmissions - 1
      | none => 0
    (w.1, w.2 ++ (if t.r1 ≤ count then [.negativeAdvice] else []) ++
      (if count = t.r1 ∧ t.reportDelivery then [.deliveryProblem] else []))
  else if due t.now t.ackDue then (t, [acknowledgment t])
  else if persisting t ∧ due t.now t.probeAt then zeroWindowProbe t
  else (t, [])

/-- RFC 9293 section 3.10.7.4: a bare ACK, carrying no text, SYN, FIN or RST. -/
def bareAck : Effect → Bool
  | .segment s => s.ack.isSome && !s.rst && !s.syn && !s.fin && s.bytes.isEmpty
  | _ => false

/-- RFC 9293 section 3.10.7.4 (MUST-58, MUST-59): "the processing of received
    segments MUST be implemented to aggregate ACK segments whenever possible",
    and "if the TCP endpoint is processing a series of queued segments, it MUST
    process them all before sending any ACK segments". While further segments
    are queued behind this one, the bare ACKs its processing calls for are not
    sent; an ACK is due at once instead. Any later segment carrying the then
    current acknowledgment settles it (`finalize`), and otherwise a poll sends
    it. Other output (RST replies, data, SYN, FIN) is unchanged. -/
def holdAcks (more : Bool) (r : Tcb × List Effect × Bool) : Tcb × List Effect × Bool :=
  if more && r.2.1.any bareAck then
    ({ r.1 with ackDue := some r.1.now }, r.2.1.filter (fun e => !bareAck e), r.2.2)
  else r

/-- RFC 9293 sections 3.10.1 through 3.10.8: application and wire events
    before the timer bookkeeping of `finalize`. The Bool marks events that
    restart the R2 deadline other than new acknowledgments. SEND in Pending
    is SEND in LISTEN with an unspecified remote socket: the SYN is retained
    but the application has not taken the connection (section 3.10.2). -/
def stepCore (t : Tcb) (c : Choice) : Event → Tcb × List Effect × Bool
  | .activeOpen iss broadcastRemote =>
    if broadcastRemote then (t, [.error .badRemote], false)
    else if t.state = .closed ∨ t.state = .listen then quiet (startSyn t iss false)
    else (t, [.error .exists], false)
  | .passiveOpen =>
    if t.state = .closed then ({ t with state := .listen, passive := true }, [.ok], false)
    else (t, [.error .exists], false)
  | .request syn wait =>
    if t.state = .closed ∧ validEnvelope syn ∧ syn.optionsLegal ∧ syn.syn ∧ ¬syn.rst ∧
        syn.ack = none then
      ({ t with
          state := .pending, retainedSyn := some syn, pendingUntil := some (t.now + max 0 wait) },
        [.request], false)
    else (t, [.error .invalid], false)
  | .accept iss =>
    if t.state = .pending then
      match t.retainedSyn with
      | some syn => receiveSegment { t with
          state := .listen, passive := true, pendingUntil := none } c syn iss
      | none => (flush t, [.error .invalid, .reset], false)
    else (t, [.error .invalid], false)
  | .reject =>
    if t.state = .pending then quiet (reject t) else (t, [.error .invalid], false)
  | .write bytes urgent =>
    if t.state = .listen ∨ t.state = .pending then (t, [.error .unspecified], false)
    else if writable t.state ∧ ¬t.closeQueued then
      if urgent ∧ bytes = [] then (t, [.error .invalid], false)
      else if t.unsent.length + (t.sndNext - t.sndUna).toNat + bytes.length ≤ t.sendCapacity then
        ({ t with
          unsent := t.unsent ++ bytes,
          sndUp := if urgent then some (t.sndNext + t.unsent.length + bytes.length)
            else t.sndUp }, [.queued], false)
      else (t, [.error .resources], false)
    else (t, [.error (if t.state = .closed then .nonexistent else .closing)], false)
  | .read more =>
    if t.state = .closed then (t, [.error .nonexistent], false)
    else if t.state = .closing ∨ t.state = .lastAck ∨ t.state = .timeWait ∨
        (t.state = .closeWait ∧ t.ready.isEmpty) then (t, [.error .closing], false)
    else ({ t with readCredit := t.readCredit + more }, [.queued], false)
  | .deliver => quiet (deliver t)
  | .close =>
    match t.state with
    | .closed => (t, [.error .nonexistent], false)
    | .pending => quiet (reject t)
    | .listen | .synSent => (flush t, [.error .closing, .closed], false)
    | .synReceived => quiet (sendFin { t with closeQueued := true })
    | .established => quiet (sendFin { t with closeQueued := true, state := .finWaitOne })
    | .closeWait => quiet (sendFin { t with closeQueued := true, state := .lastAck })
    | _ => (t, [.error .closing], false)
  | .reset => quiet (abort t)
  | .segment p iss => holdAcks p.more (receiveSegment t c p iss)
  | .dispatch count => quiet (dispatch t c count)
  | .poll => quiet (poll t c)
  | .setNagle on => ({ t with nagle := on }, [.ok], false)
  | .setThresholds r1 r2 =>
    if 1 ≤ r1 ∧ r2.all (fun x => decide ((r1 : Rat) * max 60 t.rtt.ceiling < x)) then
      ({ t with r1, r2 }, [.ok], true)
    else (t, [.error .invalid], false)

/-- RFC 9293 section 3.3.2: states in which the connection holds sequence space. -/
def holdsSequence : State → Bool
  | .closed | .pending | .listen => false
  | _ => true

/-- RFC 6298 section 5: sequence space is outstanding. -/
def live (t : Tcb) : Bool := holdsSequence t.state && decide (t.sndUna < t.sndNext)

/-- RFC 9293 section 3.8.3 (MUST-23): the R2 that applies to the earliest entry. -/
def r2For (t : Tcb) : Option Rat :=
  if t.outstanding.head?.any (fun s : Sent => s.syn) then some t.r2Syn else t.r2

/-- RFC 9293 section 3.10.7.4: a non-RST segment that acknowledges RCV.NXT. -/
def carriesAck (rcvNext : Int) : Effect → Bool
  | .segment s => !s.rst && s.ack == some (wireSeq rcvNext)
  | _ => false

/-- RFC 6298 section 5 and rule 5.4: the step sent the earliest unacknowledged
    entry again (`retransmitHead` counts each transmission of it). -/
def resent (before after : Tcb) : Bool :=
  match before.outstanding.head?, after.outstanding.head? with
  | some s, some s' => decide (s.start = s'.start) && decide (s.transmissions < s'.transmissions)
  | _, _ => false

/-- RFC 6298 section 5: the earliest time the retransmission timer may
    resend the earliest entry, one RTO after its last transmission. -/
def timerFloor (t : Tcb) : Rat :=
  (t.outstanding.head?.map (fun s : Sent => s.sentAt)).getD t.now + t.rtt.rto

/-- RFC 6298 rules 5.1 to 5.3: the retransmission timer runs exactly while
    sequence space is outstanding, starts when it does not run, and restarts
    when new data is acknowledged. RFC 9293 section 3.8.3: the R2 deadline runs
    while sequence space is outstanding, measured from when the earliest entry
    became earliest, and restarts on new acknowledgments and on the events
    `stepCore` marks; R2 = infinity never expires. Section 3.8.6.1: the
    persist timer runs while `persisting`, one RTO from when it started.
    Section 3.8.6.2.1: the SWS override timer runs while data is queued, from
    the last send. Section 3.8.6.3: any segment carrying the current ACK
    settles a pending delayed ACK. RFC 6298 section 5: a segment is never
    retransmitted less than one RTO after its previous transmission, so a
    step that sends the earliest entry again (`resent`: the fast retransmit of
    RFC 5681 section 3.2, the SYN,ACK of a simultaneous open, or the timeout
    itself) restarts the timer one RTO from now. That schedule (rules 5.1 to
    5.3) is "the RECOMMENDED algorithm", and only the "never retransmitted
    too early" rule is a MUST: the engine may instead set the running timer
    to any `retransmitDeadline` at least one RTO after the last transmission
    of the earliest entry, the one the timer resends (`timerFloor`), and no
    later than the recommended deadline, so it never retransmits later than
    rules 5.1 to 5.3 would. A choice outside that range is not taken. -/
def finalize (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb) (effects : List Effect) :
    Tcb × List Effect :=
  let running := live after
  let advanced := !holdsSequence before.state || decide (before.sndUna < after.sndUna)
  let acked := effects.any (carriesAck after.rcvNext)
  let recommended := if advanced || resent before after || after.retransmitAt.isNone then
      after.now + after.rtt.rto
    else after.retransmitAt.getD (after.now + after.rtt.rto)
  ({ after with
     retransmitAt := if !running then none
       else match c.retransmitDeadline with
         | some d => if timerFloor after ≤ d ∧ d ≤ recommended then some d else some recommended
         | none => some recommended,
     userDeadline := if !running then none
       else if advanced || refresh || before.userDeadline.isNone then
         (r2For after).map (after.now + ·)
       else before.userDeadline,
     probeAt := if persisting after then after.probeAt.or (some (after.now + after.rtt.rto))
       else none,
     overrideAt := if after.unsent.isEmpty then none
       else if after.overrideAt.isNone || decide (before.sndNext < after.sndNext) then
         some (after.now + after.overrideTimeout)
       else after.overrideAt,
     ackDue := if acked then none else after.ackDue,
     unackedBytes := if acked then 0 else after.unackedBytes }, effects)

/-- The TCB clock set to the time of the event being processed. The clock
    never runs backwards. -/
def advance (t : Tcb) (time : Rat) : Tcb := { t with now := max t.now time }

/-- RFC 9293 sections 3.10.1 through 3.10.8: one event at one time under one
    choice. Every deadline it sets and every RTT sample it takes is measured
    from this time. -/
def step (t : Tcb) (c : Choice) (time : Rat) (e : Event) : Tcb × List Effect :=
  let t0 := advance t time
  let r := stepCore t0 c e
  finalize t0 c r.2.2 r.1 r.2.1

/-- RFC 9293 section 3.10: a transition the RFCs allow. The choice must be allowed. -/
def Step (before : Tcb) (choice : Choice) (time : Rat) (event : Event) (effects : List Effect)
    (after : Tcb) : Prop :=
  Allowed before choice ∧ step before choice time event = (after, effects)

/-- RFC 9293 section 3.10: infinite executions, each event with the time it
    happens, never an implicit transition. A run starts CLOSED with valid
    settings, and event times do not decrease. -/
structure Run where
  tcb : Nat → Tcb
  time : Nat → Rat
  event : Nat → Event
  choice : Nat → Choice
  effects : Nat → List Effect
  initial : (tcb 0).state = .closed ∧ ValidConfig (tcb 0)
  ordered : ∀ n, time n ≤ time (n + 1)
  follows : ∀ n, Step (tcb n) (choice n) (time n) (event n) (effects n) (tcb (n + 1))

/-- RFC 9293 sections 3.1 and 3.7.1: the codec's obligations when it encodes an
    emitted segment: header length, sixteen-bit window and urgent fields, the
    option octets within the header, the checksum over the pseudoheader, and
    the datagram within the path MTU. -/
def WireRequirements (p : Segment) (headerBytes pathMtu ipHeaderBytes : Nat)
    (pseudoHeader tcpIncludingChecksum : List UInt8) : Prop :=
  20 ≤ headerBytes ∧ headerBytes ≤ 60 ∧ headerBytes % 4 = 0 ∧
  p.options.length ≤ headerBytes - 20 ∧ p.window ≤ 65535 ∧
  (∀ up, p.urgent = some up → up ≤ 65535) ∧
  headerBytes + ipHeaderBytes + p.bytes.length ≤ min pathMtu 65535 ∧
  checksumValid pseudoHeader tcpIncludingChecksum = true

/-- RFC 9293 section 3.4.1: the ISS is a 32-bit clock ticking every four
    microseconds plus a keyed function of the socket pair (MUST-8, SHLD-1).
    The key is secret and never leaves the engine, so F() is not computable
    from outside (MUST-9). That is a cryptographic obligation on how the key
    and the keyed function are chosen; this file cannot state it as a theorem. -/
structure IssSource where
  key : Nat
  pair : Nat
  keyed : Nat → Nat → Nat

/-- RFC 9293 section 3.4.1: the ISS the source gives at a time. -/
def IssSource.at (src : IssSource) (now : Rat) : Int :=
  (now * 250000).floor + (src.keyed src.key src.pair : Int)

/-- RFC 9293 section 3.4.1: every ISS a run uses comes from the source at the
    time of the event that uses it. -/
def IssDrawn (src : IssSource) (r : Run) : Prop :=
  ∀ n iss, ((∃ broadcast, r.event n = .activeOpen iss broadcast) ∨ r.event n = .accept iss ∨
      ∃ p, r.event n = .segment p iss) →
    wireSeq iss = wireSeq (src.at (r.time n))

/-- RFC 9293 section 3.10.8: the deadlines a poll services. The SWS override
    timer is not among them: it only permits a send (`mayDispatch`), which
    `DispatchFair` covers. -/
def deadlines (t : Tcb) : List Rat :=
  [t.pendingUntil, t.userDeadline, t.timeWaitUntil, t.retransmitAt, t.ackDue, t.probeAt].filterMap id

/-- RFC 9293 sections 3.8.6.3 and 3.10.8: the engine services every deadline
    no later than the timer slack after it: no event happens past that time
    while the deadline is still set. Every deadline `step` sets is no earlier
    than the event that sets it, and a poll at a due deadline clears or moves
    it, so an engine that polls at its deadlines meets this.
    With `Allowed`, it gives the half second of MUST-40 (`ack_deadline_bound`). -/
def TimersOnTime (r : Run) : Prop :=
  ∀ n d, d ∈ deadlines (r.tcb n) → r.time n ≤ d + (r.tcb n).timerSlack

/-- RFC 9293 section 3.9.1.2: a dispatch at this moment would send text or the FIN. -/
def DispatchEnabled (r : Run) (n : Nat) : Prop :=
  ∃ count, (step (r.tcb n) (r.choice n) (r.time n) (.dispatch count)).2 ≠ []

/-- RFC 9293 sections 3.9.1.2 (MUST-60) and 3.10.4: the engine's duty to send.
    Every SEND is pushed, so queued data MUST NOT be held indefinitely, and the
    FIN goes once preceding SENDs are segmentized. Whenever a send is possible
    again and again, the engine sends again and again (strong fairness of the
    engine's own dispatch). -/
def DispatchFair (r : Run) : Prop :=
  (∀ start, ∃ n, start ≤ n ∧ DispatchEnabled r n) →
    ∀ start, ∃ n count, start ≤ n ∧ r.event n = .dispatch count ∧ r.effects n ≠ []

/-- RFC 9293 sections 3.10.3 and 3.10.7.4: a delivery would answer a RECEIVE:
    text with credit, or the peer's FIN with no text left and EOF not yet given. -/
def Deliverable (t : Tcb) : Prop :=
  (t.ready ≠ [] ∧ t.readCredit > 0) ∨ (t.peerFin = true ∧ t.ready = [] ∧ t.endSent = false)

/-- RFC 9293 sections 3.9.1.3, 3.10.3 and 3.10.4: what answers a pending
    RECEIVE in a step: text, end of stream, termination of the connection (a
    reset or timeout signals `.reset`, a CLOSE in LISTEN or SYN-SENT and the
    end of TIME-WAIT signal `.closed`, and with them the "error: closing" or
    "connection reset" of every outstanding call), or an error returned by a
    RECEIVE call itself ("connection does not exist", "connection closing").
    An error returned to another call (SEND, OPEN, a setting) does not answer
    a RECEIVE. -/
def ReceiveResponse (event : Event) (effects : List Effect) : Prop :=
  (∃ bytes, .data bytes ∈ effects ∧ bytes ≠ []) ∨ .endOfStream ∈ effects ∨
    .reset ∈ effects ∨ .closed ∈ effects ∨
    ((∃ more, event = .read more) ∧ ∃ reason, .error reason ∈ effects)

/-- RFC 9293 sections 3.9.1.3 and 3.10.3: the engine's duty to deliver. Once
    the TCB holds what would answer a RECEIVE, the engine delivers it while it
    is still there, unless the RECEIVE is answered otherwise first. -/
def DeliveryPrompt (r : Run) : Prop :=
  ∀ n, Deliverable (r.tcb n) → ∃ m, n ≤ m ∧
    (ReceiveResponse (r.event m) (r.effects m) ∨ (r.event m = .deliver ∧ Deliverable (r.tcb m)))

/-- RFC 9293 section 3.10.7.4 (MUST-59): "if the TCP endpoint is processing a
    series of queued segments, it MUST process them all before sending any
    ACK segments". When the IP layer reports a further segment queued behind
    the one just processed, the engine's next event processes a segment, so
    no poll or other event sends the ACK `holdAcks` made due in between. -/
def QueuedTogether (r : Run) : Prop :=
  ∀ n p iss, r.event n = .segment p iss → p.more = true →
    ∃ q iss', r.event (n + 1) = .segment q iss'

/-- RFC 9293 sections 3.4.1, 3.8.6.3, 3.9.1.2, 3.9.1.3 and 3.10.7.4: a
    conforming engine runs `Step` and meets its own duties. -/
def Conforms (src : IssSource) (r : Run) : Prop :=
  IssDrawn src r ∧ DispatchFair r ∧ DeliveryPrompt r ∧ TimersOnTime r ∧ QueuedTogether r

/-- RFC 9293 sections 3.9 and 3.10.8: eventuality includes the starting observation. -/
def Eventually (r : Run) (start : Nat) (property : Tcb → Prop) : Prop :=
  ∃ later, start ≤ later ∧ property (r.tcb later)

/-- RFC 9293 section 3.10.8: the clock advances without bound and the engine
    keeps polling, without a bound on polling latency. Lower bounds on time
    (R2, TIME-WAIT, admission) need only this. -/
def PollFair (r : Run) : Prop :=
  ∀ start deadline, ∃ later, start ≤ later ∧ r.event later = .poll ∧ deadline ≤ r.time later

/-- RFC 9293 sections 3.5.3 and 3.10.8: CLOSED or return to LISTEN ends an
    incarnation; afterwards the connection holds no sequence space. -/
def Terminated (t : Tcb) : Prop := holdsSequence t.state = false

/-- RFC 9293 section 3.9.1.2: an outstanding position is cumulatively acknowledged
    or its incarnation terminates. This includes SYN and FIN as well as text. -/
def ByteProgress (r : Run) : Prop :=
  ∀ start position, (r.tcb start).sndUna ≤ position → position < (r.tcb start).sndNext →
    Eventually r start (fun t => position < t.sndUna ∨ Terminated t)

/-- RFC 9293 sections 3.8.3 and 3.8.6.1: besides new acknowledgments, the R2
    deadline restarts only when the application sets R2 (MUST-21) and when the
    peer answers while outstanding data lies beyond its window (MUST-37,
    SHLD-17). This says that from some point on neither happens and R2 is
    finite. MUST-21 and MUST-37 allow runs without such a point (an infinite R2,
    a peer that keeps a zero window and keeps answering probes), and the RFC
    keeps those connections open, so they get no progress promise. -/
def EventuallyQuiet (r : Run) (start : Nat) : Prop :=
  ∃ settled, start ≤ settled ∧ ∀ k, settled ≤ k →
    (stepCore (advance (r.tcb k) (r.time k)) (r.choice k) (r.event k)).2.2 = false ∧
      (r.tcb k).r2.isSome

/-- RFC 9293 section 3.9.1.1: admission eventually accepts the SYN or reports an error. -/
def RequestProgress (r : Run) : Prop :=
  ∀ start, (r.tcb start).state = .pending →
    Eventually r start (fun t => t.state ≠ .pending)

/-- RFC 9293 sections 3.9.1.1 and 3.10.8: admission deadlines cannot be postponed
    indefinitely by the application. Acceptance, refusal or timeout discharges this assumption. -/
def BoundedAdmission (r : Run) : Prop :=
  ∀ start, (r.tcb start).state = .pending →
    ∃ bound, ∀ later, start ≤ later → (r.tcb later).state = .pending →
    ∃ deadline, (r.tcb later).pendingUntil = some deadline ∧ deadline ≤ bound

/-- RFC 9293 section 3.6: duplicate FIN can restart TIME-WAIT, so expiry progress
    needs a finite upper bound on such restarts as well as fair polling. -/
def BoundedTimeWait (r : Run) (start : Nat) : Prop :=
  ∃ bound, ∀ later, start ≤ later → (r.tcb later).state = .timeWait →
    ∃ deadline, (r.tcb later).timeWaitUntil = some deadline ∧ deadline ≤ bound

/-- RFC 9293 section 3.6: under finite TIME-WAIT restarts and fair polling,
    TIME-WAIT eventually ends. There is no such promise with unbounded retransmitted FINs. -/
def TimeWaitProgress (r : Run) : Prop :=
  ∀ start, (r.tcb start).state = .timeWait → BoundedTimeWait r start →
    Eventually r start (fun t => t.state ≠ .timeWait)

/-- RFC 9293 sections 3.9.1.3 and 3.10.7.4: the environment's part of a
    RECEIVE. On an established connection whose SYN exchange is done, the
    application has a RECEIVE outstanding (credit) and the peer's next segment
    arrives: in order at RCV.NXT, inside an open window, with an acceptable
    ACK, no RST, SYN or illegal option, and either text with room in the
    receive buffer or a FIN (the end of stream not yet reported). -/
def InOrderArrival (t : Tcb) (p : Segment) : Prop :=
  validEnvelope p = true ∧ p.optionsLegal = true ∧ p.rst = false ∧ p.syn = false ∧
  (t.state = .established ∨ t.state = .finWaitOne ∨ t.state = .finWaitTwo) ∧
  t.iss < t.sndUna ∧
  (∃ a, p.ack = some a ∧ t.sndUna ≤ liftSeq t.sndUna a ∧ liftSeq t.sndUna a ≤ t.sndNext) ∧
  liftSeq t.rcvNext p.seq = t.rcvNext ∧ 0 < t.rcvWindow ∧ t.peerFin = false ∧
  0 < t.readCredit ∧
  ((p.bytes ≠ [] ∧ t.held.length + t.ready.length < t.receiveCapacity) ∨
    (p.fin = true ∧ p.bytes = [] ∧ t.endSent = false))

/-- RFC 9293 sections 3.9.1.3 and 3.10.3: at some point the peer's next text
    or FIN arrives for an outstanding RECEIVE. No promise is made for a peer
    that never sends. -/
def PeerSupplies (r : Run) (start : Nat) : Prop :=
  ∃ k p iss, start ≤ k ∧ r.event k = .segment p iss ∧ InOrderArrival (r.tcb k) p

/-- RFC 9293 sections 3.9.1.3 and 3.10.3: a RECEIVE gets text, end of stream
    or the end of the connection once the peer supplies its next text or FIN. -/
def ReceiveProgress (r : Run) : Prop :=
  ∀ start, PeerSupplies r start →
    ∃ later, start ≤ later ∧ ReceiveResponse (r.event later) (r.effects later)

/-- RFC 9293 section 3.10: every state and event has an outcome under an allowed
    choice, including explicit errors. -/
theorem step_total (t : Tcb) (time : Rat) (event : Event) :
    ∃ choice after effects, Step t choice time event effects after :=
  ⟨{}, (step t {} time event).1, (step t {} time event).2, fun _ h => by simp at h, rfl⟩

/-- RFC 9293 section 3.10: once the choice is fixed, an event has one outcome. -/
theorem step_function (t a b : Tcb) (choice : Choice) (time : Rat) (event : Event)
    (x y : List Effect) (first : Step t choice time event x a)
    (second : Step t choice time event y b) : a = b ∧ x = y := by
  have h : (a, x) = (b, y) := first.2.symm.trans second.2
  exact Prod.mk.inj h

/-- The default settings are within the RFC ranges. -/
theorem default_config_valid : ValidConfig ({} : Tcb) := by
  unfold ValidConfig
  decide +kernel

/-- RFC 9293 section 3.4: projecting and lifting a nearby position is lossless. -/
theorem lift_wire (base position : Int)
    (near : -(halfSpace : Int) < position - base ∧ position - base < (halfSpace : Int)) :
    liftSeq base (wireSeq position) = position := by
  simp only [liftSeq, wireSeq]
  have modnonneg := Int.emod_nonneg position (show (modulus : Int) ≠ 0 by decide)
  simp only [Int.toNat_of_nonneg modnonneg]
  have eqmod : (position % (modulus : Int) - base) % (modulus : Int) =
      (position - base) % (modulus : Int) := by simp [Int.sub_emod]
  simp only [eqmod]
  have positive := Int.emod_nonneg (position - base) (show (modulus : Int) ≠ 0 by decide)
  have bound := Int.emod_lt_of_pos (position - base) (show (0 : Int) < modulus by decide)
  by_cases small : (position - base) % (modulus : Int) < (halfSpace : Int)
  · simp only [ite_eq_left small]
    change -2147483648 < position - base ∧ position - base < 2147483648 at near
    change (position - base) % 4294967296 < 2147483648 at small
    change 0 ≤ (position - base) % 4294967296 at positive
    change (position - base) % 4294967296 < 4294967296 at bound
    change base + (position - base) % 4294967296 = position
    omega
  · simp only [ite_eq_right small]
    change -2147483648 < position - base ∧ position - base < 2147483648 at near
    change ¬(position - base) % 4294967296 < 2147483648 at small
    change 0 ≤ (position - base) % 4294967296 at positive
    change (position - base) % 4294967296 < 4294967296 at bound
    change base + ((position - base) % 4294967296 - 4294967296) = position
    omega

/-- RFC 7323 section 2.3: every receive window this connection can advertise is
    below 2^30, so twice it is below 2^31 and the old/new test is unambiguous. -/
theorem window_cap_bound (t : Tcb) (scale : t.receiveScale ≤ 14) : windowCap t < 2 ^ 30 := by
  unfold windowCap
  have h : 2 ^ t.receiveScale ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) scale
  have : 65535 * 2 ^ t.receiveScale ≤ 65535 * 2 ^ 14 := Nat.mul_le_mul_left _ h
  have k : 65535 * 2 ^ 14 < 2 ^ 30 := by decide
  omega

/-- RFC 9293 sections 3.1, 3.2 and 3.7.1 and RFC 7323 section 2.2: the options a
    SYN carries parse back to exactly the MSS and scale that were meant. -/
theorem syn_options_parse (mss : Nat) (scale : Option Nat) (small : mss < 65536)
    (shift : ∀ s, scale = some s → s < 256) :
    parseOptions true (encodeOptions mss scale) {} = some { mss := some mss, windowScale := scale } := by
  have high : (UInt8.ofNat (mss / 256)).toNat = mss / 256 := by
    simp only [UInt8.toNat_ofNat']; omega
  have low : (UInt8.ofNat (mss % 256)).toNat = mss % 256 := by
    simp only [UInt8.toNat_ofNat']; omega
  have value : mss / 256 * 256 + mss % 256 = mss := by omega
  cases scale with
  | none =>
    simp [encodeOptions, parseOptions, high, low, value]
  | some s =>
    have s' : (UInt8.ofNat s).toNat = s := by
      have := shift s rfl
      simp only [UInt8.toNat_ofNat']; omega
    simp [encodeOptions, parseOptions, high, low, value, s']

/-- RFC 9293 section 3.8: once synchronized, a retransmission carries the current
    acknowledgment and window, never the ones it was first sent with. -/
theorem render_current (t : Tcb) (s : Sent) (synced : t.state ≠ .synSent) (data : s.syn = false) :
    (render t s).ack = some (wireSeq t.rcvNext) ∧ (render t s).window = advertised t := by
  simp [render, synced, data]

/-- RFC 9293 section 3.10.7.4: consuming a prefix preserves the receive window's right edge. -/
theorem window_prefix (next position : Int) (window consumed : Nat)
    (inside : inWindow next window position) (bounded : consumed ≤ window)
    (unconsumed : next + consumed ≤ position) :
    inWindow (next + consumed) (window - consumed) position := by
  unfold inWindow at *
  omega

/-- RFC 9293 section 3.10.7.4: a zero receive window accepts only the next empty segment. -/
theorem empty_window (t : Tcb) (p : Segment) (zero : t.rcvWindow = 0) :
    acceptable t p ↔ segmentLength p = 0 ∧ liftSeq t.rcvNext p.seq = t.rcvNext := by
  by_cases length : segmentLength p = 0 <;> simp [acceptable, zero, length]

/-- RFC 9293 section 3.10.7.4: retained text cannot exceed available reassembly capacity. -/
theorem retain_bounded (next position : Int) (window capacity : Nat)
    (held : List (Int × UInt8)) (byte : UInt8) (bound : held.length ≤ capacity) :
    (retainByte next window capacity held position byte).length ≤ capacity := by
  unfold retainByte
  split
  · simp only [List.length_append, List.length_singleton]
    omega
  · exact bound

/-- RFC 9293 section 3.10.7.4: retransmission cannot replace a byte already retained. -/
theorem retain_existing (next position : Int) (window capacity : Nat)
    (held : List (Int × UInt8)) (byte : UInt8)
    (existsAlready : held.any (fun e => e.1 == position) = true) :
    retainByte next window capacity held position byte = held := by
  simp [retainByte, existsAlready]

/-- RFC 9293 section 3.10.7.4: contiguous delivery advances exactly once per octet. -/
theorem drain_advances (fuel : Nat) (next : Int) (held : List (Int × UInt8)) :
    (drain fuel next held).2.1 = next + (drain fuel next held).1.length ∧
    (drain fuel next held).1.length ≤ fuel := by
  induction fuel generalizing next held with
  | zero => simp [drain]
  | succ fuel ih =>
    simp only [drain]
    split
    · simp
    · rename_i entry found
      have h := ih (next + 1) (held.filter (fun e => e.1 != next))
      dsimp at *
      constructor
      · calc
          _ = next + 1 + (drain fuel (next + 1) (held.filter (fun e => e.1 != next))).1.length := h.1
          _ = _ := by omega
      · exact Nat.succ_le_succ h.2

/-- RFC 9293 section 3.10.7.4: every drained byte comes from its exact retained
    sequence position, so reordering cannot invent or substitute stream bytes. -/
theorem drain_positions (fuel : Nat) (next : Int) (held : List (Int × UInt8))
    (index : Nat) (byte : UInt8)
    (present : (drain fuel next held).1[index]? = some byte) :
    (next + index, byte) ∈ held := by
  induction fuel generalizing next held index with
  | zero => simp [drain] at present
  | succ fuel ih =>
    simp only [drain] at present
    split at present
    · simp at present
    · rename_i entry found
      have member := List.mem_of_find?_eq_some found
      have position : entry.1 = next := by simpa using List.find?_some found
      cases index with
      | zero =>
        have value : entry.2 = byte := by simpa using present
        have pair : entry = (next, byte) := Prod.ext position value
        simpa [pair] using member
      | succ index =>
        have fromRest := ih (next + 1) (held.filter (fun e => e.1 != next)) index
          (by simpa using present)
        have original := (List.mem_filter.mp fromRest).1
        have same : next + 1 + (index : Int) = next + (index + 1 : Nat) := by omega
        simpa only [same] using original

/-- RFC 9293 section 3.10.3: a read moves a prefix without losing or reordering bytes. -/
theorem delivery_conserves (t : Tcb) :
    (deliver t).1.delivered ++ (deliver t).1.ready = t.delivered ++ t.ready := by
  by_cases count : min t.readCredit t.ready.length = 0
  · simp only [deliver, count, ↓reduceIte]
    split <;> rfl
  · simp [deliver, count, List.append_assoc]

/-- RFC 9293 sections 3.9.1.3 and 3.10.3: nonempty credited text produces nonempty Data. -/
theorem credited_delivery (t : Tcb) (text : t.ready ≠ []) (credit : t.readCredit > 0) :
    ∃ bytes, .data bytes ∈ (deliver t).2 ∧ bytes ≠ [] := by
  have length : t.ready.length > 0 := List.length_pos_iff.mpr text
  have count : min t.readCredit t.ready.length ≠ 0 := by omega
  simp only [deliver, count, ↓reduceIte]
  refine ⟨t.ready.take (min t.readCredit t.ready.length), by simp, ?_⟩
  intro empty
  have h := congrArg List.length empty
  simp only [List.length_take, List.length_nil] at h
  omega

/-- RFC 9293 section 3.10.7.4: after the peer's FIN, with no text left, a
    delivery gives end of stream once. -/
theorem fin_delivery (t : Tcb) (fin : t.peerFin = true) (empty : t.ready = [])
    (pending : t.endSent = false) : .endOfStream ∈ (deliver t).2 := by
  simp [deliver, fin, empty, pending]

/-- RFC 9293 section 3.10.7.4, eighth step: taking an in-order FIN with no text
    waiting signals "connection closing" to the user in the same step. -/
theorem fin_ends_stream (t : Tcb) (p : Segment) (readableState : readable t.state = true)
    (before : t.peerFin = false) (fin : p.fin = true) (opened : t.rcvWindow > 0)
    (inOrder : liftSeq t.rcvNext p.seq + (if p.syn then 1 else 0) + (p.bytes.length : Int) =
      t.rcvNext)
    (empty : t.ready = []) (pending : t.endSent = false) :
    .endOfStream ∈ (receiveFin t p).2.1 := by
  have inside : inWindow t.rcvNext t.rcvWindow t.rcvNext := by unfold inWindow; omega
  unfold receiveFin
  simp [inOrder, fin, readableState, before, inside, opened, empty, pending]

/-- RFC 9293 section 3.10.4: a second CLOSE cannot consume another FIN sequence position. -/
theorem fin_once (t : Tcb) (sent : t.finSeq.isSome = true) : sendFin t = (t, []) := by
  simp [sendFin, finReady, Option.isSome_iff_ne_none.mp sent]

/-- RFC 9293 sections 3.5.2 and 3.10.7.1: RST is never answered by RST. -/
theorem no_reset_loop (p : Segment) (reset : p.rst = true) : resetReply p = [] := by
  simp [resetReply, reset]

/-- RFC 9293 section 3.1: checksum failure cannot change state or cause a response. -/
theorem bad_checksum_discarded (t : Tcb) (c : Choice) (p : Segment) (iss : Int)
    (bad : p.checksumValid = false) : receiveSegment t c p iss = (t, [], false) := by
  simp [receiveSegment, validEnvelope, bad]

/-- RFC 9293 section 3.9.2.3 (MUST-57): a SYN to a broadcast or multicast
    address is silently discarded. -/
theorem broadcast_syn_discarded (t : Tcb) (c : Choice) (p : Segment) (iss : Int)
    (syn : p.syn = true) (broadcast : p.broadcastDestination = true) :
    receiveSegment t c p iss = (t, [], false) := by
  simp [receiveSegment, validEnvelope, syn, broadcast]

/-- RFC 9293 section 3.9.2.3 (MUST-63): a SYN from an invalid source address
    is ignored. -/
theorem invalid_source_syn_discarded (t : Tcb) (c : Choice) (p : Segment) (iss : Int)
    (syn : p.syn = true) (invalid : p.sourceValid = false) :
    receiveSegment t c p iss = (t, [], false) := by
  simp [receiveSegment, validEnvelope, syn, invalid]

/-- RFC 9293 section 3.7.1 (MUST-15): a received MSS option sets SendMSS
    whatever its value; the default applies only when the SYN has none. -/
theorem received_mss_used (t : Tcb) (c : Choice) (p : Segment) (size : Nat)
    (option : p.mss = some size) :
    (negotiate t c p).congestion.mss =
      effectiveMss (some size) t.ipv6 t.pathMtu t.ipOptionBytes t.tcpOptionBytes := by
  simp [negotiate, option]

/-- RFC 6298 section 2.1 and rule 5.7 and RFC 5681 section 3.1: every new
    SYN starts its incarnation with a fresh RTT estimator and congestion
    state, whatever an earlier incarnation in the same TCB left behind. -/
theorem syn_starts_fresh (t : Tcb) (iss : Int) (passive : Bool) :
    (startSyn t iss passive).1.synRetransmitted = false ∧
    (startSyn t iss passive).1.rtt.measured = false ∧
    (startSyn t iss passive).1.rtt.rto = 1 ∧
    (startSyn t iss passive).1.congestion.ssthresh = largestWindow ∧
    (startSyn t iss passive).1.congestion.timeoutRecovery = false ∧
    (startSyn t iss passive).1.congestion.fastRecovery = false := by
  simp [startSyn]

/-- RFC 9293 section 3.10.7.4: an in-window inexact RST gets a throttled
    challenge ACK and accepts nothing. -/
theorem inexact_reset_challenged (t : Tcb) (c : Choice) (p : Segment) (reset : p.rst = true)
    (inexact : liftSeq t.rcvNext p.seq ≠ t.rcvNext)
    (inside : inWindow t.rcvNext t.rcvWindow (liftSeq t.rcvNext p.seq)) :
    receiveSynchronized t c p = quiet (challenge t) := by
  simp [receiveSynchronized, reset, inexact, inside]

/-- RFC 9293 section 3.10.7.4, first step: in SYN-RECEIVED an unacceptable
    segment, such as a retransmission of the peer's original SYN, gets an ACK
    and leaves the connection as it was. -/
theorem unacceptable_acknowledged (t : Tcb) (c : Choice) (p : Segment)
    (noReset : p.rst = false) (state : t.state = .synReceived)
    (unacceptable : ¬acceptable t p)
    (notZeroAck : ¬(t.rcvWindow = 0 ∧ liftSeq t.rcvNext p.seq = t.rcvNext ∧ p.ack.isSome)) :
    receiveSynchronized t c p = (t, [acknowledgment t], false) := by
  simp only [receiveSynchronized, noReset, state]
  simp [unacceptable, notZeroAck]

/-- RFC 9293 section 3.10.7.4: the peer's original SYN, sent again with no
    text, is unacceptable once RCV.NXT has passed it. -/
theorem old_syn_unacceptable (t : Tcb) (p : Segment) (syn : p.syn = true)
    (bare : p.bytes = []) (noFin : p.fin = false)
    (old : liftSeq t.rcvNext p.seq = t.rcvNext - 1) : ¬acceptable t p := by
  simp [acceptable, segmentLength, syn, bare, noFin, old, inWindow]
  omega

/-- RFC 9293 section 3.10.7.4: a passive handshake reset returns to LISTEN,
    flushes the retransmission queue and tells the user nothing; the user's
    queued SEND data, queued CLOSE and queued RECEIVEs stay queued. -/
theorem passive_reset_listens (t : Tcb) (state : t.state = .synReceived)
    (passive : t.passive = true) :
    (receiveReset t).1.state = .listen ∧ (receiveReset t).1.outstanding = [] ∧
    (receiveReset t).2 = [] ∧ (receiveReset t).1.unsent = t.unsent ∧
    (receiveReset t).1.closeQueued = t.closeQueued ∧
    (receiveReset t).1.readCredit = t.readCredit := by
  simp [receiveReset, state, passive, returnToListen]

/-- RFC 9293 section 3.10.7.3: in SYN-SENT, a RST with an acceptable ACK is
    "connection reset". -/
theorem syn_sent_reset (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (a : Seq)
    (valid : validEnvelope p = true) (legal : p.optionsLegal = true)
    (state : t.state = .synSent) (reset : p.rst = true) (acked : p.ack = some a)
    (acceptable : t.iss < liftSeq t.sndUna a ∧ liftSeq t.sndUna a ≤ t.sndNext) :
    (receiveSegment t c p iss).2.1 = [.error .reset, .reset] := by
  have h1 : ¬(liftSeq t.sndUna a ≤ t.iss) := by omega
  have h2 : ¬(t.sndNext < liftSeq t.sndUna a) := by omega
  simp [receiveSegment, valid, legal, state, reset, acked, h1, h2, quiet]

/-- RFC 5681 sections 3.1, 3.2 and 4.1: a chosen value never exceeds its bound,
    and reaches the floor whenever the bound does. -/
theorem pick_bounds (choice : Option Nat) (low high : Nat) :
    pick choice low high ≤ high ∧ (low ≤ high → low ≤ pick choice low high) := by
  cases choice <;> simp [pick] <;> omega

/-- RFC 5681 section 3.1: every bound value can be chosen, so `Allowed` admits
    each value up to the bound. -/
theorem pick_any (x low high : Nat) (above : low ≤ x) (below : x ≤ high) :
    pick (some x) low high = x := by
  simp [pick]; omega

/-- RFC 5681 section 3.1: IW is no more than the bound for the negotiated SMSS. -/
theorem initial_window_bound (t : Tcb) (c : Choice) (p : Segment) :
    (negotiate t c p).congestion.cwnd ≤ initialWindow (negotiate t c p).congestion.mss :=
  (pick_bounds _ _ _).1

/-- RFC 5681 section 3.1: a timeout sets cwnd to no more than one segment,
    ssthresh to no more than equation (4), and holds an existing loss threshold. -/
theorem timeout_congestion (c : Congestion) (choice : Choice) (flight : Nat) :
    (congestionTimeout c choice flight).cwnd ≤ c.mss ∧
    (c.timeoutRecovery = false →
      (congestionTimeout c choice flight).ssthresh ≤ lossThreshold flight c.mss) ∧
    (c.timeoutRecovery = true → (congestionTimeout c choice flight).ssthresh = c.ssthresh) := by
  refine ⟨(pick_bounds _ _ _).1, fun first => ?_, fun recovering => ?_⟩
  · simp only [congestionTimeout, first]
    exact (pick_bounds _ _ _).1
  · simp [congestionTimeout, recovering]

/-- RFC 5681 section 3.1: slow start adds at most one SMSS per new cumulative ACK. -/
theorem slow_start_bound (c : Congestion) (choice : Choice) (counting : Bool) (bytes : Nat)
    (slow : c.cwnd < c.ssthresh) (ordinary : c.fastRecovery = false) :
    (newAck c choice counting bytes).cwnd ≤ c.cwnd + c.mss := by
  unfold newAck
  by_cases zero : bytes = 0
  · simp [zero]
  · have bound := (pick_bounds choice.growth 0 (min bytes c.mss)).1
    simp [zero, ordinary, slow]
    omega

/-- RFC 5681 section 3.1: congestion avoidance never adds more than SMSS on one ACK. -/
theorem avoidance_bound (c : Congestion) (choice : Choice) (counting : Bool) (bytes : Nat)
    (ordinary : c.fastRecovery = false) :
    (newAck c choice counting bytes).cwnd ≤ c.cwnd + c.mss := by
  have growth := (pick_bounds choice.growth 0 c.mss).1
  have slowGrowth := (pick_bounds choice.growth 0 (min bytes c.mss)).1
  unfold newAck
  by_cases zero : bytes = 0
  · simp [zero]
  · simp only [zero, ordinary, ↓reduceIte, Bool.false_eq_true]
    repeat' split
    all_goals simp only
    all_goals omega

/-- RFC 5681 section 3.2 steps 2 and 3: the third duplicate ACK enters fast
    recovery with ssthresh no more than equation (4) over the flight without
    the octets sent by limited transmit, and cwnd = ssthresh + 3*SMSS. -/
theorem third_duplicate_recovers (c : Congestion) (choice : Choice) (flight : Nat)
    (count : c.duplicateAcks = 2) (ordinary : c.fastRecovery = false) :
    (duplicateAck c choice flight).fastRecovery = true ∧
    (duplicateAck c choice flight).ssthresh ≤ lossThreshold (flight - c.limitedSent) c.mss ∧
    (duplicateAck c choice flight).cwnd = (duplicateAck c choice flight).ssthresh + 3 * c.mss := by
  have bound := (pick_bounds choice.lossThreshold 1 (lossThreshold (flight - c.limitedSent) c.mss)).1
  simp only [duplicateAck, count, ordinary, chosenThreshold]
  simp
  exact bound

/-- RFC 6298 section 3 (MUST-18): retransmitting the timed segment cancels its
    timing, so no RTT sample is ever taken from a retransmitted segment. -/
theorem karn_cancels_timing (t : Tcb) (s : Sent) (rest : List Sent) (m : Timed)
    (queue : t.outstanding = s :: rest) (timed : t.timing = some m)
    (overlap : m.start < s.start + s.length) : (retransmitHead t).1.timing = none := by
  simp [retransmitHead, queue, timed]
  exact overlap

/-- RFC 6298 rule 5.7 and RFC 5681 section 3.1: after a lost SYN the RTO is at
    least three seconds and cwnd is one segment of at most SMSS octets,
    whatever samples were taken. -/
theorem lost_syn_conservative (t : Tcb) (c : Choice) (lost : t.synRetransmitted = true) :
    3 ≤ (finishHandshake t c).rtt.rto ∧ (finishHandshake t c).congestion.cwnd ≤ t.congestion.mss := by
  have bound := (pick_bounds c.oneSegment 1 t.congestion.mss).1
  simp [finishHandshake, lost]
  exact ⟨by grind, bound⟩

/-- RFC 9293 section 3.8.6.3 (MUST-40): under an allowed choice, a delayed ACK
    deadline set by this step lies after it, and serviced within the timer
    slack (`TimersOnTime`), it is sent less than half a second later. -/
theorem delayed_ack_bound (t : Tcb) (c : Choice) (need : AckNeed) (allowed : Allowed t c)
    (deadline : Rat) (set : (acknowledge t c need).1.ackDue = some deadline) :
    t.ackDue = some deadline ∨
      (t.now < deadline ∧ deadline + t.timerSlack < t.now + 1 / 2) := by
  cases need with
  | none => exact Or.inl (by simpa [acknowledge] using set)
  | immediate => exact Or.inl (by simpa [acknowledge] using set)
  | delayable =>
    unfold acknowledge at set
    cases h : c.ackDelay with
    | none => simp [h] at set; exact Or.inl set
    | some d =>
      simp only [h] at set
      obtain ⟨positive, small⟩ := allowed d h
      cases old : t.ackDue with
      | some x => simp [old] at set; exact Or.inl (set ▸ rfl)
      | none =>
        simp [old] at set
        right
        constructor <;> grind

/-- RFC 9293 sections 3.8.6.2.1 and 3.9.1.2 (MUST-60): queued data is never
    held indefinitely. Once the override timer is due, one octet may go out
    whenever the windows allow it. -/
theorem override_unblocks (t : Tcb) (queued : t.unsent ≠ []) (positive : 0 < t.congestion.mss)
    (fires : due t.now t.overrideAt = true)
    (room : t.sndNext + 1 ≤
      t.sndUna + (min t.sndWindow (t.congestion.cwnd + limitedTransmit t.congestion) : Nat)) :
    mayDispatch t 1 := by
  have length : 0 < t.unsent.length := List.length_pos_iff.mpr queued
  refine ⟨by omega, by omega, by omega, by exact_mod_cast room, Or.inr (Or.inr fires)⟩

/-- RFC 9293 sections 3.7.4 and 3.8.6.2.1 (MUST-17, MUST-60): with Nagle off, or
    nothing outstanding, all queued data that fits in one segment and the
    windows may go out at once. -/
theorem pushed_dispatchable (t : Tcb) (nagle : t.nagle = false ∨ t.sndNext = t.sndUna)
    (queued : 0 < t.unsent.length) (fits : t.unsent.length ≤ t.congestion.mss)
    (room : t.sndNext + t.unsent.length ≤
      t.sndUna + (min t.sndWindow (t.congestion.cwnd + limitedTransmit t.congestion) : Nat)) :
    mayDispatch t t.unsent.length :=
  ⟨queued, Nat.le_refl _, fits, room, Or.inr (Or.inl ⟨nagle, Or.inl rfl⟩)⟩

/-- RFC 6298 sections 2.4 and 2.5: every computed RTO respects the floor and cap. -/
theorem rto_bounds (r : Rtt) (sample : Rat) :
    1 ≤ boundRto r sample ∧ boundRto r sample ≤ max 60 r.ceiling := by
  grind [boundRto]

/-- RFC 9293 sections 3.9.1.2 (MUST-60) and 3.10.4: a dispatch that emits
    anything sends queued text, which leaves the queue, or the FIN, which is
    then sent and never again. -/
theorem dispatch_progress (t : Tcb) (c : Choice) (count : Nat)
    (emits : (dispatch t c count).2 ≠ []) :
    (dispatch t c count).1.unsent.length < t.unsent.length ∨
      (t.finSeq = none ∧ (dispatch t c count).1.finSeq.isSome = true) := by
  unfold dispatch at *
  dsimp only at *
  split
  · rename_i enabled
    left
    obtain ⟨_, ⟨positive, within, _⟩⟩ := enabled
    have keeps : ∀ u : Tcb, (sendFin u).1.unsent = u.unsent := by
      intro u; simp only [sendFin]; split <;> rfl
    rw [keeps]
    dsimp only at positive within ⊢
    simp only [List.length_drop]
    omega
  · rename_i idle
    simp only [idle, ↓reduceIte] at emits
    right
    unfold sendFin at *
    split
    · rename_i ready
      simp only [finReady, Bool.and_eq_true, Option.isNone_iff_eq_none] at ready
      exact ⟨ready.1.2, rfl⟩
    · rename_i notReady
      simp [notReady] at emits

/-! Timer bookkeeping and the progress theorems. -/

/-- `finalize` changes only timer and delayed-ACK fields. -/
theorem finalize_keeps (before after : Tcb) (c : Choice) (refresh : Bool) (effects : List Effect) :
    (finalize before c refresh after effects).1.state = after.state ∧
    (finalize before c refresh after effects).1.sndUna = after.sndUna ∧
    (finalize before c refresh after effects).1.sndNext = after.sndNext ∧
    (finalize before c refresh after effects).1.r2 = after.r2 ∧
    live (finalize before c refresh after effects).1 = live after ∧
    r2For (finalize before c refresh after effects).1 = r2For after ∧
    (finalize before c refresh after effects).2 = effects := by
  simp [finalize, live, r2For]

/-- RFC 6298 rule 5.1 and RFC 9293 section 3.8.3: `finalize` leaves the
    retransmission timer running, and the R2 deadline unless R2 is infinite,
    whenever sequence space is outstanding. -/
theorem finalize_armed (before after : Tcb) (c : Choice) (refresh : Bool) (effects : List Effect)
    (running : live after = true) :
    (finalize before c refresh after effects).1.retransmitAt.isSome = true ∧
    ((r2For after).isSome = true →
      (finalize before c refresh after effects).1.userDeadline.isSome = true) := by
  unfold finalize
  dsimp only
  simp only [running, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  constructor
  · repeat' split
    all_goals rfl
  · intro finite
    split
    · cases hf : r2For after <;> simp_all
    · rename_i h
      cases hd : before.userDeadline <;> simp_all

/-- RFC 6298 rule 5.1 and RFC 9293 section 3.8.3: after every step, while
    sequence space is outstanding, the retransmission timer runs, and so does
    the R2 deadline unless R2 is infinite. -/
theorem timers_armed (t : Tcb) (c : Choice) (time : Rat) (e : Event)
    (outstanding : live (step t c time e).1 = true) :
    (step t c time e).1.retransmitAt.isSome = true ∧
    ((r2For (step t c time e).1).isSome = true → (step t c time e).1.userDeadline.isSome = true) := by
  have keeps := finalize_keeps (advance t time) (stepCore (advance t time) c e).1 c
    (stepCore (advance t time) c e).2.2 (stepCore (advance t time) c e).2.1
  unfold step at *
  rw [keeps.2.2.2.2.1] at outstanding
  rw [keeps.2.2.2.2.2.1]
  exact finalize_armed _ _ _ _ _ outstanding

/-- RFC 9293 section 3.8.3: without new acknowledgments and without the events
    that restart it, the R2 deadline does not move. -/
theorem deadline_kept (t : Tcb) (c : Choice) (time : Rat) (e : Event) (deadline : Rat)
    (holds : holdsSequence t.state = true)
    (quietStep : (stepCore (advance t time) c e).2.2 = false)
    (same : (step t c time e).1.sndUna ≤ t.sndUna)
    (outstanding : live (step t c time e).1 = true)
    (armed : t.userDeadline = some deadline) :
    (step t c time e).1.userDeadline = some deadline := by
  have keeps := finalize_keeps (advance t time) (stepCore (advance t time) c e).1 c
    (stepCore (advance t time) c e).2.2 (stepCore (advance t time) c e).2.1
  unfold step at *
  rw [keeps.2.2.2.2.1] at outstanding
  rw [keeps.2.1] at same
  have notAdvanced : ¬t.sndUna < (stepCore (advance t time) c e).1.sndUna := by omega
  have state : (advance t time).state = t.state := rfl
  have una : (advance t time).sndUna = t.sndUna := rfl
  have user : (advance t time).userDeadline = t.userDeadline := rfl
  simp [finalize, outstanding, state, una, user, holds, notAdvanced, quietStep, armed]

/-- RFC 9293 section 3.10.8: servicing an expired user timer terminates the incarnation. -/
theorem user_timeout_closes (t : Tcb) (c : Choice) (deadline : Rat)
    (armed : t.userDeadline = some deadline) (expired : deadline ≤ t.now) :
    (poll t c).1.state = .closed := by
  unfold poll
  split
  · rfl
  · simp [due, armed, expired, flush]

/-- RFC 9293 sections 3.9.1.1 and 3.10.8: expired application admission reports timeout. -/
theorem admission_timeout_closes (t : Tcb) (c : Choice) (deadline : Rat)
    (pending : t.state = .pending) (armed : t.pendingUntil = some deadline)
    (expired : deadline ≤ t.now) : (poll t c).1.state = .closed := by
  simp [poll, pending, due, armed, expired, flush]

/-- RFC 9293 sections 3.6 and 3.10.8: the final timeout deletes TIME-WAIT state. -/
theorem time_wait_timeout_closes (t : Tcb) (c : Choice) (deadline : Rat)
    (waiting : t.state = .timeWait) (armed : t.timeWaitUntil = some deadline)
    (expired : deadline ≤ t.now) : (poll t c).1.state = .closed := by
  simp [poll, waiting, due, armed, expired, flush]
  split <;> rfl

/-- A step's state is the state `stepCore` chose. -/
theorem step_state (t : Tcb) (c : Choice) (time : Rat) (e : Event) :
    (step t c time e).1.state = (stepCore (advance t time) c e).1.state :=
  (finalize_keeps _ _ _ _ _).1

/-- A step's outputs are the ones `stepCore` chose. -/
theorem step_effects (t : Tcb) (c : Choice) (time : Rat) (e : Event) :
    (step t c time e).2 = (stepCore (advance t time) c e).2.1 :=
  (finalize_keeps _ _ _ _ _).2.2.2.2.2.2

/-- SND.UNA and SND.NXT do not decrease. -/
def Mono (a b : Tcb) : Prop := a.sndUna ≤ b.sndUna ∧ a.sndNext ≤ b.sndNext

theorem Mono.same (a b : Tcb) (una : b.sndUna = a.sndUna) (next : b.sndNext = a.sndNext) :
    Mono a b := ⟨by omega, by omega⟩

theorem Mono.self (a : Tcb) : Mono a a := Mono.same a a rfl rfl

theorem Mono.then {a b c : Tcb} (first : Mono a b) (second : Mono b c) : Mono a c :=
  ⟨Int.le_trans first.1 second.1, Int.le_trans first.2 second.2⟩

theorem flush_mono (t : Tcb) (s : State) : Mono t (flush t s) := Mono.same _ _ rfl rfl
theorem enterTimeWait_mono (t : Tcb) : Mono t (enterTimeWait t) := Mono.same _ _ rfl rfl

/-- Closes the goals of the record-update helpers below. -/
macro "mono_close" : tactic => `(tactic| first
  | exact Mono.self _ | exact Mono.same _ _ rfl rfl | exact flush_mono _ _
  | exact enterTimeWait_mono _)

theorem finishHandshake_mono (t : Tcb) (c : Choice) : Mono t (finishHandshake t c) := by
  simp only [finishHandshake]; repeat' split
  all_goals mono_close
theorem takeSample_mono (t : Tcb) (ack : Int) : Mono t (takeSample t ack) := by
  simp only [takeSample]; repeat' split
  all_goals mono_close
theorem challenge_mono (t : Tcb) : Mono t (challenge t).1 := by
  simp only [challenge]; repeat' split
  all_goals mono_close
theorem acknowledge_mono (t : Tcb) (c : Choice) (need : AckNeed) :
    Mono t (acknowledge t c need).1 := by
  simp only [acknowledge]; repeat' split
  all_goals mono_close
theorem retransmitHead_mono (t : Tcb) : Mono t (retransmitHead t).1 := by
  simp only [retransmitHead]; repeat' split
  all_goals mono_close
theorem receiveReset_mono (t : Tcb) : Mono t (receiveReset t).1 := by
  simp only [receiveReset]; repeat' split
  all_goals mono_close
theorem receiveUrgent_mono (t : Tcb) (p : Segment) : Mono t (receiveUrgent t p).1 := by
  simp only [receiveUrgent]; repeat' split
  all_goals mono_close
theorem receiveText_mono (t : Tcb) (p : Segment) : Mono t (receiveText t p).1 := by
  simp only [receiveText]; repeat' split
  all_goals mono_close
theorem settleFin_keeps (u : Tcb) :
    (settleFin u).sndUna = u.sndUna ∧ (settleFin u).sndNext = u.sndNext ∧
    (settleFin u).ready = u.ready ∧ (settleFin u).readCredit = u.readCredit := by
  unfold settleFin; split
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩
/-- Taking the FIN changes neither send variable nor the user's text and credit. -/
theorem takeFin_keeps (t : Tcb) :
    (takeFin t).sndUna = t.sndUna ∧ (takeFin t).sndNext = t.sndNext ∧
    (takeFin t).ready = t.ready ∧ (takeFin t).readCredit = t.readCredit :=
  settleFin_keeps _
theorem receiveFin_snd (t : Tcb) (p : Segment) :
    (receiveFin t p).1.sndUna = t.sndUna ∧ (receiveFin t p).1.sndNext = t.sndNext := by
  unfold receiveFin; dsimp only; repeat' split
  all_goals first
    | exact ⟨(takeFin_keeps t).1, (takeFin_keeps t).2.1⟩
    | exact ⟨rfl, rfl⟩
theorem receiveFin_mono (t : Tcb) (p : Segment) : Mono t (receiveFin t p).1 :=
  Mono.same _ _ (receiveFin_snd t p).1 (receiveFin_snd t p).2
theorem receiveData_mono (t : Tcb) (p : Segment) : Mono t (receiveData t p).1 :=
  (receiveUrgent_mono t p).then ((receiveText_mono _ p).then (receiveFin_mono _ p))
theorem reject_mono (t : Tcb) : Mono t (reject t).1 := flush_mono t _
theorem abort_mono (t : Tcb) : Mono t (abort t).1 := by
  simp only [abort, reject]; repeat' split
  all_goals mono_close

theorem ackAdvance_mono (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    Mono t (ackAdvance t c p ack) := by
  unfold ackAdvance
  dsimp only
  split
  · rename_i advanced
    have first : Mono t { t with
        sndUna := ack,
        outstanding := t.outstanding.filter (fun s => decide (ack < s.start + s.length)),
        sndUp := t.sndUp.filter (fun up => decide (ack < up)) } :=
      ⟨Int.le_of_lt advanced.1, Int.le_refl _⟩
    exact Mono.then (b := { t with
        sndUna := ack,
        outstanding := t.outstanding.filter (fun s => decide (ack < s.start + s.length)),
        sndUp := t.sndUp.filter (fun up => decide (ack < up)) }) first
      (Mono.then (Mono.same _ _ rfl rfl) (takeSample_mono _ ack))
  · exact Mono.same _ _ rfl rfl
theorem ackWindow_mono (t : Tcb) (p : Segment) (ack : Int) (u : Tcb) :
    Mono u (ackWindow t p ack u) := by
  simp only [ackWindow]; repeat' split
  all_goals mono_close
theorem ackFin_mono (t : Tcb) (ack : Int) (u : Tcb) : Mono u (ackFin t ack u) := by
  simp only [ackFin]; repeat' split
  all_goals mono_close
theorem receiveAck_mono (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    Mono t (receiveAck t c p ack).1 := by
  have base :=
    (ackAdvance_mono t c p ack).then ((ackWindow_mono t p ack _).then (ackFin_mono t ack _))
  unfold receiveAck
  dsimp only
  split
  · exact base.then (retransmitHead_mono _)
  · exact base

/-! Helpers that leave SND.UNA and SND.NXT as they are. -/

theorem finishHandshake_snd (t : Tcb) (c : Choice) :
    (finishHandshake t c).sndUna = t.sndUna ∧ (finishHandshake t c).sndNext = t.sndNext :=
  ⟨by simp only [finishHandshake]; split <;> rfl, by simp only [finishHandshake]; split <;> rfl⟩
theorem takeSample_snd (t : Tcb) (ack : Int) :
    (takeSample t ack).sndUna = t.sndUna ∧ (takeSample t ack).sndNext = t.sndNext := by
  simp only [takeSample]; repeat' split
  all_goals exact ⟨rfl, rfl⟩
theorem challenge_snd (t : Tcb) :
    (challenge t).1.sndUna = t.sndUna ∧ (challenge t).1.sndNext = t.sndNext := by
  simp only [challenge]; repeat' split
  all_goals exact ⟨rfl, rfl⟩
theorem acknowledge_snd (t : Tcb) (c : Choice) (need : AckNeed) :
    (acknowledge t c need).1.sndUna = t.sndUna ∧ (acknowledge t c need).1.sndNext = t.sndNext := by
  simp only [acknowledge]; repeat' split
  all_goals exact ⟨rfl, rfl⟩
theorem retransmitHead_snd (t : Tcb) :
    (retransmitHead t).1.sndUna = t.sndUna ∧ (retransmitHead t).1.sndNext = t.sndNext := by
  simp only [retransmitHead]; repeat' split
  all_goals exact ⟨rfl, rfl⟩
theorem receiveReset_snd (t : Tcb) :
    (receiveReset t).1.sndUna = t.sndUna ∧ (receiveReset t).1.sndNext = t.sndNext := by
  simp only [receiveReset]; repeat' split
  all_goals exact ⟨rfl, rfl⟩
theorem receiveUrgent_snd (t : Tcb) (p : Segment) :
    (receiveUrgent t p).1.sndUna = t.sndUna ∧ (receiveUrgent t p).1.sndNext = t.sndNext := by
  simp only [receiveUrgent]; repeat' split
  all_goals exact ⟨rfl, rfl⟩
theorem receiveText_snd (t : Tcb) (p : Segment) :
    (receiveText t p).1.sndUna = t.sndUna ∧ (receiveText t p).1.sndNext = t.sndNext := by
  simp only [receiveText]; repeat' split
  all_goals exact ⟨rfl, rfl⟩
theorem receiveData_snd (t : Tcb) (p : Segment) :
    (receiveData t p).1.sndUna = t.sndUna ∧ (receiveData t p).1.sndNext = t.sndNext := by
  simp only [receiveData]
  rw [(receiveFin_snd _ p).1, (receiveFin_snd _ p).2, (receiveText_snd _ p).1,
    (receiveText_snd _ p).2, (receiveUrgent_snd _ p).1, (receiveUrgent_snd _ p).2]
  exact ⟨rfl, rfl⟩

/-- Rewrites projections through the helpers above. -/
macro "snd_simp" : tactic => `(tactic| simp only [
  (finishHandshake_snd _ _).1, (finishHandshake_snd _ _).2, (takeSample_snd _ _).1,
  (takeSample_snd _ _).2, (challenge_snd _).1, (challenge_snd _).2,
  (acknowledge_snd _ _ _).1, (acknowledge_snd _ _ _).2, (retransmitHead_snd _).1,
  (retransmitHead_snd _).2, (receiveReset_snd _).1, (receiveReset_snd _).2,
  (receiveData_snd _ _).1, (receiveData_snd _ _).2, flush, enterTimeWait, negotiate])

theorem sendFin_mono (t : Tcb) : Mono t (sendFin t).1 := by
  simp only [sendFin]; split
  · exact ⟨Int.le_refl _, by dsimp only; omega⟩
  · exact Mono.self t

/-- Closes `Mono` goals whose second TCB is built from the helpers above, from
    `receiveAck` or from `sendFin`. -/
macro "mono_step" : tactic => `(tactic| first
  | mono_close
  | (constructor <;> (try snd_simp) <;> first
      | omega
      | exact Int.le_trans (by (try snd_simp) <;> omega) (receiveAck_mono _ _ _ _).1
      | exact Int.le_trans (by (try snd_simp) <;> omega) (receiveAck_mono _ _ _ _).2
      | exact Int.le_trans (by (try snd_simp) <;> omega) (sendFin_mono _).1
      | (refine Int.le_trans ?_ (sendFin_mono _).2); (try snd_simp) <;> omega))

theorem ackStart_mono (t : Tcb) (c : Choice) (ack : Int) : Mono t (ackStart t c ack) := by
  unfold ackStart
  dsimp only
  split
  · split
    · exact (Mono.same t { t with state := .established } rfl rfl).then (finishHandshake_mono _ _)
    · exact finishHandshake_mono t c
  · split
    · exact Mono.same _ _ rfl rfl
    · exact Mono.self t
theorem retainedData_mono (t : Tcb) (ack : Int) (u : Tcb) : Mono u (retainedData t ack u).1 := by
  unfold retainedData
  split
  · split
    · exact Mono.self u
    · exact (Mono.same u { u with retainedSyn := none } rfl rfl).then (receiveData_mono _ _)
  · exact Mono.self u
theorem completeAck_mono (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    Mono t (completeAck t c p ack).1 :=
  (ackStart_mono t c ack).then ((receiveAck_mono _ c p ack).then ((retainedData_mono t ack _).then
    ((receiveData_mono _ p).then (acknowledge_mono _ c _))))
theorem receiveAccepted_mono (t : Tcb) (c : Choice) (p : Segment) :
    Mono t (receiveAccepted t c p).1 := by
  unfold receiveAccepted
  split
  · exact Mono.self t
  · split
    · exact Mono.self t
    · split
      · exact Mono.self t
      · exact completeAck_mono t c _ _
theorem receiveSynchronized_mono (t : Tcb) (c : Choice) (p : Segment) :
    Mono t (receiveSynchronized t c p).1 := by
  unfold receiveSynchronized quiet
  repeat' split
  all_goals first | exact receiveAccepted_mono t c _ | exact receiveReset_mono t | exact challenge_mono t | mono_close

/-- Holding ACKs (MUST-59) changes only the output and the delayed ACK. -/
theorem holdAcks_keeps (more : Bool) (r : Tcb × List Effect × Bool) :
    (holdAcks more r).1.sndUna = r.1.sndUna ∧ (holdAcks more r).1.sndNext = r.1.sndNext ∧
    (holdAcks more r).1.ready = r.1.ready ∧ (holdAcks more r).1.readCredit = r.1.readCredit ∧
    (holdAcks more r).1.peerFin = r.1.peerFin ∧ (holdAcks more r).1.endSent = r.1.endSent ∧
    (holdAcks more r).2.2 = r.2.2 := by
  unfold holdAcks; split <;> simp

theorem holdAcks_mono (more : Bool) (r : Tcb × List Effect × Bool) : Mono r.1 (holdAcks more r).1 :=
  Mono.same _ _ (holdAcks_keeps more r).1 (holdAcks_keeps more r).2.1

/-- Holding ACKs keeps every answer to a RECEIVE: it removes only bare ACKs. -/
theorem holdAcks_responds (more : Bool) (r : Tcb × List Effect × Bool) (e : Event)
    (h : ReceiveResponse e r.2.1) : ReceiveResponse e (holdAcks more r).2.1 := by
  unfold holdAcks
  split
  · dsimp only
    rcases h with ⟨bytes, mem, ne⟩ | h | h | h | ⟨read, reason, mem⟩
    · exact Or.inl ⟨bytes, List.mem_filter.mpr ⟨mem, by simp [bareAck]⟩, ne⟩
    · exact Or.inr (Or.inl (List.mem_filter.mpr ⟨h, by simp [bareAck]⟩))
    · exact Or.inr (Or.inr (Or.inl (List.mem_filter.mpr ⟨h, by simp [bareAck]⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_filter.mpr ⟨h, by simp [bareAck]⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨read, reason, List.mem_filter.mpr ⟨mem, by simp [bareAck]⟩⟩)))
  · exact h

theorem receiveSegment_mono (t : Tcb) (c : Choice) (p : Segment) (iss : Int)
    (holds : holdsSequence t.state = true) : Mono t (receiveSegment t c p iss).1 := by
  simp only [receiveSegment, quiet]
  repeat' split
  all_goals first
    | mono_step
    | exact abort_mono t
    | exact receiveSynchronized_mono t c p
    | (simp_all [holdsSequence]; done)

theorem zeroWindowProbe_mono (t : Tcb) : Mono t (zeroWindowProbe t).1 := by
  simp only [zeroWindowProbe]
  exact ⟨Int.le_refl _, by dsimp only; omega⟩

theorem dispatch_mono (t : Tcb) (c : Choice) (count : Nat) : Mono t (dispatch t c count).1 := by
  simp only [dispatch]
  split
  · constructor
    · exact Int.le_trans (by dsimp only; omega) (sendFin_mono _).1
    · exact Int.le_trans (by dsimp only; omega) (sendFin_mono _).2
  · exact sendFin_mono t

theorem deliver_mono (t : Tcb) : Mono t (deliver t).1 := by
  simp only [deliver]; repeat' split
  all_goals mono_close

theorem poll_mono (t : Tcb) (c : Choice) : Mono t (poll t c).1 := by
  simp only [poll]; repeat' split
  all_goals first
    | mono_step
    | exact zeroWindowProbe_mono _

theorem stepCore_mono (t : Tcb) (c : Choice) (e : Event)
    (holds : holdsSequence t.state = true) : Mono t (stepCore t c e).1 := by
  cases e with
  | activeOpen iss broadcastRemote =>
    simp only [stepCore, quiet]; split
    · exact Mono.self t
    · split
      · rename_i h; rcases h with h | h <;> simp [h, holdsSequence] at holds
      · exact Mono.self t
  | passiveOpen => simp only [stepCore]; split <;> mono_close
  | request syn wait => simp only [stepCore]; split <;> mono_close
  | accept iss =>
    simp only [stepCore]; split
    · rename_i h; simp [h, holdsSequence] at holds
    · exact Mono.self t
  | reject =>
    simp only [stepCore, quiet]; split
    · exact reject_mono t
    · exact Mono.self t
  | write bytes urgent => simp only [stepCore]; repeat' split
                          all_goals mono_close
  | read more => simp only [stepCore]; repeat' split
                 all_goals mono_close
  | deliver => exact deliver_mono t
  | close =>
    simp only [stepCore, quiet]; split
    all_goals first
      | mono_close | exact reject_mono t | exact (Mono.same t _ rfl rfl).then (sendFin_mono _)
  | reset => exact abort_mono t
  | segment p iss => exact (receiveSegment_mono t c p iss holds).then (holdAcks_mono _ _)
  | dispatch count => exact dispatch_mono t c count
  | poll => exact poll_mono t c
  | setNagle on => exact Mono.same _ _ rfl rfl
  | setThresholds r1 r2 => simp only [stepCore]; split <;> mono_close

/-- RFC 9293 sections 3.3.1 and 3.10.7.4: while the connection holds sequence
    space, SND.UNA and SND.NXT never decrease. -/
theorem step_mono (t : Tcb) (c : Choice) (time : Rat) (e : Event)
    (holds : holdsSequence t.state = true) :
    t.sndUna ≤ (step t c time e).1.sndUna ∧ t.sndNext ≤ (step t c time e).1.sndNext := by
  have keeps := finalize_keeps (advance t time) (stepCore (advance t time) c e).1 c
    (stepCore (advance t time) c e).2.2 (stepCore (advance t time) c e).2.1
  have core := stepCore_mono (advance t time) c e holds
  unfold step
  rw [keeps.2.1, keeps.2.2.1]
  exact core

/-! Progress. -/

/-- A run's next TCB is the step's. -/
theorem run_step (r : Run) (n : Nat) :
    r.tcb (n + 1) = (step (r.tcb n) (r.choice n) (r.time n) (r.event n)).1 := by
  rw [(r.follows n).2]

/-- A run's outputs are the step's. -/
theorem run_effects (r : Run) (n : Nat) :
    r.effects n = (stepCore (advance (r.tcb n) (r.time n)) (r.choice n) (r.event n)).2.1 := by
  have h := congrArg Prod.snd (r.follows n).2
  simp only at h
  rw [← h, step_effects]

/-- RFC 9293 section 3.10.8: polling past the R2 deadline ends the incarnation. -/
theorem poll_step_closes (t : Tcb) (c : Choice) (time deadline : Rat)
    (armed : t.userDeadline = some deadline) (expired : deadline ≤ time) :
    (step t c time .poll).1.state = .closed := by
  rw [step_state]
  exact user_timeout_closes (advance t time) c deadline armed
    (show deadline ≤ max t.now time by grind)

/-- RFC 9293 section 3.8.3 (MUST-23): a finite R2 gives a finite deadline. -/
theorem r2For_finite (t : Tcb) (finite : t.r2.isSome = true) : (r2For t).isSome = true := by
  unfold r2For; split <;> simp_all

/-- In a run, while sequence space is outstanding and R2 is finite, the R2
    deadline is armed: the run starts CLOSED, and `timers_armed` covers every step. -/
theorem run_armed (r : Run) (n : Nat) (outstanding : live (r.tcb n) = true)
    (finite : (r2For (r.tcb n)).isSome = true) : ∃ d, (r.tcb n).userDeadline = some d := by
  cases n with
  | zero =>
    have closed := r.initial.1
    simp [live, closed, holdsSequence] at outstanding
  | succ k =>
    rw [run_step] at outstanding finite ⊢
    exact Option.isSome_iff_exists.mp ((timers_armed _ _ _ _ outstanding).2 finite)

/-- `ByteProgress`'s goal for one position. -/
abbrev Settled (position : Int) (t : Tcb) : Prop := position < t.sndUna ∨ Terminated t

/-- A position still outstanding in a live incarnation. -/
abbrev Pending (position : Int) (t : Tcb) : Prop :=
  holdsSequence t.state = true ∧ t.sndUna ≤ position ∧ position < t.sndNext

/-- One step from a pending position: settled, or still pending with SND.UNA not lower. -/
theorem pending_next (r : Run) (n : Nat) (position : Int) (now : Pending position (r.tcb n)) :
    Settled position (r.tcb (n + 1)) ∨
      (Pending position (r.tcb (n + 1)) ∧ (r.tcb n).sndUna ≤ (r.tcb (n + 1)).sndUna) := by
  have mono := step_mono (r.tcb n) (r.choice n) (r.time n) (r.event n) now.1
  rw [← run_step] at mono
  by_cases acked : position < (r.tcb (n + 1)).sndUna
  · exact Or.inl (Or.inl acked)
  by_cases ended : Terminated (r.tcb (n + 1))
  · exact Or.inl (Or.inr ended)
  right
  unfold Terminated at ended
  exact ⟨⟨by simpa using ended, by omega, by omega⟩, mono.1⟩

/-- A pending position stays pending until it is settled. -/
theorem pending_persists (r : Run) (n : Nat) (position : Int) (now : Pending position (r.tcb n)) :
    ∀ i, (∃ j, n ≤ j ∧ j ≤ n + i ∧ Settled position (r.tcb j)) ∨
      Pending position (r.tcb (n + i)) := by
  intro i
  induction i with
  | zero => exact Or.inr now
  | succ i ih =>
    rcases ih with ⟨j, after, before, settled⟩ | pending
    · exact Or.inl ⟨j, after, by omega, settled⟩
    · rcases pending_next r (n + i) position pending with settled | ⟨next, _⟩
      · exact Or.inl ⟨n + i + 1, by omega, by omega, settled⟩
      · exact Or.inr next

/-- After the run settles, a pending position is settled: each R2 deadline is
    either outlived by new acknowledgments, which can happen only finitely often
    before the position is acknowledged, or polled after it expires. -/
theorem pending_resolves (r : Run) (polling : PollFair r) (position : Int) (settled : Nat)
    (quietAfter : ∀ k, settled ≤ k →
      (stepCore (advance (r.tcb k) (r.time k)) (r.choice k) (r.event k)).2.2 = false ∧
        (r.tcb k).r2.isSome) :
    ∀ m n, settled ≤ n → (position - (r.tcb n).sndUna).toNat = m →
      Pending position (r.tcb n) → Eventually r n (Settled position) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro n after measure pending
  have liveNow : live (r.tcb n) = true := by
    simp only [live, pending.1, Bool.true_and, decide_eq_true_eq]; omega
  obtain ⟨d, armed⟩ := run_armed r n liveNow (r2For_finite _ (quietAfter n after).2)
  obtain ⟨last, later, event, expired⟩ := polling n d
  have walk : ∀ i, n + i ≤ last →
      (∃ j, n ≤ j ∧ j ≤ n + i ∧ (Settled position (r.tcb j) ∨
        (Pending position (r.tcb j) ∧ (r.tcb n).sndUna < (r.tcb j).sndUna))) ∨
      (Pending position (r.tcb (n + i)) ∧ (r.tcb (n + i)).sndUna = (r.tcb n).sndUna ∧
        (r.tcb (n + i)).userDeadline = some d) := by
    intro i
    induction i with
    | zero => intro _; exact Or.inr ⟨pending, rfl, armed⟩
    | succ i walked =>
      intro bound
      rcases walked (by omega) with ⟨j, a, b, h⟩ | ⟨pend, same, kept⟩
      · exact Or.inl ⟨j, a, by omega, h⟩
      · rcases pending_next r (n + i) position pend with settledNext | ⟨next, grow⟩
        · exact Or.inl ⟨n + i + 1, by omega, by omega, Or.inl settledNext⟩
        · by_cases advanced : (r.tcb n).sndUna < (r.tcb (n + i + 1)).sndUna
          · exact Or.inl ⟨n + i + 1, by omega, by omega, Or.inr ⟨next, advanced⟩⟩
          · have sameNext : (r.tcb (n + i + 1)).sndUna = (r.tcb n).sndUna := by omega
            have stays :
                (step (r.tcb (n + i)) (r.choice (n + i)) (r.time (n + i)) (r.event (n + i))).1.sndUna ≤
                (r.tcb (n + i)).sndUna := by rw [← run_step]; omega
            have running :
                live (step (r.tcb (n + i)) (r.choice (n + i)) (r.time (n + i)) (r.event (n + i))).1 =
                  true := by
              rw [← run_step]
              simp only [live, next.1, Bool.true_and, decide_eq_true_eq]; omega
            have deadline :=
              deadline_kept (r.tcb (n + i)) (r.choice (n + i)) (r.time (n + i)) (r.event (n + i)) d
              pend.1 (quietAfter (n + i) (by omega)).1 stays running kept
            rw [← run_step] at deadline
            exact Or.inr ⟨next, sameNext, deadline⟩
  rcases walk (last - n) (by omega) with ⟨j, a, b, h⟩ | ⟨pend, _, kept⟩
  · rcases h with done | ⟨pend, advanced⟩
    · exact ⟨j, a, done⟩
    · have smaller : (position - (r.tcb j).sndUna).toNat < m := by omega
      obtain ⟨k, jk, hk⟩ := ih _ smaller j (by omega) rfl pend
      exact ⟨k, by omega, hk⟩
  · have whole : n + (last - n) = last := by omega
    rw [whole] at kept
    have closed := poll_step_closes (r.tcb last) (r.choice last) (r.time last) d kept expired
    rw [← event, ← run_step] at closed
    exact ⟨last + 1, by omega, Or.inr (by simp [Terminated, closed, holdsSequence])⟩

/-- RFC 9293 sections 3.8.3, 3.9.1.2 and 3.10.8: with fair polling, every
    outstanding position (SYN, text or FIN) is acknowledged or its incarnation
    ends, even if the network loses every segment, once the run is quiet in the
    sense of `EventuallyQuiet`. The proof uses only the step relation: R2 is
    armed by `finalize` and moves only on new acknowledgments. -/
theorem bytes_progress (r : Run) (polling : PollFair r)
    (settles : ∀ start, EventuallyQuiet r start) : ByteProgress r := by
  intro start position unacked sent
  by_cases holds : holdsSequence (r.tcb start).state = true
  · obtain ⟨settled, after, quietAfter⟩ := settles start
    rcases pending_persists r start position ⟨holds, unacked, sent⟩ (settled - start) with
      ⟨j, a, _, done⟩ | pend
    · exact ⟨j, a, done⟩
    · have whole : start + (settled - start) = settled := by omega
      rw [whole] at pend
      obtain ⟨k, sk, hk⟩ :=
        pending_resolves r polling position settled quietAfter _ settled (Nat.le_refl _) rfl pend
      exact ⟨k, by omega, hk⟩
  · exact ⟨start, Nat.le_refl _, Or.inr (by simpa [Terminated] using holds)⟩

/-- RFC 9293 sections 3.9.1.1 and 3.10.8: bounded admission and fair polling
    prevent a request from remaining pending forever, even without an application decision. -/
theorem requests_progress (r : Run) (polling : PollFair r) (budget : BoundedAdmission r) :
    RequestProgress r := by
  intro start requested
  obtain ⟨bound, bounded⟩ := budget start requested
  obtain ⟨later, after, event, elapsed⟩ := polling start bound
  by_cases pending : (r.tcb later).state = .pending
  · obtain ⟨deadline, armed, limited⟩ := bounded later after pending
    have closed := admission_timeout_closes (advance (r.tcb later) (r.time later)) (r.choice later)
      deadline pending armed (by simp only [advance]; grind)
    have next : (r.tcb (later + 1)).state = .closed := by
      rw [run_step, step_state, event]; exact closed
    exact ⟨later + 1, by omega, by simp [next]⟩
  · exact ⟨later, after, pending⟩

/-- RFC 9293 sections 3.6 and 3.10.8: fair polling and finitely bounded FIN
    restarts suffice for TIME-WAIT progress; application action is unnecessary. -/
theorem time_wait_progress (r : Run) (polling : PollFair r) : TimeWaitProgress r := by
  intro start _ bounded
  obtain ⟨bound, budget⟩ := bounded
  obtain ⟨later, after, event, elapsed⟩ := polling start bound
  by_cases waiting : (r.tcb later).state = .timeWait
  · obtain ⟨deadline, armed, limited⟩ := budget later after waiting
    have closed := time_wait_timeout_closes (advance (r.tcb later) (r.time later)) (r.choice later)
      deadline waiting armed (by simp only [advance]; grind)
    have next : (r.tcb (later + 1)).state = .closed := by
      rw [run_step, step_state, event]; exact closed
    exact ⟨later + 1, by omega, by simp [next]⟩
  · exact ⟨later, after, waiting⟩

/-! Receive progress: an in-order arrival becomes deliverable. -/

/-- The receive-side fields a RECEIVE depends on. -/
def recvView (t : Tcb) :=
  (t.ready, t.readCredit, t.peerFin, t.endSent, t.held, t.rcvNext, t.rcvWindow,
    t.receiveCapacity, t.heldFin, t.state)

theorem takeSample_view (t : Tcb) (ack : Int) : recvView (takeSample t ack) = recvView t := by
  unfold takeSample; repeat' split
  all_goals rfl

theorem ackAdvance_view (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    recvView (ackAdvance t c p ack) = recvView t := by
  unfold ackAdvance; dsimp only; split
  · rw [takeSample_view]; rfl
  · rfl

theorem ackWindow_view (t : Tcb) (p : Segment) (ack : Int) (u : Tcb) :
    recvView (ackWindow t p ack u) = recvView u := by
  unfold ackWindow; split <;> rfl

theorem retransmitHead_view (t : Tcb) : recvView (retransmitHead t).1 = recvView t := by
  unfold retransmitHead; split <;> rfl

/-- The receive-side fields without the state. -/
def recvData (t : Tcb) :=
  (t.ready, t.readCredit, t.peerFin, t.endSent, t.held, t.rcvNext, t.rcvWindow,
    t.receiveCapacity, t.heldFin)

theorem recvData_of_view {a b : Tcb} (h : recvView a = recvView b) : recvData a = recvData b := by
  simp only [recvView, Prod.mk.injEq] at h
  simp only [recvData, h]

/-- RFC 9293 section 3.10.7.4, fifth step: in ESTABLISHED, FIN-WAIT-1 and
    FIN-WAIT-2 the ACK processing leaves the receive side alone and the
    connection still accepts text. -/
theorem receiveAck_receives (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (state : t.state = .established ∨ t.state = .finWaitOne ∨ t.state = .finWaitTwo) :
    recvData (receiveAck t c p ack).1 = recvData t ∧
      readable (receiveAck t c p ack).1.state = true := by
  have advance := ackAdvance_view t c p ack
  have window := ackWindow_view t p ack (ackAdvance t c p ack)
  have base : recvData (ackFin t ack (ackWindow t p ack (ackAdvance t c p ack))) = recvData t ∧
      readable (ackFin t ack (ackWindow t p ack (ackAdvance t c p ack))).state = true := by
    have inner := window.trans advance
    have same := recvData_of_view inner
    have st : (ackWindow t p ack (ackAdvance t c p ack)).state = t.state := by
      simp only [recvView, Prod.mk.injEq] at inner; exact inner.2.2.2.2.2.2.2.2.2
    unfold ackFin
    split
    · rcases state with s | s | s
      all_goals simp only [s]
      · exact ⟨same, by simp [st, s, readable]⟩
      · exact ⟨same, rfl⟩
      · exact ⟨same, by simp [st, s, readable]⟩
    · exact ⟨same, by rcases state with s | s | s <;> simp [st, s, readable]⟩
  unfold receiveAck
  dsimp only
  split
  · have r := recvData_of_view (retransmitHead_view
      (ackFin t ack (ackWindow t p ack (ackAdvance t c p ack))))
    have rs : (retransmitHead (ackFin t ack (ackWindow t p ack (ackAdvance t c p ack)))).1.state =
        (ackFin t ack (ackWindow t p ack (ackAdvance t c p ack))).state := by
      have v := retransmitHead_view (ackFin t ack (ackWindow t p ack (ackAdvance t c p ack)))
      simp only [recvView, Prod.mk.injEq] at v; exact v.2.2.2.2.2.2.2.2.2
    exact ⟨r.trans base.1, by rw [rs]; exact base.2⟩
  · exact base

/-- RFC 9293 section 3.8.5: the urgent pointer changes only RCV.UP. -/
theorem receiveUrgent_view (t : Tcb) (p : Segment) : recvView (receiveUrgent t p).1 = recvView t := by
  unfold receiveUrgent
  split
  · rfl
  · split
    · rfl
    · dsimp only
      split <;> rfl

/-- RFC 9293 section 3.10.7.4, eighth step: the FIN never changes the text waiting
    for the user or the user's credit. -/
theorem receiveFin_keeps (t : Tcb) (p : Segment) :
    (receiveFin t p).1.ready = t.ready ∧ (receiveFin t p).1.readCredit = t.readCredit := by
  unfold receiveFin; dsimp only; repeat' split
  all_goals first
    | exact (takeFin_keeps t).2.2
    | exact ⟨rfl, rfl⟩

/-- Retaining an octet never drops one already retained. -/
theorem retainByte_keeps (next position : Int) (window capacity : Nat)
    (held : List (Int × UInt8)) (byte : UInt8) (e : Int × UInt8) (member : e ∈ held) :
    e ∈ retainByte next window capacity held position byte := by
  unfold retainByte; split
  · exact List.mem_append_left _ member
  · exact member

/-- RFC 9293 section 3.10.7.4: an octet at a position inside the window is
    retained when there is room, or was retained already. -/
theorem retainByte_holds (next position : Int) (window capacity : Nat)
    (held : List (Int × UInt8)) (byte : UInt8) (inside : inWindow next window position)
    (room : held.length < capacity) :
    ∃ e ∈ retainByte next window capacity held position byte, e.1 = position := by
  unfold retainByte
  by_cases present : held.any (fun e => e.1 == position) = true
  · obtain ⟨e, member, same⟩ := List.any_eq_true.mp present
    have kept : retainByte next window capacity held position byte = held := by
      simp [retainByte, present]
    exact ⟨e, by simp [present]; exact member, by simpa using same⟩
  · refine ⟨(position, byte), ?_, rfl⟩
    have cond : inWindow next window position ∧ held.length < capacity ∧
        ¬held.any (fun e => e.1 == position) := ⟨inside, room, present⟩
    split
    · simp
    · contradiction

/-- Folding more octets in keeps every retained position. -/
theorem retain_fold_keeps (f : List (Int × UInt8) → (UInt8 × Nat) → List (Int × UInt8))
    (keeps : ∀ held entry e, e ∈ held → e ∈ f held entry) (xs : List (UInt8 × Nat))
    (held : List (Int × UInt8)) (e : Int × UInt8) (member : e ∈ held) :
    e ∈ xs.foldl f held := by
  induction xs generalizing held with
  | nil => exact member
  | cons x xs ih => exact ih (f held x) (keeps held x e member)

/-- RFC 9293 section 3.10.7.4: the first octet of an in-order segment is
    retained at RCV.NXT when the window is open and the buffer has room. -/
theorem retainText_holds (t : Tcb) (p : Segment) (b : UInt8) (rest : List UInt8)
    (hb : p.bytes = b :: rest)
    (pos : liftSeq t.rcvNext p.seq + (if p.syn = true then 1 else 0) = t.rcvNext)
    (inside : inWindow t.rcvNext t.rcvWindow t.rcvNext)
    (room : t.held.length < t.receiveCapacity - t.ready.length) :
    ∃ e ∈ retainText t p, e.1 = t.rcvNext := by
  unfold retainText
  rw [hb, List.zipIdx_cons, List.foldl_cons]
  obtain ⟨e, member, same⟩ := retainByte_holds t.rcvNext t.rcvNext t.rcvWindow
    (t.receiveCapacity - t.ready.length) t.held b inside room
  refine ⟨e, retain_fold_keeps _ (fun held entry e m => retainByte_keeps _ _ _ _ _ _ _ m) _ _ e
    ?_, same⟩
  simpa [pos] using member

/-- RFC 9293 section 3.10.7.4: draining from a position that is retained
    yields at least that octet. -/
theorem drain_nonempty (next : Int) (held : List (Int × UInt8))
    (present : ∃ e ∈ held, e.1 = next) : (drain held.length next held).1 ≠ [] := by
  obtain ⟨e, member, same⟩ := present
  have size : 0 < held.length := List.length_pos_of_mem member
  obtain ⟨fuel, hf⟩ : ∃ fuel, held.length = fuel + 1 := ⟨held.length - 1, by omega⟩
  rw [hf]
  simp only [drain]
  split
  · rename_i none
    have := List.find?_eq_none.mp none e member
    simp [same] at this
  · simp

/-- RFC 9293 sections 3.10.7.4 (seventh and eighth steps): an in-order segment in
    a state that accepts text puts text in front of the user, or ends the
    stream, or leaves earlier text waiting. -/
theorem receiveData_answers (t : Tcb) (p : Segment)
    (state : readable t.state = true) (noFin : t.peerFin = false) (noSyn : p.syn = false)
    (inOrder : liftSeq t.rcvNext p.seq = t.rcvNext) (window : 0 < t.rcvWindow)
    (payload : (p.bytes ≠ [] ∧ t.held.length + t.ready.length < t.receiveCapacity) ∨
      (p.fin = true ∧ p.bytes = [] ∧ t.endSent = false)) :
    ((receiveData t p).1.ready ≠ [] ∧ (receiveData t p).1.readCredit = t.readCredit) ∨
      .endOfStream ∈ (receiveData t p).2.1 := by
  have urgent := receiveUrgent_view t p
  simp only [recvView, Prod.mk.injEq] at urgent
  obtain ⟨uReady, uCredit, uFin, uEnd, uHeld, uNext, uWindow, uCap, uHeldFin, uState⟩ := urgent
  unfold receiveData
  generalize (receiveUrgent t p) = u at uReady uCredit uFin uEnd uHeld uNext uWindow uCap uHeldFin uState ⊢
  dsimp only
  have inside : inWindow u.1.rcvNext u.1.rcvWindow u.1.rcvNext := by
    unfold inWindow; omega
  rcases payload with ⟨text, room⟩ | ⟨fin, bare, notEnded⟩
  · left
    have fin := receiveFin_keeps (receiveText u.1 p).1 p
    rw [fin.1, fin.2]
    obtain ⟨b, rest, hb⟩ : ∃ b rest, p.bytes = b :: rest := by
      cases h : p.bytes with
      | nil => exact absurd h text
      | cons b rest => exact ⟨b, rest, rfl⟩
    have readableU : readable u.1.state = true := by rw [uState]; exact state
    simp only [receiveText, readableU, Bool.not_true, hb, List.isEmpty_cons, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, uCredit⟩
    apply List.append_ne_nil_of_right_ne_nil
    apply drain_nonempty
    exact retainText_holds u.1 p b rest hb (by simp [noSyn, uNext, inOrder]) inside
      (by rw [uHeld, uCap, uReady]; omega)
  · have readableU : readable u.1.state = true := by rw [uState]; exact state
    have textSame : (receiveText u.1 p) = (u.1, AckNeed.none) := by
      simp [receiveText, bare]
    rw [textSame]
    dsimp only
    by_cases empty : u.1.ready = []
    · right
      exact List.mem_append_right _ (fin_ends_stream u.1 p readableU (by rw [uFin]; exact noFin)
        fin (by rw [uWindow]; exact window) (by simp [noSyn, bare, uNext, inOrder]) empty
        (by rw [uEnd]; exact notEnded))
    · left
      have k := receiveFin_keeps u.1 p
      exact ⟨by rw [k.1]; exact empty, by rw [k.2, uCredit]⟩

/-- RFC 9293 section 3.10.7.4: an in-order arrival on an established connection
    makes the TCB deliverable or answers the RECEIVE at once. -/
theorem arrival_core (t : Tcb) (c : Choice) (p : Segment) (iss : Int)
    (h : InOrderArrival t p) :
    Deliverable (receiveSegment t c p iss).1 ∨
      ReceiveResponse (.segment p iss) (receiveSegment t c p iss).2.1 := by
  obtain ⟨valid, legal, noRst, noSyn, state, synDone, ⟨a, acked, low, high⟩, inOrder, window,
    noFin, credit, payload⟩ := h
  have sync : receiveSegment t c p iss = receiveSynchronized t c p := by
    rcases state with s | s | s <;> simp [receiveSegment, valid, legal, s]
  have length : segmentLength p ≠ 0 := by
    unfold segmentLength
    rcases payload with ⟨text, _⟩ | ⟨fin, _, _⟩
    · have : 0 < p.bytes.length := List.length_pos_iff.mpr text
      omega
    · simp [fin]
  have acc : acceptable t p := by
    unfold acceptable
    simp only [length, ↓reduceIte, inOrder]
    exact ⟨window, Or.inl (by unfold inWindow; omega)⟩
  have notWait : t.state ≠ .timeWait := by rcases state with s | s | s <;> simp [s]
  have notRcvd : t.state ≠ .synReceived := by rcases state with s | s | s <;> simp [s]
  have trimmed : trimSyn t p = p := by simp [trimSyn, noSyn]
  have accepted : receiveSynchronized t c p = completeAck t c p (liftSeq t.sndUna a) := by
    have above : ¬(liftSeq t.sndUna a > t.sndNext) := by omega
    simp [receiveSynchronized, noRst, notWait, acc, noSyn, trimmed, receiveAccepted, acked,
      notRcvd, above]
  have notCompletes : ¬completes t (liftSeq t.sndUna a) := by
    rintro ⟨awaited, _⟩
    rcases awaited with s | ⟨_, same⟩
    · exact notRcvd s
    · omega
  have start : ackStart t c (liftSeq t.sndUna a) = t := by
    simp [ackStart, notCompletes, notRcvd]
  have retained : ∀ u, retainedData t (liftSeq t.sndUna a) u = (u, [], AckNeed.none) := by
    intro u; simp [retainedData, notCompletes]
  rw [sync, accepted]
  simp only [completeAck, start, retained, notCompletes, ↓reduceIte, List.nil_append]
  obtain ⟨same, readableU⟩ := receiveAck_receives t c p (liftSeq t.sndUna a) state
  simp only [recvData, Prod.mk.injEq] at same
  obtain ⟨uReady, uCredit, uFin, uEnd, uHeld, uNext, uWindow, uCap, uHeldFin⟩ := same
  generalize (receiveAck t c p (liftSeq t.sndUna a)) = u at uReady uCredit uFin uEnd uHeld uNext uWindow uCap uHeldFin readableU ⊢
  have answers := receiveData_answers u.1 p readableU (by rw [uFin]; exact noFin) noSyn
    (by rw [uNext]; exact inOrder) (by rw [uWindow]; exact window)
    (by rw [uHeld, uReady, uCap, uEnd]; exact payload)
  have ackKeeps : ∀ (v : Tcb) need, (acknowledge v c need).1.ready = v.ready ∧
      (acknowledge v c need).1.readCredit = v.readCredit := by
    intro v need; cases need <;> simp only [acknowledge] <;> (try split) <;> simp
  rcases answers with ⟨text, kept⟩ | ended
  · left; left
    rw [(ackKeeps _ _).1, (ackKeeps _ _).2, kept, uCredit]
    exact ⟨text, credit⟩
  · right; right; left
    simp [ended]

/-- The receive-side fields are not timer state. -/
theorem finalize_receives (before after : Tcb) (c : Choice) (refresh : Bool) (effects : List Effect) :
    (finalize before c refresh after effects).1.ready = after.ready ∧
    (finalize before c refresh after effects).1.readCredit = after.readCredit ∧
    (finalize before c refresh after effects).1.peerFin = after.peerFin ∧
    (finalize before c refresh after effects).1.endSent = after.endSent :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- RFC 9293 sections 3.9.1.3 and 3.10.7.4: the step of an in-order arrival. -/
theorem arrival_answers (t : Tcb) (c : Choice) (time : Rat) (p : Segment) (iss : Int)
    (h : InOrderArrival t p) :
    Deliverable (step t c time (.segment p iss)).1 ∨
      ReceiveResponse (.segment p iss) (step t c time (.segment p iss)).2 := by
  have core := arrival_core (advance t time) c p iss h
  have keeps := finalize_receives (advance t time) (stepCore (advance t time) c (.segment p iss)).1 c
    (stepCore (advance t time) c (.segment p iss)).2.2
    (stepCore (advance t time) c (.segment p iss)).2.1
  have held := holdAcks_keeps p.more (receiveSegment (advance t time) c p iss)
  rw [step_effects]
  unfold step Deliverable
  dsimp only
  rw [keeps.1, keeps.2.1, keeps.2.2.1, keeps.2.2.2]
  simp only [stepCore]
  rw [held.2.2.1, held.2.2.2.1, held.2.2.2.2.1, held.2.2.2.2.2.1]
  rcases core with d | resp
  · exact Or.inl d
  · exact Or.inr (holdAcks_responds _ _ _ resp)

/-- A run's outputs are its step's outputs. -/
theorem run_outputs (r : Run) (n : Nat) :
    r.effects n = (step (r.tcb n) (r.choice n) (r.time n) (r.event n)).2 := by
  have h := congrArg Prod.snd (r.follows n).2
  simp only at h
  exact h.symm

/-- RFC 9293 sections 3.9.1.3 and 3.10.3: once the peer supplies its next text
    or FIN for an outstanding RECEIVE, the RECEIVE gets text, end of stream or
    an error. The proof shows the arrival makes the TCB deliverable (or
    answers at once) from the step relation, and uses only the engine's own
    duty to deliver what the TCB holds. -/
theorem receives_progress (r : Run) (prompt : DeliveryPrompt r) : ReceiveProgress r := by
  intro start supplied
  obtain ⟨k, p, iss, after, event, arrival⟩ := supplied
  have outcome := arrival_answers (r.tcb k) (r.choice k) (r.time k) p iss arrival
  rw [← event, ← run_step, ← run_outputs] at outcome
  rcases outcome with ready | response
  · obtain ⟨m, later, answer⟩ := prompt (k + 1) ready
    rcases answer with response | ⟨delivers, deliverable⟩
    · exact ⟨m, by omega, response⟩
    · have outputs : r.effects m = (deliver (advance (r.tcb m) (r.time m))).2 := by
        rw [run_effects, delivers]; rfl
      rcases deliverable with ⟨text, credit⟩ | ⟨fin, empty, pending⟩
      · obtain ⟨bytes, member, nonempty⟩ :=
          credited_delivery (advance (r.tcb m) (r.time m)) text credit
        rw [← outputs] at member
        exact ⟨m, by omega, Or.inl ⟨bytes, member, nonempty⟩⟩
      · have member := fin_delivery (advance (r.tcb m) (r.time m)) fin empty pending
        rw [← outputs] at member
        exact ⟨m, by omega, Or.inr (Or.inl member)⟩
  · exact ⟨k, after, response⟩

/-- RFC 9293 section 3.8.6.3 (MUST-40): in a run whose engine services timers
    on time, an event that sees a delayed ACK deadline set by `acknowledge`
    happens less than half a second after the step that set it. -/
theorem ack_deadline_bound (t : Tcb) (c : Choice) (need : AckNeed) (allowed : Allowed t c)
    (fresh : t.ackDue = none) (deadline later : Rat)
    (set : (acknowledge t c need).1.ackDue = some deadline)
    (serviced : later ≤ deadline + t.timerSlack) : later < t.now + 1 / 2 := by
  rcases delayed_ack_bound t c need allowed deadline set with old | ⟨_, bound⟩
  · rw [fresh] at old; cases old
  · grind


#print axioms step_total
#print axioms step_function
#print axioms default_config_valid
#print axioms lift_wire
#print axioms window_cap_bound
#print axioms syn_options_parse
#print axioms render_current
#print axioms window_prefix
#print axioms empty_window
#print axioms retain_bounded
#print axioms retain_existing
#print axioms drain_advances
#print axioms drain_positions
#print axioms delivery_conserves
#print axioms credited_delivery
#print axioms fin_delivery
#print axioms fin_ends_stream
#print axioms fin_once
#print axioms no_reset_loop
#print axioms bad_checksum_discarded
#print axioms broadcast_syn_discarded
#print axioms invalid_source_syn_discarded
#print axioms received_mss_used
#print axioms syn_starts_fresh
#print axioms inexact_reset_challenged
#print axioms unacceptable_acknowledged
#print axioms old_syn_unacceptable
#print axioms passive_reset_listens
#print axioms syn_sent_reset
#print axioms timeout_congestion
#print axioms slow_start_bound
#print axioms third_duplicate_recovers
#print axioms karn_cancels_timing
#print axioms lost_syn_conservative
#print axioms delayed_ack_bound
#print axioms override_unblocks
#print axioms pushed_dispatchable
#print axioms rto_bounds
#print axioms finalize_keeps
#print axioms finalize_armed
#print axioms timers_armed
#print axioms deadline_kept
#print axioms user_timeout_closes
#print axioms admission_timeout_closes
#print axioms time_wait_timeout_closes
#print axioms step_state
#print axioms step_effects
#print axioms Mono.same
#print axioms Mono.self
#print axioms Mono.then
#print axioms flush_mono
#print axioms enterTimeWait_mono
#print axioms finishHandshake_mono
#print axioms takeSample_mono
#print axioms challenge_mono
#print axioms acknowledge_mono
#print axioms retransmitHead_mono
#print axioms receiveReset_mono
#print axioms receiveUrgent_mono
#print axioms receiveText_mono
#print axioms receiveFin_mono
#print axioms receiveData_mono
#print axioms reject_mono
#print axioms abort_mono
#print axioms ackAdvance_mono
#print axioms ackWindow_mono
#print axioms ackFin_mono
#print axioms receiveAck_mono
#print axioms finishHandshake_snd
#print axioms takeSample_snd
#print axioms challenge_snd
#print axioms acknowledge_snd
#print axioms retransmitHead_snd
#print axioms receiveReset_snd
#print axioms receiveUrgent_snd
#print axioms receiveText_snd
#print axioms receiveFin_snd
#print axioms receiveData_snd
#print axioms sendFin_mono
#print axioms ackStart_mono
#print axioms retainedData_mono
#print axioms completeAck_mono
#print axioms receiveAccepted_mono
#print axioms receiveSynchronized_mono
#print axioms receiveSegment_mono
#print axioms zeroWindowProbe_mono
#print axioms dispatch_mono
#print axioms deliver_mono
#print axioms poll_mono
#print axioms stepCore_mono
#print axioms step_mono
#print axioms run_step
#print axioms run_effects
#print axioms poll_step_closes
#print axioms r2For_finite
#print axioms run_armed
#print axioms pending_next
#print axioms pending_persists
#print axioms pending_resolves
#print axioms bytes_progress
#print axioms requests_progress
#print axioms time_wait_progress
#print axioms receives_progress
#print axioms pick_bounds
#print axioms pick_any
#print axioms initial_window_bound
#print axioms avoidance_bound
#print axioms dispatch_progress
#print axioms settleFin_keeps
#print axioms takeFin_keeps
#print axioms receiveFin_keeps
#print axioms takeSample_view
#print axioms ackAdvance_view
#print axioms ackWindow_view
#print axioms retransmitHead_view
#print axioms recvData_of_view
#print axioms receiveAck_receives
#print axioms receiveUrgent_view
#print axioms retainByte_keeps
#print axioms retainByte_holds
#print axioms retain_fold_keeps
#print axioms retainText_holds
#print axioms drain_nonempty
#print axioms receiveData_answers
#print axioms arrival_core
#print axioms finalize_receives
#print axioms arrival_answers
#print axioms run_outputs
#print axioms ack_deadline_bound

/-- RFC 6298 section 5: whenever a step sends the earliest entry again now
    while sequence space stays outstanding, the retransmission timer expires
    one RTO from now, whatever schedule the engine chose, so that entry is not
    sent again by the timeout path less than one RTO after this transmission. -/
theorem resent_restarts_timer (before after : Tcb) (c : Choice) (refresh : Bool) (effects : List Effect)
    (running : live after = true) (again : resent before after = true)
    (sentNow : timerFloor after = after.now + after.rtt.rto) :
    (finalize before c refresh after effects).1.retransmitAt = some (after.now + after.rtt.rto) := by
  simp only [finalize, running, again, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bool.or_true, Bool.true_or]
  split
  · rename_i d _
    split
    · rename_i range
      rw [sentNow] at range
      have : d = after.now + after.rtt.rto := Rat.le_antisymm range.2 range.1
      rw [this]
    · rfl
  · rfl

/-- RFC 6298 section 5: the timeout path resends the earliest entry at the
    time of the poll, so after it the timer floor is one RTO from now. -/
theorem retransmitHead_floor (t : Tcb) (s : Sent) (rest : List Sent)
    (queue : t.outstanding = s :: rest) :
    timerFloor (retransmitHead t).1 = t.now + t.rtt.rto := by
  simp [retransmitHead, queue, timerFloor]

/-- RFC 9293 section 3.10.4: a CLOSE queued in SYN-RECEIVED is processed on
    entering ESTABLISHED, which enters FIN-WAIT-1, so the closing side never
    passes through CLOSE-WAIT and keeps its TIME-WAIT (MUST-13). -/
theorem queued_close_enters_fin_wait (t : Tcb) (c : Choice) (ack : Int)
    (state : t.state = .synReceived) (queued : t.closeQueued = true) :
    (ackStart t c ack).state = .finWaitOne := by
  unfold ackStart finishHandshake
  simp only [state, queued, ↓reduceIte]
  split <;> (try split) <;> rfl

/-- RFC 9293 section 3.7.1: under valid settings Eff.snd.MSS is positive
    exactly when SendMSS (the peer's MSS, or the default of MUST-15 when the
    peer sent none) is larger than the IP and TCP option bytes. -/
theorem effective_mss_positive (t : Tcb) (valid : ValidConfig t) (peer : Option Nat) :
    0 < effectiveMss peer t.ipv6 t.pathMtu t.ipOptionBytes t.tcpOptionBytes ↔
      t.ipOptionBytes + t.tcpOptionBytes < peer.getD (if t.ipv6 then 1220 else 536) := by
  have mtu := valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold effectiveMss
  cases peer <;> cases t.ipv6 <;> simp <;> omega

/-- RFC 9293 section 3.7.1 (MUST-16): with Eff.snd.MSS zero no text segment
    may be sent, so no dispatch count is permitted. -/
theorem zero_mss_sends_no_text (t : Tcb) (count : Nat) (zero : t.congestion.mss = 0) :
    ¬mayDispatch t count := by
  intro h
  have := h.2.2.1
  omega

#print axioms resent_restarts_timer
#print axioms queued_close_enters_fin_wait
#print axioms effective_mss_positive
#print axioms zero_mss_sends_no_text
#print axioms holdAcks_keeps
#print axioms holdAcks_mono
#print axioms holdAcks_responds
#print axioms retransmitHead_floor

end TcpSpec
