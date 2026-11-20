import TcpProtoSpec
import EntropySpec
import RttSpec
import StackBoundary
import ByteStream.Service

/-!
# The TCP engine's choices, limits and interface

There is one copy of TCP's rules: the protocol spec, `TcpProtoSpec`
(protocols/tcp/verification/spec/TcpProtoSpec.lean). This file imports it and
adds only what is the engine's own:

* its interface: what the application, IP and the clock give it (`Event`,
  `Arrival`, `IcmpError`, `Input`) and what it gives back (`Effect`,
  `IpOutput`, `Observation`). Segments are the protocol spec's
  `TcpProtoSpec.Segment`;
* its settings and their ranges (`Settings`, `Settings.Valid`), its choices
  where the RFCs leave one (`Choice`, `Allowed`), and how they fix the
  protocol spec's local parameters (`Settings.Fixes`);
* the algorithms it picks where the RFCs leave the algorithm to the
  implementation: the RTT estimator and timeout (`Rtt`, `sampleRtt`,
  `boundRto`, `retryDuration`) and Reno congestion control (`Congestion`,
  `newAck`, `duplicateAck`, `congestionTimeout`).

What the engine must do on the wire is `TcpProtoSpec.ValidTrace` (the MUST
rules) and `TcpProtoSpec.RecommendedTrace` (the SHOULD rules). `Conforms`
states both against one connection's log, with the engine's settings as the
protocol spec's parameters. The engine's top theorem is stated against
`Conforms`.

## Engine choices and limits

| Choice or limit | RFC section that permits it | Definition |
| --- | --- | --- |
| Follow the SHOULD rules as well as the MUST rules | RFC 2119 §3 | `Conforms` (`TcpProtoSpec.RecommendedTrace`) |
| Implement the RFC 5961 RST and SYN mitigations | RFC 9293 §3.10.7.4 second and fourth checks; RFC 5961 §§3, 4 | `Settings.Fixes` |
| Implement RFC 5961 ACK throttling, with a positive limit and interval | RFC 5961 §7 | `Settings.Fixes`, `Settings.Valid` |
| The RFC 5961 ACK range check is a setting | RFC 9293 §3.10.7.4 fifth check (MAY-12) | `Settings.ackMitigation`, `Settings.Fixes` |
| MAX.SND.WND is the largest window received | RFC 9293 §3.10.7.4 fifth check | `Settings.Fixes` |
| No TSecr check on RST | RFC 7323 §5.2 (optional) | `Settings.Fixes` |
| ISN clock of exactly 250 counts per millisecond | RFC 9293 §3.4.1 (MUST-8) | `Settings.Fixes` |
| Timestamp clock of one tick per millisecond | RFC 7323 §§4.1, 5.4 (1 ms to 1 s per tick) | `Settings.Fixes` |
| PAWS on | RFC 7323 §5.3 | `Conforms` |
| R1 at least three retransmissions | RFC 9293 §3.8.3 (SHLD-10) | `Settings.Valid` |
| R2 at least 100 seconds and more than R1's retransmissions | RFC 9293 §3.8.3 (SHLD-11) | `Settings.Valid`, `retryDuration` |
| R2 for a SYN at least three minutes | RFC 9293 §3.8.3 (MUST-23) | `Settings.Valid` |
| Sender SWS override timeout of 0.1 to 1 second | RFC 9293 §3.8.6.2.1 | `Settings.Valid` |
| Fs and Fr are fractions | RFC 9293 §§3.8.6.2.1, 3.8.6.2.2 | `Settings.Valid` |
| Offered MSS fits the option's sixteen bits | RFC 9293 §3.2 | `Settings.Valid` |
| Delayed ACK of `d` with the timer slack under half a second | RFC 9293 §3.8.6.3 (MAY delay; MUST-40) | `Allowed` |
| Initial RTO at least one second, granularity positive, any cap at least 60 seconds | RFC 6298 §§2.1, 2.4, 2.5 | `Settings.Valid`, `boundRto` |
| Clear SRTT and RTTVAR after repeated backoff | RFC 6298 §5 (MAY) | `Choice.clearRtt` |
| Retransmission timer later than rules 5.1 to 5.3 | RFC 6298 §5 ("RECOMMENDED algorithm") | `Choice.retransmitDeadline` |
| Reno, with byte counting as a setting | RFC 5681 §§3.1, 3.2 | `Congestion`, `Settings.byteCounting` |
| Congestion values at or below their RFC bound | RFC 5681 §§3.1, 3.2, 4.1 ("no more than", "at most", "up to") | `Choice`, `pick` |
| Keep-alives configurable, default off, two-hour idle, at least two unanswered probes | RFC 9293 §3.8.4 | `Settings.keepAlive`, `Settings.Valid` |
| One octet in a keep-alive, or none | RFC 9293 §3.8.4 (MAY) | `Choice.keepAliveByte` |
| An illegal option length resets the connection or drops the segment | RFC 9293 §3.1 (MUST-7) | `Choice.illegalOptionReset` |
| CLOSE in FIN-WAIT answers ok or "connection closing" | RFC 9293 §3.10.4 | `Choice.closeOk` |
| Nagle on by default, per connection | RFC 9293 §3.7.4 (MUST-17) | `Settings.nagle`, `Event.setNagle` |
| Diffserv field of six bits | RFC 2474 §3 | `Settings.Valid` |
| Send, retransmission-queue, receive and delivery capacities; output queue capacities | RFC 9293 §3.9 and RFC 1122 §1.2.2 leave them to the implementation | `Settings` |

## Not stated here or in the protocol spec

The protocol spec's section "Engine obligations and lower-layer services"
leaves these RFC duties to the engine. They were stated over the engine's
own copy of the connection state, which restated the protocol spec, and are
deleted with it. OPEN: each needs a statement over the protocol spec's log:
the retransmission timer and Karn sampling (RFC 6298 §§3, 5); R1 and R2
(RFC 9293 §3.8.3); keep-alive timing (§3.8.4); Nagle and sender SWS
avoidance (§§3.7.4, 3.8.6.2.1); receiver SWS avoidance (§3.8.6.2.2);
zero-window probe timing (§3.8.6.1); the congestion window's bound on what
is sent (RFC 5681 §2); TIME-WAIT reuse (RFC 6191 §2); quiet time (RFC 9293
§3.4.3); and the user interface (§3.9).
-/
namespace TcpSpec

/-! ## Interface: arrivals, ICMP errors and time -/

/-- What IP hands TCP with each decoded segment: the protocol spec's
    `TcpProtoSpec.Segment`, IP's verdicts on the destination and source, the
    CE mark and the completed return route (RFC 9293 §§3.1, 3.9.2). -/
abbrev Arrival := StackBoundary.Arrival TcpProtoSpec.Segment

/-- RFC 9293 section 3.9.2.2: decoded ICMP information, including the
    original type and code for asynchronous reports. IP demultiplexes the
    quoted socket pair; TCP classifies and acts on the error. -/
structure IcmpError where
  ipv6 : Bool
  type : Nat
  code : Nat
  mtu : Option Nat := none
  deriving DecidableEq

/-- Whole milliseconds on the monotone world clock. Fractions used for
SWS configuration are dimensionless; no time or estimator field is Rat. -/
abbrev Tick := Nat

def seconds (n : Nat) : Tick := 1000 * n

/-! ## The engine's algorithms: RTT estimator, timeout and congestion control -/

/-- RFC 6298 sections 1, 2 and 4: the shared fixed-precision intervals
enclose the exact recurrence. Updates round outwards and the timeout
rounds upwards to a whole millisecond. Independent rounding of the mean
and deviation would not supply this guarantee. -/
structure Rtt where
  estimate : Option RttSpec.Precision.Estimate := none
  rto : Tick := 1000
  granularity : Tick := 1
  ceiling : Option Tick := some 60000

def Rtt.measured (r : Rtt) : Bool := r.estimate.isSome

/-- Mathematical observations for proofs, not stored rationals. -/
def Rtt.srtt (r : Rtt) : Rat :=
  (r.estimate.map (fun e => (e.smoothed.upper : Rat) / RttSpec.Precision.scale)).getD 0

def Rtt.variation (r : Rtt) : Rat :=
  (r.estimate.map (fun e => (e.variation.upper : Rat) / RttSpec.Precision.scale)).getD 0

def Rtt.settings (r : Rtt) : RttSpec.Tcp.Config.Checked :=
  ⟨{ granularity := max 1 r.granularity, initialRto := 1000, minimum := 1000,
     maximum := r.ceiling.map (max 60000) }, by
    dsimp only [RttSpec.Tcp.Config.Valid]
    refine ⟨by omega, by decide, by decide, ?_⟩
    intro cap hc
    cases he : r.ceiling <;> simp [he] at hc
    cases hc
    exact ⟨by omega, by omega⟩⟩

/-- RFC 6298 sections 2.4 and 2.5: one second floor and a cap no lower
than sixty seconds. The same bounds are used by the shared estimator. -/
def boundRto (r : Rtt) (x : Tick) : Tick :=
  match r.ceiling with
  | none => max 1000 x
  | some cap => min (max 60000 cap) (max 1000 x)

def sampleRtt (r : Rtt) (sample : Tick) : Rtt :=
  let estimate := RttSpec.Precision.update r.estimate sample
  { r with estimate := some estimate, rto := RttSpec.Precision.timeout r.settings estimate }

/-- `omega` over `Tick` terms: unfold the abbreviation first. -/
local macro "tomega" : tactic => `(tactic| ((try simp only [Tick] at *) <;> omega))

/-- The earlier definition of `retryDuration`: one call per retry, each
adding the RTO and doubling it within `boundRto`. `retryDuration_eq_old`
proves `retryDuration` equal to it for every input. -/
private def retryDurationRecursive (r : Rtt) : Nat → Tick
  | 0 => 0
  | n + 1 => r.rto + retryDurationRecursive { r with rto := boundRto r (2 * r.rto) } n

/-- RFC 9293 section 3.8.3 and RFC 6298 section 5.5: elapsed milliseconds
for a retry count under the successive timeout backoffs. The value is the
sum of one RTO per retry, each double the last within `boundRto`, as in
`retryDurationRecursive` (equal by `retryDuration_eq_old`). The recursion
stops once the backoff no longer changes the RTO (the ceiling is reached),
or, with no ceiling, once every later RTO is exactly double the last, where
the sum is geometric. Then the work does not grow with the retry count
(`retryDurationWork_le`). This is a change to the engine spec for the work
bound, not to the protocol: the R1 and R2 thresholds of RFC 1122 section
4.2.3.5 (RFC 9293 section 3.8.3) mean what they meant before. -/
def retryDuration (r : Rtt) : Nat → Tick
  | 0 => 0
  | n + 1 =>
    if boundRto r (2 * r.rto) = r.rto then (n + 1) * r.rto
    else if r.ceiling = none ∧ 500 ≤ r.rto then r.rto * (2 ^ (n + 1) - 1)
    else r.rto + retryDuration { r with rto := boundRto r (2 * r.rto) } n

/-- The calls `retryDuration` makes, one unit each. Arithmetic on `Nat`
counts as one unit, as everywhere in the work model. -/
def retryDurationWork (r : Rtt) : Nat → Nat
  | 0 => 1
  | n + 1 =>
    if boundRto r (2 * r.rto) = r.rto then 1
    else if r.ceiling = none ∧ 500 ≤ r.rto then 1
    else 1 + retryDurationWork { r with rto := boundRto r (2 * r.rto) } n

theorem boundRto_rto (r : Rtt) (y x : Tick) : boundRto { r with rto := y } x = boundRto r x := rfl

theorem boundRto_none {r : Rtt} (h : r.ceiling = none) (x : Tick) : boundRto r x = max 1000 x := by
  simp [boundRto, h]

theorem boundRto_some {r : Rtt} {cap : Tick} (h : r.ceiling = some cap) (x : Tick) :
    boundRto r x = min (max 60000 cap) (max 1000 x) := by
  simp [boundRto, h]

theorem retryDurationRecursive_fixed (r : Rtt) (fixed : boundRto r (2 * r.rto) = r.rto) (n : Nat) :
    retryDurationRecursive r n = n * r.rto := by
  induction n with
  | zero => simp [retryDurationRecursive]
  | succ n ih =>
    have e : ({ r with rto := boundRto r (2 * r.rto) } : Rtt) = r := by rw [fixed]
    show r.rto + retryDurationRecursive { r with rto := boundRto r (2 * r.rto) } n = (n + 1) * r.rto
    rw [e, ih, Nat.succ_mul, Nat.add_comm]

theorem retryDurationRecursive_doubling (n : Nat) : ∀ (r : Rtt), r.ceiling = none → 500 ≤ r.rto →
    retryDurationRecursive r n = r.rto * (2 ^ n - 1) := by
  induction n with
  | zero => intro r _ _; simp [retryDurationRecursive]
  | succ n ih =>
    intro r none half
    have b : boundRto r (2 * r.rto) = 2 * r.rto := by
      rw [boundRto_none none]; tomega
    show r.rto + retryDurationRecursive { r with rto := boundRto r (2 * r.rto) } n = r.rto * (2 ^ (n + 1) - 1)
    rw [b, ih { r with rto := 2 * r.rto } none (by show 500 ≤ 2 * r.rto; tomega)]
    show r.rto + 2 * r.rto * (2 ^ n - 1) = r.rto * (2 ^ (n + 1) - 1)
    obtain ⟨q, hq⟩ : ∃ q, 2 ^ n = q + 1 := ⟨2 ^ n - 1, by have := Nat.one_le_two_pow (n := n); tomega⟩
    have h2 : 2 ^ (n + 1) - 1 = 2 * q + 1 := by rw [Nat.pow_succ, hq]; tomega
    rw [h2, hq, Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm]
    tomega

theorem retryDuration_eq_old (n : Nat) : ∀ (r : Rtt), retryDuration r n = retryDurationRecursive r n := by
  induction n with
  | zero => intro r; rfl
  | succ n ih =>
    intro r
    unfold retryDuration
    split
    · rename_i fixed; rw [retryDurationRecursive_fixed r fixed]
    · split
      · rename_i h; rw [retryDurationRecursive_doubling _ r h.1 h.2]
      · rw [ih]; rfl

/-- With a ceiling: from an RTO of at least 1000 and a ceiling within
    `2 ^ j` times it, at most `j + 2` calls. -/
theorem retryDurationWork_capped (cap : Tick) (n : Nat) : ∀ (r : Rtt) (j : Nat), r.ceiling = some cap →
    1000 ≤ r.rto → max 60000 cap ≤ 2 ^ j * r.rto → retryDurationWork r n ≤ j + 2 := by
  induction n with
  | zero => intro r j _ _ _; simp [retryDurationWork]
  | succ n ih =>
    intro r j hc low within
    unfold retryDurationWork
    split
    · tomega
    · rename_i moving
      split
      · tomega
      · rw [boundRto_some hc] at moving ⊢
        by_cases over : max 60000 cap ≤ 2 * r.rto
        · -- the next RTO is the ceiling, which is fixed
          have e : min (max 60000 cap) (max 1000 (2 * r.rto)) = max 60000 cap := by tomega
          rw [e]
          cases n with
          | zero => simp [retryDurationWork]
          | succ m =>
            have fix : boundRto { r with rto := max 60000 cap } (2 * max 60000 cap) =
                max 60000 cap := by
              rw [boundRto_rto, boundRto_some hc]; tomega
            unfold retryDurationWork
            simp only [fix, ↓reduceIte]
            tomega
        · have e : min (max 60000 cap) (max 1000 (2 * r.rto)) = 2 * r.rto := by tomega
          rw [e]
          cases j with
          | zero => rw [Nat.pow_zero, Nat.one_mul] at within; tomega
          | succ j =>
            have := ih { r with rto := 2 * r.rto } j hc (by show 1000 ≤ 2 * r.rto; tomega)
              (by show max 60000 cap ≤ 2 ^ j * (2 * r.rto)
                  rw [Nat.pow_succ, Nat.mul_assoc] at within
                  exact within)
            tomega

/-- The work bound. With a ceiling `cap`, at most
    `log2 (max 60000 cap / 1000) + 4` calls: 1000 is the least RTO and
    `max 60000 cap` the largest (`boundRto`), so the RTO reaches the ceiling
    after at most `log2 (max 60000 cap / 1000) + 1` doublings, plus a first
    call that may raise it to 1000, one that may lower it to the ceiling, and
    the call that stops. Without a ceiling, at most 2. -/
theorem retryDurationWork_le (r : Rtt) (n : Nat) :
    retryDurationWork r n ≤ (match r.ceiling with
      | none => 2
      | some cap => Nat.log2 (max 60000 cap / 1000) + 4) := by
  cases n with
  | zero => cases r.ceiling <;> simp [retryDurationWork]
  | succ n =>
    unfold retryDurationWork
    split
    · split <;> tomega
    · split
      · split <;> tomega
      · rename_i _ notDoubling
        cases hc : r.ceiling with
        | none =>
          have b : boundRto r (2 * r.rto) = 1000 := by
            rw [boundRto_none hc]; rw [hc] at notDoubling; simp at notDoubling; tomega
          rw [b]
          cases n with
          | zero => simp [retryDurationWork]
          | succ m =>
            simp [retryDurationWork, boundRto]
        | some cap =>
          simp only
          have low : 1000 ≤ boundRto r (2 * r.rto) := by rw [boundRto_some hc]; tomega
          have lt := Nat.lt_pow_succ_log_self (b := 2) (by decide) (max 60000 cap / 1000)
          rw [← Nat.log2_eq_log_two] at lt
          have within : max 60000 cap ≤ 2 ^ (Nat.log2 (max 60000 cap / 1000) + 1) *
              boundRto r (2 * r.rto) := by
            have m2 := Nat.mul_le_mul_left (2 ^ (Nat.log2 (max 60000 cap / 1000) + 1)) low
            rw [Nat.pow_succ] at lt m2 ⊢
            tomega
          have := retryDurationWork_capped cap n { r with rto := boundRto r (2 * r.rto) } _ hc low within
          rw [hc] at this
          tomega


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
    entry (the only one the timer resends) and no earlier than the timer rules
    5.1 to 5.3 would set now. `clearRtt` takes the MAY of
    RFC 6298 section 5: after the timer has backed off more than once, SRTT
    and RTTVAR are cleared and the next sample initializes them per (2.2).
    `closeOk` answers CLOSE in FIN-WAIT with ok instead of "connection
    closing" (RFC 9293 section 3.10.4: "An "ok" response would be
    acceptable, too").`keepAliveByte = some b` sends one octet in a keep-alive (section
    3.8.4, MAY). -/
structure Choice where
  ackDelay : Option Tick := none
  illegalOptionReset : Bool := false
  retransmitDeadline : Option Tick := none
  clearRtt : Bool := false
  initialWindow : Option Nat := none
  lossThreshold : Option Nat := none
  oneSegment : Option Nat := none
  restartWindow : Option Nat := none
  growth : Option Nat := none
  slowStartAtThreshold : Bool := false
  closeOk : Bool := false
  keepAliveByte : Option UInt8 := none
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

/-- RFC 5681 section 3.1: congestion choices obey the stated bounds. -/
theorem pick_bounds (choice : Option Nat) (low high : Nat) :
    pick choice low high ≤ high ∧ (low ≤ high → low ≤ pick choice low high) := by
  cases choice <;> simp [pick]

/-- RFC 5681 section 3.1: every value within the allowed interval is representable. -/
theorem pick_any (x low high : Nat) (above : low ≤ x) (below : x ≤ high) :
    pick (some x) low high = x := by
  simp [pick]; omega

/-- RFC 5681 sections 2 and 3: congestion state in octets. The initial
    ssthresh is the largest possible advertised window (section 3.1).
    `initial` is the IW this connection chose (section 4.1 uses it in RW),
    `limitedSent` the octets sent by limited transmit in this episode (section
    3.2 steps 1 and 2) and `bytesAcked` the byte counter for congestion
    avoidance (section 3.1). -/
structure Congestion where
  cwnd : Nat := 2 * 536
  ssthresh : Nat := 65535 * 2 ^ TcpProtoSpec.maxShift
  mss : Nat := 536
  initial : Nat := 2 * 536
  duplicateAcks : Nat := 0
  fastRecovery : Bool := false
  timeoutRecovery : Bool := false
  limitedSent : Nat := 0
  limitedAllowance : Nat := 0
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
    duplicateAcks := 0, timeoutRecovery := false, fastRecovery := false, limitedSent := 0, limitedAllowance := 0 }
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
def duplicateAck (c : Congestion) (choice : Choice) (flight : Nat)
    (allowLimited : Bool := true) : Congestion :=
  let count := c.duplicateAcks + 1
  if c.fastRecovery then { c with duplicateAcks := count, cwnd := c.cwnd + c.mss }
  else if count = 3 then
    let threshold := chosenThreshold choice (flight - c.limitedSent) c.mss
    { c with
      duplicateAcks := count, fastRecovery := true, bytesAcked := 0,
      ssthresh := threshold, cwnd := threshold + 3 * c.mss }
  else { c with
    duplicateAcks := count,
    limitedAllowance := c.limitedAllowance + if allowLimited && count ≤ 2 then c.mss else 0 }

/-- RFC 5681 section 3.2 step 1: on the first and second duplicate ACKs, unsent
    data may go out while the flight stays within cwnd plus 2*SMSS; cwnd itself
    does not change. -/
def limitedTransmit (c : Congestion) : Nat :=
  if c.fastRecovery then 0 else c.limitedAllowance

/-- RFC 5681 section 3.1: a timeout sets cwnd to no more than one segment and
    ssthresh to no more than equation (4); repeated timeouts of the same loss
    hold ssthresh constant. -/
def congestionTimeout (c : Congestion) (choice : Choice) (flight : Nat) : Congestion :=
  { c with
    cwnd := pick choice.oneSegment 1 c.mss, fastRecovery := false, duplicateAcks := 0,
    timeoutRecovery := true, limitedSent := 0, limitedAllowance := 0, bytesAcked := 0,
    ssthresh := if c.timeoutRecovery then c.ssthresh else chosenThreshold choice flight c.mss }


/-! ## Application and IP interface -/

/-- The state STATUS reports (RFC 9293 §§3.3.2, 3.10.6), with `pending` for
    a SYN offered to the application before it accepts or rejects it. This
    type only names states in the interface; what each state allows is the
    protocol spec's (`TcpProtoSpec.phase`, `TcpProtoSpec.CloseOk`). -/
inductive State
  | closed | pending | listen | synSent | synReceived | established
  | finWaitOne | finWaitTwo | closeWait | closing | lastAck | timeWait
  deriving DecidableEq, Repr

/-- Responses to application calls (RFC 9293 §§3.9.1, 3.10). `unspecified`
    is "error: remote socket unspecified" (§3.10.2); `badRemote` answers an
    OPEN to a broadcast or multicast remote address (§3.9.1.1, MUST-46). -/
inductive Error
  | nonexistent | exists | closing | resources | refused | reset | timeout | invalid
  | unspecified | badRemote
  deriving DecidableEq

/-- What the engine gives back: segments for IP and results for the
    application (RFC 9293 §§3.9, 3.10). `urgent n` reports urgent data with
    `n` octets of it still unread (MUST-32, MUST-33). `deliveryProblem` is
    the R1 report to the application (SHLD-9); `negativeAdvice` is the R1
    advice to IP (§3.8.3 (b)). -/
inductive Effect
  | segment (p : TcpProtoSpec.Segment)
  | request
  | established
  | data (span : ByteStream.Service.Range)
  | urgent (remaining : Nat)
  | endOfStream
  | reset
  | closed
  | error (reason : Error)
  | ok
  | deliveryProblem
  | negativeAdvice
  | icmpReport (error : IcmpError)
  | pathDiscovery
  | status (state : State) (sendQueued receiveQueued : Nat)
  | scaleClamped (received : Nat)
  | pathAck (ack : UInt32)
  deriving DecidableEq

/-- Application, IP and clock events (RFC 9293 §§3.9, 3.10). Writes carry an
    owned range, with TCP urgent metadata beside it. `dispatch n` offers up
    to `n` queued octets for sending; `deliver` moves received text, at most
    `Settings.deliveryLimit` octets, to the application. `request` carries a
    SYN offered to the application and how long admission may take.
    `activeOpen`'s `broadcastRemote` is IP's report that the remote address
    is broadcast or multicast (MUST-46). The ISS an event carries is drawn
    by the engine; `TcpProtoSpec.IsnClockOk` and `TcpProtoSpec.IsnKeyedOk`
    constrain it. `setNagle` is the switch of MUST-17; `setThresholds` sets
    R1 and R2 (MUST-21), `none` being an infinite R2. `poll` services due
    timers. -/
inductive Event
  | activeOpen (iss : Int) (broadcastRemote : Bool)
  | passiveOpen
  | request (syn : Arrival) (wait : Tick)
  | accept (iss : Int)
  | reject
  | write (span : ByteStream.Service.Range) (urgent : Bool)
  | deliver
  | close
  | reset
  | segment (p : Arrival) (iss : Int)
  /-- End the current batch of arrivals when the source has no more that
      TCP can take (RFC 9293 §3.10.7.4, MUST-58 and MUST-59). -/
  | finishBatch
  | dispatch (count : Nat)
  | poll
  | setNagle (on : Bool)
  | setThresholds (r1 : Nat) (r2 : Option Tick)
  | setSynTimeout (seconds : Tick)
  | setUserTimeout (seconds : Tick)
  | holdWindow (on : Bool)
  | setKeepAlive (on : Bool) (idle interval : Tick) (limit : Nat)
  | setReports (on : Bool)
  | setDiffserv (value : UInt8)
  | setTtl (value : UInt8)
  | setSourceRoute (route : List Nat)
  | status
  | urgentStatus
  | icmp (error : IcmpError)
  | pathMtu (mtu : Nat)
  | probePath (mtu : Nat)
  | illegalOptions
  | recover
  deriving DecidableEq

/-- An IP address (RFC 9293 §3.1). IP owns address assignment, routing and
    reassembly. -/
inductive Address where
  | v4 (value : UInt32)
  | v6 (value : Fin (2 ^ 128))
  deriving DecidableEq

/-- An address and port, one socket (RFC 9293 §3.9.1.1). -/
structure Socket where
  address : Address
  port : UInt16
  deriving DecidableEq

/-- The two sockets of one connection (RFC 9293 §§3.3.1, 3.9.1.1). -/
structure SocketPair where
  localSocket : Socket
  remoteSocket : Socket
  deriving DecidableEq

/-- One segment handed to IP, with the socket pair for the pseudo-header and
    the connection's Diffserv field, TTL, route, DF bit, ECN codepoint and
    path limit (RFC 9293 §3.9.2, RFC 7323 §5.7, RFC 3168 §6.1). The codec
    encodes it (`TcpProtoSpec.Encodes`). -/
structure Outgoing where
  pair : SocketPair
  segment : TcpProtoSpec.Segment
  diffserv : UInt8
  ttl : UInt8
  sourceRoute : Option (List Nat)
  dontFragment : Bool
  ecn : Nat
  pathMtuLimit : Nat
  deriving DecidableEq

/-- Requests the engine queues for IP (RFC 9293 §3.9.2). -/
inductive IpOutput where
  | send (packet : Outgoing)
  | negativeAdvice (pair : SocketPair)
  | discoverPath (pair : SocketPair)
  | pathAck (pair : SocketPair) (ack : UInt32)
  deriving DecidableEq

/-- What the engine is given: an event, a tick of the clock in milliseconds,
    or a request for its next queued output. -/
inductive Input where
  | event (event : Event)
  | tick (milliseconds : Nat)
  | drainIp
  | drainUser

/-- What a drain gives back: the head of that queue, if any. -/
inductive Observation where
  | none
  | ip (output : Option IpOutput)
  | user (output : Option Effect)

/-! ## Settings -/

/-- The engine's settings, fixed when a connection is made; the events
    `setNagle`, `setThresholds`, `setKeepAlive` and the other setters change
    some of them on one connection.

    * `nagle`: Nagle's algorithm, on unless the application turns it off
      (RFC 9293 §3.7.4, MUST-17).
    * `overrideTimeout`: the sender SWS override timeout (§3.8.6.2.1).
    * `r1`, `r2`, `r2Syn`: the retransmission thresholds (§3.8.3), `none` an
      infinite R2.
    * `reportDelivery`, `reportErrors`: whether R1 problems, ICMP soft
      errors and urgent data are reported to the application (§§3.8.3,
      3.9.1.8, 3.8.5).
    * `challengeLimit` challenge ACKs per `challengeInterval` (RFC 5961 §7).
    * `scaleEnabled`, `offeredScale`: whether to offer Window Scale, and the
      shift offered (RFC 7323 §2.3, R).
    * `timestampsEnabled`, `sackEnabled`, `ecnEnabled`: whether to offer
      Timestamps (RFC 7323 §3.2), SACK (RFC 2018 §2) and ECN (RFC 3168 §6.1.1).
    * `ackMitigation`: the RFC 5961 ACK range check (RFC 9293 §3.10.7.4
      fifth check, MAY-12).
    * `localMss`: the MSS offered (§3.7.1); `mmsR`: MMS_R (§3.7.1).
    * `byteCounting`: byte counting in congestion avoidance (RFC 5681 §3.1).
    * `sendFraction` and `receiveFraction`: Fs and Fr (§§3.8.6.2.1, 3.8.6.2.2).
    * `timerSlack`: how late after a deadline the engine services a timer.
    * `initialRto`, `rttGranularity`, `rtoCeiling`: RFC 6298 §§2.1, 2.4, 2.5.
    * `keepAlive`, `keepIdle`, `keepInterval`, `keepLimit`: keep-alives
      (§3.8.4), default off with a two-hour idle interval.
    * `holdWindow`: offer a zero window until the application releases it.
    * `diffserv`, `ttl`: what IP puts in each packet (§§3.9.1.9, 3.9.2.1).
    * Capacities: `sendCapacity` octets of unsent and unacknowledged text,
      `sentCapacity` retransmission-queue entries, `receiveCapacity` octets
      held for the application, at most `deliveryLimit` octets per delivery,
      and `ipCapacity` and `userCapacity` queued outputs, with
      `batchReserve` of them kept free while a batch of arrivals is pending.
      RFC 9293 sets no sizes for these (§3.9; RFC 1122 §1.2.2). -/
structure Settings where
  nagle : Bool := true
  overrideTimeout : Tick := 200
  r1 : Nat := 3
  r2 : Option Tick := some 300000
  r2Syn : Tick := 300000
  reportDelivery : Bool := true
  reportErrors : Bool := true
  challengeLimit : Nat := 10
  challengeInterval : Tick := 5000
  scaleEnabled : Bool := true
  offeredScale : Nat := 7
  timestampsEnabled : Bool := true
  sackEnabled : Bool := true
  ecnEnabled : Bool := true
  ackMitigation : Bool := false
  localMss : Nat := 1460
  mmsR : Nat := 1480
  byteCounting : Bool := false
  sendFraction : Rat := 1 / 2
  receiveFraction : Rat := 1 / 2
  timerSlack : Tick := 100
  initialRto : Tick := 1000
  rttGranularity : Tick := 1
  rtoCeiling : Option Tick := some 60000
  keepAlive : Bool := false
  keepIdle : Tick := 7200000
  keepInterval : Tick := 75000
  keepLimit : Nat := 9
  holdWindow : Bool := false
  diffserv : UInt8 := 0
  ttl : UInt8 := 64
  sendCapacity : Nat := 65535
  sentCapacity : Nat := 1024
  receiveCapacity : Nat := 65535
  deliveryLimit : UInt64 := 16384
  ipCapacity : Nat := 256
  userCapacity : Nat := 256
  batchReserve : Nat := 16

/-- The RTT estimator a connection starts with (RFC 6298 §2.1). -/
def Settings.rtt (s : Settings) : Rtt :=
  { rto := s.initialRto, granularity := s.rttGranularity, ceiling := s.rtoCeiling }

/-- Settings within the ranges the RFCs give them. RFC 9293 §3.8.3: R1 is at
    least 3 retransmissions (SHLD-10), R2 at least 100 seconds (SHLD-11) and,
    for a SYN, at least 3 minutes (MUST-23); R2 exceeds the time R1
    retransmissions take (`retryDuration`). §3.8.6.2.1: the override timeout
    is 0.1 to 1.0 seconds. RFC 5961 §7: the challenge ACK limit and interval
    are positive. §3.2: the MSS fits its sixteen-bit field. §§3.8.6.2.1 and
    3.8.6.2.2: Fs and Fr are fractions. §3.8.6.3 (MUST-40): the timer slack
    is under the half second. RFC 6298 §§2.1, 2.4 and 2.5: the initial RTO
    is at least one second, the clock granularity is positive, and a cap, if
    used, is at least 60 seconds. §3.8.4: the keep-alive intervals are
    positive, and more than one unanswered probe is needed before failure.
    The delivery limit and the retransmission queue are not empty. RFC 2474
    §3: the DSCP is six bits. -/
def Settings.Valid (s : Settings) : Prop :=
  3 ≤ s.r1 ∧ (∀ r2, s.r2 = some r2 → 100000 ≤ r2 ∧ retryDuration s.rtt s.r1 < r2) ∧
  180000 ≤ s.r2Syn ∧ retryDuration s.rtt s.r1 < s.r2Syn ∧
  100 ≤ s.overrideTimeout ∧ s.overrideTimeout ≤ 1000 ∧
  0 < s.challengeLimit ∧ 0 < s.challengeInterval ∧
  0 < s.localMss ∧ s.localMss ≤ 65535 ∧
  0 < s.sendFraction ∧ s.sendFraction ≤ 1 ∧ 0 < s.receiveFraction ∧ s.receiveFraction ≤ 1 ∧
  s.timerSlack < TcpProtoSpec.ackDelayMs ∧
  0 < s.rttGranularity ∧ 1000 ≤ s.initialRto ∧ s.rtoCeiling.all (fun cap => decide (60000 ≤ cap)) ∧
  0 < s.keepIdle ∧ 0 < s.keepInterval ∧ 2 ≤ s.keepLimit ∧
  0 < s.deliveryLimit.toNat ∧ 0 < s.sentCapacity ∧ s.diffserv.toNat < 64

/-- RFC 9293 §3.8.6.3: an ACK may be delayed (MAY), "but the delay MUST be
    less than 0.5 seconds" (MUST-40). A delay `d` the engine chooses, with
    the timer slack added, is under `TcpProtoSpec.ackDelayMs`. -/
def Allowed (s : Settings) (c : Choice) : Prop :=
  ∀ d, c.ackDelay = some d → 0 < d ∧ d + s.timerSlack < TcpProtoSpec.ackDelayMs

/-- The protocol spec's local parameters, as the engine fixes them.
    MMS_R and R are the settings (RFC 9293 §3.7.1, RFC 7323 §2.3). The RST
    and SYN mitigations and ACK throttling are implemented (RFC 9293
    §3.10.7.4 second and fourth checks; RFC 5961 §§3, 4, 7), and the ACK
    range check is the setting (MAY-12). MAX.SND.WND is the largest window
    received, not a fixed cap (§3.10.7.4 fifth check). No TSecr check is
    made on RST (RFC 7323 §5.2 leaves it optional). The ISN clock counts 250
    times a millisecond, once every 4 microseconds (§3.4.1, MUST-8), and the
    timestamp clock ticks once a millisecond (RFC 7323 §§4.1, 5.4). The
    route's path limit, the ISN offset F() and the timestamp offset are not
    settings: IP and the ISN service supply them, and the protocol spec
    constrains them (`TcpProtoSpec.ValidTrace`). -/
def Settings.Fixes (s : Settings) (cfg : TcpProtoSpec.LocalConfig) : Prop :=
  cfg.mmsR = s.mmsR ∧ cfg.rcvShiftWanted = s.offeredScale ∧
  cfg.rfc5961Rst = true ∧ cfg.rfc5961Syn = true ∧ cfg.rfc5961Ack = s.ackMitigation ∧
  cfg.ackThrottle = true ∧ cfg.maxSndWndCap = none ∧
  cfg.rstEchoCheck = (fun _ _ => true) ∧
  cfg.isnClock = (fun t => t * TcpProtoSpec.isnCountsPerMs) ∧ cfg.clock.ticks = id

/-! ## Conformance -/

/-- One connection of the engine conforms: its settings are valid and fix
    the protocol spec's parameters, PAWS is on (RFC 7323 §5.3), and its log
    `tr` meets the protocol spec's MUST and SHOULD rules
    (`TcpProtoSpec.RecommendedTrace`, which includes
    `TcpProtoSpec.ValidTrace`). `E`, `cfgOf`, `seed`, `net` and `tolPpm`
    are the protocol spec's: the entropy model, the configuration of the
    engine created from each seed, this engine's seed, the connection's
    addresses and the clock tolerance. `a` is what the handshake fixed. -/
def Conforms (E : EntropySpec.Engine) (cfgOf : EntropySpec.Seed → TcpProtoSpec.LocalConfig)
    (seed : EntropySpec.Seed) (net : TcpProtoSpec.Network) (tolPpm : Nat)
    (s : Settings) (a : TcpProtoSpec.Agreed) (tr : List TcpProtoSpec.Event) : Prop :=
  s.Valid ∧ s.Fixes (cfgOf seed) ∧ a.pawsEnabled = true ∧
  TcpProtoSpec.RecommendedTrace E cfgOf seed net tolPpm a tr

end TcpSpec
