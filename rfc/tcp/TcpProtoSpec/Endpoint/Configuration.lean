import TcpProtoSpec.Endpoint.Log

namespace TcpProtoSpec

variable {Message : Type}

/-! ## What this endpoint fixes -/

/-- The RTO computation (RFC 6298 §§2, 4): the weights alpha and beta, the
clock granularity G (ms), the initial RTO, the floor of §2.4 and the
optional maximum of §2.5 (ms). -/
structure RtoProfile where
  alpha : Rat
  beta : Rat
  granularity : Rat
  initial : Rat
  floor : Rat
  cap : Option Rat

/-- The endpoint's own values (RFC 9293 §§3.8.3, 3.8.4, 3.8.6, 3.9).

* `rto`: the RTO computation.
* `r1`, `r2`: R1 and R2 for data, `r1Syn`, `r2Syn` for a SYN (§3.8.3:
  "the values of R1 and R2 may be different for SYN and data segments");
  `none` is an infinite R2.
* `keepIdle`: the default keep-alive interval (MUST-28).
* `keepAliveOctet`: configured to send the garbage octet (MAY-6).
* `pushFlags`: SEND has a PUSH flag (MAY-15).
* `nagle`: Nagle on by default.
* `diffserv`, `ttl`: the default Diffserv field and TTL.
* `reports`: ERROR_REPORT calls on by default.
* `sendFraction`, `receiveFraction`: Fs and Fr (§§3.8.6.2.1, 3.8.6.2.2).
* `overrideMs`: the sender SWS override timeout.
* `probeBackoff`: the factor by which probe intervals grow (SHLD-30).
* `challengeLimit`, `challengeIntervalMs`: the default number of challenge
  ACKs that can be sent out in a given interval, and that interval in ms
  (RFC 5961 §7). -/
structure EndpointConfig where
  rto : RtoProfile
  r1 : Threshold
  r2 : Option Threshold
  r1Syn : Threshold
  r2Syn : Option Threshold
  keepIdle : Nat
  keepAliveOctet : Bool
  pushFlags : Bool
  nagle : Bool
  diffserv : Nat
  ttl : Nat
  reports : Bool
  sendFraction : Rat
  receiveFraction : Rat
  overrideMs : Nat
  probeBackoff : Rat
  challengeLimit : Nat
  challengeIntervalMs : Nat

/-- A threshold is below another one: R2 is "a threshold R2 greater than R1"
(§3.8.3 (c)). Thresholds in different units are compared at the segment. -/
def Threshold.lt : Threshold → Threshold → Prop
  | .count a, .count b => a < b
  | .elapsed a, .elapsed b => a < b
  | .timeouts a, .timeouts b => a < b
  | _, _ => True

/- RFC 6298 §2, verbatim:

  (2.2) When the first RTT measurement R is made, the host MUST set

           SRTT <- R
           RTTVAR <- R/2
           RTO <- SRTT + max (G, K*RTTVAR)

        where K = 4.

  (2.3) When a subsequent RTT measurement R' is made, a host MUST set

           RTTVAR <- (1 - beta) * RTTVAR + beta * |SRTT - R'|
           SRTT <- (1 - alpha) * SRTT + alpha * R'
  [...]
  (2.5) A maximum value MAY be placed on RTO provided it is at least 60
        seconds.
-/

/- RFC 6298 §4, verbatim:

  However, if the K*RTTVAR term in the RTO calculation equals zero, the
  variance term MUST be rounded to G seconds (i.e., use the equation
  given in step 2.3).

      RTO <- SRTT + max (G, K*RTTVAR)
-/

/- RFC 6298 §5, verbatim:

  An implementation MUST manage the retransmission timer(s) in such a
  way that a segment is never retransmitted too early, i.e., less than
  one RTO after the previous transmission of that segment.
  [...]
  (5.5) The host MUST set RTO <- RTO * 2 ("back off the timer").  The
        maximum value discussed in (2.5) above may be used to provide
        an upper bound to this doubling operation.
-/

/- RFC 9293 §3.8.3, verbatim:

  (c)  When the number of transmissions of the same segment reaches a
       threshold R2 greater than R1, close the connection.
  [...]
  However, the values of R1 and R2 may be different for SYN and data
  segments.  In particular, R2 for a SYN segment MUST be set large
  enough to provide retransmission of the segment for at least 3
  minutes (MUST-23).  The application can close the connection (i.e.,
  give up on the open attempt) sooner, of course.
-/

/- RFC 9293 §3.8.4, verbatim:

  Keep-alive packets MUST only be sent when no sent data is
  outstanding, and no data or acknowledgment packets have been received
  for the connection within an interval (MUST-26).  This interval MUST
  be configurable (MUST-27) and MUST default to no less than two hours
  (MUST-28).
-/

/-- The zero-window accounting regime of RFC 9293 §3.8.6.1: our SYN is
acknowledged and the peer's window is zero. A retransmission timer expiry
in this regime is a zero-window probe expiry: probing a zero window is not
loss (RFC 1122 §4.2.2.17), so it is not a congestion event
(`rtoRecoveryPoint`, `lossEpisode`). -/
def zeroWindowRegime (a : Agreed) (p : List Event) : Bool :=
  (sndState a p).synAcked && adoptedZero a p

/- RFC 9293 §3.8.6.2.1, verbatim:

  Here Fs is a fraction whose recommended value is 1/2.  The override
-/

/- RFC 9293 §3.8.6.2.2, verbatim:

  where Fr is a fraction whose recommended value is 1/2, and
-/

/-- Total elapsed time (ms) covered by `n` backed-off RTO intervals starting
from `cur`, bounded by `rto.cap` if present (RFC 6298 §5.5; RFC 9293 §3.8.3
MUST-23). -/
def rtoBackoffFrom (rto : RtoProfile) (cur : Rat) : Nat → Rat
  | 0 => 0
  | k + 1 =>
    let next := match rto.cap with
      | some cap => min (2 * cur) cap
      | none => 2 * cur
    cur + rtoBackoffFrom rto next k

/-- The values the RFCs bound.

* RFC 6298 §§2.2, 2.3, 4, 5, 5.5: positive smoothing weights `0 < alpha < 1`,
  `0 < beta < 1`, positive clock granularity `0 < granularity`, positive
  initial RTO `0 < initial`, non-negative floor `0 ≤ floor ≤ initial`, and
  optional maximum `cap ≥ 60000` bounding `initial` and `floor`.
* RFC 9293 §3.8.3 (c): "a threshold R2 greater than R1".
* RFC 9293 §3.8.3 (MUST-23): `r2Syn` provides at least 3 minutes (180000 ms)
  of SYN retransmission.
* The keep-alive interval "MUST default to no less than two hours
  (MUST-28)" (RFC 9293 §3.8.4).
* RFC 9293 §§3.8.6.2.1, 3.8.6.2.2: Fs and Fr are fractions ("Fs is a
  fraction", "Fr is a fraction"). -/
def EndpointConfig.Valid (c : EndpointConfig) : Prop :=
  0 < c.rto.alpha ∧ c.rto.alpha < 1 ∧
  0 < c.rto.beta ∧ c.rto.beta < 1 ∧
  0 < c.rto.granularity ∧ 0 < c.rto.initial ∧
  0 ≤ c.rto.floor ∧ c.rto.floor ≤ c.rto.initial ∧
  (∀ cap, c.rto.cap = some cap → 60000 ≤ cap ∧ c.rto.initial ≤ cap ∧ c.rto.floor ≤ cap) ∧
  (∀ n, c.r1 = .count n → 1 ≤ n) ∧ (∀ n, c.r1Syn = .count n → 1 ≤ n) ∧
  (∀ r2, c.r2 = some r2 → c.r1.lt r2) ∧ (∀ r2, c.r2Syn = some r2 → c.r1Syn.lt r2) ∧
  (∀ ms, c.r2Syn = some (.elapsed ms) → 180000 ≤ ms) ∧
  (∀ n, c.r2Syn = some (.count n) → (180000 : Rat) ≤ rtoBackoffFrom c.rto c.rto.initial n) ∧
  2 * 60 * 60 * 1000 ≤ c.keepIdle ∧
  0 < c.sendFraction ∧ c.sendFraction ≤ 1 ∧ 0 < c.receiveFraction ∧ c.receiveFraction ≤ 1 ∧
  100 ≤ c.overrideMs ∧ c.overrideMs ≤ 1000

end TcpProtoSpec
