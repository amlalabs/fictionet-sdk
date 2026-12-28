import TcpProtoSpec.Endpoint.WindowProbes

namespace TcpProtoSpec

variable {Message : Type}

/-! ## RFC 6298: the retransmission timeout -/

/-- The RTO state: SRTT and RTTVAR once measured, RTO, the backoffs since the
last measurement, and whether the timer expired awaiting the ACK of a SYN
while RTO was under 3 seconds (§5.7). -/
structure RtoState where
  estimate : Option (Rat × Rat)
  rto : Rat
  backoffs : Nat
  shortSyn : Bool

/- RFC 6298 §2, verbatim:

  (2.4) Whenever RTO is computed, if it is less than 1 second, then the
        RTO SHOULD be rounded up to 1 second.
-/

/- RFC 6298 §2, verbatim:

  (2.5) A maximum value MAY be placed on RTO provided it is at least 60
        seconds.
-/

/-- §§2.4, 2.5: the floor and the optional maximum. -/
def RtoProfile.bound (p : RtoProfile) (d : Rat) : Rat :=
  match p.cap with
  | none => max p.floor d
  | some c => min c (max p.floor d)

/-- Our SYN is sent and not acknowledged. -/
def awaitingSynAck (a : Agreed) (p : List Event) : Bool :=
  (sndState a p).iss.isSome && !(sndState a p).synAcked

/- RFC 6298 §2, verbatim:

  2.  The Basic Algorithm

     To compute the current RTO, a TCP sender maintains two state
     variables, SRTT (smoothed round-trip time) and RTTVAR (round-trip
     time variation).  In addition, we assume a clock granularity of G
     seconds.

     The rules governing the computation of SRTT, RTTVAR, and RTO are as
     follows:

     (2.1) Until a round-trip time (RTT) measurement has been made for a
           segment sent between the sender and receiver, the sender SHOULD
           set RTO <- 1 second, though the "backing off" on repeated
           retransmission discussed in (5.5) still applies.

           Note that the previous version of this document used an initial
           RTO of 3 seconds [PA00].  A TCP implementation MAY still use
           this value (or any other value > 1 second).  This change in the
           lower bound on the initial RTO is discussed in further detail
           in Appendix A.

     (2.2) When the first RTT measurement R is made, the host MUST set

              SRTT <- R
              RTTVAR <- R/2
              RTO <- SRTT + max (G, K*RTTVAR)

           where K = 4.

     (2.3) When a subsequent RTT measurement R' is made, a host MUST set

              RTTVAR <- (1 - beta) * RTTVAR + beta * |SRTT - R'|
              SRTT <- (1 - alpha) * SRTT + alpha * R'

           The value of SRTT used in the update to RTTVAR is its value
           before updating SRTT itself using the second assignment.  That
           is, updating RTTVAR and SRTT MUST be computed in the above
           order.

           The above SHOULD be computed using alpha=1/8 and beta=1/4 (as
           suggested in [JK88]).

           After the computation, a host MUST update
           RTO <- SRTT + max (G, K*RTTVAR)

     (2.4) Whenever RTO is computed, if it is less than 1 second, then the
           RTO SHOULD be rounded up to 1 second.

           Traditionally, TCP implementations use coarse grain clocks to
           measure the RTT and trigger the RTO, which imposes a large
           minimum value on the RTO.  Research suggests that a large
           minimum RTO is needed to keep TCP conservative and avoid
           spurious retransmissions [AP99].  Therefore, this specification
           requires a large minimum RTO as a conservative approach, while

           at the same time acknowledging that at some future point,
           research may show that a smaller minimum RTO is acceptable or
           superior.

     (2.5) A maximum value MAY be placed on RTO provided it is at least 60
           seconds.
-/

/- RFC 6298 §4, verbatim:

  4.  Clock Granularity

     There is no requirement for the clock granularity G used for
     computing RTT measurements and the different state variables.
     However, if the K*RTTVAR term in the RTO calculation equals zero, the
     variance term MUST be rounded to G seconds (i.e., use the equation
     given in step 2.3).

         RTO <- SRTT + max (G, K*RTTVAR)

     Experience has shown that finer clock granularities (<= 100 msec)
     perform somewhat better than coarser granularities.

     Note that [Jac88] outlines several clever tricks that can be used to
     obtain better precision from coarse granularity timers.  These
     changes are widely implemented in current TCP implementations.
-/

/- RFC 6298 §5, verbatim:

  (5.5) The host MUST set RTO <- RTO * 2 ("back off the timer").  The
        maximum value discussed in (2.5) above may be used to provide
        an upper bound to this doubling operation.
-/

/- RFC 6298 §5, verbatim:

  (5.7) If the timer expires awaiting the ACK of a SYN segment and the
        TCP implementation is using an RTO less than 3 seconds, the RTO
        MUST be re-initialized to 3 seconds when data transmission
        begins (i.e., after the three-way handshake completes).
-/

/- RFC 6298 §5, verbatim:

  Note that after retransmitting, once a new RTT measurement is
  obtained (which can only happen when new data has been sent and
  acknowledged), the computations outlined in Section 2 are performed,
  including the computation of RTO, which may result in "collapsing"
  RTO back down after it has been subject to exponential back off (rule
  5.5).

  Note that a TCP implementation MAY clear SRTT and RTTVAR after
  backing off the timer multiple times as it is likely that the current
  SRTT and RTTVAR are bogus in this situation.  Once SRTT and RTTVAR
  are cleared, they should be initialized with the next RTT sample
  taken per (2.2) rather than using (2.3).
-/

/-- The first sequence-occupying segment of a stall that had to wait for
the layer below. Its start clock survives the eventual first send. -/
structure DeferredSend where
  time : Nat
  seq : UInt32
  syn : Bool
  probe : Option Nat

/-- The deferred start of the live stall, if each intervening observation
left the same position to be sent or acknowledged. A probe of the closed
window ends it: the segment waits for the window then, and its first send is
its first transmission (RFC 9293 §3.8.3 (b), §3.8.6.1). -/
def deferredRtoOrigin (a : Agreed) (tr : List (Entry Message)) : Option DeferredSend :=
  (prefixes tr).foldl (fun previous (pre, e) =>
    let q := proj pre
    match e with
    | .lowerDeferred t seq syn =>
      if previous.isNone && (earliestOutstanding a q).isNone
      then some ⟨t, seq, syn, if zeroWindowRegime a q then some t else none⟩
      else previous
    | .sent x _ => if isWindowProbe a pre x.seg then none else previous
    | .wire (.closed _ _) => none
    | .received r _ =>
      let qAfter := proj (pre ++ [e])
      let before := earliestOutstanding a q
      if before.isSome && earliestOutstanding a qAfter != before then none
      else if r.seg.header.flags.ack && r.d.action == .process &&
          (zeroWindowRegime a q || zeroWindowRegime a qAfter) then
        if before.isSome then none
        else previous.map fun origin => { origin with time := r.t, probe := none }
      else previous
    | _ => previous) none

/-- The first segment waiting for its retransmission timer, including a
selected first segment that the layer below deferred. -/
def earliestRtoPosition (a : Agreed) (tr : List (Entry Message)) : Option UInt32 :=
  (earliestOutstanding a (proj tr)).or ((deferredRtoOrigin a tr).map (·.seq))

/-- One endpoint log entry's effect on the RTO state.

* RFC 6298 §2 (2.2): "When the first RTT measurement R is made, the host MUST
  set" `SRTT <- R`, `RTTVAR <- R/2`, and `RTO <- SRTT + max (G, K*RTTVAR)`
  where `K = 4`.
* RFC 6298 §2 (2.3): "When a subsequent RTT measurement R' is made, a host MUST
  set" `RTTVAR <- (1 - beta) * RTTVAR + beta * |SRTT - R'|` and `SRTT <- (1 -
  alpha) * SRTT + alpha * R'`. "The value of SRTT used in the update to RTTVAR
  is its value before updating SRTT itself using the second assignment."
  "After the computation, a host MUST update" `RTO <- SRTT + max (G, K*RTTVAR)` (RFC 6298 §2).
* RFC 6298 §4: "if the K*RTTVAR term in the RTO calculation equals zero, the variance
  term MUST be rounded to G seconds".
* §§2.4, 2.5: the floor and maximum (`RtoProfile.bound`).
* §5: "a TCP implementation MAY clear SRTT and RTTVAR after backing off the
  timer multiple times"; "Once SRTT and RTTVAR are cleared, they should be
  initialized with the next RTT sample taken per (2.2)".
* §5.2: "When all outstanding data has been acknowledged, turn off the
  retransmission timer."
* §5.5: "The host MUST set RTO <- RTO * 2 ("back off the timer"). The
  maximum value discussed in (2.5) above may be used to provide an upper
  bound to this doubling operation."
* §5.7: "If the timer expires awaiting the ACK of a SYN segment and the TCP
  implementation is using an RTO less than 3 seconds, the RTO MUST be
  re-initialized to 3 seconds when data transmission begins (i.e., after
  the three-way handshake completes)."

Because §5.2 turns off the retransmission timer when no data is outstanding,
§5.4–5.6 / §5.5 backoff applies only to expiry while
`earliestOutstanding.isSome`; an RFC 3168 §6.1.2 ECN pacing expiry with
nothing outstanding sends a new packet rather than a retransmission and does
not double RTO. -/
def rtoStep (p : RtoProfile) (a : Agreed) (st : RtoState) (pe : List (Entry Message) × Entry Message) : RtoState :=
  let st1 : RtoState := match pe.2 with
    | .rtt _ r =>
      let v : Rat := r
      let (s, var) := match st.estimate with
        | none => (v, v / 2)
        | some (s0, v0) => ((1 - p.alpha) * s0 + p.alpha * v, (1 - p.beta) * v0 + p.beta * max (s0 - v) (v - s0))
      { st with estimate := some (s, var), rto := p.bound (s + max p.granularity (4 * var)), backoffs := 0 }
    | .rttCleared _ => { st with estimate := none }
    | .timerExpired _ =>
      if (earliestRtoPosition a pe.1).isSome then
        { st with
          rto := (match p.cap with | none => 2 * st.rto | some c => min c (2 * st.rto))
          backoffs := st.backoffs + 1
          shortSyn := st.shortSyn || ((awaitingSynAck a (proj pe.1) ||
            (deferredRtoOrigin a pe.1).any (·.syn)) && decide (st.rto < 3000)) }
      else st
    | _ => st
  if st1.shortSyn && established a (proj (pe.1 ++ [pe.2])) && !established a (proj pe.1) then
    { st1 with rto := 3000, shortSyn := false }
  else st1

/-- The RTO state after the log. -/
def rtoAfter (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) : RtoState :=
  (prefixes tr).foldl (rtoStep p a) { estimate := none, rto := p.initial, backoffs := 0, shortSyn := false }

/-- Effective RTO after index `k` and its immediate reaction burst, so an
`.rtt` sample recorded after an advancing ACK updates the RTO used for
RFC 6298 §5.3 timer restart and RFC 3168 §6.1.2 ECN backoff. -/
def rtoAtReaction (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) (k : Nat) : Rat :=
  (rtoAfter p a (tr.take (reactionEnd tr k))).rto

/- RFC 6298 §5, verbatim:

  (5.1) Every time a packet containing data is sent (including a
        retransmission), if the timer is not running, start it running
        so that it will expire after RTO seconds (for the current value
        of RTO).

  (5.2) When all outstanding data has been acknowledged, turn off the
        retransmission timer.

  (5.3) When an ACK is received that acknowledges new data, restart the
        retransmission timer so that it will expire after RTO seconds
        (for the current value of RTO).
-/

/-- The re-initialisation of RFC 6298 §5, rule (5.7), happens at the received entry `e` after
`pre`: a short SYN timeout was recorded (`shortSyn`) and `e` completes the
handshake, which is `rtoStep`'s last clause ("the RTO MUST be re-initialized
to 3 seconds when data transmission begins (i.e., after the three-way
handshake completes)"). Only a received segment completes the handshake in a
log of entered segments (`ShapeOk`), and a received entry leaves `shortSyn` as
it was before `rtoStep`'s last clause. -/
def synRtoReinit (p : RtoProfile) (a : Agreed) (pre : List (Entry Message)) (e : Entry Message) : Bool :=
  (rtoAfter p a pre).shortSyn && established a (proj (pre ++ [e])) && !established a (proj pre)

theorem synRtoReinit_false_of_established {p : RtoProfile} {a : Agreed} {pre : List (Entry Message)}
    (e : Entry Message) (h : established a (proj pre) = true) : synRtoReinit p a pre e = false := by
  simp [synRtoReinit, h]

theorem synRtoReinit_false_of_unestablished {p : RtoProfile} {a : Agreed} {pre : List (Entry Message)}
    {e : Entry Message} (h : established a (proj (pre ++ [e])) = false) :
    synRtoReinit p a pre e = false := by
  simp [synRtoReinit, h]

theorem synRtoReinit_false_of_shortSyn {p : RtoProfile} {a : Agreed} {pre : List (Entry Message)}
    (e : Entry Message) (h : (rtoAfter p a pre).shortSyn = false) : synRtoReinit p a pre e = false := by
  simp [synRtoReinit, h]

/-- The time of the last transmission of position `y` and the effective RTO
governing its retransmission: initialized to the RTO in force at transmission,
and updated whenever a subsequent `.rtt` measurement updates RTO (RFC 6298
§§5, 5.3: accounts for both RTO collapse and RTO growth without conflating
§5.5's post-expiry backoff), and when §5.7 re-initializes the RTO at the
received segment that completes the handshake (`synRtoReinit`). The time of
the transmission is kept in both updates. -/
def lastSend (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) (y : UInt32) : Option (Nat × Rat) :=
  (prefixes tr).foldl (fun acc pe => match pe.2 with
    | .sent x _ =>
      if streamSend a (proj pe.1) x.seg && occupies x.seg y then some (x.t, (rtoAfter p a pe.1).rto) else acc
    | .rtt _ _ =>
      acc.map fun (t0, _) => (t0, (rtoAfter p a (pe.1 ++ [pe.2])).rto)
    | .received _ _ =>
      if synRtoReinit p a pe.1 pe.2 then
        acc.map fun (t0, _) => (t0, (rtoAfter p a (pe.1 ++ [pe.2])).rto)
      else acc
    | _ => acc) none

/- RFC 6298 §5, verbatim:

  Note that a TCP implementation MAY clear SRTT and RTTVAR after
  backing off the timer multiple times as it is likely that the current
  SRTT and RTTVAR are bogus in this situation.  Once SRTT and RTTVAR
  are cleared, they should be initialized with the next RTT sample
  taken per (2.2) rather than using (2.3).
-/

/-- RFC 6298 §5: "Clearing" SRTT and RTTVAR only "after backing off the timer
multiple times". -/
def RttClearOk (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .rttCleared _ => 2 ≤ (rtoAfter p a pe.1).backoffs
    | _ => True

end TcpProtoSpec
