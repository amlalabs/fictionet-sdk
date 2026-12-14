import Quic.Spec.Core

section

/-!
# QUIC loss detection and congestion control (RFC 9002)

The rules of RFC 9002 on what a sender measures and does: RTT samples and
the RTT estimator (section 5), acknowledgment- and time-based loss detection
(6.1), the probe timeout (6.2), discarding keys (6.4), and the congestion
controller of section 7 with its initial and minimum windows (7.2), its
states (7.3), probe packets (7.5), persistent congestion (7.6) and pacing
(7.7). RFC 9000 13.3: "Upon detecting losses, a sender MUST take
appropriate congestion control action."

Times and durations are milliseconds, as rationals: the RFC's arithmetic
(7/8, 9/8, 1/2) is exact here. Byte counts are natural numbers.

Each rule takes the quantities it reads as arguments; it does not fix how an
endpoint stores them.
-/

namespace QuicSpec.Recovery

open QuicSpec

/-! ## RTT samples (RFC 9002 5.1) -/

/- RFC 9002 §5.1, verbatim:

   latest_rtt = ack_time - send_time_of_largest_acked
-/
/-- 5.1: "latest_rtt = ack_time - send_time_of_largest_acked". -/
def latestRtt (ackTime sendTimeOfLargestAcked : Rat) : Rat :=
  ackTime - sendTimeOfLargestAcked

/- RFC 9002 §5.1, verbatim:

   An RTT sample MUST NOT be generated on receiving an ACK frame that
   does not newly acknowledge at least one ack-eliciting packet.  A peer
   usually does not send an ACK frame when only non-ack-eliciting
   packets are received.  Therefore, an ACK frame that contains
   acknowledgments for only non-ack-eliciting packets could include an
   arbitrarily large ACK Delay value.  Ignoring such ACK frames avoids
   complications in subsequent smoothed_rtt and rttvar computations.
-/
/-- 5.1: "An RTT sample MUST NOT be generated on receiving an ACK frame that
does not newly acknowledge at least one ack-eliciting packet."
`newlyAckedAckEliciting`: the ACK frame newly acknowledges at least one
ack-eliciting packet; `sampled`: the endpoint generated an RTT sample from
it. -/
def RttSampleOk (newlyAckedAckEliciting sampled : Bool) : Prop :=
  sampled = true → newlyAckedAckEliciting = true

/- RFC 9002 §5.1, verbatim:

   To avoid generating multiple RTT samples for a single packet, an ACK
   frame SHOULD NOT be used to update RTT estimates if it does not newly
   acknowledge the largest acknowledged packet.
-/
/-- 5.1: "To avoid generating multiple RTT samples for a single packet, an
ACK frame SHOULD NOT be used to update RTT estimates if it does not newly
acknowledge the largest acknowledged packet." -/
def RttSampleRecommended (largestNewlyAcked sampled : Bool) : Prop :=
  sampled = true → largestNewlyAcked = true

/- RFC 9002 §5.3, verbatim:

   Additionally, an endpoint might postpone the processing of
   acknowledgments when the corresponding decryption keys are not
   immediately available.  For example, a client might receive an
   acknowledgment for a 0-RTT packet that it cannot decrypt because
   1-RTT packet protection keys are not yet available to it.  In such
   cases, an endpoint SHOULD subtract such local delays from its RTT
   sample until the handshake is confirmed.
-/
/-- 5.3: "an endpoint might postpone the processing of acknowledgments when
the corresponding decryption keys are not immediately available ... In such
cases, an endpoint SHOULD subtract such local delays from its RTT sample
until the handshake is confirmed." Before confirmation the sample ends when
the acknowledgment arrived (`ackReceived`), not when it was processed. -/
def LocalDelaySubtracted (confirmed : Bool) (ackReceived sendTimeOfLargestAcked sample : Rat) :
    Prop :=
  confirmed = false → sample = latestRtt ackReceived sendTimeOfLargestAcked

/-! ## min_rtt (RFC 9002 5.2) -/

/- RFC 9002 §5.2, verbatim:

   min_rtt MUST be set to the latest_rtt on the first RTT sample.
   min_rtt MUST be set to the lesser of min_rtt and latest_rtt
   (Section 5.1) on all other samples.
-/
/-- 5.2: "min_rtt MUST be set to the latest_rtt on the first RTT sample.
min_rtt MUST be set to the lesser of min_rtt and latest_rtt (Section 5.1) on
all other samples." `previous` is none before the first sample. -/
def MinRttAfterSample (previous : Option Rat) (latest next : Rat) : Prop :=
  match previous with
  | none => next = latest
  | some m => next = min m latest

/- RFC 9002 §5.2, verbatim:

   Endpoints SHOULD set the min_rtt to the newest RTT sample after
   persistent congestion is established.  This avoids repeatedly
   declaring persistent congestion when the RTT increases.  This also
   allows a connection to reset its estimate of min_rtt and smoothed_rtt
   after a disruptive network event; see Section 5.3.
-/
/-- 5.2: "Endpoints SHOULD set the min_rtt to the newest RTT sample after
persistent congestion is established." -/
def MinRttAfterPersistentCongestion (newestSample next : Rat) : Prop :=
  next = newestSample

/-! ## smoothed_rtt and rttvar (RFC 9002 5.3) -/

/- RFC 9002 §5.3, verbatim:

   smoothed_rtt is an exponentially weighted moving average of an
   endpoint's RTT samples, and rttvar estimates the variation in the RTT
   samples using a mean variation.
-/
/- RFC 9002 §5.2, verbatim:

   min_rtt is the sender's estimate of the minimum RTT observed for a
   given network path over a period of time.  In this document, min_rtt
   is used by loss detection to reject implausibly small RTT samples.
-/
/-- The RTT estimator of one network path. -/
structure RttEstimator where
  minRtt : Rat
  smoothedRtt : Rat
  rttvar : Rat

/- RFC 9002 §5.3, verbatim:

   smoothed_rtt and rttvar are initialized as follows, where kInitialRtt
   contains the initial RTT value:
-/
/-- 5.3: "smoothed_rtt and rttvar are initialized as follows, where
kInitialRtt contains the initial RTT value". -/
def initialEstimator (kInitialRtt : Rat) : RttEstimator :=
  { minRtt := 0, smoothedRtt := kInitialRtt, rttvar := kInitialRtt / 2 }

/- RFC 9002 §6.2.2, verbatim:

   Resumed connections over the same network MAY use the previous
   connection's final smoothed RTT value as the resumed connection's
   initial RTT.  When no previous RTT is available, the initial RTT
   SHOULD be set to 333 milliseconds.  This results in handshakes
   starting with a PTO of 1 second, as recommended for TCP's initial
   RTO; see Section 2 of [RFC6298].
-/
/-- 6.2.2: "When no previous RTT is available, the initial RTT SHOULD be set
to 333 milliseconds." `resumed` is the previous connection's final
smoothed RTT over the same network, which "Resumed connections over the
same network MAY use". -/
def InitialRttRecommended (resumed : Option Rat) (kInitialRtt : Rat) : Prop :=
  resumed = some kInitialRtt ∨ (resumed = none ∧ kInitialRtt = 333)

/- RFC 9002 §5.3, verbatim:

   The peer might report acknowledgment delays that are larger than the
   peer's max_ack_delay during the handshake (Section 13.2.1 of
   [QUIC-TRANSPORT]).  To account for this, the endpoint SHOULD ignore
   max_ack_delay until the handshake is confirmed, as defined in
   Section 4.1.2 of [QUIC-TLS].  When they occur, these large
   acknowledgment delays are likely to be non-repeating and limited to
   the handshake.  The endpoint can therefore use them without limiting
   them to the max_ack_delay, avoiding unnecessary inflation of the RTT
   estimate.

   *  MAY ignore the acknowledgment delay for Initial packets, since
      these acknowledgments are not delayed by the peer (Section 13.2.1
      of [QUIC-TRANSPORT]);

   *  MUST use the lesser of the acknowledgment delay and the peer's
      max_ack_delay after the handshake is confirmed; and
-/
/-- 5.3, the acknowledgment delay an endpoint subtracts:
* "MUST use the lesser of the acknowledgment delay and the peer's
  max_ack_delay after the handshake is confirmed";
* before confirmation the delay may be used as reported ("the endpoint
  SHOULD ignore max_ack_delay until the handshake is confirmed"), or limited
  by max_ack_delay, which only follows the SHOULD less closely;
* "MAY ignore the acknowledgment delay for Initial packets". -/
def AckDelayUsedOk (confirmed initialSpace : Bool) (ackDelay maxAckDelay used : Rat) : Prop :=
  (confirmed = true → used = min ackDelay maxAckDelay ∨ (initialSpace = true ∧ used = 0)) ∧
  (confirmed = false →
    used = ackDelay ∨ used = min ackDelay maxAckDelay ∨ (initialSpace = true ∧ used = 0))

/- RFC 9002 §5.3, verbatim:

   *  SHOULD ignore the peer's max_ack_delay until the handshake is
      confirmed;
-/
/-- 5.3: "SHOULD ignore the peer's max_ack_delay until the handshake is
confirmed". -/
def AckDelayUsedRecommended (confirmed initialSpace : Bool) (ackDelay used : Rat) : Prop :=
  confirmed = false → used = ackDelay ∨ (initialSpace = true ∧ used = 0)

/- RFC 9002 §5.3, verbatim:

   *  MUST NOT subtract the acknowledgment delay from the RTT sample if
      the resulting value is smaller than the min_rtt.  This limits the
      underestimation of the smoothed_rtt due to a misreporting peer.
-/
/-- 5.3: "MUST NOT subtract the acknowledgment delay from the RTT sample if
the resulting value is smaller than the min_rtt":
`if (latest_rtt >= min_rtt + ack_delay): adjusted_rtt = latest_rtt - ack_delay`. -/
def adjustedRtt (latest minRtt ackDelay : Rat) : Rat :=
  if minRtt + ackDelay ≤ latest then latest - ackDelay else latest

/- RFC 9002 §5.3, verbatim:

   Note that a large acknowledgment delay can result in a substantially
   inflated smoothed_rtt if there is an error either in the peer's
   reporting of the acknowledgment delay or in the endpoint's min_rtt
   estimate.  Therefore, prior to handshake confirmation, an endpoint
   MAY ignore RTT samples if adjusting the RTT sample for acknowledgment
   delay causes the sample to be less than the min_rtt.

   RTT samples for the network path are recorded in latest_rtt; see
   Section 5.1.  On the first RTT sample after initialization, the
   estimator is reset using that sample.  This ensures that the
   estimator retains no history of past samples.  Packets sent on other
   paths do not contribute RTT samples to the current path, as described
   in Section 9.4 of [QUIC-TRANSPORT].

   On the first RTT sample after initialization, smoothed_rtt and rttvar
   are set as follows:

   smoothed_rtt = latest_rtt
   rttvar = latest_rtt / 2

   On subsequent RTT samples, smoothed_rtt and rttvar evolve as follows:

   ack_delay = decoded acknowledgment delay from ACK frame
   if (handshake confirmed):
     ack_delay = min(ack_delay, max_ack_delay)
   adjusted_rtt = latest_rtt
   if (latest_rtt >= min_rtt + ack_delay):
     adjusted_rtt = latest_rtt - ack_delay
   smoothed_rtt = 7/8 * smoothed_rtt + 1/8 * adjusted_rtt
   rttvar_sample = abs(smoothed_rtt - adjusted_rtt)
   rttvar = 3/4 * rttvar + 1/4 * rttvar_sample
-/
/- RFC 9002 §Appendix A.7, verbatim:

   UpdateRtt(ack_delay):
     if (first_rtt_sample == 0):
       min_rtt = latest_rtt
       smoothed_rtt = latest_rtt
       rttvar = latest_rtt / 2
       first_rtt_sample = now()
       return

     // min_rtt ignores acknowledgment delay.
     min_rtt = min(min_rtt, latest_rtt)
     // Limit ack_delay by max_ack_delay after handshake
     // confirmation.
     if (handshake confirmed):
       ack_delay = min(ack_delay, max_ack_delay)

     // Adjust for acknowledgment delay if plausible.
     adjusted_rtt = latest_rtt
     if (latest_rtt >= min_rtt + ack_delay):
       adjusted_rtt = latest_rtt - ack_delay

     rttvar = 3/4 * rttvar + 1/4 * abs(smoothed_rtt - adjusted_rtt)
     smoothed_rtt = 7/8 * smoothed_rtt + 1/8 * adjusted_rtt
-/
/-- 5.3: the estimator after an RTT sample.
* "On the first RTT sample after initialization, smoothed_rtt and rttvar are
  set as follows:" `smoothed_rtt = latest_rtt`, `rttvar = latest_rtt / 2`.
* On later samples, `smoothed_rtt = 7/8 * smoothed_rtt + 1/8 * adjusted_rtt`
  and `rttvar = 3/4 * rttvar + 1/4 * rttvar_sample`. Section 5.3 computes
  `rttvar_sample = abs(smoothed_rtt - adjusted_rtt)` after updating
  smoothed_rtt; Appendix A.7 (`UpdateRtt`) computes it from smoothed_rtt
  before the update. The RFC gives both orders, so both are allowed.
* min_rtt follows `MinRttAfterSample`.
* "prior to handshake confirmation, an endpoint MAY ignore RTT samples if
  adjusting the RTT sample for acknowledgment delay causes the sample to be
  less than the min_rtt": then smoothed_rtt and rttvar stay as they were;
  min_rtt still follows 5.2, whose MUST covers "all other samples".
`first`: no RTT sample was taken since the estimator was initialized;
`ackDelay`: the delay `AckDelayUsedOk` allows. -/
def RttUpdateOk (first confirmed : Bool) (before : RttEstimator) (latest ackDelay : Rat)
    (after : RttEstimator) : Prop :=
  MinRttAfterSample (if first then none else some before.minRtt) latest after.minRtt ∧
  (first = true → after.smoothedRtt = latest ∧ after.rttvar = latest / 2) ∧
  (first = false →
    let adjusted := adjustedRtt latest after.minRtt ackDelay
    (after.smoothedRtt = 7 / 8 * before.smoothedRtt + 1 / 8 * adjusted ∧
      (after.rttvar = 3 / 4 * before.rttvar + 1 / 4 * |after.smoothedRtt - adjusted| ∨
       after.rttvar = 3 / 4 * before.rttvar + 1 / 4 * |before.smoothedRtt - adjusted|)) ∨
    (confirmed = false ∧ latest - ackDelay < after.minRtt ∧
      after.smoothedRtt = before.smoothedRtt ∧ after.rttvar = before.rttvar))

/-! ## Loss detection (RFC 9002 6.1) -/

/- RFC 9002 §6.1.2, verbatim:

   Once a later packet within the same packet number space has been
   acknowledged, an endpoint SHOULD declare an earlier packet lost if it
   was sent a threshold amount of time in the past.  To avoid declaring
   packets as lost too early, this time threshold MUST be set to at
   least the local timer granularity, as indicated by the kGranularity
   constant.  The time threshold is:

   max(kTimeThreshold * max(smoothed_rtt, latest_rtt), kGranularity)

   The RECOMMENDED time threshold (kTimeThreshold), expressed as an RTT
   multiplier, is 9/8.  The RECOMMENDED value of the timer granularity
   (kGranularity) is 1 millisecond.
-/
/-- 6.1.2: "The time threshold is: max(kTimeThreshold * max(smoothed_rtt,
latest_rtt), kGranularity)"; "The RECOMMENDED time threshold
(kTimeThreshold), expressed as an RTT multiplier, is 9/8." -/
def timeThreshold (kTimeThreshold kGranularity smoothed latest : Rat) : Rat :=
  max (kTimeThreshold * max smoothed latest) kGranularity

/- RFC 9002 §6.1.2, verbatim:

   Once a later packet within the same packet number space has been
   acknowledged, an endpoint SHOULD declare an earlier packet lost if it
   was sent a threshold amount of time in the past.  To avoid declaring
   packets as lost too early, this time threshold MUST be set to at
   least the local timer granularity, as indicated by the kGranularity
   constant.  The time threshold is:
-/
/-- 6.1.2: "To avoid declaring packets as lost too early, this time
threshold MUST be set to at least the local timer granularity, as indicated
by the kGranularity constant." -/
def TimeThresholdOk (kGranularity threshold : Rat) : Prop :=
  kGranularity ≤ threshold

/- RFC 9002 §6.1.2, verbatim:

   The RECOMMENDED time threshold (kTimeThreshold), expressed as an RTT
   multiplier, is 9/8.  The RECOMMENDED value of the timer granularity
   (kGranularity) is 1 millisecond.
-/
/-- 6.1.2: "The RECOMMENDED time threshold (kTimeThreshold), expressed as an
RTT multiplier, is 9/8. The RECOMMENDED value of the timer granularity
(kGranularity) is 1 millisecond." -/
def TimeThresholdRecommended (smoothed latest threshold : Rat) : Prop :=
  threshold = timeThreshold (9 / 8) 1 smoothed latest

/- RFC 9002 §6.1.1, verbatim:

   The RECOMMENDED initial value for the packet reordering threshold
   (kPacketThreshold) is 3, based on best practices for TCP loss
   detection [RFC5681] [RFC6675].  In order to remain similar to TCP,
   implementations SHOULD NOT use a packet threshold less than 3; see
   [RFC5681].
-/
/-- 6.1.1: "The RECOMMENDED initial value for the packet reordering threshold
(kPacketThreshold) is 3 ... implementations SHOULD NOT use a packet threshold
less than 3". -/
def PacketThresholdRecommended (kPacketThreshold : Nat) : Prop :=
  3 ≤ kPacketThreshold

/- RFC 9002 §Appendix A.1.1, verbatim:

   packet_number:  The packet number of the sent packet.

   ack_eliciting:  A Boolean that indicates whether a packet is ack-
      eliciting.  If true, it is expected that an acknowledgment will be
      received, though the peer could delay sending the ACK frame
      containing it by up to the max_ack_delay.

   in_flight:  A Boolean that indicates whether the packet counts toward
      bytes in flight.

   sent_bytes:  The number of bytes sent in the packet, not including
      UDP or IP overhead, but including QUIC framing overhead.

   time_sent:  The time the packet was sent.
-/
/-- A sent packet as loss detection reads it. -/
structure SentRecord where
  number : Nat
  timeSent : Rat
  ackEliciting : Bool
  inFlight : Bool
  sentBytes : Nat

/- RFC 9002 §6.1, verbatim:

   A packet is declared lost if it meets all of the following
   conditions:

   *  The packet is unacknowledged, in flight, and was sent prior to an
      acknowledged packet.

   *  The packet was sent kPacketThreshold packets before an
      acknowledged packet (Section 6.1.1), or it was sent long enough in
      the past (Section 6.1.2).
-/
/-- 6.1: "A packet is declared lost if it meets all of the following
conditions: The packet is unacknowledged, in flight, and was sent prior to
an acknowledged packet. The packet was sent kPacketThreshold packets before
an acknowledged packet (Section 6.1.1), or it was sent long enough in the
past (Section 6.1.2)." `largestAcked` is the largest acknowledged packet
number of the space; `threshold` is the time threshold of 6.1.2. -/
def LossCondition (kPacketThreshold : Nat) (threshold now : Rat) (largestAcked : Nat)
    (acked : Bool) (p : SentRecord) : Prop :=
  acked = false ∧ p.inFlight = true ∧ p.number < largestAcked ∧
  (p.number + kPacketThreshold ≤ largestAcked ∨ p.timeSent + threshold ≤ now)

/- RFC 9002 §6.1.2, verbatim:

   Once a later packet within the same packet number space has been
   acknowledged, an endpoint SHOULD declare an earlier packet lost if it
   was sent a threshold amount of time in the past.  To avoid declaring
   packets as lost too early, this time threshold MUST be set to at
   least the local timer granularity, as indicated by the kGranularity
   constant.  The time threshold is:
-/
/-- 6.1.2: "Once a later packet within the same packet number space has been
acknowledged, an endpoint SHOULD declare an earlier packet lost if it was
sent a threshold amount of time in the past." Loss is declared only under
`LossCondition` (6.1); this is the time-threshold SHOULD. -/
def TimeLossRecommended (threshold now : Rat) (largestAcked : Nat) (acked : Bool)
    (p : SentRecord) (declaredLost : Bool) : Prop :=
  acked = false → p.inFlight = true → p.number < largestAcked → p.timeSent + threshold ≤ now →
    declaredLost = true

/- RFC 9002 §6.2.4, verbatim:

   Alternatively, instead of sending an ack-eliciting packet, the sender
   MAY mark any packets still in flight as lost.  Doing so avoids
   sending an additional packet but increases the risk that loss is
   declared too aggressively, resulting in an unnecessary rate reduction
   by the congestion controller.
-/
/-- 6.1: a packet is declared lost only when `LossCondition` holds. 6.2.4
adds the one other way: on PTO expiration "the sender MAY mark any packets
still in flight as lost" (`ptoMarked`). -/
def LossDeclarationOk (kPacketThreshold : Nat) (threshold now : Rat) (largestAcked : Nat)
    (acked ptoMarked : Bool) (p : SentRecord) (declaredLost : Bool) : Prop :=
  declaredLost = true →
    LossCondition kPacketThreshold threshold now largestAcked acked p ∨
    (ptoMarked = true ∧ acked = false ∧ p.inFlight = true)

/- RFC 9002 §6.1.2, verbatim:

   If packets sent prior to the largest acknowledged packet cannot yet
   be declared lost, then a timer SHOULD be set for the remaining time.
-/
/-- 6.1.2: "If packets sent prior to the largest acknowledged packet cannot
yet be declared lost, then a timer SHOULD be set for the remaining time."
The loss timer of the space is at the earliest time a packet sent before the
largest acknowledged one reaches the time threshold. -/
def LossTimerRecommended (threshold : Rat) (largestAcked : Nat) (unacked : List SentRecord)
    (timer : Option Rat) : Prop :=
  (∀ p ∈ unacked, p.number < largestAcked → p.inFlight = true →
    ∃ t, timer = some t ∧ t ≤ p.timeSent + threshold)

/-! ## Probe timeout (RFC 9002 6.2) -/

/- RFC 9002 §6.2.1, verbatim:

   PTO = smoothed_rtt + max(4*rttvar, kGranularity) + max_ack_delay

   When the PTO is armed for Initial or Handshake packet number spaces,
   the max_ack_delay in the PTO period computation is set to 0, since
   the peer is expected to not delay these packets intentionally; see
   Section 13.2.1 of [QUIC-TRANSPORT].

   When a PTO timer expires, the PTO backoff MUST be increased,
   resulting in the PTO period being set to twice its current value.
   The PTO backoff factor is reset when an acknowledgment is received,
   except in the following case.  A server might take longer to respond
   to packets during the handshake than otherwise.  To protect such a
   server from repeated client probes, the PTO backoff is not reset at a
   client that is not yet certain that the server has finished
   validating the client's address.  That is, a client does not reset
   the PTO backoff factor on receiving acknowledgments in Initial
   packets.
-/
/-- 6.2.1: "PTO = smoothed_rtt + max(4*rttvar, kGranularity) +
max_ack_delay"; "When the PTO is armed for Initial or Handshake packet
number spaces, the max_ack_delay in the PTO period computation is set to
0"; "When a PTO timer expires, the PTO backoff MUST be increased, resulting
in the PTO period being set to twice its current value": `ptoCount`
expirations double the period that many times. -/
def ptoPeriod (kGranularity maxAckDelay : Rat) (e : RttEstimator) (space : Space)
    (ptoCount : Nat) : Rat :=
  (e.smoothedRtt + max (4 * e.rttvar) kGranularity +
    (match space with | .appData => maxAckDelay | _ => 0)) * (2 ^ ptoCount : Nat)

/- RFC 9002 §6.2.1, verbatim:

   The PTO period MUST be at least kGranularity to avoid the timer
   expiring immediately.
-/
/-- 6.2.1: "The PTO period MUST be at least kGranularity to avoid the timer
expiring immediately." -/
def PtoPeriodOk (kGranularity period : Rat) : Prop := kGranularity ≤ period

/- RFC 9002 §6.2.1, verbatim:

   When ack-eliciting packets in multiple packet number spaces are in
   flight, the timer MUST be set to the earlier value of the Initial and
   Handshake packet number spaces.

   An endpoint MUST NOT set its PTO timer for the Application Data
   packet number space until the handshake is confirmed.  Doing so
   prevents the endpoint from retransmitting information in packets when
   either the peer does not yet have the keys to process them or the
   endpoint does not yet have the keys to process their acknowledgments.
   For example, this can happen when a client sends 0-RTT packets to the
   server; it does so without knowing whether the server will be able to
   decrypt them.  Similarly, this can happen when a server sends 1-RTT
   packets before confirming that the client has verified the server's
   certificate and can therefore read these 1-RTT packets.

   The PTO timer MUST NOT be set if a timer is set for time threshold
   loss detection; see Section 6.1.2.  A timer that is set for time
   threshold loss detection will expire earlier than the PTO timer in
   most cases and is less likely to spuriously retransmit data.
-/
/- RFC 9002 §6.2.2.1, verbatim:

   Until the server has validated the client's address on the path, the
   amount of data it can send is limited to three times the amount of
   data received, as specified in Section 8.1 of [QUIC-TRANSPORT].  If
   no additional data can be sent, the server's PTO timer MUST NOT be
   armed until datagrams have been received from the client because
   packets sent on PTO count against the anti-amplification limit.

   Since the server could be blocked until more datagrams are received
   from the client, it is the client's responsibility to send packets to
   unblock the server until it is certain that the server has finished
   its address validation (see Section 8 of [QUIC-TRANSPORT]).  That is,
   the client MUST set the PTO timer if the client has not received an
   acknowledgment for any of its Handshake packets and the handshake is
   not confirmed (see Section 4.1.2 of [QUIC-TLS]), even if there are no
   packets in flight.  When the PTO fires, the client MUST send a
   Handshake packet if it has Handshake keys, otherwise it MUST send an
   Initial packet in a UDP datagram with a payload of at least 1200
   bytes.
-/
/-- The state the PTO timer rules of 6.2.1 and 6.2.2.1 read. -/
structure PtoState where
  /-- Time of the last ack-eliciting packet sent in each space. -/
  lastAckElicitingSent : Space → Option Rat
  /-- Ack-eliciting packets are in flight in each space. -/
  ackElicitingInFlight : Space → Bool
  confirmed : Bool
  /-- A time-threshold loss timer is set (6.1.2). -/
  lossTimerSet : Bool
  /-- 6.2.2.1: at a server, the anti-amplification limit lets no more data
  be sent. -/
  amplificationBlocked : Bool
  /-- 6.2.2.1: at a client, it has received an acknowledgment for one of its
  Handshake packets. -/
  handshakeAcked : Bool
  role : Role

/- RFC 9002 §6.2.1, verbatim:

   When ack-eliciting packets in multiple packet number spaces are in
   flight, the timer MUST be set to the earlier value of the Initial and
   Handshake packet number spaces.

   An endpoint MUST NOT set its PTO timer for the Application Data
   packet number space until the handshake is confirmed.  Doing so
   prevents the endpoint from retransmitting information in packets when
   either the peer does not yet have the keys to process them or the
   endpoint does not yet have the keys to process their acknowledgments.
   For example, this can happen when a client sends 0-RTT packets to the
   server; it does so without knowing whether the server will be able to
   decrypt them.  Similarly, this can happen when a server sends 1-RTT
   packets before confirming that the client has verified the server's
   certificate and can therefore read these 1-RTT packets.

   The PTO timer MUST NOT be set if a timer is set for time threshold
   loss detection; see Section 6.1.2.  A timer that is set for time
   threshold loss detection will expire earlier than the PTO timer in
   most cases and is less likely to spuriously retransmit data.
-/
/- RFC 9002 §6.2.2.1, verbatim:

   Until the server has validated the client's address on the path, the
   amount of data it can send is limited to three times the amount of
   data received, as specified in Section 8.1 of [QUIC-TRANSPORT].  If
   no additional data can be sent, the server's PTO timer MUST NOT be
   armed until datagrams have been received from the client because
   packets sent on PTO count against the anti-amplification limit.

   Since the server could be blocked until more datagrams are received
   from the client, it is the client's responsibility to send packets to
   unblock the server until it is certain that the server has finished
   its address validation (see Section 8 of [QUIC-TRANSPORT]).  That is,
   the client MUST set the PTO timer if the client has not received an
   acknowledgment for any of its Handshake packets and the handshake is
   not confirmed (see Section 4.1.2 of [QUIC-TLS]), even if there are no
   packets in flight.  When the PTO fires, the client MUST send a
   Handshake packet if it has Handshake keys, otherwise it MUST send an
   Initial packet in a UDP datagram with a payload of at least 1200
   bytes.
-/
/-- 6.2.1 and 6.2.2.1: when the PTO timer may be set, and for which space.
* "The PTO timer MUST NOT be set if a timer is set for time threshold loss
  detection".
* "An endpoint MUST NOT set its PTO timer for the Application Data packet
  number space until the handshake is confirmed."
* "When ack-eliciting packets in multiple packet number spaces are in
  flight, the timer MUST be set to the earlier value of the Initial and
  Handshake packet number spaces."
* 6.2.2.1: "If no additional data can be sent, the server's PTO timer MUST
  NOT be armed until datagrams have been received from the client".
* 6.2.2.1: "the client MUST set the PTO timer if the client has not received
  an acknowledgment for any of its Handshake packets and the handshake is
  not confirmed ..., even if there are no packets in flight."
`timer` is the armed PTO timer: its space and expiry; `period space` is the
space's PTO period. -/
def PtoTimerOk (s : PtoState) (period : Space → Rat) (timer : Option (Space × Rat)) : Prop :=
  (s.lossTimerSet = true → timer = none) ∧
  (∀ t, timer = some (.appData, t) → s.confirmed = true) ∧
  (s.role = .server → s.amplificationBlocked = true → timer = none) ∧
  (s.lossTimerSet = false → s.role = .client → s.handshakeAcked = false →
    s.confirmed = false → timer.isSome) ∧
  (∀ sp t, timer = some (sp, t) → s.ackElicitingInFlight sp = true →
    ∀ sp', (sp' = .initial ∨ sp' = .handshake) → s.ackElicitingInFlight sp' = true →
      ∀ last, s.lastAckElicitingSent sp' = some last → t ≤ last + period sp')

/- RFC 9002 §6.2.1, verbatim:

   When a PTO timer expires, the PTO backoff MUST be increased,
   resulting in the PTO period being set to twice its current value.
   The PTO backoff factor is reset when an acknowledgment is received,
   except in the following case.  A server might take longer to respond
   to packets during the handshake than otherwise.  To protect such a
   server from repeated client probes, the PTO backoff is not reset at a
   client that is not yet certain that the server has finished
   validating the client's address.  That is, a client does not reset
   the PTO backoff factor on receiving acknowledgments in Initial
   packets.
-/
/-- 6.2.1: "When a PTO timer expires, the PTO backoff MUST be increased ...
The PTO backoff factor is reset when an acknowledgment is received, except
in the following case. ... the PTO backoff is not reset at a client that is
not yet certain that the server has finished validating the client's
address. That is, a client does not reset the PTO backoff factor on
receiving acknowledgments in Initial packets." -/
inductive PtoCountStep (role : Role) (peerCompletedValidation : Bool) : Nat → Nat → Prop
  | expire {n} : PtoCountStep role peerCompletedValidation n (n + 1)
  | ackReset {n} : (role = .server ∨ peerCompletedValidation = true) →
      PtoCountStep role peerCompletedValidation n 0
  | ackKeep {n} : role = .client → peerCompletedValidation = false →
      PtoCountStep role peerCompletedValidation n n

/- RFC 9002 §6.2.1, verbatim:

   A sender SHOULD restart its PTO timer every time an ack-eliciting
   packet is sent or acknowledged, or when Initial or Handshake keys are
   discarded (Section 4.9 of [QUIC-TLS]).  This ensures the PTO is
   always set based on the latest estimate of the RTT and for the
   correct packet across packet number spaces.
-/
/- RFC 9002 §6.2.2, verbatim:

   When the Initial keys and Handshake keys are discarded (see
   Section 6.4), any Initial packets and Handshake packets can no longer
   be acknowledged, so they are removed from bytes in flight.  When
   Initial or Handshake keys are discarded, the PTO and loss detection
   timers MUST be reset, because discarding keys indicates forward
   progress and the loss detection timer might have been set for a now-
   discarded packet number space.
-/
/-- 6.2.1: "A sender SHOULD restart its PTO timer every time an ack-eliciting
packet is sent or acknowledged, or when Initial or Handshake keys are
discarded". 6.2.2: "When Initial or Handshake keys are discarded, the PTO and
loss detection timers MUST be reset". The events that restart the timer. -/
inductive PtoRestart
  | ackElicitingSent
  | ackElicitingAcked
  | keysDiscarded

/- RFC 9002 §Appendix A.8, verbatim:

   GetPtoTimeAndSpace():
     duration = (smoothed_rtt + max(4 * rttvar, kGranularity))
         * (2 ^ pto_count)
     // Anti-deadlock PTO starts from the current time
     if (no ack-eliciting packets in flight):
       assert(!PeerCompletedAddressValidation())
       if (has handshake keys):
         return (now() + duration), Handshake
       else:
         return (now() + duration), Initial
     pto_timeout = infinite
     pto_space = Initial
     for space in [ Initial, Handshake, ApplicationData ]:
       if (no ack-eliciting packets in flight in space):
           continue;
       if (space == ApplicationData):
         // Skip Application Data until handshake confirmed.
         if (handshake is not confirmed):
           return pto_timeout, pto_space
         // Include max_ack_delay and backoff for Application Data.
         duration += max_ack_delay * (2 ^ pto_count)

       t = time_of_last_ack_eliciting_packet[space] + duration
       if (t < pto_timeout):
         pto_timeout = t
         pto_space = space
     return pto_timeout, pto_space
-/
/-- RFC 9002 Appendix A.8, `GetPtoTimeAndSpace`: where an armed PTO timer
expires. With ack-eliciting packets in flight in the timer's space, at the
last ack-eliciting packet of that space plus the period; for the client's
anti-deadlock timer with none in flight, "Anti-deadlock PTO starts from the
current time". -/
def PtoTimerValue (s : PtoState) (period : Space → Rat) (now : Rat)
    (timer : Option (Space × Rat)) : Prop :=
  ∀ sp t, timer = some (sp, t) →
    (s.ackElicitingInFlight sp = true ∧ ∃ last, s.lastAckElicitingSent sp = some last ∧
      t = last + period sp) ∨
    (s.ackElicitingInFlight sp = false ∧ t = now + period sp)

/- RFC 9002 §6.2.2, verbatim:

   When the Initial keys and Handshake keys are discarded (see
   Section 6.4), any Initial packets and Handshake packets can no longer
   be acknowledged, so they are removed from bytes in flight.  When
   Initial or Handshake keys are discarded, the PTO and loss detection
   timers MUST be reset, because discarding keys indicates forward
   progress and the loss detection timer might have been set for a now-
   discarded packet number space.
-/
/-- 6.2.2: "When Initial or Handshake keys are discarded, the PTO and loss
detection timers MUST be reset, because discarding keys indicates forward
progress and the loss detection timer might have been set for a now-
discarded packet number space." After the discard the loss timer of the
discarded space is gone and the PTO timer is set again from the state after
the discard (A.8, `SetLossDetectionTimer`). -/
def KeyDiscardTimersOk (discarded : Space) (lossTimerAfter : Space → Option Rat)
    (after : PtoState) (period : Space → Rat) (now : Rat) (timer : Option (Space × Rat)) : Prop :=
  lossTimerAfter discarded = none ∧ after.ackElicitingInFlight discarded = false ∧
  PtoTimerOk after period timer ∧ PtoTimerValue after period now timer

end QuicSpec.Recovery

end
