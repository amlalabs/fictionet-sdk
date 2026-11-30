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

/- RFC 9002 §6.2.1, verbatim:

   A sender SHOULD restart its PTO timer every time an ack-eliciting
   packet is sent or acknowledged, or when Initial or Handshake keys are
   discarded (Section 4.9 of [QUIC-TLS]).  This ensures the PTO is
   always set based on the latest estimate of the RTT and for the
   correct packet across packet number spaces.
-/
/-- 6.2.1: "A sender SHOULD restart its PTO timer every time an ack-eliciting
packet is sent or acknowledged, or when Initial or Handshake keys are
discarded". After a `PtoRestart` event the timer is set again from the
current state. -/
def PtoRestartRecommended (_event : PtoRestart) (s : PtoState) (period : Space → Rat) (now : Rat)
    (timer : Option (Space × Rat)) : Prop :=
  PtoTimerOk s period timer ∧ PtoTimerValue s period now timer

/- RFC 9002 §6.2.4, verbatim:

   When a PTO timer expires, a sender MUST send at least one ack-
   eliciting packet in the packet number space as a probe.  An endpoint
   MAY send up to two full-sized datagrams containing ack-eliciting
   packets to avoid an expensive consecutive PTO expiration due to a
   single lost datagram or to transmit data from multiple packet number
   spaces.  All probe packets sent on a PTO MUST be ack-eliciting.
-/
/-- One packet sent when a PTO timer expired. -/
structure ProbePacket where
  space : Space
  ackEliciting : Bool
  /-- The packet carries data not sent before. -/
  newData : Bool

/- RFC 9002 §6.2.4, verbatim:

   When a PTO timer expires, a sender MUST send at least one ack-
   eliciting packet in the packet number space as a probe.  An endpoint
   MAY send up to two full-sized datagrams containing ack-eliciting
   packets to avoid an expensive consecutive PTO expiration due to a
   single lost datagram or to transmit data from multiple packet number
   spaces.  All probe packets sent on a PTO MUST be ack-eliciting.

   Alternatively, instead of sending an ack-eliciting packet, the sender
   MAY mark any packets still in flight as lost.  Doing so avoids
   sending an additional packet but increases the risk that loss is
   declared too aggressively, resulting in an unnecessary rate reduction
   by the congestion controller.
-/
/-- 6.2.4: "When a PTO timer expires, a sender MUST send at least one
ack-eliciting packet in the packet number space as a probe. ... All probe
packets sent on a PTO MUST be ack-eliciting." The alternative: "instead of
sending an ack-eliciting packet, the sender MAY mark any packets still in
flight as lost" (`markedLost`). -/
def ProbeOk (expired : Space) (probes : List ProbePacket) (markedLost : Bool) : Prop :=
  (∀ p ∈ probes, p.ackEliciting = true) ∧
  ((∃ p ∈ probes, p.space = expired) ∨ markedLost = true)

/- RFC 9002 §6.2.4, verbatim:

   When a PTO timer expires, a sender MUST send at least one ack-
   eliciting packet in the packet number space as a probe.  An endpoint
   MAY send up to two full-sized datagrams containing ack-eliciting
   packets to avoid an expensive consecutive PTO expiration due to a
   single lost datagram or to transmit data from multiple packet number
   spaces.  All probe packets sent on a PTO MUST be ack-eliciting.
-/
/-- 6.2.4: "An endpoint MAY send up to two full-sized datagrams containing
ack-eliciting packets": the probes of one expiration fill at most two
datagrams. -/
def ProbeDatagramsOk (datagrams : Nat) : Prop := datagrams ≤ 2

/- RFC 9002 §6.2.4, verbatim:

   In addition to sending data in the packet number space for which the
   timer expired, the sender SHOULD send ack-eliciting packets from
   other packet number spaces with in-flight data, coalescing packets if
   possible.  This is particularly valuable when the server has both
   Initial and Handshake data in flight or when the client has both
   Handshake and Application Data in flight because the peer might only
   have receive keys for one of the two packet number spaces.

   An endpoint SHOULD include new data in packets that are sent on PTO
   expiration.  Previously sent data MAY be sent if no new data can be
   sent.  Implementations MAY use alternative strategies for determining
   the content of probe packets, including sending new or retransmitted
   data based on the application's priorities.

   It is possible the sender has no new or previously sent data to send.
   As an example, consider the following sequence of events: new
   application data is sent in a STREAM frame, deemed lost, then
   retransmitted in a new packet, and then the original transmission is
   acknowledged.  When there is no data to send, the sender SHOULD send
   a PING or other ack-eliciting frame in a single packet, rearming the
   PTO timer.
-/
/-- 6.2.4, the SHOULDs on what probes carry:
* "In addition to sending data in the packet number space for which the
  timer expired, the sender SHOULD send ack-eliciting packets from other
  packet number spaces with in-flight data, coalescing packets if possible."
  (The coalescing is `CoalescesWhenPossible` in QuicPacketRules.)
* "An endpoint SHOULD include new data in packets that are sent on PTO
  expiration. Previously sent data MAY be sent if no new data can be sent."
* "When there is no data to send, the sender SHOULD send a PING or other
  ack-eliciting frame in a single packet, rearming the PTO timer."
`inFlight sp`: the space has packets in flight; `newDataAvailable`: new data
can be sent. -/
def ProbeRecommended (inFlight : Space → Bool) (newDataAvailable : Bool)
    (probes : List ProbePacket) : Prop :=
  (∀ sp, inFlight sp = true → ∃ p ∈ probes, p.space = sp ∧ p.ackEliciting = true) ∧
  (newDataAvailable = true → ∃ p ∈ probes, p.newData = true)

/-! ## Discarding keys (RFC 9002 6.4) -/

/- RFC 9002 §6.4, verbatim:

   When Initial and Handshake packet protection keys are discarded (see
   Section 4.9 of [QUIC-TLS]), all packets that were sent with those
   keys can no longer be acknowledged because their acknowledgments
   cannot be processed.  The sender MUST discard all recovery state
   associated with those packets and MUST remove them from the count of
   bytes in flight.
-/
/-- 6.4: "When Initial and Handshake packet protection keys are discarded
..., all packets that were sent with those keys can no longer be
acknowledged because their acknowledgments cannot be processed. The sender
MUST discard all recovery state associated with those packets and MUST
remove them from the count of bytes in flight." `sentAfter` is the sent
packet record of the discarded space afterwards. -/
def KeyDiscardOk (bytesInFlightBefore bytesInFlightAfter : Nat) (discardedInFlight : List SentRecord)
    (sentAfter : List SentRecord) : Prop :=
  sentAfter = [] ∧
  bytesInFlightAfter + ((discardedInFlight.filter (·.inFlight)).map (·.sentBytes)).sum =
    bytesInFlightBefore

/-! ## Congestion control (RFC 9002 7) -/

/- RFC 9002 §7.2, verbatim:

   QUIC begins every connection in slow start with the congestion window
   set to an initial value.  Endpoints SHOULD use an initial congestion
   window of ten times the maximum datagram size (max_datagram_size),
   while limiting the window to the larger of 14,720 bytes or twice the
   maximum datagram size.  This follows the analysis and recommendations
   in [RFC6928], increasing the byte limit to account for the smaller
   8-byte overhead of UDP compared to the 20-byte overhead for TCP.
-/
/-- 7.2: "Endpoints SHOULD use an initial congestion window of ten times the
maximum datagram size (max_datagram_size), while limiting the window to the
larger of 14,720 bytes or twice the maximum datagram size." -/
def initialWindow (maxDatagramSize : Nat) : Nat :=
  min (10 * maxDatagramSize) (max 14720 (2 * maxDatagramSize))

/- RFC 9002 §7.2, verbatim:

   The minimum congestion window is the smallest value the congestion
   window can attain in response to loss, an increase in the peer-
   reported ECN-CE count, or persistent congestion.  The RECOMMENDED
   value is 2 * max_datagram_size.
-/
/-- 7.2: "The minimum congestion window is the smallest value the congestion
window can attain in response to loss, an increase in the peer-reported
ECN-CE count, or persistent congestion. The RECOMMENDED value is 2 *
max_datagram_size." -/
def minimumWindowRecommended (maxDatagramSize : Nat) : Nat := 2 * maxDatagramSize

/- RFC 9002 §7, verbatim:

   An endpoint MUST NOT send a packet if it would cause bytes_in_flight
   (see Appendix B.2) to be larger than the congestion window, unless
   the packet is sent on a PTO timer expiration (see Section 6.2) or
   when entering recovery (see Section 7.3.2).
-/
/- RFC 9002 §7.5, verbatim:

   Probe packets MUST NOT be blocked by the congestion controller.  A
   sender MUST however count these packets as being additionally in
   flight, since these packets add network load without establishing
   packet loss.  Note that sending probe packets might cause the
   sender's bytes in flight to exceed the congestion window until an
   acknowledgment is received that establishes loss or delivery of
   packets.
-/
/- RFC 9002 §7.3.2, verbatim:

   Implementations MAY reduce the congestion window immediately upon
   entering a recovery period or use other mechanisms, such as
   Proportional Rate Reduction [PRR], to reduce the congestion window
   more gradually.  If the congestion window is reduced immediately, a
   single packet can be sent prior to reduction.  This speeds up loss
   recovery if the data in the lost packet is retransmitted and is
   similar to TCP as described in Section 5 of [RFC6675].
-/
/- RFC 9002 §7, verbatim:

   Similar to TCP, packets containing only ACK frames do not count
   toward bytes in flight and are not congestion controlled.  Unlike
   TCP, QUIC can detect the loss of these packets and MAY use that
   information to adjust the congestion controller or the rate of ACK-
   only packets being sent, but this document does not describe a
   mechanism for doing so.
-/
/-- 7: "An endpoint MUST NOT send a packet if it would cause bytes_in_flight
(see Appendix B.2) to be larger than the congestion window, unless the
packet is sent on a PTO timer expiration (see Section 6.2) or when entering
recovery (see Section 7.3.2)." 7.5: "Probe packets MUST NOT be blocked by the
congestion controller." 7.3.2: "If the congestion window is reduced
immediately, a single packet can be sent prior to reduction." 7: "packets
containing only ACK frames do not count toward bytes in flight and are not
congestion controlled." -/
inductive SendPermission
  | window
  | probe
  | enteringRecovery
  | ackOnly

/- RFC 9002 §7, verbatim:

   Similar to TCP, packets containing only ACK frames do not count
   toward bytes in flight and are not congestion controlled.  Unlike
   TCP, QUIC can detect the loss of these packets and MAY use that
   information to adjust the congestion controller or the rate of ACK-
   only packets being sent, but this document does not describe a
   mechanism for doing so.

   An endpoint MUST NOT send a packet if it would cause bytes_in_flight
   (see Appendix B.2) to be larger than the congestion window, unless
   the packet is sent on a PTO timer expiration (see Section 6.2) or
   when entering recovery (see Section 7.3.2).
-/
/- RFC 9002 §7.5, verbatim:

   Probe packets MUST NOT be blocked by the congestion controller.  A
   sender MUST however count these packets as being additionally in
   flight, since these packets add network load without establishing
   packet loss.  Note that sending probe packets might cause the
   sender's bytes in flight to exceed the congestion window until an
   acknowledgment is received that establishes loss or delivery of
   packets.
-/
def CongestionSendOk (bytesInFlight congestionWindow packetBytes : Nat) : SendPermission → Prop
  | .window => bytesInFlight + packetBytes ≤ congestionWindow
  | .probe => True
  | .enteringRecovery => True
  | .ackOnly => True

/- RFC 9002 §7.5, verbatim:

   Probe packets MUST NOT be blocked by the congestion controller.  A
   sender MUST however count these packets as being additionally in
   flight, since these packets add network load without establishing
   packet loss.  Note that sending probe packets might cause the
   sender's bytes in flight to exceed the congestion window until an
   acknowledgment is received that establishes loss or delivery of
   packets.
-/
/-- 7.5: "A sender MUST however count these packets as being additionally in
flight, since these packets add network load without establishing packet
loss." A probe adds its bytes to bytes in flight like any in-flight
packet. -/
def ProbeCountedOk (bytesInFlightBefore probeBytes bytesInFlightAfter : Nat) : Prop :=
  bytesInFlightAfter = bytesInFlightBefore + probeBytes

/- RFC 9002 §7.3.1, verbatim:

   A NewReno sender is in slow start any time the congestion window is
   below the slow start threshold.  A sender begins in slow start
   because the slow start threshold is initialized to an infinite value.
-/
/-- The NewReno controller of section 7.3: the congestion window, the slow
start threshold ("initialized to an infinite value", 7.3.1: `none`), and the
start of the current recovery period (B.2: `congestion_recovery_start_time`;
`none` when not in recovery). -/
structure Controller where
  congestionWindow : Nat
  ssthresh : Option Nat
  recoveryStart : Option Rat

/- RFC 9002 §7.2, verbatim:

   QUIC begins every connection in slow start with the congestion window
   set to an initial value.  Endpoints SHOULD use an initial congestion
   window of ten times the maximum datagram size (max_datagram_size),
   while limiting the window to the larger of 14,720 bytes or twice the
   maximum datagram size.  This follows the analysis and recommendations
   in [RFC6928], increasing the byte limit to account for the smaller
   8-byte overhead of UDP compared to the 20-byte overhead for TCP.
-/
/- RFC 9002 §7.3.1, verbatim:

   A NewReno sender is in slow start any time the congestion window is
   below the slow start threshold.  A sender begins in slow start
   because the slow start threshold is initialized to an infinite value.
-/
/-- 7.3.1: "QUIC begins every connection in slow start with the congestion
window set to an initial value" (7.2); "A sender begins in slow start because
the slow start threshold is initialized to an infinite value." -/
def Controller.initial (window : Nat) : Controller :=
  { congestionWindow := window, ssthresh := none, recoveryStart := none }

/- RFC 9002 §7.3.2, verbatim:

   A recovery period ends and the sender enters congestion avoidance
   when a packet sent during the recovery period is acknowledged.  This
   is slightly different from TCP's definition of recovery, which ends
   when the lost segment that started recovery is acknowledged
   [RFC5681].
-/
/-- B.5: `InCongestionRecovery(sent_time): return sent_time <=
congestion_recovery_start_time`. 7.3.2: "A recovery period ends and the
sender enters congestion avoidance when a packet sent during the recovery
period is acknowledged." -/
def Controller.InRecovery (c : Controller) (timeSent : Rat) : Prop :=
  ∃ start, c.recoveryStart = some start ∧ timeSent ≤ start

/- RFC 9002 §7.3.1, verbatim:

   A NewReno sender is in slow start any time the congestion window is
   below the slow start threshold.  A sender begins in slow start
   because the slow start threshold is initialized to an infinite value.
-/
/-- 7.3.1: "A NewReno sender is in slow start any time the congestion window
is below the slow start threshold." -/
def Controller.SlowStart (c : Controller) : Prop :=
  match c.ssthresh with
  | none => True
  | some t => c.congestionWindow < t

/- RFC 9002 §7.3.2, verbatim:

   On entering a recovery period, a sender MUST set the slow start
   threshold to half the value of the congestion window when loss is
   detected.  The congestion window MUST be set to the reduced value of
   the slow start threshold before exiting the recovery period.

   A recovery period ends and the sender enters congestion avoidance
   when a packet sent during the recovery period is acknowledged.
-/
/-- 7.3.2: the acknowledgment of a packet sent at `timeSent` ends the
current recovery period: a recovery period began (B.2:
`congestion_recovery_start_time`) and the packet was sent after it began. -/
def Controller.EndsRecovery (c : Controller) (timeSent : Rat) : Prop :=
  ∃ start, c.recoveryStart = some start ∧ start < timeSent

/- RFC 9002 §7.3.1, verbatim:

   The sender MUST exit slow start and enter a recovery period when a
   packet is lost or when the ECN-CE count reported by its peer
   increases.
-/
/- RFC 9002 §7.3.2, verbatim:

   A NewReno sender enters a recovery period when it detects the loss of
   a packet or when the ECN-CE count reported by its peer increases.  A
   sender that is already in a recovery period stays in it and does not
   reenter it.
-/
/- RFC 9002 §7.6.1, verbatim:

   The persistent congestion duration is computed as follows:

   (smoothed_rtt + max(4*rttvar, kGranularity) + max_ack_delay) *
       kPersistentCongestionThreshold

   The RECOMMENDED value for kPersistentCongestionThreshold is 3, which
   results in behavior that is approximately equivalent to a TCP sender
   declaring an RTO after two TLPs.
-/
/-- 7.6.1: "The persistent congestion duration is computed as follows:
(smoothed_rtt + max(4*rttvar, kGranularity) + max_ack_delay) *
kPersistentCongestionThreshold". "The RECOMMENDED value for
kPersistentCongestionThreshold is 3". -/
def persistentCongestionDuration (kGranularity maxAckDelay : Rat) (e : RttEstimator)
    (kPersistentCongestionThreshold : Rat) : Rat :=
  (e.smoothedRtt + max (4 * e.rttvar) kGranularity + maxAckDelay) * kPersistentCongestionThreshold

/- RFC 9002 §7.6.2, verbatim:

   A sender establishes persistent congestion after the receipt of an
   acknowledgment if two packets that are ack-eliciting are declared
   lost, and:

   *  across all packet number spaces, none of the packets sent between
      the send times of these two packets are acknowledged;

   *  the duration between the send times of these two packets exceeds
      the persistent congestion duration (Section 7.6.1); and

   *  a prior RTT sample existed when these two packets were sent.

   These two packets MUST be ack-eliciting, since a receiver is required
   to acknowledge only ack-eliciting packets within its maximum
   acknowledgment delay; see Section 13.2 of [QUIC-TRANSPORT].

   The persistent congestion period SHOULD NOT start until there is at
   least one RTT sample.  Before the first RTT sample, a sender arms its
   PTO timer based on the initial RTT (Section 6.2.2), which could be
   substantially larger than the actual RTT.  Requiring a prior RTT
   sample prevents a sender from establishing persistent congestion with
   potentially too few probes.
-/
/-- 7.6.2: "A sender establishes persistent congestion after the receipt of
an acknowledgment if two packets that are ack-eliciting are declared lost,
and: across all packet number spaces, none of the packets sent between the
send times of these two packets are acknowledged; the duration between the
send times of these two packets exceeds the persistent congestion duration
(Section 7.6.1); and a prior RTT sample existed when these two packets were
sent." `firstRttSample` is the time of the first RTT sample; `ackedTimes`
the send times of every acknowledged packet, across all spaces. -/
def PersistentCongestion (duration : Rat) (firstRttSample : Option Rat)
    (ackedTimes : List Rat) (first last : SentRecord) : Prop :=
  first.ackEliciting = true ∧ last.ackEliciting = true ∧
  (∀ t ∈ ackedTimes, ¬ (first.timeSent ≤ t ∧ t ≤ last.timeSent)) ∧
  duration < last.timeSent - first.timeSent ∧
  ∃ s, firstRttSample = some s ∧ s < first.timeSent

/-- 7.6.2: persistent congestion is established on the receipt of an
acknowledgment when two of the packets `lost` that it declared lost meet
`PersistentCongestion`. -/
def PersistentCongestionIn (duration : Rat) (firstRttSample : Option Rat)
    (ackedTimes : List Rat) (lost : List SentRecord) : Prop :=
  ∃ first ∈ lost, ∃ last ∈ lost, PersistentCongestion duration firstRttSample ackedTimes first last

/- RFC 9002 §7.1, verbatim:

   If a path has been validated to support Explicit Congestion
   Notification (ECN) [RFC3168] [RFC8311], QUIC treats a Congestion
   Experienced (CE) codepoint in the IP header as a signal of
   congestion.  This document specifies an endpoint's response when the
   peer-reported ECN-CE count increases; see Section 13.4.2 of
   [QUIC-TRANSPORT].
-/
/-- What reaches the controller. -/
inductive CongestionEvent
  /-- An in-flight packet sent at `timeSent`, of `bytes` bytes, was
  acknowledged. `limited`: B.5, "IsAppOrFlowControlLimited()". -/
  | acked (timeSent : Rat) (bytes : Nat) (limited : Bool)
  /-- 7.3.1: "a packet is lost", the latest-sent lost in-flight packet sent
  at `timeSent` (B.8: `sent_time_of_last_loss`). -/
  | lost (timeSent : Rat)
  /-- 7.1 and 7.3.1: "the ECN-CE count reported by its peer increases", in
  an acknowledgment of a packet sent at `timeSent`, on a path "validated to
  support Explicit Congestion Notification (ECN)". -/
  | ecnCe (timeSent : Rat) (pathEcnValidated : Bool)
  /-- 7.6.2: persistent congestion was declared on the receipt of an
  acknowledgment that declared the packets `lost` lost. `duration` is the
  persistent congestion duration (7.6.1), `firstRttSample` the time of the
  first RTT sample, `ackedTimes` the send times of every acknowledged packet
  across all packet number spaces. -/
  | persistentCongestion (duration : Rat) (firstRttSample : Option Rat)
      (ackedTimes : List Rat) (lost : List SentRecord)

/- RFC 9002 §7.3.1, verbatim:

   While a sender is in slow start, the congestion window increases by
   the number of bytes acknowledged when each acknowledgment is
   processed.  This results in exponential growth of the congestion
   window.
-/
/- RFC 9002 §Appendix B.5, verbatim:

   OnPacketAcked(acked_packet):
     if (!acked_packet.in_flight):
       return;
     // Remove from bytes_in_flight.
     bytes_in_flight -= acked_packet.sent_bytes
     // Do not increase congestion_window if application
     // limited or flow control limited.
     if (IsAppOrFlowControlLimited())
       return
     // Do not increase congestion window in recovery period.
     if (InCongestionRecovery(acked_packet.time_sent)):
       return
     if (congestion_window < ssthresh):
       // Slow start.
       congestion_window += acked_packet.sent_bytes
     else:
       // Congestion avoidance.
       congestion_window +=
         max_datagram_size * acked_packet.sent_bytes
         / congestion_window
-/
/- RFC 9002 §7.3.3, verbatim:

   A sender in congestion avoidance uses an Additive Increase
   Multiplicative Decrease (AIMD) approach that MUST limit the increase
   to the congestion window to at most one maximum datagram size for
   each congestion window that is acknowledged.
-/
/- RFC 9002 §7.3.2, verbatim:

   On entering a recovery period, a sender MUST set the slow start
   threshold to half the value of the congestion window when loss is
   detected.  The congestion window MUST be set to the reduced value of
   the slow start threshold before exiting the recovery period.

   Implementations MAY reduce the congestion window immediately upon
   entering a recovery period or use other mechanisms, such as
   Proportional Rate Reduction [PRR], to reduce the congestion window
   more gradually.  If the congestion window is reduced immediately, a
   single packet can be sent prior to reduction.  This speeds up loss
   recovery if the data in the lost packet is retransmitted and is
   similar to TCP as described in Section 5 of [RFC6675].

   The recovery period aims to limit congestion window reduction to once
   per round trip.  Therefore, during a recovery period, the congestion
   window does not change in response to new losses or increases in the
   ECN-CE count.

   A recovery period ends and the sender enters congestion avoidance
   when a packet sent during the recovery period is acknowledged.  This
   is slightly different from TCP's definition of recovery, which ends
   when the lost segment that started recovery is acknowledged
   [RFC5681].
-/
/- RFC 9002 §7.3.1, verbatim:

   The sender MUST exit slow start and enter a recovery period when a
   packet is lost or when the ECN-CE count reported by its peer
   increases.
-/
/- RFC 9002 §7.3.2, verbatim:

   A NewReno sender enters a recovery period when it detects the loss of
   a packet or when the ECN-CE count reported by its peer increases.  A
   sender that is already in a recovery period stays in it and does not
   reenter it.
-/
/- RFC 9002 §7.1, verbatim:

   If a path has been validated to support Explicit Congestion
   Notification (ECN) [RFC3168] [RFC8311], QUIC treats a Congestion
   Experienced (CE) codepoint in the IP header as a signal of
   congestion.  This document specifies an endpoint's response when the
   peer-reported ECN-CE count increases; see Section 13.4.2 of
   [QUIC-TRANSPORT].
-/
/- RFC 9002 §7.6.2, verbatim:

   When persistent congestion is declared, the sender's congestion
   window MUST be reduced to the minimum congestion window
   (kMinimumWindow), similar to a TCP sender's response on an RTO
   [RFC5681].
-/
/- RFC 9002 §7.3.1, verbatim:

   A NewReno sender is in slow start any time the congestion window is
   below the slow start threshold.  A sender begins in slow start
   because the slow start threshold is initialized to an infinite value.

   A sender reenters slow start any time the congestion window is less
   than the slow start threshold, which only occurs after persistent
   congestion is declared.
-/
/- RFC 9002 §7.3.3, verbatim:

   A NewReno sender is in congestion avoidance any time the congestion
   window is at or above the slow start threshold and not in a recovery
   period.

   The sender exits congestion avoidance and enters a recovery period
   when a packet is lost or when the ECN-CE count reported by its peer
   increases.
-/
/- RFC 9002 §Appendix B.5, verbatim:

   InCongestionRecovery(sent_time):
     return sent_time <= congestion_recovery_start_time
-/
/- RFC 9002 §Appendix B.6, verbatim:

   This is invoked from ProcessECN and OnPacketsLost when a new
   congestion event is detected.  If not already in recovery, this
   starts a recovery period and reduces the slow start threshold and
   congestion window immediately.

   OnCongestionEvent(sent_time):
     // No reaction if already in a recovery period.
     if (InCongestionRecovery(sent_time)):
       return

     // Enter recovery period.
     congestion_recovery_start_time = now()
     ssthresh = congestion_window * kLossReductionFactor
     congestion_window = max(ssthresh, kMinimumWindow)
     // A packet can be sent to speed up loss recovery.
     MaybeSendOnePacket()
-/
/- RFC 9002 §Appendix B.8, verbatim:

   This is invoked when DetectAndRemoveLostPackets deems packets lost.

   OnPacketsLost(lost_packets):
     sent_time_of_last_loss = 0
     // Remove lost packets from bytes_in_flight.
     for lost_packet in lost_packets:
       if lost_packet.in_flight:
         bytes_in_flight -= lost_packet.sent_bytes
         sent_time_of_last_loss =
           max(sent_time_of_last_loss, lost_packet.time_sent)
     // Congestion event if in-flight packets were lost
     if (sent_time_of_last_loss != 0):
       OnCongestionEvent(sent_time_of_last_loss)

     // Reset the congestion window if the loss of these
     // packets indicates persistent congestion.
     // Only consider packets sent after getting an RTT sample.
     if (first_rtt_sample == 0):
       return
     pc_lost = []
     for lost in lost_packets:
       if lost.time_sent > first_rtt_sample:
         pc_lost.insert(lost)
     if (InPersistentCongestion(pc_lost)):
       congestion_window = kMinimumWindow
       congestion_recovery_start_time = 0
-/
/-- Section 7.3 and 7.6.2: the transitions of the NewReno controller.
`now` is the time of the event; `mds` the maximum datagram size; `minWindow`
the minimum congestion window (7.2).
* 7.3.1: "While a sender is in slow start, the congestion window increases
  by the number of bytes acknowledged when each acknowledgment is
  processed." B.5: no increase for an application- or flow-control-limited
  sender (B.5, `OnPacketAcked`: "Do not increase congestion_window if
  application" / "limited or flow control limited.").
* 7.3.3: "A sender in congestion avoidance uses an Additive Increase
  Multiplicative Decrease (AIMD) approach that MUST limit the increase to the
  congestion window to at most one maximum datagram size for each congestion
  window that is acknowledged": the window grows by at most
  `mds * bytes / congestion_window` (B.5).
* 7.3.2: "during a recovery period, the congestion window does not change
  in response to new losses or increases in the ECN-CE count", and B.5: "Do
  not increase congestion window in recovery period". Under the MAY of 7.3.2
  ("use other mechanisms, such as Proportional Rate Reduction [PRR], to
  reduce the congestion window more gradually") the window may shrink
  toward the slow start threshold during recovery.
* 7.3.2: "A recovery period ends and the sender enters congestion avoidance
  when a packet sent during the recovery period is acknowledged." "The
  congestion window MUST be set to the reduced value of the slow start
  threshold before exiting the recovery period", never below the minimum
  window (7.2; B.6: `congestion_window = max(ssthresh, kMinimumWindow)`).
  An acknowledgment that ends the recovery period (`EndsRecovery`) therefore
  takes `exitRecovery` and no other step, limited or not.
* 7.3.1: "The sender MUST exit slow start and enter a recovery period when a
  packet is lost or when the ECN-CE count reported by its peer increases."
  7.3.2: "A sender that is already in a recovery period stays in it and does
  not reenter it." "On entering a recovery period, a sender MUST set the slow
  start threshold to half the value of the congestion window when loss is
  detected." "Implementations MAY reduce the congestion window immediately
  upon entering a recovery period or use other mechanisms".
* 7.1: "If a path has been validated to support Explicit Congestion
  Notification (ECN) ..., QUIC treats a Congestion Experienced (CE) codepoint
  in the IP header as a signal of congestion."
* 7.6.2: "When persistent congestion is declared, the sender's congestion
  window MUST be reduced to the minimum congestion window (kMinimumWindow),
  similar to a TCP sender's response on an RTO [RFC5681]." Persistent
  congestion is declared only when it is established
  (`PersistentCongestionIn`). B.8: `congestion_recovery_start_time
  = 0`. RFC 9002 7.3.1: "A sender reenters slow start any time the congestion window
  is less than the slow start threshold, which only occurs after persistent
  congestion is declared." -/
inductive ControllerStep (mds minWindow : Nat) (now : Rat) :
    Controller → CongestionEvent → Controller → Prop
  | ackSlowStart {c t b} (notRecovery : ¬ c.InRecovery t) (notEnding : ¬ c.EndsRecovery t)
      (ss : c.SlowStart) :
      ControllerStep mds minWindow now c (.acked t b false)
        { c with congestionWindow := c.congestionWindow + b }
  | ackAvoidance {c t b w} (notRecovery : ¬ c.InRecovery t) (notEnding : ¬ c.EndsRecovery t)
      (avoid : ¬ c.SlowStart)
      (grow : c.congestionWindow ≤ w)
      (bound : (w - c.congestionWindow) * c.congestionWindow ≤ mds * b) :
      ControllerStep mds minWindow now c (.acked t b false) { c with congestionWindow := w }
  | ackLimited {c t b} (notEnding : ¬ c.EndsRecovery t) :
      ControllerStep mds minWindow now c (.acked t b true) c
  | ackInRecovery {c t b limited w} (inRecovery : c.InRecovery t)
      (floor : max (c.ssthresh.getD c.congestionWindow) minWindow ≤ w)
      (shrink : w ≤ c.congestionWindow) :
      ControllerStep mds minWindow now c (.acked t b limited) { c with congestionWindow := w }
  | exitRecovery {c t b limited start} (began : c.recoveryStart = some start)
      (after : start < t) :
      ControllerStep mds minWindow now c (.acked t b limited)
        { c with congestionWindow := max (c.ssthresh.getD c.congestionWindow) minWindow,
                 recoveryStart := none }
  | lossInRecovery {c t} (inRecovery : c.InRecovery t) :
      ControllerStep mds minWindow now c (.lost t) c
  | enterRecovery {c t w} (notRecovery : ¬ c.InRecovery t)
      (floor : max (c.congestionWindow / 2) minWindow ≤ w) (shrink : w ≤ max c.congestionWindow minWindow) :
      ControllerStep mds minWindow now c (.lost t)
        { congestionWindow := w, ssthresh := some (c.congestionWindow / 2), recoveryStart := some now }
  | ecnInRecovery {c t} (inRecovery : c.InRecovery t) :
      ControllerStep mds minWindow now c (.ecnCe t true) c
  | ecnEnterRecovery {c t w} (notRecovery : ¬ c.InRecovery t)
      (floor : max (c.congestionWindow / 2) minWindow ≤ w) (shrink : w ≤ max c.congestionWindow minWindow) :
      ControllerStep mds minWindow now c (.ecnCe t true)
        { congestionWindow := w, ssthresh := some (c.congestionWindow / 2), recoveryStart := some now }
  | ecnUnvalidated {c t} :
      ControllerStep mds minWindow now c (.ecnCe t false) c
  | persistent {c duration firstRttSample ackedTimes lost}
      (established : PersistentCongestionIn duration firstRttSample ackedTimes lost) :
      ControllerStep mds minWindow now c
        (.persistentCongestion duration firstRttSample ackedTimes lost)
        { c with congestionWindow := minWindow, recoveryStart := none }

/- RFC 9002 §7.6.2, verbatim:

   A sender establishes persistent congestion after the receipt of an
   acknowledgment if two packets that are ack-eliciting are declared
   lost, and:

   *  across all packet number spaces, none of the packets sent between
      the send times of these two packets are acknowledged;

   *  the duration between the send times of these two packets exceeds
      the persistent congestion duration (Section 7.6.1); and

   *  a prior RTT sample existed when these two packets were sent.
-/
/- RFC 9002 §7.6.2, verbatim:

   When persistent congestion is declared, the sender's congestion
   window MUST be reduced to the minimum congestion window
   (kMinimumWindow), similar to a TCP sender's response on an RTO
   [RFC5681].
-/
/-- 7.6.2: when the acknowledgment that declared the packets `lost` lost
establishes persistent congestion, with the persistent congestion duration
of 7.6.1 computed from the RTT estimator `e` and
`kPersistentCongestionThreshold`, the congestion window after the sender
processes it is the minimum congestion window. `after` is the controller once
the acknowledgment is processed. -/
def PersistentCongestionResponseOk (minWindow : Nat) (kGranularity maxAckDelay : Rat)
    (e : RttEstimator) (kPersistentCongestionThreshold : Rat) (firstRttSample : Option Rat)
    (ackedTimes : List Rat) (lost : List SentRecord) (after : Controller) : Prop :=
  PersistentCongestionIn
      (persistentCongestionDuration kGranularity maxAckDelay e kPersistentCongestionThreshold)
      firstRttSample ackedTimes lost →
    after.congestionWindow = minWindow

/- RFC 9002 §7, verbatim:

   This document specifies a sender-side congestion controller for QUIC
   similar to TCP NewReno [RFC6582].

   If a sender uses a different controller than that specified in this
   document, the chosen controller MUST conform to the congestion
   control guidelines specified in Section 3.1 of [RFC8085].
-/
/- RFC 9000 §13.3, verbatim:

   Upon detecting losses, a sender MUST take appropriate congestion
   control action.  The details of loss detection and congestion control
   are described in [QUIC-RECOVERY].
-/
/-- 7: "This document specifies a sender-side congestion controller for QUIC
similar to TCP NewReno"; "If a sender uses a different controller than that
specified in this document, the chosen controller MUST conform to the
congestion control guidelines specified in Section 3.1 of [RFC8085]."
The sender's controller has states `σ`; `step now s e t` is its transition
on the event `e` at time `now`. It uses the controller of this document when,
read through `view`, every transition it takes is one of `ControllerStep`
(`UsesNewReno`). `conformsRfc8085` is the conformance of another controller
to RFC 8085 section 3.1, which no package of `rfc/` states. RFC 9000 13.3: "Upon
detecting losses, a sender MUST take appropriate congestion control action." -/
def UsesNewReno {σ : Type} (mds minWindow : Nat) (step : Rat → σ → CongestionEvent → σ → Prop)
    (view : σ → Controller) : Prop :=
  ∀ now s e t, step now s e t → ControllerStep mds minWindow now (view s) e (view t)

def ControllerChoiceOk {σ : Type} (mds minWindow : Nat)
    (step : Rat → σ → CongestionEvent → σ → Prop) (view : σ → Controller)
    (conformsRfc8085 : Prop) : Prop :=
  UsesNewReno mds minWindow step view ∨ conformsRfc8085

/- RFC 9002 §7.7, verbatim:

   Sending multiple packets into the network without any delay between
   them creates a packet burst that might cause short-term congestion
   and losses.  Senders MUST either use pacing or limit such bursts.
   Senders SHOULD limit bursts to the initial congestion window; see
   Section 7.2.  A sender with knowledge that the network path to the
   receiver can absorb larger bursts MAY use a higher limit.
-/
/-- 7.7: "Senders MUST either use pacing or limit such bursts. Senders
SHOULD limit bursts to the initial congestion window". `paced`: the sender
paces its in-flight packets; `burst` the bytes it sends without delay. -/
def BurstOk (paced : Bool) (initialCongestionWindow burst : Nat) : Prop :=
  paced = true ∨ burst ≤ initialCongestionWindow

/- RFC 9002 §7.7, verbatim:

   A sender SHOULD pace sending of all in-flight packets based on input
   from the congestion controller.
-/
/-- 7.7: "A sender SHOULD pace sending of all in-flight packets based on
input from the congestion controller." -/
def PacingRecommended (paced : Bool) : Prop := paced = true

end QuicSpec.Recovery

end
