import Quic.Spec.Recovery

section

namespace QuicSpec.Recovery

open QuicSpec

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
