import Quic.Spec.Connection.Part1

section

namespace QuicSpec.Connection

open QuicSpec

/- RFC 9000 §10.2, verbatim:

   After sending a CONNECTION_CLOSE frame, an endpoint immediately
   enters the closing state; see Section 10.2.1.  After receiving a
   CONNECTION_CLOSE frame, endpoints enter the draining state; see
   Section 10.2.2.
-/
/- RFC 9000 §10.2.2, verbatim:

   An endpoint MAY enter the draining state from the closing state if it
   receives a CONNECTION_CLOSE frame, which indicates that the peer is
   also closing or draining.  In this case, the draining state ends when
   the closing state would have ended.  In other words, the endpoint
   uses the same end time but ceases transmission of any packets on this
   connection.
-/
/- RFC 9000 §10.2, verbatim:

   Once its closing or draining state ends, an endpoint SHOULD discard
   all connection state.  The endpoint MAY send a Stateless Reset in
   response to any further incoming packets belonging to this
   connection.
-/
/- RFC 9000 §10.3.1, verbatim:

   If the last 16 bytes of the datagram are identical in value to a
   stateless reset token, the endpoint MUST enter the draining period
   and not send any further packets on this connection.
-/
/-- What moves a connection between the states of 10.2. -/
inductive CloseEvent
  /-- The endpoint sent a packet carrying `frames`. -/
  | sent (frames : List Frame)
  /-- The endpoint received and processed a packet carrying `frames`. -/
  | received (frames : List Frame)
  /-- 10.3.1: a datagram whose last 16 bytes are identical in value to a
  stateless reset token arrived. -/
  | statelessReset
  /-- 10.1: the idle timer is read at time `now`; `period` is the idle
  timeout and `lastRestart` the last time the idle timer was restarted. -/
  | idle (period : Option Rat) (lastRestart now : Rat)
  /-- 10.2: "Once its closing or draining state ends": the closing or
  draining period is over. -/
  | periodEnds

/-- 10.2: the transitions into closing and draining, each taken on the event
that the RFC gives for it.
* "After sending a CONNECTION_CLOSE frame, an endpoint immediately enters the
  closing state": only a packet that carries a CONNECTION_CLOSE frame.
* "After receiving a CONNECTION_CLOSE frame, endpoints enter the draining
  state"; 10.2.2, "An endpoint MAY enter the draining state from the closing
  state if it receives a CONNECTION_CLOSE frame".
* 10.3.1: on a stateless reset "the endpoint MUST enter the draining period".
* 10.1: "the connection is silently closed and its state is discarded when it
  remains idle for longer than" the idle timeout (`IdleExpired`): no
  CONNECTION_CLOSE, no closing or draining state.
* 10.2: "Once its closing or draining state ends, an endpoint SHOULD discard
  all connection state." -/
inductive CloseStep : CloseState → CloseEvent → CloseState → Prop
  | sendClose {frames} (close : ∃ f ∈ frames, f.IsConnectionClose) :
      CloseStep .open (.sent frames) .closing
  | idleTimeout {period lastRestart now} (expired : IdleExpired period lastRestart now) :
      CloseStep .open (.idle period lastRestart now) .discarded
  | receiveClose {frames} (close : ∃ f ∈ frames, f.IsConnectionClose) :
      CloseStep .open (.received frames) .draining
  | closingToDraining {frames} (close : ∃ f ∈ frames, f.IsConnectionClose) :
      CloseStep .closing (.received frames) .draining
  | resetOpen : CloseStep .open .statelessReset .draining
  | resetClosing : CloseStep .closing .statelessReset .draining
  | endClosing : CloseStep .closing .periodEnds .discarded
  | endDraining : CloseStep .draining .periodEnds .discarded

/- RFC 9000 §10.1, verbatim:

   If a max_idle_timeout is specified by either endpoint in its
   transport parameters (Section 18.2), the connection is silently
   closed and its state is discarded when it remains idle for longer
   than the minimum of the max_idle_timeout value advertised by both
   endpoints.
-/
/-- 10.1: "the connection is silently closed and its state is discarded when
it remains idle for longer than" the idle timeout: at any time `now` past
the period since the last restart of the idle timer, the connection is no
longer open. Closing it is silent and discards the state
(`CloseStep.idleTimeout`). -/
def IdleClosedOk (period : Option Rat) (lastRestart now : Rat) (s : CloseState) : Prop :=
  IdleExpired period lastRestart now → s ≠ .open

/- RFC 9000 §10.2, verbatim:

   The closing and draining connection states exist to ensure that
   connections close cleanly and that delayed or reordered packets are
   properly discarded.  These states SHOULD persist for at least three
   times the current PTO interval as defined in [QUIC-RECOVERY].
-/
/- RFC 9000 §10.2.2, verbatim:

   An endpoint MAY enter the draining state from the closing state if it
   receives a CONNECTION_CLOSE frame, which indicates that the peer is
   also closing or draining.  In this case, the draining state ends when
   the closing state would have ended.  In other words, the endpoint
   uses the same end time but ceases transmission of any packets on this
   connection.
-/
/-- 10.2: "These states SHOULD persist for at least three times the current
PTO interval as defined in [QUIC-RECOVERY]." 10.2.2: "the draining state ends
when the closing state would have ended". `entered` is when the closing or
draining state began; `ended` when it ends. -/
def CloseDurationRecommended (currentPto entered ended : Rat) : Prop :=
  entered + 3 * currentPto ≤ ended

/- RFC 9000 §10.2.1, verbatim:

   In the closing state, an endpoint retains only enough information to
   generate a packet containing a CONNECTION_CLOSE frame and to identify
   packets as belonging to the connection.  An endpoint in the closing
   state sends a packet containing a CONNECTION_CLOSE frame in response
   to any incoming packet that it attributes to the connection.

   An endpoint MAY drop packet protection keys when entering the closing
   state and send a packet containing a CONNECTION_CLOSE frame in
   response to any UDP datagram that is received.  However, an endpoint
   that discards packet protection keys cannot identify and discard
   invalid packets.  To avoid being used for an amplification attack,
   such endpoints MUST limit the cumulative size of packets it sends to
   three times the cumulative size of the packets that are received and
   attributed to the connection.  To minimize the state that an endpoint
   maintains for a closing connection, endpoints MAY send the exact same
   packet in response to any received packet.

   While in the closing state, an endpoint could receive packets from a
   new source address, possibly indicating a connection migration; see
   Section 9.  An endpoint in the closing state MUST either discard
   packets received from an unvalidated address or limit the cumulative
   size of packets it sends to an unvalidated address to three times the
   size of packets it receives from that address.
-/
/- RFC 9000 §10.2.2, verbatim:

   The draining state is entered once an endpoint receives a
   CONNECTION_CLOSE frame, which indicates that its peer is closing or
   draining.  While otherwise identical to the closing state, an
   endpoint in the draining state MUST NOT send any packets.  Retaining
   packet protection keys is unnecessary once a connection is in the
   draining state.
-/
/-- 10.2.1 and 10.2.2: what an endpoint may send in the closing and draining
states.
* 10.2.1: "An endpoint in the closing state sends a packet containing a
  CONNECTION_CLOSE frame in response to any incoming packet that it
  attributes to the connection." Only such packets: "In the closing state, an
  endpoint retains only enough information to generate a packet containing a
  CONNECTION_CLOSE frame".
* 10.2.1: an endpoint that dropped its keys "MUST limit the cumulative size
  of packets it sends to three times the cumulative size of the packets that
  are received and attributed to the connection"; "An endpoint in the closing
  state MUST either discard packets received from an unvalidated address or
  limit the cumulative size of packets it sends to an unvalidated address to
  three times the size of packets it receives from that address."
* 10.2.2: "an endpoint in the draining state MUST NOT send any packets."
`frames` is the content of a packet sent; `sentBytes`/`receivedBytes` the
cumulative bytes the limits count. -/
def ClosingSendOk (s : CloseState) (frames : List Frame) (amplificationLimited : Bool)
    (sentBytes receivedBytes : Nat) : Prop :=
  match s with
  | .closing => (∀ f ∈ frames, match f with
        | .connectionCloseQuic .. | .connectionCloseApp .. | .padding => True
        | _ => False) ∧
      (amplificationLimited = true → sentBytes ≤ 3 * receivedBytes)
  | .draining => False
  | .discarded => False
  | .open => True

/- RFC 9000 §10.2.2, verbatim:

   An endpoint that receives a CONNECTION_CLOSE frame MAY send a single
   packet containing a CONNECTION_CLOSE frame before entering the
   draining state, using a NO_ERROR code if appropriate.  An endpoint
   MUST NOT send further packets.  Doing so could result in a constant
   exchange of CONNECTION_CLOSE frames until one of the endpoints exits
   the closing state.
-/
/-- 10.2.2: "An endpoint that receives a CONNECTION_CLOSE frame MAY send a
single packet containing a CONNECTION_CLOSE frame before entering the
draining state, using a NO_ERROR code if appropriate. An endpoint MUST NOT
send further packets." The packets sent between receiving the peer's close
and entering draining. -/
def CloseResponseOk (sent : List (List Frame)) : Prop :=
  sent.length ≤ 1 ∧ ∀ frames ∈ sent, ∃ f ∈ frames,
    match f with | .connectionCloseQuic .. | .connectionCloseApp .. => True | _ => False

/- RFC 9000 §10.2.1, verbatim:

   An endpoint SHOULD limit the rate at which it generates packets in
   the closing state.  For instance, an endpoint could wait for a
   progressively increasing number of received packets or amount of time
   before responding to received packets.
-/
/-- 10.2.1: "An endpoint SHOULD limit the rate at which it generates packets
in the closing state." `responses n`: the packets sent in response to the
first `n` packets received while closing. The RFC gives no rate; the rule is
that not every received packet is answered once enough have arrived: "an
endpoint could wait for a progressively increasing number of received
packets or amount of time before responding". -/
def ClosingRateRecommended (responses : Nat → Nat) : Prop :=
  ∃ n, responses n < n

/- RFC 9000 §10.2.3, verbatim:

   When sending a CONNECTION_CLOSE frame, the goal is to ensure that the
   peer will process the frame.  Generally, this means sending the frame
   in a packet with the highest level of packet protection to avoid the
   packet being discarded.  After the handshake is confirmed (see
   Section 4.1.2 of [QUIC-TLS]), an endpoint MUST send any
   CONNECTION_CLOSE frames in a 1-RTT packet.  However, prior to
   confirming the handshake, it is possible that more advanced packet
   protection keys are not available to the peer, so another
   CONNECTION_CLOSE frame MAY be sent in a packet that uses a lower
   packet protection level.  More specifically:

   *  A client will always know whether the server has Handshake keys
      (see Section 17.2.2.1), but it is possible that a server does not
      know whether the client has Handshake keys.  Under these
      circumstances, a server SHOULD send a CONNECTION_CLOSE frame in
      both Handshake and Initial packets to ensure that at least one of
      them is processable by the client.

   *  Prior to confirming the handshake, a peer might be unable to
      process 1-RTT packets, so an endpoint SHOULD send a
      CONNECTION_CLOSE frame in both Handshake and 1-RTT packets.  A
      server SHOULD also send a CONNECTION_CLOSE frame in an Initial
      packet.
-/
/-- 10.2.3: the packet types an endpoint puts its CONNECTION_CLOSE in.
* "After the handshake is confirmed ..., an endpoint MUST send any
  CONNECTION_CLOSE frames in a 1-RTT packet" (`FrameSendOk`).
* "a server SHOULD send a CONNECTION_CLOSE frame in both Handshake and
  Initial packets to ensure that at least one of them is processable by the
  client."
* "Prior to confirming the handshake, a peer might be unable to process 1-RTT
  packets, so an endpoint SHOULD send a CONNECTION_CLOSE frame in both
  Handshake and 1-RTT packets. A server SHOULD also send a CONNECTION_CLOSE
  frame in an Initial packet."
`keys pt`: the endpoint holds send keys for packet type `pt`; `types` are the
packet types the close was sent in. -/
def CloseLevelsRecommended (role : Role) (confirmed : Bool) (keys : PacketType → Bool)
    (types : List PacketType) : Prop :=
  confirmed = false →
    (keys .handshake = true → .handshake ∈ types) ∧
    (keys .oneRtt = true → .oneRtt ∈ types) ∧
    (role = .server → keys .initial = true → .initial ∈ types)

/-! ## Sending acknowledgments (RFC 9000 13.2.1, 13.2.2) -/

/- RFC 9000 §13.2.1, verbatim:

   An endpoint MUST acknowledge all ack-eliciting Initial and Handshake
   packets immediately and all ack-eliciting 0-RTT and 1-RTT packets
   within its advertised max_ack_delay, with the following exception.
   Prior to handshake confirmation, an endpoint might not have packet
   protection keys for decrypting Handshake, 0-RTT, or 1-RTT packets
   when they are received.  It might therefore buffer them and
   acknowledge them when the requisite keys become available.
-/
/-- 13.2.1: "An endpoint MUST acknowledge all ack-eliciting Initial and
Handshake packets immediately and all ack-eliciting 0-RTT and 1-RTT packets
within its advertised max_ack_delay, with the following exception. Prior to
handshake confirmation, an endpoint might not have packet protection keys
for decrypting Handshake, 0-RTT, or 1-RTT packets when they are received. It
might therefore buffer them and acknowledge them when the requisite keys
become available." The latest time an ack-eliciting packet of type `pt`,
processed at `processed`, is acknowledged. -/
def ackDeadline (pt : PacketType) (maxAckDelayMs processed : Rat) : Rat :=
  match pt with
  | .initial | .handshake => processed
  | .zeroRtt | .oneRtt => processed + maxAckDelayMs

/- RFC 9000 §13.2.1, verbatim:

   Every packet SHOULD be acknowledged at least once, and ack-eliciting
   packets MUST be acknowledged at least once within the maximum delay
   an endpoint communicated using the max_ack_delay transport parameter;
   see Section 18.2.  max_ack_delay declares an explicit contract: an
   endpoint promises to never intentionally delay acknowledgments of an
   ack-eliciting packet by more than the indicated value.  If it does,
   any excess accrues to the RTT estimate and could result in spurious
   or delayed retransmissions from the peer.  A sender uses the
   receiver's max_ack_delay value in determining timeouts for timer-
   based retransmission, as detailed in Section 6.2 of [QUIC-RECOVERY].
-/
/-- 13.2.1: "ack-eliciting packets MUST be acknowledged at least once within
the maximum delay an endpoint communicated using the max_ack_delay transport
parameter". `ackedAt`: when an ACK frame covering the packet was sent. -/
def AckSentInTime (pt : PacketType) (maxAckDelayMs processed : Rat) (ackedAt : Option Rat) : Prop :=
  ∃ t, ackedAt = some t ∧ t ≤ ackDeadline pt maxAckDelayMs processed

/- RFC 9000 §13.2.1, verbatim:

   Since packets containing only ACK frames are not congestion
   controlled, an endpoint MUST NOT send more than one such packet in
   response to receiving an ack-eliciting packet.

   An endpoint MUST NOT send a non-ack-eliciting packet in response to a
   non-ack-eliciting packet, even if there are packet gaps that precede
   the received packet.  This avoids an infinite feedback loop of
   acknowledgments, which could prevent the connection from ever
   becoming idle.  Non-ack-eliciting packets are eventually acknowledged
   when the endpoint sends an ACK frame in response to other events.
-/
/-- 13.2.1: "Since packets containing only ACK frames are not congestion
controlled, an endpoint MUST NOT send more than one such packet in response
to receiving an ack-eliciting packet." "An endpoint MUST NOT send a
non-ack-eliciting packet in response to a non-ack-eliciting packet, even if
there are packet gaps that precede the received packet." `responses`: the
packets sent in response to one received packet, each as its frames. -/
def AckResponseOk (receivedAckEliciting : Bool) (responses : List (List Frame)) : Prop :=
  let ackOnly := responses.filter fun fs => fs.all fun f => match f with
    | .ack .. | .padding => true | _ => false
  (receivedAckEliciting = true → ackOnly.length ≤ 1) ∧
  (receivedAckEliciting = false → ∀ fs ∈ responses, ∃ f ∈ fs, f.AckEliciting)

/- RFC 9000 §13.2.1, verbatim:

   An endpoint that is only sending non-ack-eliciting packets might
   choose to occasionally add an ack-eliciting frame to those packets to
   ensure that it receives an acknowledgment; see Section 13.2.4.  In
   that case, an endpoint MUST NOT send an ack-eliciting frame in all
   packets that would otherwise be non-ack-eliciting, to avoid an
   infinite feedback loop of acknowledgments.
-/
/-- 13.2.1: "an endpoint MUST NOT send an ack-eliciting frame in all packets
that would otherwise be non-ack-eliciting, to avoid an infinite feedback loop
of acknowledgments." `added n`: an ack-eliciting frame was added to the
`n`-th packet that would otherwise be non-ack-eliciting. -/
def AckElicitingAdditionOk (added : Nat → Bool) : Prop :=
  ∃ n, added n = false

/- RFC 9000 §13.2.1, verbatim:

   Every packet SHOULD be acknowledged at least once, and ack-eliciting
   packets MUST be acknowledged at least once within the maximum delay
   an endpoint communicated using the max_ack_delay transport parameter;
   see Section 18.2.  max_ack_delay declares an explicit contract: an
   endpoint promises to never intentionally delay acknowledgments of an
   ack-eliciting packet by more than the indicated value.  If it does,
   any excess accrues to the RTT estimate and could result in spurious
   or delayed retransmissions from the peer.  A sender uses the
   receiver's max_ack_delay value in determining timeouts for timer-
   based retransmission, as detailed in Section 6.2 of [QUIC-RECOVERY].

   Similarly, packets marked with the ECN Congestion Experienced (CE)
   codepoint in the IP header SHOULD be acknowledged immediately, to
   reduce the peer's response time to congestion events.
-/
/- RFC 9000 §13.2.2, verbatim:

   A receiver SHOULD send an ACK frame after receiving at least two ack-
   eliciting packets.  This recommendation is general in nature and
   consistent with recommendations for TCP endpoint behavior [RFC5681].
   Knowledge of network conditions, knowledge of the peer's congestion
   controller, or further research and experimentation might suggest
   alternative acknowledgment strategies with better performance
   characteristics.
-/
/- RFC 9000 §13.2.1, verbatim:

   In order to assist loss detection at the sender, an endpoint SHOULD
   generate and send an ACK frame without delay when it receives an ack-
   eliciting packet either:

   *  when the received packet has a packet number less than another
      ack-eliciting packet that has been received, or

   *  when the packet has a packet number larger than the highest-
      numbered ack-eliciting packet that has been received and there are
      missing packets between that packet and this packet.
-/
/-- 13.2.1 and 13.2.2, the SHOULDs on when to acknowledge:
* "Every packet SHOULD be acknowledged at least once";
* "an endpoint SHOULD generate and send an ACK frame without delay when it
  receives an ack-eliciting packet either: when the received packet has a
  packet number less than another ack-eliciting packet that has been
  received, or when the packet has a packet number larger than the
  highest-numbered ack-eliciting packet that has been received and there are
  missing packets between that packet and this packet."
* "packets marked with the ECN Congestion Experienced (CE) codepoint in the IP
  header SHOULD be acknowledged immediately";
* 13.2.2: "A receiver SHOULD send an ACK frame after receiving at least two
  ack-eliciting packets."
`highestAckEliciting`: the highest ack-eliciting packet number received
before this one; `gap`: packets are missing between it and this one;
`unackedAckEliciting`: ack-eliciting packets received and not yet
acknowledged, this one included. -/
def ImmediateAckRecommended (pn : Nat) (ackEliciting ce gap : Bool)
    (highestAckEliciting : Option Nat) (unackedAckEliciting : Nat) (immediate : Bool) : Prop :=
  ackEliciting = true →
    ((∃ h, highestAckEliciting = some h ∧ pn < h) ∨
     (∃ h, highestAckEliciting = some h ∧ h < pn ∧ gap = true) ∨
     ce = true ∨ 2 ≤ unackedAckEliciting) →
    immediate = true

/-! ## Handshake confirmation and key discard (RFC 9001 4.1.2, 4.9) -/

/- RFC 9001 §4.1.2, verbatim:

   In this document, the TLS handshake is considered confirmed at the
   server when the handshake completes.  The server MUST send a
   HANDSHAKE_DONE frame as soon as the handshake is complete.  At the
   client, the handshake is considered confirmed when a HANDSHAKE_DONE
   frame is received.

   Additionally, a client MAY consider the handshake to be confirmed
   when it receives an acknowledgment for a 1-RTT packet.  This can be
   implemented by recording the lowest packet number sent with 1-RTT
   keys and comparing it to the Largest Acknowledged field in any
   received 1-RTT ACK frame: once the latter is greater than or equal to
   the former, the handshake is confirmed.
-/
/-- RFC 9001 4.1.2: "the TLS handshake is considered confirmed at the server
when the handshake completes. ... At the client, the handshake is considered
confirmed when a HANDSHAKE_DONE frame is received." "Additionally, a client
MAY consider the handshake to be confirmed when it receives an
acknowledgment for a 1-RTT packet." -/
def Confirmed (role : Role) (handshakeComplete handshakeDoneReceived oneRttAcked : Bool) : Prop :=
  match role with
  | .server => handshakeComplete = true
  | .client => handshakeDoneReceived = true ∨ oneRttAcked = true

/- RFC 9001 §4.1.2, verbatim:

   In this document, the TLS handshake is considered confirmed at the
   server when the handshake completes.  The server MUST send a
   HANDSHAKE_DONE frame as soon as the handshake is complete.  At the
   client, the handshake is considered confirmed when a HANDSHAKE_DONE
   frame is received.
-/
/-- RFC 9001 4.1.2: "The server MUST send a HANDSHAKE_DONE frame as soon as
the handshake is complete." -/
def HandshakeDoneDue (role : Role) (handshakeComplete : Bool) : Prop :=
  role = .server ∧ handshakeComplete = true

/-- A 1-RTT packet a server sends once its handshake is complete: its frames,
whether the peer acknowledged it, and whether the server declared it lost. -/
structure OneRttSent where
  frames : List Frame
  acknowledged : Bool
  declaredLost : Bool

/- RFC 9001 §4.1.2, verbatim:

   In this document, the TLS handshake is considered confirmed at the
   server when the handshake completes.  The server MUST send a
   HANDSHAKE_DONE frame as soon as the handshake is complete.  At the
   client, the handshake is considered confirmed when a HANDSHAKE_DONE
   frame is received.
-/
/- RFC 9000 §13.3, verbatim:

   *  The HANDSHAKE_DONE frame MUST be retransmitted until it is
      acknowledged.
-/
/-- RFC 9001 4.1.2: "The server MUST send a HANDSHAKE_DONE frame as soon as
the handshake is complete."

RFC 9000 13.3: "The HANDSHAKE_DONE frame MUST be
retransmitted until it is acknowledged." `after` is every 1-RTT packet the
server sends from when its handshake completes, in order. When the frame is
due (`HandshakeDoneDue`), the first of them carries it, and while every packet
that carried it so far is unacknowledged, the loss of one is followed by a
later packet that carries it again. -/
def HandshakeDoneSent (role : Role) (handshakeComplete : Bool) (after : List OneRttSent) : Prop :=
  HandshakeDoneDue role handshakeComplete →
    (∃ p rest, after = p :: rest ∧ Frame.handshakeDone ∈ p.frames) ∧
    ∀ (i : Nat) (p : OneRttSent), after[i]? = some p → Frame.handshakeDone ∈ p.frames →
      p.declaredLost = true →
      (∀ (j : Nat) (q : OneRttSent), j < i → after[j]? = some q →
        Frame.handshakeDone ∈ q.frames → q.acknowledged = false) →
      ∃ (j : Nat) (q : OneRttSent), i < j ∧ after[j]? = some q ∧ Frame.handshakeDone ∈ q.frames

/- RFC 9001 §4.9.1, verbatim:

   The successful use of Handshake packets indicates that no more
   Initial packets need to be exchanged, as these keys can only be
   produced after receiving all CRYPTO frames from Initial packets.
   Thus, a client MUST discard Initial keys when it first sends a
   Handshake packet and a server MUST discard Initial keys when it first
   successfully processes a Handshake packet.  Endpoints MUST NOT send
   Initial packets after this point.
-/
/- RFC 9001 §4.9.2, verbatim:

   An endpoint MUST discard its Handshake keys when the TLS handshake is
   confirmed (Section 4.1.2).
-/
/-- RFC 9001 4.9.1: "a client MUST discard Initial keys when it first sends a
Handshake packet and a server MUST discard Initial keys when it first
successfully processes a Handshake packet. Endpoints MUST NOT send Initial
packets after this point."

RFC 9001 4.9.2: "An endpoint MUST discard its
Handshake keys when the TLS handshake is confirmed (Section 4.1.2)."
`handshakeSent`/`handshakeProcessed`: a Handshake packet was sent / was
successfully processed; `initialKeys`/`handshakeKeys`: the keys are still
held. -/
def KeysDiscardedOk (role : Role) (handshakeSent handshakeProcessed confirmed : Bool)
    (initialKeys handshakeKeys : Bool) : Prop :=
  (role = .client → handshakeSent = true → initialKeys = false) ∧
  (role = .server → handshakeProcessed = true → initialKeys = false) ∧
  (confirmed = true → handshakeKeys = false)

/-! ## Closing before the AEAD limits (RFC 9001 6.6) -/

/- RFC 9001 §6.6, verbatim:

   Endpoints MUST count the number of encrypted packets for each set of
   keys.  If the total number of encrypted packets with the same key
   exceeds the confidentiality limit for the selected AEAD, the endpoint
   MUST stop using those keys.  Endpoints MUST initiate a key update
   before sending more protected packets than the confidentiality limit
   for the selected AEAD permits.  If a key update is not possible or
   integrity limits are reached, the endpoint MUST stop using the
   connection and only send stateless resets in response to receiving
   packets.  It is RECOMMENDED that endpoints immediately close the
   connection with a connection error of type AEAD_LIMIT_REACHED before
   reaching a state where key updates are not possible.
-/
/-- RFC 9001 6.6: "If a key update is not possible or integrity limits are
reached, the endpoint MUST stop using the connection and only send
stateless resets in response to receiving packets. It is RECOMMENDED that
endpoints immediately close the connection with a connection error of type
AEAD_LIMIT_REACHED before reaching a state where key updates are not
possible." A key update is possible when 6.1 allows one (`OneRttGenOk`
admits the next generation); keys are spent when one more packet would
exceed the confidentiality limit (`ConfWithin`). The close must already have
happened when the endpoint reaches spent keys with no update possible.
`sentWithKey`: packets protected with the current 1-RTT key; `closed`: the
error the endpoint closed the connection with, if it did. -/
def AeadLimitCloseRecommended (k : KeySendState) (suite : Aead) (small : Bool)
    (sentWithKey : Nat) (closed : Option TransportError) : Prop :=
  ¬ ConfWithin suite small (sentWithKey + 1) → ¬ OneRttGenOk k (k.sendGen + 1) →
    closed = some .aeadLimitReached

/-! ## Version negotiation across connections (RFC 9368 2.1 to 2.4 and 6) -/

/- RFC 9368 §2.1, verbatim:

   Upon receiving the Version Negotiation packet, the client SHALL
   search for a version it supports in the list provided by the server.
   If it doesn't find one, it SHALL abort the connection attempt.
   Otherwise, it SHALL select a mutually supported version and send a
   new first flight with that version -- this version is now the
   Negotiated Version.
-/
/-- RFC 9368 2.1: "Upon receiving the Version Negotiation packet, the client
SHALL search for a version it supports in the list provided by the server.
If it doesn't find one, it SHALL abort the connection attempt. Otherwise, it
SHALL select a mutually supported version and send a new first flight with
that version -- this version is now the Negotiated Version."
(`VnMustDiscard` and `VnRecvAllowed` in `QuicPacketRules` state when the
packet is acted on at all.) `outcome`: none when the attempt is aborted, or
the version of the new first flight. -/
def IncompatibleNegotiationOk (supported : Version → Prop) (listed : List Nat)
    (outcome : Option Version) : Prop :=
  match outcome with
  | none => ∀ v, supported v → v.wire ∉ listed
  | some v => supported v ∧ v.wire ∈ listed

/- RFC 9368 §2.2, verbatim:

   When a new version of QUIC is defined, it is assumed to not be
   compatible with any other version unless otherwise specified.
   Similarly, no other version is compatible with the new version unless
   otherwise specified.  Implementations MUST NOT assume compatibility
   between versions unless explicitly specified.
-/
/- RFC 9369 §4, verbatim:

   Note that version 2 meets the definition in [QUIC-VN] of a compatible
   version with version 1, and version 1 is compatible with version 2.
   Therefore, servers can use compatible negotiation to switch a
   connection between the two versions.  Endpoints that support both
   versions SHOULD support compatible version negotiation to avoid a
   round trip.
-/
/-- RFC 9368 2.2: "Implementations MUST NOT assume compatibility between
versions unless explicitly specified."

RFC 9369 4: "version 2 meets the
definition in [QUIC-VN] of a compatible version with version 1, and version 1
is compatible with version 2." The compatibility this document's versions
have: every version with itself, and versions 1 and 2 with each other. -/
def Compatible (a b : Version) : Prop := a = b ∨ (a = .v1 ∧ b = .v2) ∨ (a = .v2 ∧ b = .v1)

/- RFC 9368 §2.3, verbatim:

   In order to perform compatible version negotiation, the server MUST
   select one of these versions that it (1) supports and (2) knows the
   client's Chosen Version is compatible with.  This selected version is
   now the Negotiated Version.  After selecting it, the server attempts
   to convert the client's first flight into that version and replies to
   the client as if it had received the converted first flight.

   If those formats are identical, as in cases where the Negotiated
   Version is the same as the client's Chosen Version, then this will be
   the identity transformation.  If the first flight is correctly
   formatted, then this conversion process cannot fail by definition of
   the first flight being compatible; if the server is unable to convert
   the first flight, it MUST abort the handshake.
-/
/-- RFC 9368 2.3: "In order to perform compatible version negotiation, the
server MUST select one of these versions that it (1) supports and (2) knows
the client's Chosen Version is compatible with." The versions are those of
the client's Available Versions. "if the server is unable to convert the
first flight, it MUST abort the handshake." `available`: the client's
Available Versions; `chosen`: its Chosen Version; `converted`: the server
converted the first flight into the negotiated version; `aborted`: it aborted
the handshake. -/
def CompatibleNegotiationOk (supported : Version → Prop) (available : List Nat)
    (chosen negotiated : Version) (converted aborted : Bool) : Prop :=
  supported negotiated ∧ (negotiated = chosen ∨ negotiated.wire ∈ available) ∧
  Compatible chosen negotiated ∧ (converted = false → aborted = true)

/- RFC 9368 §2.3, verbatim:

   Note that, after the first flight is converted to the Negotiated
   Version, the handshake completes in the Negotiated Version.  If the
   Negotiated Version has requirements that apply during the handshake,
   those requirements apply to the entire handshake, including the
   converted first flight.  In particular, if the Negotiated Version
   mandates that endpoints perform validations on Handshake packets,
   endpoints MUST also perform such validations on the converted first
   flight.  For instance, if the Negotiated Version requires that the
   5-tuple remain stable for the entire handshake (as QUIC version 1
   does), then both endpoints need to validate the 5-tuple of all
   packets received during the handshake, including the converted first
   flight.
-/
/-- RFC 9368 2.3: "if the Negotiated Version mandates that endpoints perform
validations on Handshake packets, endpoints MUST also perform such
validations on the converted first flight." `validated p`: the endpoint
applied the negotiated version's handshake validations to packet `p`. -/
def ConvertedFlightValidated (convertedFlight : List Nat) (validated : Nat → Prop) : Prop :=
  ∀ p ∈ convertedFlight, validated p

/- RFC 9368 §6, verbatim:

   When incompatible version negotiation is in use, the second
   connection that is created in response to the received Version
   Negotiation packet MUST restart its application-layer protocol
   negotiation process without taking into account the Original Version.
-/
/-- RFC 9368 6: "When incompatible version negotiation is in use, the second
connection that is created in response to the received Version Negotiation
packet MUST restart its application-layer protocol negotiation process
without taking into account the Original Version." `offeredAlpn v`: the
ALPN tokens the client offers when its connection uses version `v`; the
second connection's offer depends only on its own version. -/
def AlpnRestartOk (offeredAlpn : Version → List Bytes) (secondOffer : List Bytes)
    (negotiated : Version) : Prop :=
  secondOffer = offeredAlpn negotiated

end QuicSpec.Connection

end
