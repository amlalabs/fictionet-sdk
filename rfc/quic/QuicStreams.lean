import QuicPacketRules

/-!
# QUIC streams (RFC 9000 sections 2 to 4)

The stream rules that sit above single frames: the sending and receiving
stream state machines (3.1, 3.2), delivery of stream data (2.2), the
solicited state transitions (3.5), and the flow control duties of sections
4.1, 4.2, 4.4 and 4.6. The frame-level rules (what may be sent, what a
receiver rejects, the credit a frame may use) are in `QuicPacketRules`
(`FrameSendOk`, `FrameViolation`, `ResponseDue`, `AbortReadingDue`).
-/

namespace QuicSpec.Streams

open QuicSpec

/-! ## The sending part of a stream (RFC 9000 3.1) -/

/- RFC 9000 §3.1, verbatim:

          o
          | Create Stream (Sending)
          | Peer Creates Bidirectional Stream
          v
      +-------+
      | Ready | Send RESET_STREAM
      |       |-----------------------.
      +-------+                       |
          |                           |
          | Send STREAM /             |
          |      STREAM_DATA_BLOCKED  |
          v                           |
      +-------+                       |
      | Send  | Send RESET_STREAM     |
      |       |---------------------->|
      +-------+                       |
          |                           |
          | Send STREAM + FIN         |
          v                           v
      +-------+                   +-------+
      | Data  | Send RESET_STREAM | Reset |
      | Sent  |------------------>| Sent  |
      +-------+                   +-------+
          |                           |
          | Recv All ACKs             | Recv ACK
          v                           v
      +-------+                   +-------+
      | Data  |                   | Reset |
      | Recvd |                   | Recvd |
      +-------+                   +-------+

               Figure 2: States for Sending Parts of Streams

   The sending part of a stream that the endpoint initiates (types 0 and
   2 for clients, 1 and 3 for servers) is opened by the application.
   The "Ready" state represents a newly created stream that is able to
   accept data from the application.  Stream data might be buffered in
   this state in preparation for sending.
-/
/-- What moves the sending part of a stream through Figure 2. -/
inductive SendEvent
  /-- The application opens the stream ("is opened by the application"). -/
  | open
  /-- A STREAM or STREAM_DATA_BLOCKED frame is sent; `fin`: the STREAM frame
  carries the FIN bit. -/
  | sendFrame (fin : Bool)
  /-- All stream data was acknowledged. -/
  | allAcked
  /-- A RESET_STREAM frame is sent. -/
  | sendReset
  /-- The packet containing the RESET_STREAM was acknowledged. -/
  | resetAcked

/- RFC 9000 §3.1, verbatim:

          o
          | Create Stream (Sending)
          | Peer Creates Bidirectional Stream
          v
      +-------+
      | Ready | Send RESET_STREAM
      |       |-----------------------.
      +-------+                       |
          |                           |
          | Send STREAM /             |
          |      STREAM_DATA_BLOCKED  |
          v                           |
      +-------+                       |
      | Send  | Send RESET_STREAM     |
      |       |---------------------->|
      +-------+                       |
          |                           |
          | Send STREAM + FIN         |
          v                           v
      +-------+                   +-------+
      | Data  | Send RESET_STREAM | Reset |
      | Sent  |------------------>| Sent  |
      +-------+                   +-------+
          |                           |
          | Recv All ACKs             | Recv ACK
          v                           v
      +-------+                   +-------+
      | Data  |                   | Reset |
      | Recvd |                   | Recvd |
      +-------+                   +-------+

               Figure 2: States for Sending Parts of Streams

   The sending part of a stream that the endpoint initiates (types 0 and
   2 for clients, 1 and 3 for servers) is opened by the application.
   The "Ready" state represents a newly created stream that is able to
   accept data from the application.  Stream data might be buffered in
   this state in preparation for sending.

   Sending the first STREAM or STREAM_DATA_BLOCKED frame causes a
   sending part of a stream to enter the "Send" state.  An
   implementation might choose to defer allocating a stream ID to a
   stream until it sends the first STREAM frame and enters this state,
   which can allow for better stream prioritization.

   After the application indicates that all stream data has been sent
   and a STREAM frame containing the FIN bit is sent, the sending part
   of the stream enters the "Data Sent" state.  From this state, the
   endpoint only retransmits stream data as necessary.  The endpoint
   does not need to check flow control limits or send
   STREAM_DATA_BLOCKED frames for a stream in this state.
   MAX_STREAM_DATA frames might be received until the peer receives the
   final stream offset.  The endpoint can safely ignore any
   MAX_STREAM_DATA frames it receives from its peer for a stream in this
   state.

   Once all stream data has been successfully acknowledged, the sending
   part of the stream enters the "Data Recvd" state, which is a terminal
   state.

   From any state that is one of "Ready", "Send", or "Data Sent", an
   application can signal that it wishes to abandon transmission of
   stream data.  Alternatively, an endpoint might receive a STOP_SENDING
   frame from its peer.  In either case, the endpoint sends a
   RESET_STREAM frame, which causes the stream to enter the "Reset Sent"
   state.

   Once a packet containing a RESET_STREAM has been acknowledged, the
   sending part of the stream enters the "Reset Recvd" state, which is a
   terminal state.
-/
/-- RFC 9000 3.1, Figure 2: the transitions of the sending part, with the
states of `QuicSpec.SendStreamPhase`.
* "The "Ready" state represents a newly created stream that is able to accept
  data from the application."
* "Sending the first STREAM or STREAM_DATA_BLOCKED frame causes a sending part
  of a stream to enter the "Send" state."
* "After the application indicates that all stream data has been sent and a
  STREAM frame containing the FIN bit is sent, the sending part of the stream
  enters the "Data Sent" state." (A FIN in the first frame goes from Ready
  through Send to Data Sent, as Figure 2 shows "Send STREAM + FIN" from
  "Send".)
* "Once all stream data has been successfully acknowledged, the sending part
  of the stream enters the "Data Recvd" state, which is a terminal state."
* "From any state that is one of "Ready", "Send", or "Data Sent", an
  application can signal that it wishes to abandon transmission of stream
  data. Alternatively, an endpoint might receive a STOP_SENDING frame from its
  peer. In either case, the endpoint sends a RESET_STREAM frame, which causes
  the stream to enter the "Reset Sent" state."
* "Once a packet containing a RESET_STREAM has been acknowledged, the sending
  part of the stream enters the "Reset Recvd" state, which is a terminal
  state." -/
inductive SendStep : SendStreamPhase → SendEvent → SendStreamPhase → Prop
  | readySend : SendStep .ready (.sendFrame false) .send
  | readyFin : SendStep .ready (.sendFrame true) .dataSent
  | send : SendStep .send (.sendFrame false) .send
  | sendFin : SendStep .send (.sendFrame true) .dataSent
  | retransmit {fin} : SendStep .dataSent (.sendFrame fin) .dataSent
  | acked : SendStep .dataSent .allAcked .dataRecvd
  | resetReady : SendStep .ready .sendReset .resetSent
  | resetSend : SendStep .send .sendReset .resetSent
  | resetDataSent : SendStep .dataSent .sendReset .resetSent
  | resetAcked : SendStep .resetSent .resetAcked .resetRecvd

/- RFC 9000 §3.1, verbatim:

   Once all stream data has been successfully acknowledged, the sending
   part of the stream enters the "Data Recvd" state, which is a terminal
   state.

   Once a packet containing a RESET_STREAM has been acknowledged, the
   sending part of the stream enters the "Reset Recvd" state, which is a
   terminal state.
-/
/-- RFC 9000 3.1: "Data Recvd" and "Reset Recvd" are terminal states. -/
def SendTerminal : SendStreamPhase → Prop
  | .dataRecvd | .resetRecvd => True
  | _ => False

/- RFC 9000 §3.3, verbatim:

   A sender MUST NOT send any of these frames from a terminal state
   ("Data Recvd" or "Reset Recvd").  A sender MUST NOT send a STREAM or
   STREAM_DATA_BLOCKED frame for a stream in the "Reset Sent" state or
   any terminal state -- that is, after sending a RESET_STREAM frame.  A
   receiver could receive any of these three frames in any state, due to
   the possibility of delayed delivery of packets carrying them.
-/
/-- RFC 9000 3.3: "A sender MUST NOT send any of these frames from a terminal
state ("Data Recvd" or "Reset Recvd"). A sender MUST NOT send a STREAM or
STREAM_DATA_BLOCKED frame for a stream in the "Reset Sent" state or any
terminal state -- that is, after sending a RESET_STREAM frame." -/
theorem terminal_sends_nothing {s t : SendStreamPhase} {e : SendEvent} (h : SendStep s e t) :
    ¬ SendTerminal s := by
  cases h <;> simp [SendTerminal]

/- RFC 9000 §3.3, verbatim:

   A sender MUST NOT send any of these frames from a terminal state
   ("Data Recvd" or "Reset Recvd").  A sender MUST NOT send a STREAM or
   STREAM_DATA_BLOCKED frame for a stream in the "Reset Sent" state or
   any terminal state -- that is, after sending a RESET_STREAM frame.  A
   receiver could receive any of these three frames in any state, due to
   the possibility of delayed delivery of packets carrying them.
-/
theorem reset_sent_sends_no_data {t : SendStreamPhase} {fin : Bool}
    (h : SendStep .resetSent (.sendFrame fin) t) : False := by
  cases h

/-! ## The receiving part of a stream (RFC 9000 3.2) -/

/- RFC 9000 §3.2, verbatim:

          o
          | Recv STREAM / STREAM_DATA_BLOCKED / RESET_STREAM
          | Create Bidirectional Stream (Sending)
          | Recv MAX_STREAM_DATA / STOP_SENDING (Bidirectional)
          | Create Higher-Numbered Stream
          v
      +-------+
      | Recv  | Recv RESET_STREAM
      |       |-----------------------.
      +-------+                       |
          |                           |
          | Recv STREAM + FIN         |
          v                           |
      +-------+                       |
      | Size  | Recv RESET_STREAM     |
      | Known |---------------------->|
      +-------+                       |
          |                           |
          | Recv All Data             |
          v                           v
      +-------+ Recv RESET_STREAM +-------+
      | Data  |--- (optional) --->| Reset |
      | Recvd |  Recv All Data    | Recvd |
      +-------+<-- (optional) ----+-------+
          |                           |
          | App Read All Data         | App Read Reset
          v                           v
      +-------+                   +-------+
      | Data  |                   | Reset |
      | Read  |                   | Read  |
      +-------+                   +-------+

              Figure 3: States for Receiving Parts of Streams
-/
/-- What moves the receiving part of a stream through Figure 3. -/
inductive RecvEvent
  /-- A STREAM frame; `fin`: it carries the FIN bit. -/
  | streamFrame (fin : Bool)
  /-- All data up to the final size has been received. -/
  | allReceived
  /-- The application read all data. -/
  | allRead
  | resetReceived
  /-- The application received the signal that the stream was reset. -/
  | resetRead

/- RFC 9000 §3.2, verbatim:

   The receiving part of a stream initiated by a peer (types 1 and 3 for
   a client, or 0 and 2 for a server) is created when the first STREAM,
   STREAM_DATA_BLOCKED, or RESET_STREAM frame is received for that
   stream.  For bidirectional streams initiated by a peer, receipt of a
   MAX_STREAM_DATA or STOP_SENDING frame for the sending part of the
   stream also creates the receiving part.  The initial state for the
   receiving part of a stream is "Recv".

   When a STREAM frame with a FIN bit is received, the final size of the
   stream is known; see Section 4.5.  The receiving part of the stream
   then enters the "Size Known" state.  In this state, the endpoint no
   longer needs to send MAX_STREAM_DATA frames; it only receives any
   retransmissions of stream data.

   Once all data for the stream has been received, the receiving part
   enters the "Data Recvd" state.  This might happen as a result of
   receiving the same STREAM frame that causes the transition to "Size
   Known".  After all data has been received, any STREAM or
   STREAM_DATA_BLOCKED frames for the stream can be discarded.

   The "Data Recvd" state persists until stream data has been delivered
   to the application.  Once stream data has been delivered, the stream
   enters the "Data Read" state, which is a terminal state.
-/
/- RFC 9000 §3.1, verbatim:

   Once all stream data has been successfully acknowledged, the sending
   part of the stream enters the "Data Recvd" state, which is a terminal
   state.

   Once a packet containing a RESET_STREAM has been acknowledged, the
   sending part of the stream enters the "Reset Recvd" state, which is a
   terminal state.
-/
/- RFC 9000 §3.2, verbatim:

          o
          | Recv STREAM / STREAM_DATA_BLOCKED / RESET_STREAM
          | Create Bidirectional Stream (Sending)
          | Recv MAX_STREAM_DATA / STOP_SENDING (Bidirectional)
          | Create Higher-Numbered Stream
          v
      +-------+
      | Recv  | Recv RESET_STREAM
      |       |-----------------------.
      +-------+                       |
          |                           |
          | Recv STREAM + FIN         |
          v                           |
      +-------+                       |
      | Size  | Recv RESET_STREAM     |
      | Known |---------------------->|
      +-------+                       |
          |                           |
          | Recv All Data             |
          v                           v
      +-------+ Recv RESET_STREAM +-------+
      | Data  |--- (optional) --->| Reset |
      | Recvd |  Recv All Data    | Recvd |
      +-------+<-- (optional) ----+-------+
          |                           |
          | App Read All Data         | App Read Reset
          v                           v
      +-------+                   +-------+
      | Data  |                   | Reset |
      | Read  |                   | Read  |
      +-------+                   +-------+

              Figure 3: States for Receiving Parts of Streams

   Receiving a RESET_STREAM frame in the "Recv" or "Size Known" state
   causes the stream to enter the "Reset Recvd" state.  This might cause
   the delivery of stream data to the application to be interrupted.

   It is possible that all stream data has already been received when a
   RESET_STREAM is received (that is, in the "Data Recvd" state).
   Similarly, it is possible for remaining stream data to arrive after
   receiving a RESET_STREAM frame (the "Reset Recvd" state).  An
   implementation is free to manage this situation as it chooses.

   Sending a RESET_STREAM means that an endpoint cannot guarantee
   delivery of stream data; however, there is no requirement that stream
   data not be delivered if a RESET_STREAM is received.  An
   implementation MAY interrupt delivery of stream data, discard any
   data that was not consumed, and signal the receipt of the
   RESET_STREAM.  A RESET_STREAM signal might be suppressed or withheld
   if stream data is completely received and is buffered to be read by
   the application.  If the RESET_STREAM is suppressed, the receiving
   part of the stream remains in "Data Recvd".

   Once the application receives the signal indicating that the stream
   was reset, the receiving part of the stream transitions to the "Reset
   Read" state, which is a terminal state.
-/
/-- RFC 9000 3.2, Figure 3: the transitions of the receiving part, with the
states of `QuicSpec.RecvStreamPhase`.
* "The initial state for the receiving part of a stream is "Recv"."
* "When a STREAM frame with a FIN bit is received, the final size of the
  stream is known; see Section 4.5. The receiving part of the stream then
  enters the "Size Known" state."
* "Once all data for the stream has been received, the receiving part enters
  the "Data Recvd" state. This might happen as a result of receiving the same
  STREAM frame that causes the transition to "Size Known"."
* "Once stream data has been delivered, the stream enters the "Data Read"
  state, which is a terminal state."
* "Receiving a RESET_STREAM frame in the "Recv" or "Size Known" state causes
  the stream to enter the "Reset Recvd" state."
* "It is possible that all stream data has already been received when a
  RESET_STREAM is received (that is, in the "Data Recvd" state)."; "A
  RESET_STREAM signal might be suppressed or withheld if stream data is
  completely received and is buffered to be read by the application. If the
  RESET_STREAM is suppressed, the receiving part of the stream remains in
  "Data Recvd"." Figure 3 also lets "Data Recvd" move to "Reset Recvd".
* "Once the application receives the signal indicating that the stream was
  reset, the receiving part of the stream transitions to the "Reset Read"
  state, which is a terminal state." -/
inductive RecvStep : RecvStreamPhase → RecvEvent → RecvStreamPhase → Prop
  | recv : RecvStep .recv (.streamFrame false) .recv
  | fin : RecvStep .recv (.streamFrame true) .sizeKnown
  | sizeKnown {fin} : RecvStep .sizeKnown (.streamFrame fin) .sizeKnown
  | complete : RecvStep .sizeKnown .allReceived .dataRecvd
  | read : RecvStep .dataRecvd .allRead .dataRead
  | resetRecv : RecvStep .recv .resetReceived .resetRecvd
  | resetSizeKnown : RecvStep .sizeKnown .resetReceived .resetRecvd
  | resetDataRecvd : RecvStep .dataRecvd .resetReceived .resetRecvd
  | resetSuppressed : RecvStep .dataRecvd .resetReceived .dataRecvd
  | resetRead : RecvStep .resetRecvd .resetRead .resetRead

/- RFC 9000 §3.2, verbatim:

   The "Data Recvd" state persists until stream data has been delivered
   to the application.  Once stream data has been delivered, the stream
   enters the "Data Read" state, which is a terminal state.

   Once the application receives the signal indicating that the stream
   was reset, the receiving part of the stream transitions to the "Reset
   Read" state, which is a terminal state.
-/
/-- RFC 9000 3.2: "Data Read" and "Reset Read" are terminal states. -/
def RecvTerminal : RecvStreamPhase → Prop
  | .dataRead | .resetRead => True
  | _ => False

/- RFC 9000 §3.3, verbatim:

   The receiver only sends MAX_STREAM_DATA frames in the "Recv" state.
   A receiver MAY send a STOP_SENDING frame in any state where it has
   not received a RESET_STREAM frame -- that is, states other than
   "Reset Recvd" or "Reset Read".  However, there is little value in
   sending a STOP_SENDING frame in the "Data Recvd" state, as all stream
   data has been received.  A sender could receive either of these two
   types of frames in any state as a result of delayed delivery of
   packets.
-/
/-- RFC 9000 3.3: "The receiver only sends MAX_STREAM_DATA frames in the
"Recv" state. A receiver MAY send a STOP_SENDING frame in any state where it
has not received a RESET_STREAM frame -- that is, states other than "Reset
Recvd" or "Reset Read"." -/
def ReceiverFrameOk (s : RecvStreamPhase) : Frame → Prop
  | .maxStreamData .. => s = .recv
  | .stopSending .. => s ≠ .resetRecvd ∧ s ≠ .resetRead
  | _ => True

/-! ## Bidirectional streams (RFC 9000 3.4, 4.4) -/

/- RFC 9000 §3.4, verbatim:

   A bidirectional stream is composed of sending and receiving parts.
   Implementations can represent states of the bidirectional stream as
   composites of sending and receiving stream states.  The simplest
   model presents the stream as "open" when either sending or receiving
   parts are in a non-terminal state and "closed" when both sending and
   receiving streams are in terminal states.

   Table 2 shows a more complex mapping of bidirectional stream states
   that loosely correspond to the stream states defined in HTTP/2
   [HTTP2].  This shows that multiple states on sending or receiving
   parts of streams are mapped to the same composite state.  Note that
   this is just one possibility for such a mapping; this mapping
   requires that data be acknowledged before the transition to a
   "closed" or "half-closed" state.

      +===================+=======================+=================+
      | Sending Part      | Receiving Part        | Composite State |
      +===================+=======================+=================+
      | No Stream / Ready | No Stream / Recv (*1) | idle            |
      +-------------------+-----------------------+-----------------+
      | Ready / Send /    | Recv / Size Known     | open            |
      | Data Sent         |                       |                 |
      +-------------------+-----------------------+-----------------+
      | Ready / Send /    | Data Recvd / Data     | half-closed     |
      | Data Sent         | Read                  | (remote)        |
      +-------------------+-----------------------+-----------------+
      | Ready / Send /    | Reset Recvd / Reset   | half-closed     |
      | Data Sent         | Read                  | (remote)        |
      +-------------------+-----------------------+-----------------+
      | Data Recvd        | Recv / Size Known     | half-closed     |
      |                   |                       | (local)         |
      +-------------------+-----------------------+-----------------+
      | Reset Sent /      | Recv / Size Known     | half-closed     |
      | Reset Recvd       |                       | (local)         |
      +-------------------+-----------------------+-----------------+
      | Reset Sent /      | Data Recvd / Data     | closed          |
      | Reset Recvd       | Read                  |                 |
      +-------------------+-----------------------+-----------------+
      | Reset Sent /      | Reset Recvd / Reset   | closed          |
      | Reset Recvd       | Read                  |                 |
      +-------------------+-----------------------+-----------------+
      | Data Recvd        | Data Recvd / Data     | closed          |
      |                   | Read                  |                 |
      +-------------------+-----------------------+-----------------+
      | Data Recvd        | Reset Recvd / Reset   | closed          |
      |                   | Read                  |                 |
      +-------------------+-----------------------+-----------------+

            Table 2: Possible Mapping of Stream States to HTTP/2

      |  Note (*1): A stream is considered "idle" if it has not yet been
      |  created or if the receiving part of the stream is in the "Recv"
      |  state without yet having received any frames.
-/
/-- A bidirectional stream at one endpoint: its sending and receiving parts. -/
structure Bidi where
  send : SendStreamPhase
  recv : RecvStreamPhase

/- RFC 9000 §4.4, verbatim:

   RESET_STREAM terminates one direction of a stream abruptly.  For a
   bidirectional stream, RESET_STREAM has no effect on data flow in the
   opposite direction.  Both endpoints MUST maintain flow control state
   for the stream in the unterminated direction until that direction
   enters a terminal state.
-/
/-- RFC 9000 4.4: "RESET_STREAM terminates one direction of a stream
abruptly. For a bidirectional stream, RESET_STREAM has no effect on data
flow in the opposite direction. Both endpoints MUST maintain flow control
state for the stream in the unterminated direction until that direction
enters a terminal state." An event on one part leaves the other part as it
was. -/
inductive BidiStep : Bidi → (SendEvent ⊕ RecvEvent) → Bidi → Prop
  | send {b e s} : SendStep b.send e s → BidiStep b (.inl e) { b with send := s }
  | recv {b e r} : RecvStep b.recv e r → BidiStep b (.inr e) { b with recv := r }

/-! ## Delivery (RFC 9000 2.2) -/

/- RFC 9000 §2.2, verbatim:

   Endpoints MUST be able to deliver stream data to an application as an
   ordered byte stream.  Delivering an ordered byte stream requires that
   an endpoint buffer any data that is received out of order, up to the
   advertised flow control limit.
-/
/-- RFC 9000 2.2: "Endpoints MUST be able to deliver stream data to an
application as an ordered byte stream. Delivering an ordered byte stream
requires that an endpoint buffer any data that is received out of order, up
to the advertised flow control limit." `received`: the stream bytes received
by offset; `delivered`: the bytes delivered so far, in order. Every
delivered byte is the received byte at its offset. -/
def OrderedDelivery (received : Nat → Option UInt8) (delivered : List UInt8) : Prop :=
  ∀ i (h : i < delivered.length), received i = some delivered[i]

/- RFC 9000 §2.2, verbatim:

   Endpoints MUST be able to deliver stream data to an application as an
   ordered byte stream.  Delivering an ordered byte stream requires that
   an endpoint buffer any data that is received out of order, up to the
   advertised flow control limit.
-/
/-- RFC 9000 2.2: "Endpoints MUST be able to deliver stream data to an
application as an ordered byte stream." Once every byte before offset `n`
has been received, the endpoint can deliver up to `n`: `canDeliver n`. -/
def DeliveryAvailable (received : Nat → Option UInt8) (canDeliver : Nat → Prop) : Prop :=
  ∀ n, (∀ i, i < n → received i ≠ none) → canDeliver n

/- RFC 9000 §2.2, verbatim:

   Endpoints MUST be able to deliver stream data to an application as an
   ordered byte stream.  Delivering an ordered byte stream requires that
   an endpoint buffer any data that is received out of order, up to the
   advertised flow control limit.
-/
/-- RFC 9000 2.2, the buffering half: a byte received out of order, at an
offset below the advertised limit, is kept until it is delivered. `kept`:
the bytes the endpoint holds after receiving `received`. -/
def OutOfOrderBuffered (advertisedLimit : Nat) (received kept : Nat → Option UInt8)
    (deliveredUpTo : Nat) : Prop :=
  ∀ i b, received i = some b → deliveredUpTo ≤ i → i < advertisedLimit → kept i = some b

/-! ## Solicited state transitions (RFC 9000 3.5) -/

/- RFC 9000 §3.5, verbatim:

   If the stream is in the "Recv" or "Size Known" state, the transport
   SHOULD signal this by sending a STOP_SENDING frame to prompt closure
   of the stream in the opposite direction.  This typically indicates
   that the receiving application is no longer reading data it receives
   from the stream, but it is not a guarantee that incoming data will be
   ignored.

   A STOP_SENDING frame requests that the receiving endpoint send a
   RESET_STREAM frame.  An endpoint that receives a STOP_SENDING frame
   MUST send a RESET_STREAM frame if the stream is in the "Ready" or
   "Send" state.  If the stream is in the "Data Sent" state, the
   endpoint MAY defer sending the RESET_STREAM frame until the packets
   containing outstanding data are acknowledged or declared lost.  If
   any outstanding data is declared lost, the endpoint SHOULD send a
   RESET_STREAM frame instead of retransmitting the data.
-/
/-- RFC 9000 3.5: "If the stream is in the "Data Sent" state, the endpoint
MAY defer sending the RESET_STREAM frame until the packets containing
outstanding data are acknowledged or declared lost. If any outstanding data
is declared lost, the endpoint SHOULD send a RESET_STREAM frame instead of
retransmitting the data." After a STOP_SENDING in Data Sent, data declared
lost is not retransmitted; a RESET_STREAM is sent. -/
def LostAfterStopRecommended (stopReceived lostDeclared retransmitted resetSent : Bool) : Prop :=
  stopReceived = true → lostDeclared = true → retransmitted = false ∧ resetSent = true

/- RFC 9000 §3.5, verbatim:

   An endpoint SHOULD copy the error code from the STOP_SENDING frame to
   the RESET_STREAM frame it sends, but it can use any application error
   code.  An endpoint that sends a STOP_SENDING frame MAY ignore the
   error code in any RESET_STREAM frames subsequently received for that
   stream.
-/
/-- RFC 9000 3.5: "An endpoint SHOULD copy the error code from the
STOP_SENDING frame to the RESET_STREAM frame it sends, but it can use any
application error code." -/
def ResetCodeRecommended (stopCode resetCode : Nat) : Prop := resetCode = stopCode

/- RFC 9000 §3.5, verbatim:

   STOP_SENDING SHOULD only be sent for a stream that has not been reset
   by the peer.  STOP_SENDING is most useful for streams in the "Recv"
   or "Size Known" state.
-/
/-- RFC 9000 3.5: "STOP_SENDING SHOULD only be sent for a stream that has not
been reset by the peer." -/
def StopSendingRecommended (resetByPeer : Bool) : Prop := resetByPeer = false

/-! ## Flow control duties (RFC 9000 4.1, 4.2, 4.6) -/

/- RFC 9000 §4.1, verbatim:

   If a sender has sent data up to the limit, it will be unable to send
   new data and is considered blocked.  A sender SHOULD send a
   STREAM_DATA_BLOCKED or DATA_BLOCKED frame to indicate to the receiver
   that it has data to write but is blocked by flow control limits.  If
   a sender is blocked for a period longer than the idle timeout
   (Section 10.1), the receiver might close the connection even when the
   sender has data that is available for transmission.  To keep the
   connection from closing, a sender that is flow control limited SHOULD
   periodically send a STREAM_DATA_BLOCKED or DATA_BLOCKED frame when it
   has no ack-eliciting packets in flight.
-/
/-- RFC 9000 4.1: "A sender SHOULD send a STREAM_DATA_BLOCKED or DATA_BLOCKED
frame to indicate to the receiver that it has data to write but is blocked
by flow control limits." "a sender that is flow control limited SHOULD
periodically send a STREAM_DATA_BLOCKED or DATA_BLOCKED frame when it has no
ack-eliciting packets in flight." `blocked`: the sender has data to write and
has sent up to the limit; `blockedSent`: it sent a blocked frame for that
limit; `ackElicitingInFlight`: it has ack-eliciting packets in flight;
`sentSinceIdle`: it sent a blocked frame since it last had none in flight. -/
def BlockedRecommended (blocked blockedSent ackElicitingInFlight sentSinceIdle : Bool) : Prop :=
  blocked = true → blockedSent = true ∧ (ackElicitingInFlight = false → sentSinceIdle = true)

/- RFC 9000 §4.2, verbatim:

   A blocked sender is not required to send STREAM_DATA_BLOCKED or
   DATA_BLOCKED frames.  Therefore, a receiver MUST NOT wait for a
   STREAM_DATA_BLOCKED or DATA_BLOCKED frame before sending a
   MAX_STREAM_DATA or MAX_DATA frame; doing so could result in the
   sender being blocked for the rest of the connection.  Even if the
   sender sends these frames, waiting for them will result in the sender
   being blocked for at least an entire round trip.
-/
/- RFC 9000 §4.6, verbatim:

   An endpoint that is unable to open a new stream due to the peer's
   limits SHOULD send a STREAMS_BLOCKED frame (Section 19.14).  This
   signal is considered useful for debugging.  An endpoint MUST NOT wait
   to receive this signal before advertising additional credit, since
   doing so will mean that the peer will be blocked for at least an
   entire round trip, and potentially indefinitely if the peer chooses
   not to send STREAMS_BLOCKED frames.
-/
/-- RFC 9000 4.2: "a receiver MUST NOT wait for a STREAM_DATA_BLOCKED or
DATA_BLOCKED frame before sending a MAX_STREAM_DATA or MAX_DATA frame". RFC
9000 4.6: "An endpoint MUST NOT wait to receive this signal before
advertising additional credit". `sendsCredit blockedSeen`: whether the
receiver, in a given state, sends credit, as a function of whether it has
received a blocked frame; credit it would send after the blocked frame it
sends without one. -/
def NoWaitForBlocked (sendsCredit : Bool → Bool) : Prop :=
  sendsCredit true = true → sendsCredit false = true

/- RFC 9000 §4.6, verbatim:

   An endpoint that is unable to open a new stream due to the peer's
   limits SHOULD send a STREAMS_BLOCKED frame (Section 19.14).  This
   signal is considered useful for debugging.  An endpoint MUST NOT wait
   to receive this signal before advertising additional credit, since
   doing so will mean that the peer will be blocked for at least an
   entire round trip, and potentially indefinitely if the peer chooses
   not to send STREAMS_BLOCKED frames.
-/
/-- RFC 9000 4.6: "An endpoint that is unable to open a new stream due to the
peer's limits SHOULD send a STREAMS_BLOCKED frame (Section 19.14)." -/
def StreamsBlockedRecommended (unableToOpen streamsBlockedSent : Bool) : Prop :=
  unableToOpen = true → streamsBlockedSent = true

/- RFC 9000 §4, verbatim:

   Data sent in CRYPTO frames is not flow controlled in the same way as
   stream data.  QUIC relies on the cryptographic protocol
   implementation to avoid excessive buffering of data; see [QUIC-TLS].
   To avoid excessive buffering at multiple layers, QUIC implementations
   SHOULD provide an interface for the cryptographic protocol
   implementation to communicate its buffering limits.
-/
/-- RFC 9000 4: "To avoid excessive buffering at multiple layers, QUIC
implementations SHOULD provide an interface for the cryptographic protocol
implementation to communicate its buffering limits." `cryptoLimit`: the
limit the cryptographic protocol communicated, which the CRYPTO buffer
(7.5) uses. -/
def CryptoLimitInterfaceRecommended (cryptoLimit : Option Nat) : Prop := cryptoLimit.isSome

end QuicSpec.Streams
