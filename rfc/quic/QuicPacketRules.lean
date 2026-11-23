import QuicProtoSpec
import QuicPathValidation

namespace QuicSpec

/- RFC 9000 §1.2, verbatim:

   The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT",
   "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and
   "OPTIONAL" in this document are to be interpreted as described in BCP
   14 [RFC2119] [RFC8174] when, and only when, they appear in all
   capitals, as shown here.
-/
/-- Whether a requirement is MUST (the receiver may not accept) or MAY /
SHOULD (the receiver may accept or report the error). -/
inductive Req | must | may
  deriving DecidableEq, Repr
/- RFC 9000 §3.1, verbatim:

   The sending part of a stream that the endpoint initiates (types 0 and
   2 for clients, 1 and 3 for servers) is opened by the application.
   The "Ready" state represents a newly created stream that is able to
   accept data from the application.  Stream data might be buffered in
   this state in preparation for sending.

   The sending part of a bidirectional stream initiated by a peer (type
   0 for a server, type 1 for a client) starts in the "Ready" state when
   the receiving part is created.

   In the "Send" state, an endpoint transmits -- and retransmits as
   necessary -- stream data in STREAM frames.  The endpoint respects the
   flow control limits set by its peer and continues to accept and
   process MAX_STREAM_DATA frames.  An endpoint in the "Send" state
   generates STREAM_DATA_BLOCKED frames if it is blocked from sending by
   stream flow control limits (Section 4.1).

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
-/
/-- RFC 9000 3.1 and 3.3: states that constrain transmission of stream
frames, including retransmission after FIN and cessation after reset. -/
inductive SendStreamPhase
  | ready | send | dataSent | dataRecvd | resetSent | resetRecvd
  deriving DecidableEq, Repr

/- RFC 9000 §3.2, verbatim:

   The receiving part of a stream initiated by a peer (types 1 and 3 for
   a client, or 0 and 2 for a server) is created when the first STREAM,
   STREAM_DATA_BLOCKED, or RESET_STREAM frame is received for that
   stream.  For bidirectional streams initiated by a peer, receipt of a
   MAX_STREAM_DATA or STOP_SENDING frame for the sending part of the
   stream also creates the receiving part.  The initial state for the
   receiving part of a stream is "Recv".

   In the "Recv" state, the endpoint receives STREAM and
   STREAM_DATA_BLOCKED frames.  Incoming data is buffered and can be
   reassembled into the correct order for delivery to the application.
   As data is consumed by the application and buffer space becomes
   available, the endpoint sends MAX_STREAM_DATA frames to allow the
   peer to send more data.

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

   Receiving a RESET_STREAM frame in the "Recv" or "Size Known" state
   causes the stream to enter the "Reset Recvd" state.  This might cause
   the delivery of stream data to the application to be interrupted.
-/
/-- RFC 9000 3.2, 3.3, 19.5 and 19.10: receiving stream states used when
sending STOP_SENDING and MAX_STREAM_DATA. -/
inductive RecvStreamPhase
  | recv | sizeKnown | dataRecvd | dataRead | resetRecvd | resetRead
  deriving DecidableEq, Repr
/- RFC 9000 §19.6, verbatim:

   Unlike STREAM frames, which include a stream ID indicating to which
   stream the data belongs, the CRYPTO frame carries data for a single
   stream per encryption level.  The stream does not have an explicit
   end, so CRYPTO frames do not have a FIN bit.
-/
/-- The CRYPTO bytes received at one encryption level, by stream offset
(19.6: "The stream does not have an explicit end, so CRYPTO frames do not
have a FIN bit"). A byte already received keeps its first value. -/
def cryptoAfter (m : Nat → Option UInt8) (off : Nat) (data : Bytes) : Nat → Option UInt8 :=
  fun i => match m i with
    | some b => some b
    | none => if off ≤ i then data[i - off]? else none

/- RFC 9001 §4.1.3, verbatim:

   QUIC CRYPTO frames only carry TLS handshake messages.  TLS alerts are
   turned into QUIC CONNECTION_CLOSE error codes; see Section 4.8.  TLS
   application data and other content types cannot be carried by QUIC at
   any encryption level; it is an error if they are received from the
   TLS stack.
-/
/-- `s` is the in-order part of the received CRYPTO bytes `m`: every byte
from offset 0 with no gap, up to the first missing offset. This is what the
QUIC layer hands to TLS (RFC 9001 4.1.3). -/
def CryptoInOrder (m : Nat → Option UInt8) (s : Bytes) : Prop :=
  (∀ i (h : i < s.length), m i = some s[i]) ∧ m s.length = none

/- RFC 9000 §7.4.1, verbatim:

   If 0-RTT data is accepted by the server, the server MUST NOT reduce
   any limits or alter any values that might be violated by the client
   with its 0-RTT data.  In particular, a server that accepts 0-RTT data
   MUST NOT set values for the following parameters (Section 18.2) that
   are smaller than the remembered values of the parameters.
-/
/-- RFC 9000 7.4.1: the transport parameters of a server that bound what a
client sends in 0-RTT, as stored with a session ticket: "a server that
accepts 0-RTT data MUST NOT set values for the following parameters (Section
18.2) that are smaller than the remembered values of the parameters":
active_connection_id_limit, initial_max_data,
initial_max_stream_data_bidi_local, initial_max_stream_data_bidi_remote,
initial_max_stream_data_uni, initial_max_streams_bidi and
initial_max_streams_uni. The names are the server's: bidi_local is its
limit for streams it opens, bidi_remote for streams the client opens. -/
structure ZeroRttLimits where
  activeConnectionIdLimit : Nat
  initialMaxData : Nat
  initialMaxStreamDataBidiLocal : Nat
  initialMaxStreamDataBidiRemote : Nat
  initialMaxStreamDataUni : Nat
  initialMaxStreamsBidi : Nat
  initialMaxStreamsUni : Nat

/- RFC 9000 §18.2, verbatim:

   initial_max_stream_data_bidi_local (0x05):  This parameter is an
      integer value specifying the initial flow control limit for
      locally initiated bidirectional streams.  This limit applies to
      newly created bidirectional streams opened by the endpoint that
      sends the transport parameter.  In client transport parameters,
      this applies to streams with an identifier with the least
      significant two bits set to 0x00; in server transport parameters,
      this applies to streams with the least significant two bits set to
      0x01.

   initial_max_stream_data_bidi_remote (0x06):  This parameter is an
      integer value specifying the initial flow control limit for peer-
      initiated bidirectional streams.  This limit applies to newly
      created bidirectional streams opened by the endpoint that receives
      the transport parameter.  In client transport parameters, this
      applies to streams with an identifier with the least significant
      two bits set to 0x01; in server transport parameters, this applies
      to streams with the least significant two bits set to 0x00.

   initial_max_stream_data_uni (0x07):  This parameter is an integer
      value specifying the initial flow control limit for unidirectional
      streams.  This limit applies to newly created unidirectional
      streams opened by the endpoint that receives the transport
      parameter.  In client transport parameters, this applies to
      streams with an identifier with the least significant two bits set
      to 0x03; in server transport parameters, this applies to streams
      with the least significant two bits set to 0x02.
-/
/-- 7.4.1 with 18.2: the remembered stream data limit for the data a client
sends on stream `s`: initial_max_stream_data_uni for a unidirectional
stream, initial_max_stream_data_bidi_remote for a bidirectional stream the
client opened, initial_max_stream_data_bidi_local for one the server
opened. -/
def ZeroRttLimits.streamData (r : ZeroRttLimits) (s : Nat) : Nat :=
  match streamDir s with
  | .uni => r.initialMaxStreamDataUni
  | .bidi =>
      if streamInitiator s = .client then r.initialMaxStreamDataBidiRemote
      else r.initialMaxStreamDataBidiLocal

/- RFC 9000 §18.2, verbatim:

   initial_max_streams_bidi (0x08):  The initial maximum bidirectional
      streams parameter is an integer value that contains the initial
      maximum number of bidirectional streams the endpoint that receives
      this transport parameter is permitted to initiate.  If this
      parameter is absent or zero, the peer cannot open bidirectional
      streams until a MAX_STREAMS frame is sent.  Setting this parameter
      is equivalent to sending a MAX_STREAMS (Section 19.11) of the
      corresponding type with the same value.

   initial_max_streams_uni (0x09):  The initial maximum unidirectional
      streams parameter is an integer value that contains the initial
      maximum number of unidirectional streams the endpoint that
      receives this transport parameter is permitted to initiate.  If
      this parameter is absent or zero, the peer cannot open
      unidirectional streams until a MAX_STREAMS frame is sent.  Setting
      this parameter is equivalent to sending a MAX_STREAMS
      (Section 19.11) of the corresponding type with the same value.
-/
/-- 7.4.1 with 18.2: the remembered limit on streams of one type. -/
def ZeroRttLimits.streams (r : ZeroRttLimits) : Dir → Nat
  | .bidi => r.initialMaxStreamsBidi
  | .uni => r.initialMaxStreamsUni

/- RFC 9000 §19.5, verbatim:

   A STOP_SENDING frame can be sent for streams in the "Recv" or "Size
   Known" states; see Section 3.2.  Receiving a STOP_SENDING frame for a
   locally initiated stream that has not yet been created MUST be
   treated as a connection error of type STREAM_STATE_ERROR.  An
   endpoint that receives a STOP_SENDING frame for a receive-only stream
   MUST terminate the connection with error STREAM_STATE_ERROR.
-/
/- RFC 9000 §19.8, verbatim:

   An endpoint MUST terminate the connection with error
   STREAM_STATE_ERROR if it receives a STREAM frame for a locally
   initiated stream that has not yet been created, or for a send-only
   stream.
-/
/- RFC 9000 §19.9, verbatim:

   All data sent in STREAM frames counts toward this limit.  The sum of
   the final sizes on all streams -- including streams in terminal
   states -- MUST NOT exceed the value advertised by a receiver.  An
   endpoint MUST terminate a connection with an error of type
   FLOW_CONTROL_ERROR if it receives more data than the maximum data
   value that it has sent.  This includes violations of remembered
   limits in Early Data; see Section 7.4.1.
-/
/- RFC 9000 §5.1.1, verbatim:

   When an endpoint issues a connection ID, it MUST accept packets that
   carry this connection ID for the duration of the connection or until
   its peer invalidates the connection ID via a RETIRE_CONNECTION_ID
   frame (Section 19.16).  Connection IDs that are issued and not
   retired are considered active; any active connection ID is valid for
   use with the current connection at any time, in any packet type.
   This includes the connection ID issued by the server via the
   preferred_address transport parameter.
-/
/- RFC 9000 §5.1.2, verbatim:

   An endpoint SHOULD limit the number of connection IDs it has retired
   locally for which RETIRE_CONNECTION_ID frames have not yet been
   acknowledged.  An endpoint SHOULD allow for sending and tracking a
   number of RETIRE_CONNECTION_ID frames of at least twice the value of
   the active_connection_id_limit transport parameter.  An endpoint MUST
   NOT forget a connection ID without retiring it, though it MAY choose
   to treat having connection IDs in need of retirement that exceed this
   limit as a connection error of type CONNECTION_ID_LIMIT_ERROR.
-/
/-- What a receiver knows when it checks a frame. Every field is something a
rule of section 19 (or 12.4/12.5) refers to. -/
structure RecvState where
  /-- The receiver's role. -/
  role : Role
  /-- Locally initiated streams this endpoint has created (19.5, 19.8, 19.10:
  "locally initiated stream that has not yet been created"). -/
  localCreated : Nat → Prop
  /-- RFC 9000 2.1 and 3.2: peer streams created so far, including lower
  numbered streams of the same type implicitly opened by a larger ID. -/
  peerCreated : Nat → Prop
  /-- The stream limit in force for the peer, by type: the larger of this
  endpoint's initial_max_streams_bidi / initial_max_streams_uni transport
  parameter (18.2, 4.6) and the largest Maximum Streams it sent in a
  MAX_STREAMS frame of that type (19.11). -/
  peerStreamLimit : Dir → Nat
  /-- The connection flow control limit in force for the peer: the larger of
  this endpoint's initial_max_data transport parameter (18.2, 4.1) and the
  largest Maximum Data it sent in a MAX_DATA frame (19.9). -/
  maxDataSent : Nat
  /-- The stream flow control limit in force for the peer, per stream: the
  larger of this endpoint's initial limit for the stream's type (18.2:
  initial_max_stream_data_bidi_local for a bidirectional stream this
  endpoint opened, initial_max_stream_data_bidi_remote for a bidirectional
  stream the peer opened, initial_max_stream_data_uni for a unidirectional
  stream the peer opened; 4.1) and the largest Maximum Stream Data it sent
  for the stream in a MAX_STREAM_DATA frame (19.10). -/
  maxStreamDataSent : Nat → Nat
  /-- Largest received offset (offset plus length) per stream (19.10, 4.5). -/
  highestRecv : Nat → Nat
  /-- RFC 9000 2.2 and 19.8: stream bytes retained for reassembly and
  optional detection of inconsistent retransmissions. -/
  streamRecv : Nat → Nat → Option UInt8
  /-- Sum of `highestRecv` over all streams: data counted toward MAX_DATA
  (19.9: "The sum of the final sizes on all streams"). -/
  connRecv : Nat
  /-- Final size of each stream, once known (4.5, 20.1 FINAL_SIZE_ERROR). -/
  finalSize : Nat → Option Nat
  /-- This endpoint sends packets with a zero-length Destination Connection
  ID (19.15). -/
  sendsZeroLenDcid : Prop
  /-- This endpoint provided a zero-length connection ID to the peer (19.16). -/
  ownCidZeroLen : Prop
  /-- Largest connection ID sequence number this endpoint sent to the peer
  (19.16). -/
  largestCidSeqSent : Nat
  /-- Every connection ID the peer issued so far, as (sequence, CID, token)
  (5.1.1, 19.15): the one it chose in the Source Connection ID field of its
  long header packets (sequence 0; its token is the server's
  stateless_reset_token transport parameter, and empty for a client, which
  sends no token for it, 18.2), the server's preferred_address connection ID
  (sequence 1, with the token preferred_address carries), and each
  NEW_CONNECTION_ID frame received. A real token is 16 bytes (19.15), so the
  empty one never equals a received token. -/
  peerCids : List (Nat × Bytes × Bytes)
  /-- Largest Retire Prior To received (19.15). -/
  largestRetirePriorTo : Nat
  /-- Sequence numbers of the active connection IDs the peer issued to this
  endpoint: issued (in the handshake as sequence 0, in preferred_address as
  1, or in NEW_CONNECTION_ID) and not retired (5.1.1: "Connection IDs that
  are issued and not retired are considered active"). No duplicates. -/
  activePeerSeqs : List Nat
  /-- Sequence numbers of the peer's connection IDs this endpoint has
  retired (5.1.2). -/
  retiredPeerSeqs : List Nat
  /-- This endpoint's active_connection_id_limit transport parameter
  (5.1.1). -/
  activeCidLimit : Nat
  /-- Connection IDs this endpoint has retired whose RETIRE_CONNECTION_ID
  frames are not yet acknowledged (5.1.2). -/
  pendingRetire : Nat
  /-- The limit this endpoint chose for `pendingRetire` (5.1.2: it "SHOULD
  allow for sending and tracking a number of RETIRE_CONNECTION_ID frames of
  at least twice the value of the active_connection_id_limit"). -/
  retireTrackLimit : Nat
  /-- PATH_CHALLENGE data this endpoint sent (19.18). -/
  challengesSent : List Bytes
  /-- Packet numbers this endpoint sent, per packet number space (13.1,
  19.3, 12.5). -/
  sentPns : Space → Nat → Prop
  /-- The 1-RTT key generation (RFC 9001 section 6: 0 for the first 1-RTT
  keys, plus one per key update) each 1-RTT packet this endpoint sent was
  protected with. -/
  sentGen : Nat → Option Nat
  /-- The CRYPTO bytes received so far at each encryption level, by stream
  offset (19.6), for the KeyUpdate rule of RFC 9001 section 6. -/
  cryptoRecv : Space → Nat → Option UInt8
  /-- RFC 9000 19.3: acknowledgments already received are irrevocable. -/
  ackedPns : Space → Nat → Prop
  /-- RFC 9000 19.7: distinct NEW_TOKEN values retained for future use. -/
  newTokens : List Bytes
  /-- RFC 9000 4.1, 19.9 and 19.10: the peer's current advertised limits,
  initialized from its transport parameters. -/
  maxDataRecv : Nat
  maxStreamDataRecv : Nat → Nat
  /-- RFC 9000 19.11: the peer's current cumulative stream limits. -/
  maxStreamsRecv : Dir → Nat
  /-- RFC 9000 3.5: the local sending state and highest offset sent, used
  to determine the RESET_STREAM response to STOP_SENDING. -/
  sendPhase : Nat → SendStreamPhase
  sentHighest : Nat → Nat
  /-- RFC 9000 19.20 and RFC 9001 4.1.2: confirmation at the client. -/
  handshakeConfirmed : Bool
  /-- RFC 9000 19.19: CONNECTION_CLOSE closes every remaining stream. -/
  connectionClosed : Bool
  /-- RFC 9000 7.4.1: at a server that accepted 0-RTT, the limits the client
  remembers from the connection its session ticket came from; none when no
  0-RTT was accepted. -/
  zeroRttLimits : Option ZeroRttLimits

/- RFC 9000 §19.9, verbatim:

   Maximum Data:  A variable-length integer indicating the maximum
      amount of data that can be sent on the entire connection, in units
      of bytes.
-/
/- RFC 9000 §4.5, verbatim:

   An endpoint will know the final size for a stream when the receiving
   part of the stream enters the "Size Known" or "Reset Recvd" state
   (Section 3).  The receiver MUST use the final size of the stream to
   account for all bytes sent on the stream in its connection-level flow
   controller.
-/
/-- RFC 9000 19.6, 19.9 and 19.10: stream offsets are finite, and the
connection counter is the sum of per-stream accounted offsets. In
particular, an infinite CRYPTO map cannot make in-order TLS parsing empty.
Closed streams may retain their offsets, as required for flow accounting. -/
def RecvStateOk (st : RecvState) : Prop :=
  st.maxDataSent ≤ varintMax ∧ (∀ s, st.maxStreamDataSent s ≤ varintMax) ∧
  (∀ d, st.peerStreamLimit d ≤ 2 ^ 60) ∧
  st.connRecv = ((List.range (varintMax + 1)).map st.highestRecv).sum ∧
  (∀ s, st.highestRecv s ≤ varintMax) ∧
  (∀ s, varintMax < s → st.highestRecv s = 0) ∧
  (∀ sp i, varintMax ≤ i → st.cryptoRecv sp i = none) ∧
  st.activePeerSeqs.Nodup ∧ st.retiredPeerSeqs.Nodup ∧
  (∀ seq ∈ st.activePeerSeqs, seq ∉ st.retiredPeerSeqs)

/-- The packet a frame arrived in. -/
structure PacketCtx where
  pt : PacketType
  /-- Sequence number of the connection ID in the packet's Destination
  Connection ID field, if known (19.16). -/
  dcidSeq : Option Nat
  /-- The 1-RTT key generation the packet was opened with (0 for other
  packet types; RFC 9001 section 6). -/
  keyGen : Nat

/- RFC 9000 §19.15, verbatim:

   Once a sender indicates a Retire Prior To value, smaller values sent
   in subsequent NEW_CONNECTION_ID frames have no effect.  A receiver
   MUST ignore any Retire Prior To fields that do not increase the
   largest received Retire Prior To value.
-/
/-- 19.15: the Retire Prior To in force after a NEW_CONNECTION_ID frame
("A receiver MUST ignore any Retire Prior To fields that do not increase the
largest received Retire Prior To value"). -/
def retireBoundAfter (st : RecvState) (rpt : Nat) : Nat := max st.largestRetirePriorTo rpt

/- RFC 9000 §19.15, verbatim:

   Transmission errors, timeouts, and retransmissions might cause the
   same NEW_CONNECTION_ID frame to be received multiple times.  Receipt
   of the same frame multiple times MUST NOT be treated as a connection
   error.  A receiver can use the sequence number supplied in the
   NEW_CONNECTION_ID frame to handle receiving the same
   NEW_CONNECTION_ID frame multiple times.
-/
/-- The active sequence numbers plus the one a NEW_CONNECTION_ID frame
carries, when it is new (a repeat of a known sequence number adds nothing;
19.15). -/
def withNewSeq (st : RecvState) (seq : Nat) : List Nat :=
  if seq ∈ st.activePeerSeqs ∨ seq ∈ st.retiredPeerSeqs then st.activePeerSeqs
  else seq :: st.activePeerSeqs

/- RFC 9000 §5.1.1, verbatim:

   A NEW_CONNECTION_ID frame might cause an endpoint to add some active
   connection IDs and retire others based on the value of the Retire
   Prior To field.  After processing a NEW_CONNECTION_ID frame and
   adding and retiring active connection IDs, if the number of active
   connection IDs exceeds the value advertised in its
   active_connection_id_limit transport parameter, an endpoint MUST
   close the connection with an error of type CONNECTION_ID_LIMIT_ERROR.
-/
/-- 5.1.1, 5.1.2: the active connection IDs "after processing a
NEW_CONNECTION_ID frame and adding and retiring active connection IDs":
every sequence number below the Retire Prior To in force is retired. -/
def activeAfterNcid (st : RecvState) (seq rpt : Nat) : List Nat :=
  (withNewSeq st seq).filter fun s => decide (retireBoundAfter st rpt ≤ s)

/- RFC 9000 §5.1.2, verbatim:

   An endpoint might need to stop accepting previously issued connection
   IDs in certain circumstances.  Such an endpoint can cause its peer to
   retire connection IDs by sending a NEW_CONNECTION_ID frame with an
   increased Retire Prior To field.  The endpoint SHOULD continue to
   accept the previously issued connection IDs until they are retired by
   the peer.  If the endpoint can no longer process the indicated
   connection IDs, it MAY close the connection.

   Upon receipt of an increased Retire Prior To field, the peer MUST
   stop using the corresponding connection IDs and retire them with
   RETIRE_CONNECTION_ID frames before adding the newly provided
   connection ID to the set of active connection IDs.  This ordering
   allows an endpoint to replace all active connection IDs without the
   possibility of a peer having no available connection IDs and without
   exceeding the limit the peer sets in the active_connection_id_limit
   transport parameter; see Section 18.2.  Failure to cease using the
   connection IDs when requested can result in connection failures, as
   the issuing endpoint might be unable to continue using the connection
   IDs with the active connection.
-/
/- RFC 9000 §19.15, verbatim:

   NEW_CONNECTION_ID Frame {
     Type (i) = 0x18,
     Sequence Number (i),
     Retire Prior To (i),
     Length (8),
     Connection ID (8..160),
     Stateless Reset Token (128),
   }

   Retire Prior To:  A variable-length integer indicating which
      connection IDs should be retired; see Section 5.1.2.
-/
/-- 5.1.2, 19.15: the connection IDs a NEW_CONNECTION_ID frame forces this
endpoint to retire. -/
def retiredByNcid (st : RecvState) (seq rpt : Nat) : List Nat :=
  (withNewSeq st seq).filter fun s => decide (s < retireBoundAfter st rpt)

/- RFC 9000 §4.5, verbatim:

   An endpoint will know the final size for a stream when the receiving
   part of the stream enters the "Size Known" or "Reset Recvd" state
   (Section 3).  The receiver MUST use the final size of the stream to
   account for all bytes sent on the stream in its connection-level flow
   controller.
-/
/- RFC 9000 §4.1, verbatim:

   A sender MUST ignore any MAX_STREAM_DATA or MAX_DATA frames that do
   not increase flow control limits.
-/
/- RFC 9000 §4.6, verbatim:

   Once a receiver advertises a stream limit using the MAX_STREAMS
   frame, advertising a smaller limit has no effect.  MAX_STREAMS frames
   that do not increase the stream limit MUST be ignored.
-/
/-- RFC 9000 4.5 and 19: receiving a frame in number space `sp` changes
the state used by later frames, including duplicate and flow accounting. -/
def RecvState.advanceFrame (st : RecvState) (sp : Space) : Frame → RecvState
  | .ack l _ fr rs _ =>
      { st with ackedPns := fun space pn =>
          st.ackedPns space pn ∨ (space = sp ∧ AckAcknowledges l fr rs pn) }
  | .newToken token =>
      { st with newTokens := if token ∈ st.newTokens then st.newTokens else st.newTokens ++ [token] }
  | .maxData n => { st with maxDataRecv := max st.maxDataRecv n }
  | .maxStreamData s n =>
      { st with maxStreamDataRecv := fun x =>
          if x = s then max (st.maxStreamDataRecv s) n else st.maxStreamDataRecv x }
  | .maxStreams d n =>
      { st with maxStreamsRecv := fun x =>
          if x = d then max (st.maxStreamsRecv d) n else st.maxStreamsRecv x }
  | .handshakeDone => { st with handshakeConfirmed := true }
  | .connectionCloseQuic .. | .connectionCloseApp .. => { st with connectionClosed := true }
  | .crypto off data =>
      { st with
        cryptoRecv := fun x => if x = sp then cryptoAfter (st.cryptoRecv x) off data else st.cryptoRecv x }
  | .stream s off data fin =>
      let e := off + data.length
      let old := st.highestRecv s
      let endOffset := match st.finalSize s with | some final => min e final | none => e
      let keptData := data.take (endOffset - off)
      let new := max old endOffset
      { st with
        streamRecv := fun x => if x = s then cryptoAfter (st.streamRecv s) off keptData else st.streamRecv x
        highestRecv := fun x => if x = s then new else st.highestRecv x
        connRecv := st.connRecv + (new - old)
        -- RFC 9000 4.5: an already known final size cannot change, even if
        -- the receiver elects not to report the recommended error.
        finalSize := fun x => if x = s ∧ fin = true ∧ old ≤ e then (st.finalSize x).or (some e)
          else st.finalSize x }
  | .resetStream s _ fs =>
      let old := st.highestRecv s
      let new := max old ((st.finalSize s).getD fs)
      { st with
        highestRecv := fun x => if x = s then new else st.highestRecv x
        connRecv := st.connRecv + (new - old)
        finalSize := fun x => if x = s ∧ old ≤ fs then (st.finalSize x).or (some fs) else st.finalSize x }
  | .newConnectionId seq rpt cid tok =>
      { st with
        peerCids := if (seq, cid, tok) ∈ st.peerCids then st.peerCids else st.peerCids ++ [(seq, cid, tok)]
        -- 19.15: Retire Prior To values that do not increase it are ignored.
        largestRetirePriorTo := retireBoundAfter st rpt
        activePeerSeqs := activeAfterNcid st seq rpt
        retiredPeerSeqs := st.retiredPeerSeqs ++ retiredByNcid st seq rpt
        pendingRetire := st.pendingRetire + (retiredByNcid st seq rpt).length }
  | _ => st

/- RFC 9000 §3.2, verbatim:

   Before a stream is created, all streams of the same type with lower-
   numbered stream IDs MUST be created.  This ensures that the creation
   order for streams is consistent on both endpoints.
-/
/- RFC 9000 §2.1, verbatim:

   The stream space for each type begins at the minimum value (0x00
   through 0x03, respectively); successive streams of each type are
   created with numerically increasing stream IDs.  A stream ID that is
   used out of order results in all streams of that type with lower-
   numbered stream IDs also being opened.
-/
/-- RFC 9000 2.1, 3.2 and 19.8: mentioning a peer stream opens every
lower stream of the same type before processing the frame's effect. -/
def RecvState.advance (st : RecvState) (sp : Space) (f : Frame) : RecvState :=
  let next := st.advanceFrame sp f
  match f.streamId? with
  | none => next
  | some s => { next with peerCreated := fun x => st.peerCreated x ∨
      (streamInitiator s ≠ st.role ∧ x ≤ s ∧ x % 4 = s % 4) }

/- RFC 9000 §19.11, verbatim:

   An endpoint MUST NOT open more streams than permitted by the current
   stream limit set by its peer.  For instance, a server that receives a
   unidirectional stream limit of 3 is permitted to open streams 3, 7,
   and 11, but not stream 15.  An endpoint MUST terminate a connection
   with an error of type STREAM_LIMIT_ERROR if a peer opens more streams
   than was permitted.  This includes violations of remembered limits in
   Early Data; see Section 7.4.1.
-/
/- RFC 9000 §20.1, verbatim:

   STREAM_LIMIT_ERROR (0x04):  An endpoint received a frame for a stream
      identifier that exceeded its advertised stream limit for the
      corresponding stream type.
-/
/-- A peer-initiated stream at or above the advertised limit (19.11:
"if a peer opens more streams than was permitted"; 20.1 STREAM_LIMIT_ERROR:
"a frame for a stream identifier that exceeded its advertised stream
limit"). -/
def OverLimit (st : RecvState) (s : Nat) : Prop :=
  streamInitiator s ≠ st.role ∧ streamIndex s ≥ st.peerStreamLimit (streamDir s)

/- RFC 9000 §19.5, verbatim:

   A STOP_SENDING frame can be sent for streams in the "Recv" or "Size
   Known" states; see Section 3.2.  Receiving a STOP_SENDING frame for a
   locally initiated stream that has not yet been created MUST be
   treated as a connection error of type STREAM_STATE_ERROR.  An
   endpoint that receives a STOP_SENDING frame for a receive-only stream
   MUST terminate the connection with error STREAM_STATE_ERROR.
-/
/- RFC 9000 §19.8, verbatim:

   An endpoint MUST terminate the connection with error
   STREAM_STATE_ERROR if it receives a STREAM frame for a locally
   initiated stream that has not yet been created, or for a send-only
   stream.
-/
/-- A locally initiated stream not yet created. -/
def LocalUncreated (st : RecvState) (s : Nat) : Prop :=
  streamInitiator s = st.role ∧ ¬ st.localCreated s

/- RFC 9000 §7.4.1, verbatim:

   When sending frames in 0-RTT packets, a client MUST only use
   remembered transport parameters; importantly, it MUST NOT use updated
   values that it learns from the server's updated transport parameters
   or from frames received in 1-RTT packets.  Updated values of
   transport parameters from the handshake apply only to 1-RTT packets.
   For instance, flow control limits from remembered transport
   parameters apply to all 0-RTT packets even if those values are
   increased by the handshake or by frames sent in 1-RTT packets.  A
   server MAY treat the use of updated transport parameters in 0-RTT as
   a connection error of type PROTOCOL_VIOLATION.
-/
/-- RFC 9000 7.4.1 and 17.2.3: a frame in a 0-RTT packet goes past a limit
the client remembers, with the error code of the limit it exceeds: "flow
control limits from remembered transport parameters apply to all 0-RTT
packets even if those values are increased by the handshake or by frames
sent in 1-RTT packets". Stream data and final sizes against the remembered
stream limit and initial_max_data (FLOW_CONTROL_ERROR, 4.1), and a stream
the client opens against the remembered stream count (STREAM_LIMIT_ERROR,
4.6). -/
inductive ZeroRttExceeds (r : ZeroRttLimits) (st : RecvState) : Frame → TransportError → Prop
  | streamData {s off data fin} : r.streamData s < off + data.length →
      ZeroRttExceeds r st (.stream s off data fin) .flowControlError
  | resetSize {s e fs} : r.streamData s < fs →
      ZeroRttExceeds r st (.resetStream s e fs) .flowControlError
  | connData {s off data fin} :
      r.initialMaxData < st.connRecv + (max (st.highestRecv s) (off + data.length) - st.highestRecv s) →
      ZeroRttExceeds r st (.stream s off data fin) .flowControlError
  | connReset {s e fs} :
      r.initialMaxData < st.connRecv + (max (st.highestRecv s) fs - st.highestRecv s) →
      ZeroRttExceeds r st (.resetStream s e fs) .flowControlError
  | streams {f s} : f.streamId? = some s → streamInitiator s = .client →
      r.streams (streamDir s) ≤ streamIndex s →
      ZeroRttExceeds r st f .streamLimitError

/- RFC 9000 §12.4, verbatim:

   For more details about these restrictions, see Section 12.5.  Note
   that all frames can appear in 1-RTT packets.  An endpoint MUST treat
   receipt of a frame in a packet type that is not permitted as a
   connection error of type PROTOCOL_VIOLATION.
-/
/- RFC 9000 §12.5, verbatim:

   Note that it is not possible to send the following frames in 0-RTT
   packets for various reasons: ACK, CRYPTO, HANDSHAKE_DONE, NEW_TOKEN,
   PATH_RESPONSE, and RETIRE_CONNECTION_ID.  A server MAY treat receipt
   of these frames in 0-RTT packets as a connection error of type
   PROTOCOL_VIOLATION.
-/
/- RFC 9000 §13.1, verbatim:

   An endpoint SHOULD treat receipt of an acknowledgment for a packet it
   did not send as a connection error of type PROTOCOL_VIOLATION, if it
   is able to detect the condition.  For further discussion of how this
   might be achieved, see Section 21.4.
-/
/- RFC 9001 §6.2, verbatim:

   An endpoint that receives an acknowledgment that is carried in a
   packet protected with old keys where any acknowledged packet was
   protected with newer keys MAY treat that as a connection error of
   type KEY_UPDATE_ERROR.  This indicates that a peer has received and
   acknowledged a packet that initiates a key update, but has not
   updated keys in response.
-/
/- RFC 9001 §6, verbatim:

   This mechanism replaces the key update mechanism of TLS, which relies
   on KeyUpdate messages sent using 1-RTT encryption keys.  Endpoints
   MUST NOT send a TLS KeyUpdate message.  Endpoints MUST treat the
   receipt of a TLS KeyUpdate message as a connection error of type
   0x010a, equivalent to a fatal TLS alert of unexpected_message; see
   Section 4.8.
-/
/- RFC 9000 §19.7, verbatim:

   Token:  An opaque blob that the client can use with a future Initial
      packet.  The token MUST NOT be empty.  A client MUST treat receipt
      of a NEW_TOKEN frame with an empty Token field as a connection
      error of type FRAME_ENCODING_ERROR.

   Clients MUST NOT send NEW_TOKEN frames.  A server MUST treat receipt
   of a NEW_TOKEN frame as a connection error of type
   PROTOCOL_VIOLATION.
-/
/- RFC 9000 §19.15, verbatim:

   Transmission errors, timeouts, and retransmissions might cause the
   same NEW_CONNECTION_ID frame to be received multiple times.  Receipt
   of the same frame multiple times MUST NOT be treated as a connection
   error.  A receiver can use the sequence number supplied in the
   NEW_CONNECTION_ID frame to handle receiving the same
   NEW_CONNECTION_ID frame multiple times.
-/
/- RFC 9000 §10.3.2, verbatim:

   The same stateless reset token MUST NOT be used for multiple
   connection IDs.  Endpoints are not required to compare new values
   against all previous values, but a duplicate value MAY be treated as
   a connection error of type PROTOCOL_VIOLATION.
-/
/- RFC 9000 §5.1.1, verbatim:

   A NEW_CONNECTION_ID frame might cause an endpoint to add some active
   connection IDs and retire others based on the value of the Retire
   Prior To field.  After processing a NEW_CONNECTION_ID frame and
   adding and retiring active connection IDs, if the number of active
   connection IDs exceeds the value advertised in its
   active_connection_id_limit transport parameter, an endpoint MUST
   close the connection with an error of type CONNECTION_ID_LIMIT_ERROR.
-/
/- RFC 9000 §5.1.2, verbatim:

   An endpoint SHOULD limit the number of connection IDs it has retired
   locally for which RETIRE_CONNECTION_ID frames have not yet been
   acknowledged.  An endpoint SHOULD allow for sending and tracking a
   number of RETIRE_CONNECTION_ID frames of at least twice the value of
   the active_connection_id_limit transport parameter.  An endpoint MUST
   NOT forget a connection ID without retiring it, though it MAY choose
   to treat having connection IDs in need of retirement that exceed this
   limit as a connection error of type CONNECTION_ID_LIMIT_ERROR.
-/
/- RFC 9000 §19.20, verbatim:

   A HANDSHAKE_DONE frame can only be sent by the server.  Servers MUST
   NOT send a HANDSHAKE_DONE frame before completing the handshake.  A
   server MUST treat receipt of a HANDSHAKE_DONE frame as a connection
   error of type PROTOCOL_VIOLATION.
-/
/- RFC 9000 §17.2.3, verbatim:

   A server SHOULD treat a violation of remembered limits
   (Section 7.4.1) as a connection error of an appropriate type (for
   instance, a FLOW_CONTROL_ERROR for exceeding stream data limits).
-/
/- RFC 9000 §7.4.1, verbatim:

   When sending frames in 0-RTT packets, a client MUST only use
   remembered transport parameters; importantly, it MUST NOT use updated
   values that it learns from the server's updated transport parameters
   or from frames received in 1-RTT packets.  Updated values of
   transport parameters from the handshake apply only to 1-RTT packets.
   For instance, flow control limits from remembered transport
   parameters apply to all 0-RTT packets even if those values are
   increased by the handshake or by frames sent in 1-RTT packets.  A
   server MAY treat the use of updated transport parameters in 0-RTT as
   a connection error of type PROTOCOL_VIOLATION.
-/
/-- Every receive-side error condition of a single frame, with its error
code and whether the RFC requires it. -/
inductive FrameViolation (ctx : PacketCtx) (st : RecvState) : Frame → TransportError → Req → Prop
  /-- 12.4: "An endpoint MUST treat receipt of a frame in a packet type that
  is not permitted as a connection error of type PROTOCOL_VIOLATION."
  17.2.4 states the same for Handshake packets. (12.5 lists ACK, CRYPTO,
  HANDSHAKE_DONE, NEW_TOKEN, PATH_RESPONSE as a MAY for 0-RTT; for those the
  Table 3 MUST of 12.4 already applies.) -/
  | notPermitted {f} : ¬ f.PermittedIn ctx.pt → FrameViolation ctx st f .protocolViolation .must
  /-- 12.5: RETIRE_CONNECTION_ID cannot be sent in 0-RTT; "A server MAY treat
  receipt of these frames in 0-RTT packets as a connection error of type
  PROTOCOL_VIOLATION." -/
  | retireIn0Rtt {seq} : ctx.pt = .zeroRtt →
      FrameViolation ctx st (.retireConnectionId seq) .protocolViolation .may
  /-- 19.3.1: a negative computed packet number. -/
  | ackNegative {l d fr rs ecn} : AckNegative l fr rs →
      FrameViolation ctx st (.ack l d fr rs ecn) .frameEncodingError .must
  /-- 13.1: "An endpoint SHOULD treat receipt of an acknowledgment for a
  packet it did not send as a connection error of type PROTOCOL_VIOLATION".
  An ACK acknowledges packets of the space it arrives in (12.5, 19.3), so a
  packet number sent only in another space counts as not sent. -/
  | ackUnsent {l d fr rs ecn pn} : AckAcknowledges l fr rs pn → ¬ st.sentPns ctx.pt.space pn →
      FrameViolation ctx st (.ack l d fr rs ecn) .protocolViolation .may
  /-- RFC 9001 6.2: "An endpoint that receives an acknowledgment that is
  carried in a packet protected with old keys where any acknowledged packet
  was protected with newer keys MAY treat that as a connection error of type
  KEY_UPDATE_ERROR." -/
  | ackFromOldKeys {l d fr rs ecn pn g} : ctx.pt = .oneRtt → AckAcknowledges l fr rs pn →
      st.sentGen pn = some g → g > ctx.keyGen →
      FrameViolation ctx st (.ack l d fr rs ecn) .keyUpdateError .may
  /-- 19.4: RESET_STREAM for a send-only stream. -/
  | resetSendOnly {s e fs} : SendOnly st.role s →
      FrameViolation ctx st (.resetStream s e fs) .streamStateError .must
  /-- 19.5: STOP_SENDING for a locally initiated stream not yet created. -/
  | stopUncreated {s e} : LocalUncreated st s →
      FrameViolation ctx st (.stopSending s e) .streamStateError .must
  /-- 19.5: STOP_SENDING for a receive-only stream. -/
  | stopRecvOnly {s e} : RecvOnly st.role s →
      FrameViolation ctx st (.stopSending s e) .streamStateError .must
  /-- 19.6: offset plus length above 2^62-1: FRAME_ENCODING_ERROR or
  CRYPTO_BUFFER_EXCEEDED. -/
  | cryptoTooFarFE {off data} : off + data.length > varintMax →
      FrameViolation ctx st (.crypto off data) .frameEncodingError .must
  | cryptoTooFarCB {off data} : off + data.length > varintMax →
      FrameViolation ctx st (.crypto off data) .cryptoBufferExceeded .must
  /-- RFC 9001 section 6: "Endpoints MUST treat the receipt of a TLS
  KeyUpdate message as a connection error of type 0x010a" (CRYPTO_ERROR with
  the unexpected_message alert, 10). The message is received once all of it
  is in the in-order CRYPTO stream of its level. -/
  | tlsKeyUpdate {off data s} :
      CryptoInOrder (cryptoAfter (st.cryptoRecv ctx.pt.space) off data) s →
      TlsMsgWhole tlsKeyUpdateType s →
      FrameViolation ctx st (.crypto off data) (.cryptoError 10) .must
  /-- The same error raised as soon as the msg_type byte of the KeyUpdate
  message is in order, before its body arrives: the message is a KeyUpdate
  from that byte on, so this is also allowed. -/
  | tlsKeyUpdateStarted {off data s} :
      CryptoInOrder (cryptoAfter (st.cryptoRecv ctx.pt.space) off data) s →
      TlsMsgStarted tlsKeyUpdateType s →
      FrameViolation ctx st (.crypto off data) (.cryptoError 10) .may
  /-- 19.7: "A client MUST treat receipt of a NEW_TOKEN frame with an empty
  Token field as a connection error of type FRAME_ENCODING_ERROR." -/
  | newTokenEmpty : st.role = .client →
      FrameViolation ctx st (.newToken []) .frameEncodingError .must
  /-- 19.7: "A server MUST treat receipt of a NEW_TOKEN frame as a connection
  error of type PROTOCOL_VIOLATION." -/
  | newTokenAtServer {tok} : st.role = .server →
      FrameViolation ctx st (.newToken tok) .protocolViolation .must
  /-- 19.8: STREAM for a locally initiated stream not yet created. -/
  | streamUncreated {s off data fin} : LocalUncreated st s →
      FrameViolation ctx st (.stream s off data fin) .streamStateError .must
  /-- 19.8: STREAM for a send-only stream. -/
  | streamSendOnly {s off data fin} : SendOnly st.role s →
      FrameViolation ctx st (.stream s off data fin) .streamStateError .must
  /-- RFC 9000 2.2 and 19.8: changed bytes at an already received offset
  may be reported; merely overlapping or repeating data is valid. -/
  | streamDataChanged {s off data fin i old} : i < data.length →
      st.streamRecv s (off + i) = some old → data[i]? ≠ some old →
      FrameViolation ctx st (.stream s off data fin) .protocolViolation .may
  /-- 19.8: offset plus length above 2^62-1: FRAME_ENCODING_ERROR or
  FLOW_CONTROL_ERROR. -/
  | streamTooFarFE {s off data fin} : off + data.length > varintMax →
      FrameViolation ctx st (.stream s off data fin) .frameEncodingError .must
  | streamTooFarFC {s off data fin} : off + data.length > varintMax →
      FrameViolation ctx st (.stream s off data fin) .flowControlError .must
  /-- 19.10: more data on a stream than the largest MAX_STREAM_DATA sent. -/
  | streamOverStreamLimit {s off data fin} : off + data.length > st.maxStreamDataSent s →
      FrameViolation ctx st (.stream s off data fin) .flowControlError .must
  /-- 19.10 with 4.5 (the final size is the data a RESET_STREAM accounts
  for): a final size above the stream limit. -/
  | resetOverStreamLimit {s e fs} : fs > st.maxStreamDataSent s →
      FrameViolation ctx st (.resetStream s e fs) .flowControlError .must
  /-- 19.9: more data on the connection than the largest MAX_DATA sent. -/
  | streamOverConnLimit {s off data fin} :
      st.connRecv + (max (st.highestRecv s) (off + data.length) - st.highestRecv s) > st.maxDataSent →
      FrameViolation ctx st (.stream s off data fin) .flowControlError .must
  | resetOverConnLimit {s e fs} :
      st.connRecv + (max (st.highestRecv s) fs - st.highestRecv s) > st.maxDataSent →
      FrameViolation ctx st (.resetStream s e fs) .flowControlError .must
  /-- 4.5 and 20.1 FINAL_SIZE_ERROR (1): data beyond a known final size
  (SHOULD). -/
  | streamBeyondFinal {s off data fin F} : st.finalSize s = some F → off + data.length > F →
      FrameViolation ctx st (.stream s off data fin) .finalSizeError .may
  /-- 20.1 FINAL_SIZE_ERROR (2): a final size below the data already received
  (SHOULD, 4.5). -/
  | streamFinalBelow {s off data} : off + data.length < st.highestRecv s →
      FrameViolation ctx st (.stream s off data true) .finalSizeError .may
  | resetFinalBelow {s e fs} : fs < st.highestRecv s →
      FrameViolation ctx st (.resetStream s e fs) .finalSizeError .may
  /-- 20.1 FINAL_SIZE_ERROR (3): a final size different from the one known
  (SHOULD, 4.5). -/
  | streamFinalChanged {s off data F} : st.finalSize s = some F → off + data.length ≠ F →
      FrameViolation ctx st (.stream s off data true) .finalSizeError .may
  | resetFinalChanged {s e fs F} : st.finalSize s = some F → fs ≠ F →
      FrameViolation ctx st (.resetStream s e fs) .finalSizeError .may
  /-- 19.10: MAX_STREAM_DATA for a locally initiated stream not yet created. -/
  | msdUncreated {s n} : LocalUncreated st s →
      FrameViolation ctx st (.maxStreamData s n) .streamStateError .must
  /-- 19.10: MAX_STREAM_DATA for a receive-only stream. -/
  | msdRecvOnly {s n} : RecvOnly st.role s →
      FrameViolation ctx st (.maxStreamData s n) .streamStateError .must
  /-- 19.11: Maximum Streams above 2^60. -/
  | maxStreamsTooBig {d n} : n > 2 ^ 60 →
      FrameViolation ctx st (.maxStreams d n) .frameEncodingError .must
  /-- 19.11, 20.1: a frame for a peer stream beyond the advertised limit. -/
  | overStreamLimit {f s} : f.streamId? = some s → OverLimit st s →
      FrameViolation ctx st f .streamLimitError .must
  /-- 19.13: STREAM_DATA_BLOCKED for a send-only stream. -/
  | sdbSendOnly {s n} : SendOnly st.role s →
      FrameViolation ctx st (.streamDataBlocked s n) .streamStateError .must
  /-- 19.14: Maximum Streams above 2^60: STREAM_LIMIT_ERROR or
  FRAME_ENCODING_ERROR. -/
  | streamsBlockedTooBigSL {d n} : n > 2 ^ 60 →
      FrameViolation ctx st (.streamsBlocked d n) .streamLimitError .must
  | streamsBlockedTooBigFE {d n} : n > 2 ^ 60 →
      FrameViolation ctx st (.streamsBlocked d n) .frameEncodingError .must
  /-- 19.15: Retire Prior To greater than Sequence Number. -/
  | ncidRetireAboveSeq {seq rpt cid tok} : rpt > seq →
      FrameViolation ctx st (.newConnectionId seq rpt cid tok) .frameEncodingError .must
  /-- 19.15: received while this endpoint sends zero-length DCIDs. -/
  | ncidZeroLen {seq rpt cid tok} : st.sendsZeroLenDcid →
      FrameViolation ctx st (.newConnectionId seq rpt cid tok) .protocolViolation .must
  /-- 19.15: a previously issued CID with a different token or sequence
  number, or a sequence number reused for a different CID (MAY). An exact
  repeat is not a violation ("MUST NOT be treated as a connection error"). -/
  | ncidConflict {seq rpt cid tok} :
      (∃ p ∈ st.peerCids,
        (p.2.1 = cid ∧ ((p.2.2 ≠ [] ∧ p.2.2 ≠ tok) ∨ p.1 ≠ seq)) ∨
        (p.1 = seq ∧ p.2.1 ≠ cid)) →
      FrameViolation ctx st (.newConnectionId seq rpt cid tok) .protocolViolation .may
  /-- 10.3.2: "The same stateless reset token MUST NOT be used for multiple
  connection IDs. Endpoints are not required to compare new values against
  all previous values, but a duplicate value MAY be treated as a connection
  error of type PROTOCOL_VIOLATION." A token already issued for a different
  connection ID. -/
  | ncidTokenReused {seq rpt cid tok} :
      (∃ p ∈ st.peerCids, p.2.2 = tok ∧ p.2.1 ≠ cid) →
      FrameViolation ctx st (.newConnectionId seq rpt cid tok) .protocolViolation .may
  /-- 5.1.1: "After processing a NEW_CONNECTION_ID frame and adding and
  retiring active connection IDs, if the number of active connection IDs
  exceeds the value advertised in its active_connection_id_limit transport
  parameter, an endpoint MUST close the connection with an error of type
  CONNECTION_ID_LIMIT_ERROR." -/
  | ncidOverLimit {seq rpt cid tok} : (activeAfterNcid st seq rpt).length > st.activeCidLimit →
      FrameViolation ctx st (.newConnectionId seq rpt cid tok) .connectionIdLimitError .must
  /-- 5.1.2: an endpoint "MAY choose to treat having connection IDs in need
  of retirement that exceed this limit as a connection error of type
  CONNECTION_ID_LIMIT_ERROR". -/
  | ncidRetireBacklog {seq rpt cid tok} :
      st.pendingRetire + (retiredByNcid st seq rpt).length > st.retireTrackLimit →
      FrameViolation ctx st (.newConnectionId seq rpt cid tok) .connectionIdLimitError .may
  /-- 19.16: a sequence number greater than any sent to the peer. -/
  | retireUnsent {seq} : seq > st.largestCidSeqSent →
      FrameViolation ctx st (.retireConnectionId seq) .protocolViolation .must
  /-- 19.16: refers to the packet's own Destination Connection ID (MAY). -/
  | retireOwnDcid {seq} : ctx.dcidSeq = some seq →
      FrameViolation ctx st (.retireConnectionId seq) .protocolViolation .may
  /-- 19.16: received by an endpoint that provided a zero-length CID. -/
  | retireZeroLen {seq} : st.ownCidZeroLen →
      FrameViolation ctx st (.retireConnectionId seq) .protocolViolation .must
  /-- 19.18: PATH_RESPONSE matching no PATH_CHALLENGE sent (MAY). -/
  | pathResponseUnmatched {d} : d ∉ st.challengesSent →
      FrameViolation ctx st (.pathResponse d) .protocolViolation .may
  /-- 19.20: "A server MUST treat receipt of a HANDSHAKE_DONE frame as a
  connection error of type PROTOCOL_VIOLATION." -/
  | handshakeDoneAtServer : st.role = .server →
      FrameViolation ctx st .handshakeDone .protocolViolation .must
  /-- 17.2.3: "A server SHOULD treat a violation of remembered limits
  (Section 7.4.1) as a connection error of an appropriate type (for
  instance, a FLOW_CONTROL_ERROR for exceeding stream data limits)." -/
  | zeroRttOverRemembered {f r e} : ctx.pt = .zeroRtt → st.zeroRttLimits = some r →
      ZeroRttExceeds r st f e → FrameViolation ctx st f e .may
  /-- 7.4.1: "A server MAY treat the use of updated transport parameters in
  0-RTT as a connection error of type PROTOCOL_VIOLATION." -/
  | zeroRttUpdatedParameters {f r e} : ctx.pt = .zeroRtt → st.zeroRttLimits = some r →
      ZeroRttExceeds r st f e → FrameViolation ctx st f .protocolViolation .may

/- RFC 9000 §12.4, verbatim:

   The Frame Type field uses a variable-length integer encoding (see
   Section 16), with one exception.  To ensure simple and efficient
   implementations of frame parsing, a frame type MUST use the shortest
   possible encoding.  For frame types defined in this document, this
   means a single-byte encoding, even though it is possible to encode
   these values as a two-, four-, or eight-byte variable-length integer.
   For instance, though 0x4001 is a legitimate two-byte encoding for a
   variable-length integer with a value of 1, PING frames are always
   encoded as a single byte with the value 0x01.  This rule applies to
   all current and future QUIC frame types.  An endpoint MAY treat the
   receipt of a frame type that uses a longer encoding than necessary as
   a connection error of type PROTOCOL_VIOLATION.
-/
/-- Violations across the frames of a payload, each frame checked in the
state left by the frames before it. -/
inductive ItemsViolation (ctx : PacketCtx) : RecvState → List (Frame × Bool) → TransportError → Req → Prop
  | head {st f m rest e r} : FrameViolation ctx st f e r → ItemsViolation ctx st ((f, m) :: rest) e r
  /-- 12.4: "An endpoint MAY treat the receipt of a frame type that uses a
  longer encoding than necessary as a connection error of type
  PROTOCOL_VIOLATION." -/
  | longType {st f rest} : ItemsViolation ctx st ((f, false) :: rest) .protocolViolation .may
  | tail {st f m rest e r} : ItemsViolation ctx (st.advance ctx.pt.space f) rest e r →
      ItemsViolation ctx st ((f, m) :: rest) e r

/- RFC 9000 §12.4, verbatim:

   The payload of a packet that contains frames MUST contain at least
   one frame, and MAY contain multiple frames and multiple frame types.
   An endpoint MUST treat receipt of a packet containing no frames as a
   connection error of type PROTOCOL_VIOLATION.  Frames always fit
   within a single QUIC packet and cannot span multiple packets.
-/
/-- Errors a receiver may raise for the decrypted payload `bs`. -/
def PayloadSpecificError (ctx : PacketCtx) (st : RecvState) (bs : Bytes) (e : TransportError) : Prop :=
  -- 12.4: "An endpoint MUST treat receipt of a packet containing no frames as
  -- a connection error of type PROTOCOL_VIOLATION."
  (bs = [] ∧ e = .protocolViolation) ∨
  ∃ items rest, PrefixParse bs items rest ∧
    (ItemsViolation ctx st items e .must ∨ ItemsViolation ctx st items e .may ∨
      -- 12.4 (unknown type) and 20.1 ("badly formatted"): FRAME_ENCODING_ERROR.
      (NoFrameAt rest ∧ e = .frameEncodingError))

/- RFC 9000 §11, verbatim:

   The most appropriate error code (Section 20) SHOULD be included in
   the frame that signals the error.  Where this specification
   identifies error conditions, it also identifies the error code that
   is used; though these are worded as requirements, different
   implementation strategies might lead to different errors being
   reported.  In particular, an endpoint MAY use any applicable error
   code when it detects an error condition; a generic error code (such
   as PROTOCOL_VIOLATION or INTERNAL_ERROR) can always be used in place
   of specific error codes.
-/
/-- RFC 9000 sections 11, 12.4 and 19: a specific frame error or the
generic replacement codes section 11 permits. -/
def PayloadErrorAllowed (ctx : PacketCtx) (st : RecvState) (bs : Bytes) (e : TransportError) : Prop :=
  RecvStateOk st ∧ ∃ specified, PayloadSpecificError ctx st bs specified ∧ ErrorCodeAllowed specified e

/- RFC 9000 §12.4, verbatim:

   The payload of a packet that contains frames MUST contain at least
   one frame, and MAY contain multiple frames and multiple frame types.
   An endpoint MUST treat receipt of a packet containing no frames as a
   connection error of type PROTOCOL_VIOLATION.  Frames always fit
   within a single QUIC packet and cannot span multiple packets.

   An endpoint MUST treat the receipt of a frame of unknown type as a
   connection error of type FRAME_ENCODING_ERROR.
-/
/-- The receiver may accept payload `bs` as the frames `fs` exactly when the
whole payload parses into at least one frame and no MUST rule is violated. -/
def PayloadAcceptAllowed (ctx : PacketCtx) (st : RecvState) (bs : Bytes) (fs : List Frame) : Prop :=
  RecvStateOk st ∧ bs ≠ [] ∧ ∃ items, PrefixParse bs items [] ∧ fs = items.map Prod.fst ∧
    ∀ e, ¬ ItemsViolation ctx st items e .must

/- RFC 9000 §19.17, verbatim:

   The recipient of this frame MUST generate a PATH_RESPONSE frame
   (Section 19.18) containing the same Data value.
-/
/- RFC 9000 §19.15, verbatim:

   An endpoint that receives a NEW_CONNECTION_ID frame with a sequence
   number smaller than the Retire Prior To field of a previously
   received NEW_CONNECTION_ID frame MUST send a corresponding
   RETIRE_CONNECTION_ID frame that retires the newly received connection
   ID, unless it has already done so for that sequence number.
-/
/- RFC 9000 §5.1.2, verbatim:

   Upon receipt of an increased Retire Prior To field, the peer MUST
   stop using the corresponding connection IDs and retire them with
   RETIRE_CONNECTION_ID frames before adding the newly provided
   connection ID to the set of active connection IDs.  This ordering
   allows an endpoint to replace all active connection IDs without the
   possibility of a peer having no available connection IDs and without
   exceeding the limit the peer sets in the active_connection_id_limit
   transport parameter; see Section 18.2.  Failure to cease using the
   connection IDs when requested can result in connection failures, as
   the issuing endpoint might be unable to continue using the connection
   IDs with the active connection.
-/
/-- What a receiver must do in response to frames it accepted (no error is
involved). -/
inductive ResponseDue (st : RecvState) : Frame → Frame → Prop
  /-- 19.17: "The recipient of this frame MUST generate a PATH_RESPONSE frame
  (Section 19.18) containing the same Data value." -/
  | pathResponse {d} : ResponseDue st (.pathChallenge d) (.pathResponse d)
  /-- 19.15: "An endpoint that receives a NEW_CONNECTION_ID frame with a
  sequence number smaller than the Retire Prior To field of a previously
  received NEW_CONNECTION_ID frame MUST send a corresponding
  RETIRE_CONNECTION_ID frame that retires the newly received connection ID,
  unless it has already done so for that sequence number." -/
  | retire {seq rpt cid tok} : seq < st.largestRetirePriorTo → seq ∉ st.retiredPeerSeqs →
      ResponseDue st (.newConnectionId seq rpt cid tok) (.retireConnectionId seq)
  /-- 5.1.2: "Upon receipt of an increased Retire Prior To field, the peer
  MUST stop using the corresponding connection IDs and retire them with
  RETIRE_CONNECTION_ID frames": every active connection ID below the new
  value. -/
  | retirePrior {seq rpt cid tok s} : rpt > st.largestRetirePriorTo →
      s ∈ st.activePeerSeqs → s < rpt →
      ResponseDue st (.newConnectionId seq rpt cid tok) (.retireConnectionId s)

/- RFC 9000 §3.5, verbatim:

   A STOP_SENDING frame requests that the receiving endpoint send a
   RESET_STREAM frame.  An endpoint that receives a STOP_SENDING frame
   MUST send a RESET_STREAM frame if the stream is in the "Ready" or
   "Send" state.  If the stream is in the "Data Sent" state, the
   endpoint MAY defer sending the RESET_STREAM frame until the packets
   containing outstanding data are acknowledged or declared lost.  If
   any outstanding data is declared lost, the endpoint SHOULD send a
   RESET_STREAM frame instead of retransmitting the data.
-/
/- RFC 9000 §19.17, verbatim:

   The recipient of this frame MUST generate a PATH_RESPONSE frame
   (Section 19.18) containing the same Data value.
-/
/- RFC 9000 §5.1.2, verbatim:

   Upon receipt of an increased Retire Prior To field, the peer MUST
   stop using the corresponding connection IDs and retire them with
   RETIRE_CONNECTION_ID frames before adding the newly provided
   connection ID to the set of active connection IDs.  This ordering
   allows an endpoint to replace all active connection IDs without the
   possibility of a peer having no available connection IDs and without
   exceeding the limit the peer sets in the active_connection_id_limit
   transport parameter; see Section 18.2.  Failure to cease using the
   connection IDs when requested can result in connection failures, as
   the issuing endpoint might be unable to continue using the connection
   IDs with the active connection.
-/
/-- RFC 9000 3.5, 19.5, 19.15 and 19.17: the required response frames.
STOP_SENDING requires one RESET_STREAM in Ready or Send; its error code is
an allowed choice, not a requirement to emit every possible error code.
Scheduling and retransmission do not require an immediate response packet. -/
def FrameResponsesOk (st : RecvState) (received : Frame) (responses : List Frame) : Prop :=
  (∀ f, ResponseDue st received f → f ∈ responses) ∧
  (∀ s requested, received = .stopSending s requested →
    (st.sendPhase s = .ready ∨ st.sendPhase s = .send) →
    ∃ chosen, chosen ≤ varintMax ∧ .resetStream s chosen (st.sentHighest s) ∈ responses)

/- RFC 9000 §4.6, verbatim:

   Once a receiver advertises a stream limit using the MAX_STREAMS
   frame, advertising a smaller limit has no effect.  MAX_STREAMS frames
   that do not increase the stream limit MUST be ignored.
-/
/- RFC 9000 §19.11, verbatim:

   Loss or reordering can cause an endpoint to receive a MAX_STREAMS
   frame with a lower stream limit than was previously received.
   MAX_STREAMS frames that do not increase the stream limit MUST be
   ignored.
-/
/-- 19.11: "MAX_STREAMS frames that do not increase the stream limit MUST be
ignored": the limit after a MAX_STREAMS frame. -/
def peerLimitAfter (current received : Nat) : Nat := max current received

/-! ## Sender rules for frames -/

/- RFC 9000 §13.1, verbatim:

   A packet MUST NOT be acknowledged until packet protection has been
   successfully removed and all frames contained in the packet have been
   processed.  For STREAM frames, this means the data has been enqueued
   in preparation to be received by the application protocol, but it
   does not require that data be delivered and consumed.
-/
/- RFC 9000 §8.2.1, verbatim:

   The endpoint MUST use unpredictable data in every PATH_CHALLENGE
   frame so that it can associate the peer's response with the
   corresponding PATH_CHALLENGE.
-/
/- RFC 9000 §5.1, verbatim:

   Connection IDs MUST NOT contain any information that can be used by
   an external observer (that is, one that does not cooperate with the
   issuer) to correlate them with other connection IDs for the same
   connection.  As a trivial example, this means the same connection ID
   MUST NOT be issued more than once on the same connection.
-/
/- RFC 9000 §10.3.2, verbatim:

   The stateless reset token MUST be difficult to guess.  In order to
   create a stateless reset token, an endpoint could randomly generate
   [RANDOM] a secret for every connection that it creates.  However,
   this presents a coordination problem when there are multiple
   instances in a cluster or a storage problem for an endpoint that
   might lose state.  Stateless reset specifically exists to handle the
   case where state is lost, so this approach is suboptimal.
-/
/- RFC 9000 §10.3, verbatim:

   To support this process, an endpoint issues a stateless reset token,
   which is a 16-byte value that is hard to guess.  If the peer
   subsequently receives a Stateless Reset, which is a UDP datagram that
   ends in that stateless reset token, the peer will immediately end the
   connection.
-/
/-- What a sender knows when it writes a frame. -/
structure SendCtx where
  role : Role
  pt : PacketType
  /-- 19.20: the server has completed the handshake. -/
  handshakeComplete : Prop
  /-- 19.15: this endpoint requires the peer to send zero-length DCIDs. -/
  requiresZeroLenDcid : Prop
  /-- 19.16: the peer provided a zero-length connection ID. -/
  peerCidZeroLen : Prop
  /-- Sequence number of the DCID of the packet being built (19.16). -/
  packetDcidSeq : Option Nat
  /-- The stream limit the peer has in force, by type: the larger of the
  peer's initial_max_streams_bidi / initial_max_streams_uni transport
  parameter (18.2, 4.6) and the largest Maximum Streams received in a
  MAX_STREAMS frame of that type (19.11). For 0-RTT packets the transport
  parameter is the value remembered from the earlier connection (7.4.1). -/
  peerStreamLimit : Dir → Nat
  /-- The connection flow control limit the peer has in force: the larger of
  the peer's initial_max_data transport parameter (18.2, 4.1) and the largest
  Maximum Data received in a MAX_DATA frame (19.9). For 0-RTT packets the
  transport parameter is the remembered value (7.4.1). -/
  peerMaxData : Nat
  /-- The stream flow control limit the peer has in force, per stream: the
  larger of the peer's initial limit for the stream's type (18.2:
  initial_max_stream_data_bidi_remote for a bidirectional stream this
  endpoint opened, initial_max_stream_data_bidi_local for a bidirectional
  stream the peer opened, initial_max_stream_data_uni for a unidirectional
  stream this endpoint opened; 4.1) and the largest Maximum Stream Data
  received for the stream in a MAX_STREAM_DATA frame (19.10). For 0-RTT
  packets the transport parameters are the remembered values (7.4.1). -/
  peerMaxStreamData : Nat → Nat
  /-- Peer-initiated streams whose receiving part this endpoint has created
  (3.2: on the first STREAM, STREAM_DATA_BLOCKED or RESET_STREAM frame for
  it, or MAX_STREAM_DATA or STOP_SENDING for a bidirectional one; 2.1: using
  a stream ID opens every lower-numbered stream of that type). Only these
  exist on the peer's side (3.1: the sending part of a peer-initiated
  bidirectional stream starts when the receiving part is created). -/
  peerStreamOpened : Nat → Prop
  /-- The peer's active_connection_id_limit transport parameter (5.1.1). -/
  peerActiveCidLimit : Nat
  /-- Packet numbers this endpoint received and fully processed, per packet
  number space (13.1: "A packet MUST NOT be acknowledged until packet
  protection has been successfully removed and all frames contained in the
  packet have been processed"). -/
  received : Space → Nat → Prop
  /-- RFC 9000 19.3.2: cumulative counts of received ECN-marked packets
  in each space, not merely packets covered by this ACK's ranges. -/
  ecnReceived : Space → EcnCounts
  /-- RFC 9000 13.4.1, used by 19.3.2: the endpoint can read and report
  ECN marks from received IP headers. -/
  ecnAccessible : Bool
  /-- RFC 9000 19.3 and 13.2.5: measured host-controlled delay for the
  largest acknowledged packet, in microseconds; excludes delays outside
  the endpoint's control. -/
  measuredAckDelay : Space → Nat → Nat
  /-- RFC 9000 19.3: the exponent this endpoint advertised. -/
  ackDelayExponent : Nat
  /-- RFC 9000 13.2.5 and 18.2: max_ack_delay expressed in microseconds. -/
  maxAckDelayMicros : Nat
  /-- RFC 9000 19.5, 19.10 and 3.3: local receiving states. -/
  recvPhase : Nat → RecvStreamPhase
  /-- RFC 9000 19.12 and 19.13: the limits at which blocking was observed
  for the notification being sent. These may precede a later limit update. -/
  dataBlockedAt : Option Nat
  streamBlockedAt : Nat → Option Nat
  /-- RFC 9000 19.19: triggering frame type, or none if unknown. -/
  closeFrameType : Option Nat
  /-- Largest sequence number among the connection IDs the peer issued to
  this endpoint (19.16). -/
  largestPeerCidSeq : Nat
  /-- The network path the packet is sent on (8.2.2). -/
  path : Nat
  /-- 8.2.1: the endpoint's unpredictable source for PATH_CHALLENGE data:
  `challengeSource i` is its `i`-th 8-byte output ("The endpoint MUST use
  unpredictable data in every PATH_CHALLENGE frame"). -/
  challengeSource : Nat → Bytes
  /-- The handshake is confirmed (RFC 9001 4.1.2: at the server when the
  handshake completes; at the client when HANDSHAKE_DONE is received, or,
  as it MAY choose, when a 1-RTT packet it sent is acknowledged). -/
  confirmed : Prop
  /-- The connection is being closed with an application error: the close a
  0-RTT or 1-RTT packet carries as a CONNECTION_CLOSE of type 0x1d (19.19,
  10.2.3). -/
  appClose : Prop
  /-- The bytes of the cryptographic handshake stream this endpoint sends
  at each encryption level, as TLS hands them to QUIC (RFC 9001 4.1.3; RFC
  9000 19.6: CRYPTO frames carry this stream, one per number space). -/
  cryptoStream : Space → Bytes
  /-- 5.1: the endpoint's connection ID generator: `cidSource seq` is the
  connection ID it issues with sequence number `seq`. The RFC requires of it:
  "Connection IDs MUST NOT contain any information that can be used by an
  external observer (that is, one that does not cooperate with the issuer)
  to correlate them with other connection IDs for the same connection". -/
  cidSource : Nat → Bytes
  /-- 10.3.2: the endpoint's stateless reset token generator:
  `resetTokenSource seq cid` is the token it issues for connection ID `cid`
  with sequence number `seq` (a random value per connection ID, or a
  pseudorandom function of a static key and the connection ID as 10.3.2
  describes). The RFC requires of it: "The stateless reset token MUST be
  difficult to guess"; 10.3: "a 16-byte value that is hard to guess". -/
  resetTokenSource : Nat → Bytes → Bytes

/- RFC 9000 §16, verbatim:

   The QUIC variable-length integer encoding reserves the two most
   significant bits of the first byte to encode the base-2 logarithm of
   the integer encoding length in bytes.  The integer value is encoded
   on the remaining bits, in network byte order.

   This means that integers are encoded on 1, 2, 4, or 8 bytes and can
   encode 6-, 14-, 30-, or 62-bit values, respectively.  Table 4
   summarizes the encoding properties.
-/
/- RFC 9000 §19.11, verbatim:

   Maximum Streams:  A count of the cumulative number of streams of the
      corresponding type that can be opened over the lifetime of the
      connection.  This value cannot exceed 2^60, as it is not possible
      to encode stream IDs larger than 2^62-1.  Receipt of a frame that
      permits opening of a stream larger than this limit MUST be treated
      as a connection error of type FRAME_ENCODING_ERROR.
-/
/-- RFC 9000 16, 18.2 and 19.11: values supplied by validated transport
parameters and MAX frames stay within their wire domains. In particular,
unbounded credit cannot silently disable the flow-control rules. -/
def SendCtxOk (c : SendCtx) : Prop :=
  c.peerMaxData ≤ varintMax ∧ (∀ s, c.peerMaxStreamData s ≤ varintMax) ∧
  (∀ d, c.peerStreamLimit d ≤ 2 ^ 60) ∧ c.ackDelayExponent ≤ 20

/- RFC 9000 §3.1, verbatim:

   The sending part of a stream that the endpoint initiates (types 0 and
   2 for clients, 1 and 3 for servers) is opened by the application.
   The "Ready" state represents a newly created stream that is able to
   accept data from the application.  Stream data might be buffered in
   this state in preparation for sending.
-/
/-- Sender-side state the rules read and frames change. -/
structure SendState where
  /-- RFC 9000 3.1, 3.3 and 19.4: current sending state per stream. -/
  streamPhase : Nat → SendStreamPhase
  /-- Per stream: one higher than the largest byte offset sent (4.5). -/
  sentHighest : Nat → Nat
  /-- RFC 9000 2.2 and 19.8: the immutable bytes already sent, by stream
  and offset, including bytes sent in packets subsequently lost. -/
  streamSent : Nat → Nat → Option UInt8
  /-- Sum of `sentHighest` over all streams (19.9). -/
  connSent : Nat
  /-- Per stream: the final size this endpoint sent (a STREAM frame with
  FIN, or a RESET_STREAM), once sent (4.5). -/
  finalSent : Nat → Option Nat
  /-- RFC 9000 13.3, applying to 19.4: a retransmitted RESET_STREAM
  preserves both its application error and final size. -/
  resetSent : Nat → Option (Nat × Nat)
  /-- Connection IDs this endpoint issued: (sequence, CID, token), the
  handshake one (sequence 0) and the preferred_address one (1) included. A
  connection ID issued without a token (a client's handshake one, 18.2) has
  the empty token here. -/
  cidsIssued : List (Nat × Bytes × Bytes)
  /-- Largest sequence number issued (5.1.1). -/
  lastCidSeq : Nat
  /-- Sequence numbers of issued connection IDs that are still active at
  the peer: not retired by a RETIRE_CONNECTION_ID from the peer and not
  below a Retire Prior To this endpoint sent (5.1.1, 5.1.2). -/
  ownActiveSeqs : List Nat
  /-- Largest Retire Prior To this endpoint sent (19.15). -/
  rptSent : Nat
  /-- Number of PATH_CHALLENGE frames this endpoint has sent: the next one
  carries the next output of the unpredictable source (8.2.1). -/
  challengesSent : Nat
  /-- PATH_CHALLENGE frames received from the peer and not yet answered,
  each with its Data and the network path it arrived on (8.2.2). Receiving a
  PATH_CHALLENGE adds an entry; sending its PATH_RESPONSE removes it. -/
  challengesToAnswer : List (Nat × Bytes)

/- RFC 9000 §19.9, verbatim:

   Maximum Data:  A variable-length integer indicating the maximum
      amount of data that can be sent on the entire connection, in units
      of bytes.
-/
/-- RFC 9000 19.9 and 19.10: the sender cannot lower its connection-level
usage independently of the stream offsets it has already sent. -/
def SendStateOk (ss : SendState) : Prop :=
  ss.connSent = ((List.range (varintMax + 1)).map ss.sentHighest).sum ∧
  (∀ s, ss.sentHighest s ≤ varintMax) ∧
  (∀ s, varintMax < s → ss.sentHighest s = 0) ∧ ss.ownActiveSeqs.Nodup

/- RFC 9000 §5.1.1, verbatim:

   An endpoint SHOULD ensure that its peer has a sufficient number of
   available and unused connection IDs.  Endpoints advertise the number
   of active connection IDs they are willing to maintain using the
   active_connection_id_limit transport parameter.  An endpoint MUST NOT
   provide more connection IDs than the peer's limit.  An endpoint MAY
   send connection IDs that temporarily exceed a peer's limit if the
   NEW_CONNECTION_ID frame also requires the retirement of any excess,
   by including a sufficiently large value in the Retire Prior To field.
-/
/- RFC 9000 §5.1.2, verbatim:

   An endpoint might need to stop accepting previously issued connection
   IDs in certain circumstances.  Such an endpoint can cause its peer to
   retire connection IDs by sending a NEW_CONNECTION_ID frame with an
   increased Retire Prior To field.  The endpoint SHOULD continue to
   accept the previously issued connection IDs until they are retired by
   the peer.  If the endpoint can no longer process the indicated
   connection IDs, it MAY close the connection.

   Upon receipt of an increased Retire Prior To field, the peer MUST
   stop using the corresponding connection IDs and retire them with
   RETIRE_CONNECTION_ID frames before adding the newly provided
   connection ID to the set of active connection IDs.  This ordering
   allows an endpoint to replace all active connection IDs without the
   possibility of a peer having no available connection IDs and without
   exceeding the limit the peer sets in the active_connection_id_limit
   transport parameter; see Section 18.2.  Failure to cease using the
   connection IDs when requested can result in connection failures, as
   the issuing endpoint might be unable to continue using the connection
   IDs with the active connection.
-/
/-- 5.1.1, 5.1.2: the connection IDs active at the peer after it processes
NEW_CONNECTION_ID `seq`, `rpt` from this endpoint. -/
def ownActiveAfter (ss : SendState) (seq rpt : Nat) : List Nat :=
  let w := if seq ∈ ss.cidsIssued.map Prod.fst then ss.ownActiveSeqs else seq :: ss.ownActiveSeqs
  w.filter fun s => decide (max ss.rptSent rpt ≤ s)

/- RFC 9000 §3.1, verbatim:

   The sending part of a stream that the endpoint initiates (types 0 and
   2 for clients, 1 and 3 for servers) is opened by the application.
   The "Ready" state represents a newly created stream that is able to
   accept data from the application.  Stream data might be buffered in
   this state in preparation for sending.
-/
/- RFC 9000 §8.2.2, verbatim:

   An endpoint MUST NOT send more than one PATH_RESPONSE frame in
   response to one PATH_CHALLENGE frame; see Section 13.3.  The peer is
   expected to send more PATH_CHALLENGE frames as necessary to evoke
   additional PATH_RESPONSE frames.
-/
/-- RFC 9000 3.1, 3.3, 4.5, 8.2.2 and 19: sending a frame on network
path `path` advances stream, connection-ID and response state. -/
def SendState.advance (ss : SendState) (path : Nat) : Frame → SendState
  | .pathChallenge _ => { ss with challengesSent := ss.challengesSent + 1 }
  -- 8.2.2: the PATH_RESPONSE answers one PATH_CHALLENGE received on this path.
  | .pathResponse d => { ss with challengesToAnswer := ss.challengesToAnswer.erase (path, d) }
  | .streamDataBlocked s _ =>
      { ss with streamPhase := fun x =>
          if x = s ∧ ss.streamPhase s = .ready then .send else ss.streamPhase x }
  | .stream s off data fin =>
      let old := ss.sentHighest s
      let new := max old (off + data.length)
      { ss with
        streamSent := fun x => if x = s then cryptoAfter (ss.streamSent s) off data else ss.streamSent x
        streamPhase := fun x => if x = s then (if fin then .dataSent else
          if ss.streamPhase s = .dataSent then .dataSent else .send) else ss.streamPhase x
        sentHighest := fun x => if x = s then new else ss.sentHighest x
        connSent := ss.connSent + (new - old)
        finalSent := fun x => if x = s ∧ fin = true then some (off + data.length) else ss.finalSent x }
  | .resetStream s error fs =>
      let old := ss.sentHighest s
      let new := max old fs
      { ss with
        resetSent := fun x => if x = s then some (error, fs) else ss.resetSent x
        streamPhase := fun x => if x = s then .resetSent else ss.streamPhase x
        sentHighest := fun x => if x = s then new else ss.sentHighest x
        connSent := ss.connSent + (new - old)
        finalSent := fun x => if x = s then some fs else ss.finalSent x }
  | .newConnectionId seq rpt cid tok =>
      { ss with
        cidsIssued :=
          if seq ∈ ss.cidsIssued.map Prod.fst then ss.cidsIssued else ss.cidsIssued ++ [(seq, cid, tok)]
        lastCidSeq := max ss.lastCidSeq seq
        ownActiveSeqs := ownActiveAfter ss seq rpt
        rptSent := max ss.rptSent rpt }
  | _ => ss

/- RFC 9000 §19.4, verbatim:

   An endpoint that receives a RESET_STREAM frame for a send-only stream
   MUST terminate the connection with error STREAM_STATE_ERROR.
-/
/- RFC 9000 §19.8, verbatim:

   An endpoint MUST terminate the connection with error
   STREAM_STATE_ERROR if it receives a STREAM frame for a locally
   initiated stream that has not yet been created, or for a send-only
   stream.
-/
/- RFC 9000 §19.13, verbatim:

   An endpoint that receives a STREAM_DATA_BLOCKED frame for a send-only
   stream MUST terminate the connection with error STREAM_STATE_ERROR.
-/
/-- Frames that act on this endpoint's sending part of a stream (19.4, 19.8,
19.13): the receiver closes with STREAM_STATE_ERROR when the stream is
send-only for it, that is receive-only for the sender. -/
def Frame.UsesSendPart : Frame → Prop
  | .stream .. | .resetStream .. | .streamDataBlocked .. => True
  | _ => False

/- RFC 9000 §19.5, verbatim:

   A STOP_SENDING frame can be sent for streams in the "Recv" or "Size
   Known" states; see Section 3.2.  Receiving a STOP_SENDING frame for a
   locally initiated stream that has not yet been created MUST be
   treated as a connection error of type STREAM_STATE_ERROR.  An
   endpoint that receives a STOP_SENDING frame for a receive-only stream
   MUST terminate the connection with error STREAM_STATE_ERROR.
-/
/- RFC 9000 §19.10, verbatim:

   A MAX_STREAM_DATA frame can be sent for streams in the "Recv" state;
   see Section 3.2.  Receiving a MAX_STREAM_DATA frame for a locally
   initiated stream that has not yet been created MUST be treated as a
   connection error of type STREAM_STATE_ERROR.  An endpoint that
   receives a MAX_STREAM_DATA frame for a receive-only stream MUST
   terminate the connection with error STREAM_STATE_ERROR.
-/
/-- Frames that act on this endpoint's receiving part of a stream (19.5,
19.10): the receiver closes when the stream is receive-only for it, that is
send-only for the sender. -/
def Frame.UsesRecvPart : Frame → Prop
  | .stopSending .. | .maxStreamData .. => True
  | _ => False

/- RFC 9000 §13.2.5, verbatim:

   An endpoint measures the delays intentionally introduced between the
   time the packet with the largest packet number is received and the
   time an acknowledgment is sent.  The endpoint encodes this
   acknowledgment delay in the ACK Delay field of an ACK frame; see
   Section 19.3.  This allows the receiver of the ACK frame to adjust
   for any intentional delays, which is important for getting a better
   estimate of the path RTT when acknowledgments are delayed.

   A packet might be held in the OS kernel or elsewhere on the host
   before being processed.  An endpoint MUST NOT include delays that it
   does not control when populating the ACK Delay field in an ACK frame.
   However, endpoints SHOULD include buffering delays caused by
   unavailability of decryption keys, since these delays can be large
   and are likely to be non-repeating.
-/
/- RFC 9000 §19.3, verbatim:

   ACK Frame {
     Type (i) = 0x02..0x03,
     Largest Acknowledged (i),
     ACK Delay (i),
     ACK Range Count (i),
     First ACK Range (i),
     ACK Range (..) ...,
     [ECN Counts (..)],
   }

   ACK Delay:  A variable-length integer encoding the acknowledgment
      delay in microseconds; see Section 13.2.5.  It is decoded by
      multiplying the value in the field by 2 to the power of the
      ack_delay_exponent transport parameter sent by the sender of the
      ACK frame; see Section 18.2.  Compared to simply expressing the
      delay as an integer, this encoding allows for a larger range of
      values within the same number of bytes, at the cost of lower
      resolution.
-/
/-- RFC 9000 19.3 and 13.2.5: the delay reports measured, controlled host
delay at the advertised resolution. The RFC does not prescribe rounding.
Reporting a delay beyond max_ack_delay is recommended rather than required,
so a smaller report is also permitted in that case. -/
def AckDelaySendOk (c : SendCtx) (largest field : Nat) : Prop :=
  let measured := c.measuredAckDelay c.pt.space largest
  let quantum := 2 ^ c.ackDelayExponent
  let reported := ackDelayMicros c.ackDelayExponent field
  (reported < measured + quantum ∧ measured < reported + quantum) ∨
    (c.maxAckDelayMicros < measured ∧ reported ≤ measured)

/- RFC 9000 §19.11, verbatim:

   An endpoint MUST NOT open more streams than permitted by the current
   stream limit set by its peer.  For instance, a server that receives a
   unidirectional stream limit of 3 is permitted to open streams 3, 7,
   and 11, but not stream 15.  An endpoint MUST terminate a connection
   with an error of type STREAM_LIMIT_ERROR if a peer opens more streams
   than was permitted.  This includes violations of remembered limits in
   Early Data; see Section 7.4.1.
-/
/- RFC 9001 §6, verbatim:

   This mechanism replaces the key update mechanism of TLS, which relies
   on KeyUpdate messages sent using 1-RTT encryption keys.  Endpoints
   MUST NOT send a TLS KeyUpdate message.  Endpoints MUST treat the
   receipt of a TLS KeyUpdate message as a connection error of type
   0x010a, equivalent to a fatal TLS alert of unexpected_message; see
   Section 4.8.
-/
/- RFC 9000 §19.7, verbatim:

   Token:  An opaque blob that the client can use with a future Initial
      packet.  The token MUST NOT be empty.  A client MUST treat receipt
      of a NEW_TOKEN frame with an empty Token field as a connection
      error of type FRAME_ENCODING_ERROR.
-/
/- RFC 9000 §4.5, verbatim:

   An endpoint MUST NOT send data on a stream at or beyond the final
   size.

   Once a final size for a stream is known, it cannot change.  If a
   RESET_STREAM or STREAM frame is received indicating a change in the
   final size for the stream, an endpoint SHOULD respond with an error
   of type FINAL_SIZE_ERROR; see Section 11 for details on error
   handling.  A receiver SHOULD treat receipt of data at or beyond the
   final size as an error of type FINAL_SIZE_ERROR, even after a stream
   is closed.  Generating these errors is not mandatory, because
   requiring that an endpoint generate these errors also means that the
   endpoint needs to maintain the final size state for closed streams,
   which could mean a significant state commitment.
-/
/- RFC 9000 §5.1.1, verbatim:

   Additional connection IDs are communicated to the peer using
   NEW_CONNECTION_ID frames (Section 19.15).  The sequence number on
   each newly issued connection ID MUST increase by 1.  The connection
   ID that a client selects for the first Destination Connection ID
   field it sends and any connection ID provided by a Retry packet are
   not assigned sequence numbers.
-/
/- RFC 9000 §5.1, verbatim:

   Connection IDs MUST NOT contain any information that can be used by
   an external observer (that is, one that does not cooperate with the
   issuer) to correlate them with other connection IDs for the same
   connection.  As a trivial example, this means the same connection ID
   MUST NOT be issued more than once on the same connection.
-/
/- RFC 9000 §10.3.2, verbatim:

   The same stateless reset token MUST NOT be used for multiple
   connection IDs.  Endpoints are not required to compare new values
   against all previous values, but a duplicate value MAY be treated as
   a connection error of type PROTOCOL_VIOLATION.
-/
/- RFC 9000 §5.1.1, verbatim:

   An endpoint SHOULD ensure that its peer has a sufficient number of
   available and unused connection IDs.  Endpoints advertise the number
   of active connection IDs they are willing to maintain using the
   active_connection_id_limit transport parameter.  An endpoint MUST NOT
   provide more connection IDs than the peer's limit.  An endpoint MAY
   send connection IDs that temporarily exceed a peer's limit if the
   NEW_CONNECTION_ID frame also requires the retirement of any excess,
   by including a sufficiently large value in the Retire Prior To field.
-/
/- RFC 9000 §19.16, verbatim:

   Receipt of a RETIRE_CONNECTION_ID frame containing a sequence number
   greater than any previously sent to the peer MUST be treated as a
   connection error of type PROTOCOL_VIOLATION.
-/
/- RFC 9000 §12.5, verbatim:

   Note that it is not possible to send the following frames in 0-RTT
   packets for various reasons: ACK, CRYPTO, HANDSHAKE_DONE, NEW_TOKEN,
   PATH_RESPONSE, and RETIRE_CONNECTION_ID.  A server MAY treat receipt
   of these frames in 0-RTT packets as a connection error of type
   PROTOCOL_VIOLATION.
-/
/- RFC 9000 §8.2.1, verbatim:

   The endpoint MUST use unpredictable data in every PATH_CHALLENGE
   frame so that it can associate the peer's response with the
   corresponding PATH_CHALLENGE.
-/
/- RFC 9000 §8.2.2, verbatim:

   A PATH_RESPONSE frame MUST be sent on the network path where the
   PATH_CHALLENGE frame was received.  This ensures that path validation
   by a peer only succeeds if the path is functional in both directions.
   This requirement MUST NOT be enforced by the endpoint that initiates
   path validation, as that would enable an attack on migration; see
   Section 9.3.3.

   An endpoint MUST NOT send more than one PATH_RESPONSE frame in
   response to one PATH_CHALLENGE frame; see Section 13.3.  The peer is
   expected to send more PATH_CHALLENGE frames as necessary to evoke
   additional PATH_RESPONSE frames.
-/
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

   Sending a CONNECTION_CLOSE of type 0x1d in an Initial or Handshake
   packet could expose application state or be used to alter application
   state.  A CONNECTION_CLOSE of type 0x1d MUST be replaced by a
   CONNECTION_CLOSE of type 0x1c when sending the frame in Initial or
   Handshake packets.  Otherwise, information about the application
   state might be revealed.  Endpoints MUST clear the value of the
   Reason Phrase field and SHOULD use the APPLICATION_ERROR code when
   converting to a CONNECTION_CLOSE of type 0x1c.
-/
/-- Every MUST / MUST NOT on sending a single frame. A sender must never
send a frame its receiver is required (MUST) to close on, so each receive
MUST of `FrameViolation` that depends on the sender's choice has a sender
rule here. -/
def FrameSendOk (c : SendCtx) (ss : SendState) (f : Frame) : Prop :=
  -- 12.4, 12.5, 17.2.2, 17.2.4: only frames permitted in the packet type.
  f.PermittedIn c.pt ∧
  (∀ s, f.streamId? = some s →
    -- 19.11: "An endpoint MUST NOT open more streams than permitted"; any
    -- frame naming a stream opens it at the peer (3.2), and the peer closes
    -- with STREAM_LIMIT_ERROR on any frame for a stream over the limit.
    (streamInitiator s = c.role → streamIndex s < c.peerStreamLimit (streamDir s)) ∧
    -- 3.1, 3.2 with 19.5, 19.8, 19.10: no frame for a peer-initiated stream
    -- the peer has not created.
    (streamInitiator s ≠ c.role → c.peerStreamOpened s) ∧
    -- 19.4, 19.8, 19.13: no STREAM, RESET_STREAM or STREAM_DATA_BLOCKED on
    -- a stream this endpoint cannot send on.
    (f.UsesSendPart → ¬ RecvOnly c.role s ∧
      ss.streamPhase s ≠ .dataRecvd ∧ ss.streamPhase s ≠ .resetRecvd) ∧
    -- 19.5, 19.10: no STOP_SENDING or MAX_STREAM_DATA on a stream this
    -- endpoint cannot receive on.
    (f.UsesRecvPart → ¬ SendOnly c.role s)) ∧
  match f with
  | .ack l delay fr rs ecn =>
      ¬ AckNegative l fr rs ∧
      -- 12.5 and 19.3: an ACK frame only acknowledges packet numbers of the
      -- space of its packet; 13.1: only packets received and processed.
      (∀ pn, AckAcknowledges l fr rs pn → c.received c.pt.space pn) ∧
      -- 19.3.2: ECN fields report cumulative counts for this space.
      (∀ e, ecn = some e → e = c.ecnReceived c.pt.space) ∧
      (c.ecnAccessible = false → ecn = none) ∧
      (c.ecnAccessible = true →
        let e := c.ecnReceived c.pt.space
        e.ect0 + e.ect1 + e.ce > 0 → ecn = some e) ∧
      AckDelaySendOk c l delay
  | .crypto off data =>
      off + data.length ≤ varintMax ∧
      -- 19.6: the frame carries the stream bytes at its offset.
      off + data.length ≤ (c.cryptoStream c.pt.space).length ∧
      data = ((c.cryptoStream c.pt.space).drop off).take data.length ∧
      -- RFC 9001 section 6: "Endpoints MUST NOT send a TLS KeyUpdate
      -- message": no byte of one, its msg_type byte included, is sent.
      ¬ TlsMsgStarted tlsKeyUpdateType ((c.cryptoStream c.pt.space).take (off + data.length))
  -- 19.7: only servers send NEW_TOKEN; "The token MUST NOT be empty."
  | .newToken tok => c.role = .server ∧ tok ≠ []
  | .stream s off data fin =>
      -- 19.4, 3.3: no transmission or retransmission after RESET_STREAM.
      ss.streamPhase s ≠ .resetSent ∧
      -- 2.2: data at an offset cannot change on retransmission.
      (∀ i old, i < data.length → ss.streamSent s (off + i) = some old → data[i]? = some old) ∧
      off + data.length ≤ varintMax ∧
      -- 19.10: data MUST NOT exceed the largest MAX_STREAM_DATA advertised.
      off + data.length ≤ c.peerMaxStreamData s ∧
      -- 19.9: total data MUST NOT exceed the MAX_DATA advertised.
      (ss.advance c.path f).connSent ≤ c.peerMaxData ∧
      -- 4.5: "An endpoint MUST NOT send data on a stream at or beyond the
      -- final size"; "Once a final size for a stream is known, it cannot
      -- change".
      (∀ F, ss.finalSent s = some F → off + data.length ≤ F ∧ (fin = true → off + data.length = F)) ∧
      -- 4.5: the final size is one higher than the largest offset sent.
      (fin = true → ss.sentHighest s ≤ off + data.length)
  | .resetStream s error fs =>
      fs ≤ c.peerMaxStreamData s ∧ (ss.advance c.path f).connSent ≤ c.peerMaxData ∧
      (∀ old, ss.resetSent s = some old → old = (error, fs)) ∧
      -- 4.5: the Final Size is the final size of the stream: one higher
      -- than the largest offset sent (zero if none), and it cannot change.
      fs = ss.sentHighest s ∧
      (∀ F, ss.finalSent s = some F → fs = F)
  -- 19.11, 19.14: the count cannot exceed 2^60.
  | .maxStreams _ n => n ≤ 2 ^ 60
  | .streamsBlocked d n => n ≤ 2 ^ 60 ∧ n = c.peerStreamLimit d
  -- 19.12 and 19.13: fields identify the limit at which blocking occurred.
  | .dataBlocked n => c.dataBlockedAt = some n
  | .streamDataBlocked s n =>
      ss.streamPhase s ≠ .resetSent ∧ c.streamBlockedAt s = some n
  -- 19.10 and 3.3: only while receiving, before final size is known.
  | .maxStreamData s _ => c.recvPhase s = .recv
  -- 3.3: "A receiver MAY send a STOP_SENDING frame in any state where it has
  -- not received a RESET_STREAM frame"; 3.5: "STOP_SENDING SHOULD only be
  -- sent for a stream that has not been reset by the peer". No MUST limits
  -- STOP_SENDING by state; the SHOULD is `QuicSpec.Streams.StopSendingRecommended`.
  | .newConnectionId seq rpt cid tok =>
      -- 19.15: Retire Prior To MUST be at most the Sequence Number; not sent
      -- while requiring zero-length DCIDs.
      rpt ≤ seq ∧ ¬ c.requiresZeroLenDcid ∧
      -- 5.1.1: "The sequence number on each newly issued connection ID MUST
      -- increase by 1"; 5.1: "the same connection ID MUST NOT be issued more
      -- than once". Otherwise the frame repeats one already issued (19.15:
      -- the same frame may be received several times).
      -- A newly issued connection ID and its token come from the endpoint's
      -- uncorrelated connection ID source (5.1) and hard-to-guess token
      -- source (10.3.2).
      ((seq = ss.lastCidSeq + 1 ∧ cid ∉ ss.cidsIssued.map (fun x => x.2.1) ∧
          cid = c.cidSource seq ∧ tok = c.resetTokenSource seq cid) ∨
        (seq, cid, tok) ∈ ss.cidsIssued) ∧
      -- 10.3.2: "The same stateless reset token MUST NOT be used for multiple
      -- connection IDs."
      (∀ p ∈ ss.cidsIssued, p.2.2 = tok → p.2.1 = cid) ∧
      -- 5.1.1: "An endpoint MUST NOT provide more connection IDs than the
      -- peer's limit", unless Retire Prior To retires the excess.
      (ownActiveAfter ss seq rpt).length ≤ c.peerActiveCidLimit
  | .retireConnectionId seq =>
      -- 19.16: not if the peer gave a zero-length CID; MUST NOT refer to the
      -- packet's own DCID; the peer closes on a sequence number "greater
      -- than any previously sent to the peer".
      ¬ c.peerCidZeroLen ∧ c.packetDcidSeq ≠ some seq ∧ seq ≤ c.largestPeerCidSeq ∧
      -- 12.5: "it is not possible to send the following frames in 0-RTT
      -- packets ... RETIRE_CONNECTION_ID", which a server MAY treat as a
      -- PROTOCOL_VIOLATION (`FrameViolation.retireIn0Rtt`).
      c.pt ≠ .zeroRtt
  -- 19.20: only the server, and not before the handshake completes.
  | .handshakeDone => c.role = .server ∧ c.handshakeComplete
  -- 8.2.1: "The endpoint MUST use unpredictable data in every PATH_CHALLENGE
  -- frame": the next output of the unpredictable source.
  | .pathChallenge d => d = c.challengeSource ss.challengesSent
  -- 8.2.2: a PATH_RESPONSE answers a PATH_CHALLENGE received and not yet
  -- answered ("An endpoint MUST NOT send more than one PATH_RESPONSE frame in
  -- response to one PATH_CHALLENGE frame"), on the path it arrived on ("A
  -- PATH_RESPONSE frame MUST be sent on the network path where the
  -- PATH_CHALLENGE frame was received"). Sending removes the entry
  -- (`SendState.advance`).
  | .pathResponse d => (c.path, d) ∈ ss.challengesToAnswer
  -- 10.2.3: "After the handshake is confirmed ..., an endpoint MUST send any
  -- CONNECTION_CLOSE frames in a 1-RTT packet." "A CONNECTION_CLOSE of type
  -- 0x1d MUST be replaced by a CONNECTION_CLOSE of type 0x1c when sending the
  -- frame in Initial or Handshake packets" (Table 3 forbids 0x1d there);
  -- "Endpoints MUST clear the value of the Reason Phrase field and SHOULD use
  -- the APPLICATION_ERROR code when converting": the Reason Phrase of the
  -- converted frame is empty, and its error code is a choice.
  | .connectionCloseQuic _ ft reason =>
      ft = c.closeFrameType.getD 0 ∧
      (c.confirmed → c.pt = .oneRtt) ∧
      ((c.pt = .initial ∨ c.pt = .handshake) → c.appClose → reason = [])
  | .connectionCloseApp _ _ => c.confirmed → c.pt = .oneRtt
  | _ => True

/- RFC 9000 §12.4, verbatim:

   The payload of QUIC packets, after removing packet protection,
   consists of a sequence of complete frames, as shown in Figure 11.
   Version Negotiation, Stateless Reset, and Retry packets do not
   contain frames.

   The payload of a packet that contains frames MUST contain at least
   one frame, and MAY contain multiple frames and multiple frame types.
   An endpoint MUST treat receipt of a packet containing no frames as a
   connection error of type PROTOCOL_VIOLATION.  Frames always fit
   within a single QUIC packet and cannot span multiple packets.
-/
/-- Frames a sender may put in one packet, checked in order. -/
inductive FramesSendOk (c : SendCtx) : SendState → List Frame → Prop
  | nil {ss} : FramesSendOk c ss []
  | cons {ss f fs} : FrameSendOk c ss f → FramesSendOk c (ss.advance c.path f) fs →
      FramesSendOk c ss (f :: fs)

/- RFC 9000 §12.4, verbatim:

   The payload of a packet that contains frames MUST contain at least
   one frame, and MAY contain multiple frames and multiple frame types.
   An endpoint MUST treat receipt of a packet containing no frames as a
   connection error of type PROTOCOL_VIOLATION.  Frames always fit
   within a single QUIC packet and cannot span multiple packets.
-/
/-- A valid plaintext payload from a sender: 12.4 "MUST contain at least one
frame", every frame allowed, types in their shortest encoding. -/
def PayloadSendOk (c : SendCtx) (ss : SendState) (fs : List Frame) (bs : Bytes) : Prop :=
  SendCtxOk c ∧ SendStateOk ss ∧ fs ≠ [] ∧ FramesSendOk c ss fs ∧ FramesEnc fs bs

/-- RFC 9000 19.4 and 3.3: resetting a stream forbids even retransmission
of an empty STREAM frame on that stream. -/
example (c : SendCtx) (ss : SendState) (s error size off : Nat) (fin : Bool) :
    ¬ FrameSendOk c (ss.advance c.path (.resetStream s error size)) (.stream s off [] fin) := by
  simp [FrameSendOk, SendState.advance]

/-- RFC 9000 4.5: accepting a conflicting reset instead of raising the
recommended error still cannot replace an already known final size. -/
example (st : RecvState) (sp : Space) (s error old new : Nat) (h : st.finalSize s = some old) :
    (st.advance sp (.resetStream s error new)).finalSize s = some old := by
  simp [RecvState.advance, RecvState.advanceFrame, Frame.streamId?, h]
/- RFC 9000 §12.3, verbatim:

   This enforces cryptographic separation between the data sent in the
   different packet number spaces.  Packet numbers in each space start
   at packet number 0.  Subsequent packets sent in the same packet
   number space MUST increase the packet number by at least one.

   A QUIC endpoint MUST NOT reuse a packet number within the same packet
   number space in one connection.  If the packet number for sending
   reaches 2^62-1, the sender MUST close the connection without sending
   a CONNECTION_CLOSE frame or any further packets; an endpoint MAY send
   a Stateless Reset (Section 10.3) in response to further packets that
   it receives.
-/
/-- 12.3: each packet after the first has a larger number than the one
before ("MUST increase the packet number by at least one"; "MUST NOT
reuse"). "If the packet number for sending reaches 2^62-1, the sender MUST
close the connection without sending a CONNECTION_CLOSE frame or any further
packets": no packet with number 2^62-1 is sent, so every number is below it,
as `PacketSendOk` requires of each packet. -/
def PnIncreasing : List Nat → Prop
  | [] => True
  | [p] => p < pnMax
  | p :: q :: r => p < q ∧ PnIncreasing (q :: r)

/-- 12.3: the last packet number that can be sent is 2^62-2. -/
example : PnIncreasing [0, pnMax - 1] ∧ ¬ PnIncreasing [0, pnMax] := by
  simp [PnIncreasing, pnMax]

/- RFC 9000 §12.3, verbatim:

   This enforces cryptographic separation between the data sent in the
   different packet number spaces.  Packet numbers in each space start
   at packet number 0.  Subsequent packets sent in the same packet
   number space MUST increase the packet number by at least one.
-/
/-- 12.3: the packet numbers sent in one space, in sending order. "Packet
numbers in each space start at packet number 0." -/
def PnSequenceOk (pns : List Nat) : Prop :=
  (pns = [] ∨ pns.head? = some 0) ∧ PnIncreasing pns
/-! ## Spin bit (RFC 9000 17.4) -/

/- RFC 9000 §17.4, verbatim:

   When a server receives a 1-RTT packet that increases the highest
   packet number seen by the server from the client on a given network
   path, it sets the spin value for that path to be equal to the spin
   bit in the received packet.

   When a client receives a 1-RTT packet that increases the highest
   packet number seen by the client from the server on a given network
   path, it sets the spin value for that path to the inverse of the spin
   bit in the received packet.
-/
/-- 17.4: on a 1-RTT packet that increases the highest packet number seen on
the path, the server sets its spin value to the received bit and the client
to its inverse. -/
def spinOnReceive (role : Role) (received : Bool) : Bool :=
  match role with
  | .server => received
  | .client => !received

/- RFC 9000 §17.4, verbatim:

   If the spin bit is enabled for the connection, the endpoint maintains
   a spin value for each network path and sets the spin bit in the
   packet header to the currently stored value when a 1-RTT packet is
   sent on that path.  The spin value is initialized to 0 in the
   endpoint for each network path.  Each endpoint also remembers the
   highest packet number seen from its peer on each path.

   When a server receives a 1-RTT packet that increases the highest
   packet number seen by the server from the client on a given network
   path, it sets the spin value for that path to be equal to the spin
   bit in the received packet.

   When a client receives a 1-RTT packet that increases the highest
   packet number seen by the client from the server on a given network
   path, it sets the spin value for that path to the inverse of the spin
   bit in the received packet.
-/
/-- 17.4: the spin value after receiving a 1-RTT packet. -/
def spinAfter (role : Role) (current : Bool) (highestSeen : Option Nat) (pn : Nat) (received : Bool) : Bool :=
  match highestSeen with
  | none => spinOnReceive role received
  | some h => if pn > h then spinOnReceive role received else current

/- RFC 9000 §17.4, verbatim:

   If the spin bit is enabled for the connection, the endpoint maintains
   a spin value for each network path and sets the spin bit in the
   packet header to the currently stored value when a 1-RTT packet is
   sent on that path.  The spin value is initialized to 0 in the
   endpoint for each network path.  Each endpoint also remembers the
   highest packet number seen from its peer on each path.

   When a server receives a 1-RTT packet that increases the highest
   packet number seen by the server from the client on a given network
   path, it sets the spin value for that path to be equal to the spin
   bit in the received packet.

   When a client receives a 1-RTT packet that increases the highest
   packet number seen by the client from the server on a given network
   path, it sets the spin value for that path to the inverse of the spin
   bit in the received packet.

   An endpoint resets the spin value for a network path to 0 when
   changing the connection ID being used on that network path.
-/
/-- 17.4: what changes the spin value of one network path: a 1-RTT packet
received on it (packet number and spin bit), or this endpoint changing the
connection ID it uses on the path. -/
inductive SpinEvent
  | recv (pn : Nat) (bit : Bool)
  | cidChange

/- RFC 9000 §17.4, verbatim:

   If the spin bit is enabled for the connection, the endpoint maintains
   a spin value for each network path and sets the spin bit in the
   packet header to the currently stored value when a 1-RTT packet is
   sent on that path.  The spin value is initialized to 0 in the
   endpoint for each network path.  Each endpoint also remembers the
   highest packet number seen from its peer on each path.
-/
/-- 17.4: the per-path spin state: the spin value and the highest packet
number seen from the peer on the path. -/
structure SpinPath where
  value : Bool
  highest : Option Nat

/- RFC 9000 §17.4, verbatim:

   If the spin bit is enabled for the connection, the endpoint maintains
   a spin value for each network path and sets the spin bit in the
   packet header to the currently stored value when a 1-RTT packet is
   sent on that path.  The spin value is initialized to 0 in the
   endpoint for each network path.  Each endpoint also remembers the
   highest packet number seen from its peer on each path.
-/
/-- 17.4: "The spin value is initialized to 0 in the endpoint for each
network path." -/
def SpinPath.init : SpinPath := ⟨false, none⟩

/- RFC 9000 §17.4, verbatim:

   An endpoint resets the spin value for a network path to 0 when
   changing the connection ID being used on that network path.
-/
/-- 17.4: one event. "An endpoint resets the spin value for a network path
to 0 when changing the connection ID being used on that network path." -/
def SpinPath.step (role : Role) (sp : SpinPath) : SpinEvent → SpinPath
  | .recv pn bit =>
      { value := spinAfter role sp.value sp.highest pn bit
        highest := some (match sp.highest with | none => pn | some h => max h pn) }
  | .cidChange => { sp with value := false }

/- RFC 9000 §17.4, verbatim:

   If the spin bit is enabled for the connection, the endpoint maintains
   a spin value for each network path and sets the spin bit in the
   packet header to the currently stored value when a 1-RTT packet is
   sent on that path.  The spin value is initialized to 0 in the
   endpoint for each network path.  Each endpoint also remembers the
   highest packet number seen from its peer on each path.

   When a server receives a 1-RTT packet that increases the highest
   packet number seen by the server from the client on a given network
   path, it sets the spin value for that path to be equal to the spin
   bit in the received packet.

   When a client receives a 1-RTT packet that increases the highest
   packet number seen by the client from the server on a given network
   path, it sets the spin value for that path to the inverse of the spin
   bit in the received packet.

   An endpoint resets the spin value for a network path to 0 when
   changing the connection ID being used on that network path.
-/
/-- The stored spin value of a path after its events, oldest first. -/
def spinValueOf (role : Role) (events : List SpinEvent) : Bool :=
  (events.foldl (SpinPath.step role) SpinPath.init).value

/- RFC 9000 §17.4, verbatim:

   Each endpoint unilaterally decides if the spin bit is enabled or
   disabled for a connection.  Implementations MUST allow administrators
   of clients and servers to disable the spin bit either globally or on
   a per-connection basis.  Even when the spin bit is not disabled by
   the administrator, endpoints MUST disable their use of the spin bit
   for a random selection of at least one in every 16 network paths, or
   for one in every 16 connection IDs, in order to ensure that QUIC
   connections that disable the spin bit are commonly observed on the
   network.  As each endpoint disables the spin bit independently, this
   ensures that the spin bit signal is disabled on approximately one in
   eight network paths.
-/
/-- RFC 9000 17.4: a finite distribution for the endpoint's independent
random choice on each path or connection ID. A uniform draw in the total
weight selects the enabled interval first and the disabled interval second.
Randomness of the draw is an external source obligation, like randomness
used by the cryptographic primitives; the distribution's disabled mass is
checked here rather than inferred from a single chosen integer. -/
structure SpinPolicy where
  enabledWeight : Nat
  disabledWeight : Nat
  supported : Bool
  adminDisabled : Bool
  /-- 17.4: implementations must allow an administrator to disable spin. -/
  adminCanDisable : Prop

/- RFC 9000 §17.4, verbatim:

   The spin bit is an OPTIONAL feature of this version of QUIC.  An
   endpoint that does not support this feature MUST disable it, as
   defined below.

   Each endpoint unilaterally decides if the spin bit is enabled or
   disabled for a connection.  Implementations MUST allow administrators
   of clients and servers to disable the spin bit either globally or on
   a per-connection basis.  Even when the spin bit is not disabled by
   the administrator, endpoints MUST disable their use of the spin bit
   for a random selection of at least one in every 16 network paths, or
   for one in every 16 connection IDs, in order to ensure that QUIC
   connections that disable the spin bit are commonly observed on the
   network.  As each endpoint disables the spin bit independently, this
   ensures that the spin bit signal is disabled on approximately one in
   eight network paths.
-/
/-- 17.4: the distribution disables at least one path or CID in sixteen,
and the administrator has the required control. -/
def SpinPolicyOk (policy : SpinPolicy) : Prop :=
  0 < policy.enabledWeight + policy.disabledWeight ∧
  policy.enabledWeight + policy.disabledWeight ≤ 16 * policy.disabledWeight ∧
  policy.adminCanDisable

/- RFC 9000 §17.4, verbatim:

   The spin bit is an OPTIONAL feature of this version of QUIC.  An
   endpoint that does not support this feature MUST disable it, as
   defined below.

   Each endpoint unilaterally decides if the spin bit is enabled or
   disabled for a connection.  Implementations MUST allow administrators
   of clients and servers to disable the spin bit either globally or on
   a per-connection basis.  Even when the spin bit is not disabled by
   the administrator, endpoints MUST disable their use of the spin bit
   for a random selection of at least one in every 16 network paths, or
   for one in every 16 connection IDs, in order to ensure that QUIC
   connections that disable the spin bit are commonly observed on the
   network.  As each endpoint disables the spin bit independently, this
   ensures that the spin bit signal is disabled on approximately one in
   eight network paths.

   When the spin bit is disabled, endpoints MAY set the spin bit to any
   value and MUST ignore any incoming value.  It is RECOMMENDED that
   endpoints set the spin bit to a random value either chosen
   independently for each packet or chosen independently for each
   connection ID.
-/
/-- 17.4: enabling is possible only on an enabled random outcome, when
supported and not administratively disabled. Additional disabling is
permitted. The draw is uniform over the finite weighted distribution. -/
def SpinUseAllowed (enabled : Bool) (policy : SpinPolicy) (selector : Nat) : Prop :=
  SpinPolicyOk policy ∧ selector < policy.enabledWeight + policy.disabledWeight ∧
  (enabled = true → policy.supported = true ∧ policy.adminDisabled = false ∧
    selector < policy.enabledWeight)

/- RFC 9000 §17.4, verbatim:

   When the spin bit is disabled, endpoints MAY set the spin bit to any
   value and MUST ignore any incoming value.  It is RECOMMENDED that
   endpoints set the spin bit to a random value either chosen
   independently for each packet or chosen independently for each
   connection ID.

   If the spin bit is enabled for the connection, the endpoint maintains
   a spin value for each network path and sets the spin bit in the
   packet header to the currently stored value when a 1-RTT packet is
   sent on that path.  The spin value is initialized to 0 in the
   endpoint for each network path.  Each endpoint also remembers the
   highest packet number seen from its peer on each path.
-/
/-- 17.4: the spin bit a sender may put in a 1-RTT packet on a path whose
events so far are `events`. Enabled: "sets the spin bit in the packet header
to the currently stored value". Disabled: any value ("MAY set the spin bit
to any value"). Enabling is limited by `SpinUseAllowed`. -/
def SpinBitOk (role : Role) (enabled : Bool) (policy : SpinPolicy) (selector : Nat)
    (events : List SpinEvent) (bit : Bool) : Prop :=
  SpinUseAllowed enabled policy selector ∧ (enabled = true → bit = spinValueOf role events)

/-! ## Key update on the send side (RFC 9001 section 6) -/

/- RFC 9001 §6.1, verbatim:

   An endpoint MUST NOT initiate a key update prior to having confirmed
   the handshake (Section 4.1.2).  An endpoint MUST NOT initiate a
   subsequent key update unless it has received an acknowledgment for a
   packet that was sent protected with keys from the current key phase.
   This ensures that keys are available to both peers before another key
   update can be initiated.  This can be implemented by tracking the
   lowest packet number sent with each key phase and the highest
   acknowledged packet number in the 1-RTT space: once the latter is
   higher than or equal to the former, another key update can be
   initiated.
-/
/-- The sender's 1-RTT key state. Key generations count key updates: 0 is
the first set of 1-RTT keys, and each update adds one. -/
structure KeySendState where
  /-- Generation of the current write keys. -/
  sendGen : Nat
  /-- Highest generation a packet from the peer was successfully opened
  with. -/
  recvGen : Nat
  /-- The handshake is confirmed (RFC 9001 4.1.2). -/
  confirmed : Prop
  /-- An acknowledgment was received for a packet this endpoint sent
  protected with keys of the given generation. -/
  ackedInGen : Nat → Prop

/- RFC 9001 §6.2, verbatim:

   If a packet is successfully processed using the next key and IV, then
   the peer has initiated a key update.  The endpoint MUST update its
   send keys to the corresponding key phase in response, as described in
   Section 6.1.  Sending keys MUST be updated before sending an
   acknowledgment for the packet that was received with updated keys.
   By acknowledging the packet that triggered the key update in a packet
   protected with the updated keys, the endpoint signals that the key
   update is complete.
-/
/- RFC 9001 §6.4, verbatim:

   An endpoint never sends packets that are protected with old keys.
   Only the current keys are used.  Keys used for protecting packets can
   be discarded immediately after switching to newer keys.
-/
/- RFC 9001 §6.1, verbatim:

   An endpoint MUST NOT initiate a key update prior to having confirmed
   the handshake (Section 4.1.2).  An endpoint MUST NOT initiate a
   subsequent key update unless it has received an acknowledgment for a
   packet that was sent protected with keys from the current key phase.
   This ensures that keys are available to both peers before another key
   update can be initiated.  This can be implemented by tracking the
   lowest packet number sent with each key phase and the highest
   acknowledged packet number in the 1-RTT space: once the latter is
   higher than or equal to the former, another key update can be
   initiated.
-/
/- RFC 9001 §6.4, verbatim:

   Packets with higher packet numbers MUST be protected with either the
   same or newer packet protection keys than packets with lower packet
   numbers.  An endpoint that successfully removes protection with old
   keys when newer keys were used for packets with lower packet numbers
   MUST treat this as a connection error of type KEY_UPDATE_ERROR.
-/
/-- RFC 9001 section 6: the key generation a sender may protect its next
1-RTT packet with.
* 6.2: "If a packet is successfully processed using the next key and IV,
  then the peer has initiated a key update. The endpoint MUST update its send
  keys to the corresponding key phase in response"; 6.4: "An endpoint never
  sends packets that are protected with old keys."
* 6.1: an endpoint initiates an update by moving to the next generation, but
  "MUST NOT initiate a key update prior to having confirmed the handshake"
  and "MUST NOT initiate a subsequent key update unless it has received an
  acknowledgment for a packet that was sent protected with keys from the
  current key phase".
* 6.4: "Packets with higher packet numbers MUST be protected with either the
  same or newer packet protection keys": the generation never goes down.
* 6.6: the AEAD confidentiality limit also restricts the generation: keys
  at the limit may not be used, which forces a key update. That rule is in
  `PacketKeysOk`, which every packet must also satisfy. -/
def OneRttGenOk (k : KeySendState) (gen : Nat) : Prop :=
  if k.recvGen > k.sendGen then gen = k.recvGen
  else gen = k.sendGen ∨
    (gen = k.sendGen + 1 ∧ k.confirmed ∧ (k.sendGen = 0 ∨ k.ackedInGen k.sendGen))

/- RFC 9001 §6, verbatim:

   The Key Phase bit indicates which packet protection keys are used to
   protect the packet.  The Key Phase bit is initially set to 0 for the
   first set of 1-RTT packets and toggled to signal each subsequent key
   update.
-/
/-- RFC 9001 section 6: "The Key Phase bit is initially set to 0 for the
first set of 1-RTT packets and toggled to signal each subsequent key
update." -/
def keyPhaseOf (gen : Nat) : Bool := decide (gen % 2 = 1)

/-! ## AEAD usage limits (RFC 9001 6.6, Appendix B) -/

/- RFC 9001 §5, verbatim:

   *  Initial packets use AEAD_AES_128_GCM with keys derived from the
      Destination Connection ID field of the first Initial packet sent
      by the client; see Section 5.2.
-/
/-- RFC 9001 section 5 and 5.2: "Initial packets use AEAD_AES_128_GCM";
every other packet type uses the AEAD of the cipher suite TLS selected. -/
def aeadFor (pt : PacketType) (suite : Aead) : Aead :=
  match pt with
  | .initial => .aes128gcm
  | _ => suite

/- RFC 9001 §6.6, verbatim:

   For AEAD_AES_128_GCM and AEAD_AES_256_GCM, the confidentiality limit
   is 2^23 encrypted packets; see Appendix B.1.  For
   AEAD_CHACHA20_POLY1305, the confidentiality limit is greater than the
   number of possible packets (2^62) and so can be disregarded.  For
   AEAD_AES_128_CCM, the confidentiality limit is 2^21.5 encrypted
   packets; see Appendix B.2.  Applying a limit reduces the probability
   that an attacker can distinguish the AEAD in use from a random
   permutation; see [AEBounds], [ROBUST], and [GCM-MU].
-/
/-- `n ≤ 2^(e/2)`, for the limits 6.6 and Appendix B state as half powers of
two (2^21.5, 2^26.5), written `n^2 ≤ 2^e`. -/
def AtMostHalfPow (n e : Nat) : Prop := n * n ≤ 2 ^ e

/- RFC 9001 §6.6, verbatim:

   For AEAD_AES_128_GCM and AEAD_AES_256_GCM, the confidentiality limit
   is 2^23 encrypted packets; see Appendix B.1.  For
   AEAD_CHACHA20_POLY1305, the confidentiality limit is greater than the
   number of possible packets (2^62) and so can be disregarded.  For
   AEAD_AES_128_CCM, the confidentiality limit is 2^21.5 encrypted
   packets; see Appendix B.2.  Applying a limit reduces the probability
   that an attacker can distinguish the AEAD in use from a random
   permutation; see [AEBounds], [ROBUST], and [GCM-MU].

   Endpoints that limit the size of packets MAY use higher
   confidentiality and integrity limits; see Appendix B for details.
-/
/-- 6.6: `n` packets protected with one key are within the confidentiality
limit of AEAD `a`. `small`: the endpoint does not send packets larger than
2^11 bytes and uses the higher limit Appendix B gives for that ("Endpoints
that limit the size of packets MAY use higher confidentiality and integrity
limits; see Appendix B"). -/
def ConfWithin (a : Aead) (small : Bool) (n : Nat) : Prop :=
  match a with
  -- 6.6: "For AEAD_AES_128_GCM and AEAD_AES_256_GCM, the confidentiality
  -- limit is 2^23 encrypted packets"; B.1.1: 2^28 for packets up to 2^11
  -- bytes.
  | .aes128gcm | .aes256gcm => n ≤ 2 ^ (if small then 28 else 23)
  -- 6.6: "For AEAD_AES_128_CCM, the confidentiality limit is 2^21.5
  -- encrypted packets"; B.2: 2^26.5 for packets up to 2^11 bytes.
  | .aes128ccm => AtMostHalfPow n (if small then 53 else 43)
  -- 6.6: "For AEAD_CHACHA20_POLY1305, the confidentiality limit is greater
  -- than the number of possible packets (2^62) and so can be disregarded."
  | .chacha20poly1305 => True

/- RFC 9001 §6.6, verbatim:

   For AEAD_AES_128_GCM and AEAD_AES_256_GCM, the integrity limit is
   2^52 invalid packets; see Appendix B.1.  For AEAD_CHACHA20_POLY1305,
   the integrity limit is 2^36 invalid packets; see [AEBounds].  For
   AEAD_AES_128_CCM, the integrity limit is 2^21.5 invalid packets; see
   Appendix B.2.  Applying this limit reduces the probability that an
   attacker can successfully forge a packet; see [AEBounds], [ROBUST],
   and [GCM-MU].
-/
/-- 6.6: `n` received packets that failed authentication are within the
integrity limit of AEAD `a`. `small`: the endpoint does not attempt to
remove protection from packets larger than 2^11 bytes and uses the higher
limit Appendix B gives for that. -/
def IntegWithin (a : Aead) (small : Bool) (n : Nat) : Prop :=
  match a with
  -- 6.6: "For AEAD_AES_128_GCM and AEAD_AES_256_GCM, the integrity limit is
  -- 2^52 invalid packets"; B.1.2: 2^57 for packets up to 2^11 bytes.
  | .aes128gcm | .aes256gcm => n ≤ 2 ^ (if small then 57 else 52)
  -- 6.6: "For AEAD_AES_128_CCM, the integrity limit is 2^21.5 invalid
  -- packets"; B.2: 2^26.5 for packets up to 2^11 bytes.
  | .aes128ccm => AtMostHalfPow n (if small then 53 else 43)
  -- 6.6: "For AEAD_CHACHA20_POLY1305, the integrity limit is 2^36 invalid
  -- packets" (Appendix B gives no higher value).
  | .chacha20poly1305 => n ≤ 2 ^ 36

/-! ## Sender rules for packets and datagrams -/

/- RFC 9000 §7.2, verbatim:

   When an Initial packet is sent by a client that has not previously
   received an Initial or Retry packet from the server, the client
   populates the Destination Connection ID field with an unpredictable
   value.  This Destination Connection ID MUST be at least 8 bytes in
   length.  Until a packet is received from the server, the client MUST
   use the same Destination Connection ID value on all packets in this
   connection.
-/
/- RFC 9000 §17.2.5.1, verbatim:

   The server includes a connection ID of its choice in the Source
   Connection ID field.  This value MUST NOT be equal to the Destination
   Connection ID field of the packet sent by the client.  A client MUST
   discard a Retry packet that contains a Source Connection ID field
   that is identical to the Destination Connection ID field of its
   Initial packet.  The client MUST use the value from the Source
   Connection ID field of the Retry packet in the Destination Connection
   ID field of subsequent packets that it sends.
-/
/- RFC 9000 §17.2.5.3, verbatim:

   Subsequent Initial packets from the client include the connection ID
   and token values from the Retry packet.  The client copies the Source
   Connection ID field from the Retry packet to the Destination
   Connection ID field and uses this value until an Initial packet with
   an updated value is received; see Section 7.2.  The value of the
   Token field is copied to all subsequent Initial packets; see
   Section 8.1.2.
-/
/- RFC 9000 §7.2, verbatim:

   A client MUST change the Destination Connection ID it uses for
   sending packets in response to only the first received Initial or
   Retry packet.  A server MUST set the Destination Connection ID it
   uses for sending packets based on the first received Initial packet.
   Any further changes to the Destination Connection ID are only
   permitted if the values are taken from NEW_CONNECTION_ID frames; if
   subsequent Initial packets include a different Source Connection ID,
   they MUST be discarded.  This avoids unpredictable outcomes that
   might otherwise result from stateless processing of multiple Initial
   packets with different Source Connection IDs.
-/
/-- The client's Destination Connection ID duty (RFC 9000 7.2, 17.2.5.1,
17.2.5.3). -/
inductive ClientDcidPhase
  /-- Nothing received from the server yet; `firstDcid` is the DCID of the
  client's first Initial. 7.2: "This Destination Connection ID MUST be at
  least 8 bytes in length. Until a packet is received from the server, the
  client MUST use the same Destination Connection ID value on all packets in
  this connection." -/
  | beforeServer (firstDcid : Bytes)
  /-- A Retry was processed and no server Initial yet. 17.2.5.1: "The client
  MUST use the value from the Source Connection ID field of the Retry packet
  in the Destination Connection ID field of subsequent packets that it
  sends"; 17.2.5.3: it "uses this value until an Initial packet with an
  updated value is received". -/
  | afterRetry (retryScid : Bytes)
  /-- A server Initial was processed; `serverScid` is its Source Connection
  ID. 7.2: "A client MUST change the Destination Connection ID it uses for
  sending packets in response to only the first received Initial or Retry
  packet"; "Any further changes to the Destination Connection ID are only
  permitted if the values are taken from NEW_CONNECTION_ID frames" (and from
  preferred_address, 5.1.1, 9.6). -/
  | established (serverScid : Bytes)

/- RFC 9000 §17.2.2.1, verbatim:

   A client stops both sending and processing Initial packets when it
   sends its first Handshake packet.  A server stops sending and
   processing Initial packets when it receives its first Handshake
   packet.  Though packets might still be in flight or awaiting
   acknowledgment, no further Initial packets need to be exchanged
   beyond this point.  Initial packet protection keys are discarded (see
   Section 4.9.1 of [QUIC-TLS]) along with any loss recovery and
   congestion control state; see Section 6.4 of [QUIC-RECOVERY].
-/
/- RFC 9001 §5.6, verbatim:

   Once a client has installed 1-RTT keys, it MUST NOT send any more
   0-RTT packets.
-/
/- RFC 9000 §7.2, verbatim:

   A client MUST change the Destination Connection ID it uses for
   sending packets in response to only the first received Initial or
   Retry packet.  A server MUST set the Destination Connection ID it
   uses for sending packets based on the first received Initial packet.
   Any further changes to the Destination Connection ID are only
   permitted if the values are taken from NEW_CONNECTION_ID frames; if
   subsequent Initial packets include a different Source Connection ID,
   they MUST be discarded.  This avoids unpredictable outcomes that
   might otherwise result from stateless processing of multiple Initial
   packets with different Source Connection IDs.
-/
/- RFC 9000 §5.1.2, verbatim:

   Upon receipt of an increased Retire Prior To field, the peer MUST
   stop using the corresponding connection IDs and retire them with
   RETIRE_CONNECTION_ID frames before adding the newly provided
   connection ID to the set of active connection IDs.  This ordering
   allows an endpoint to replace all active connection IDs without the
   possibility of a peer having no available connection IDs and without
   exceeding the limit the peer sets in the active_connection_id_limit
   transport parameter; see Section 18.2.  Failure to cease using the
   connection IDs when requested can result in connection failures, as
   the issuing endpoint might be unable to continue using the connection
   IDs with the active connection.
-/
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
/- RFC 9369 §5, verbatim:

   TLS session tickets and NEW_TOKEN tokens are specific to the QUIC
   version of the connection that provided them.  Clients MUST NOT use a
   session ticket or token from a QUIC version 1 connection to initiate
   a QUIC version 2 connection, and vice versa.  When a connection
   includes compatible version negotiation, any issued server tokens are
   considered to originate from the negotiated version, not the original
   one.

   After compatible version negotiation, any resulting session ticket
   maps to the negotiated version rather than the original one.
-/
/-- What a sender knows about the packet it builds. -/
structure PacketSendCtx where
  role : Role
  /-- RFC 9000 12.3: all packet numbers already sent in each space, in
  sending order. The application space includes both 0-RTT and 1-RTT;
  Retry does not clear this history (17.2.5.3). -/
  sentPacketNumbers : Space → List Nat
  /-- Largest packet number acknowledged separately in each space (17.1).
  Initial and Handshake acknowledgments do not permit app-data truncation. -/
  largestAcked : Space → Option Nat
  /-- The spin bit state of the path (17.4): whether it is enabled, and the
  path's events so far. -/
  spinEnabled : Bool
  spinPolicy : SpinPolicy
  spinEvents : List SpinEvent
  /-- 17.4: the endpoint's uniform random draw in the finite total weight
  of `spinPolicy`, for this path or connection ID (`SpinUseAllowed`). -/
  spinSelector : Nat
  /-- RFC 9369 4.1 "original version" and "negotiated version". -/
  originalVersion : Version
  negotiatedVersion : Version
  /-- RFC 9369 4.1: the server has processed the client's transport
  parameters before it sends any CRYPTO frames. -/
  peerTransportParametersProcessed : Prop
  /-- 17.2.2.1: the Initial space is abandoned. "A client stops both sending
  and processing Initial packets when it sends its first Handshake packet. A
  server stops sending and processing Initial packets when it receives its
  first Handshake packet." -/
  initialAbandoned : Prop
  /-- 17.2.3: the client has started processing 1-RTT packets from the
  server. -/
  processedOneRtt : Prop
  /-- RFC 9001 5.6: the client has installed 1-RTT keys ("Once a client has
  installed 1-RTT keys, it MUST NOT send any more 0-RTT packets"). TLS
  provides them when it has processed the server's first flight, which can
  be before the client processes any 1-RTT packet. -/
  oneRttKeysInstalled : Prop
  /-- Client only: the DCID duty of 7.2 and 17.2.5. -/
  clientDcid : ClientDcidPhase
  /-- 17.2.5.2, 17.2.5.3: the Retry this client processed, if any; its
  first Source Connection ID and cryptographic handshake message are kept
  below so every subsequent Initial can preserve them. -/
  retryReceived : Option Packet
  /-- RFC 9000 7.2: this endpoint's first Initial Source Connection ID. -/
  firstScid : Bytes
  firstHello : Bytes
  /-- Server only: the Source Connection ID of the first Initial packet it
  received from the client (7.2: "A server MUST set the Destination
  Connection ID it uses for sending packets based on the first received
  Initial packet"). -/
  clientFirstScid : Bytes
  /-- Connection IDs the peer issued besides the one in its first Initial:
  those received in NEW_CONNECTION_ID frames and, for a client, the
  server's preferred_address connection ID (7.2, 5.1.1, 9.6). -/
  peerIssuedCids : List Bytes
  /-- RFC 9000 5.1.1 and 19.16: the peer's issued connection IDs with
  their sequence numbers, including its handshake ID at sequence zero.
  The client's original destination and a Retry ID have no sequence. -/
  peerIssuedCidSeqs : List (Nat × Bytes)
  /-- 5.1.2: the packet's DCID is a connection ID the peer asked this
  endpoint to retire with an increased Retire Prior To ("the peer MUST stop
  using the corresponding connection IDs"). -/
  dcidRetired : Prop
  /-- The 1-RTT key state (RFC 9001 section 6). -/
  keys : KeySendState
  /-- RFC 9001 6.6: the AEAD of the cipher suite TLS selected. -/
  suite : Aead
  /-- RFC 9001 6.6, Appendix B: this endpoint does not send packets larger
  than 2^11 bytes and uses the higher confidentiality limit for that (the
  size rule is `SmallPacketOk`). -/
  smallPackets : Bool
  /-- RFC 9001 6.6: "Endpoints MUST count the number of encrypted packets for
  each set of keys": packets this endpoint has protected with the keys of
  each packet type, version and, for 1-RTT, key generation (0 for the other
  types). Initial keys for different versions are distinct (RFC 9369 3.3);
  after Retry the Initial counters refer to the new DCID-derived keys
  (RFC 9001 5.2). -/
  protectedCount : PacketType → Version → Nat → Nat
  /-- RFC 9001 6.6: the integrity limit was reached on this connection. -/
  integrityReached : Prop
  /-- RFC 9369 5: the QUIC version of the connection that issued each token
  this client holds: for a Retry token the version of the Retry, for a
  NEW_TOKEN token the version of the connection that sent it ("When a
  connection includes compatible version negotiation, any issued server
  tokens are considered to originate from the negotiated version"). -/
  tokenVersion : Bytes → Option Version
  /-- RFC 9369 5: the QUIC version of the connection that issued the TLS
  session ticket the client resumes with ("After compatible version
  negotiation, any resulting session ticket maps to the negotiated
  version"); none for a full handshake. -/
  ticketVersion : Option Version

/- RFC 9000 §19.6, verbatim:

   A CRYPTO frame (type=0x06) is used to transmit cryptographic
   handshake messages.  It can be sent in all packet types except 0-RTT.
   The CRYPTO frame offers the cryptographic protocol an in-order stream
   of bytes.  CRYPTO frames are functionally identical to STREAM frames,
   except that they do not bear a stream identifier; they are not flow
   controlled; and they do not carry markers for optional offset,
   optional length, and the end of the stream.
-/
def Frame.IsCrypto : Frame → Prop
  | .crypto .. => True
  | _ => False

/- RFC 9000 §7.2, verbatim:

   When an Initial packet is sent by a client that has not previously
   received an Initial or Retry packet from the server, the client
   populates the Destination Connection ID field with an unpredictable
   value.  This Destination Connection ID MUST be at least 8 bytes in
   length.  Until a packet is received from the server, the client MUST
   use the same Destination Connection ID value on all packets in this
   connection.

   A client MUST change the Destination Connection ID it uses for
   sending packets in response to only the first received Initial or
   Retry packet.  A server MUST set the Destination Connection ID it
   uses for sending packets based on the first received Initial packet.
   Any further changes to the Destination Connection ID are only
   permitted if the values are taken from NEW_CONNECTION_ID frames; if
   subsequent Initial packets include a different Source Connection ID,
   they MUST be discarded.  This avoids unpredictable outcomes that
   might otherwise result from stateless processing of multiple Initial
   packets with different Source Connection IDs.
-/
/-- The Destination Connection ID rules for any packet a client or server
sends. -/
def DcidSendOk (c : PacketSendCtx) (dcid : Bytes) : Prop :=
  (c.role = .client →
    match c.clientDcid with
    | .beforeServer d => dcid = d ∧ 8 ≤ d.length
    | .afterRetry d => dcid = d
    | .established s => dcid = s ∨ dcid ∈ c.peerIssuedCids) ∧
  -- 7.2: the server's DCID is the client's first Source Connection ID, or a
  -- connection ID the client issued later.
  (c.role = .server → dcid = c.clientFirstScid ∨ dcid ∈ c.peerIssuedCids) ∧
  ¬ c.dcidRetired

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
/-- RFC 9001 6.6: the AEAD usage rules for a packet with a packet number,
protected with key generation `gen` (1-RTT; 0 is used for other types).
* "If the total number of encrypted packets with the same key exceeds the
  confidentiality limit for the selected AEAD, the endpoint MUST stop using
  those keys. Endpoints MUST initiate a key update before sending more
  protected packets than the confidentiality limit for the selected AEAD
  permits": this packet must keep its keys within the limit, so keys at the
  limit cannot be used and a 1-RTT sender must move to a new generation
  (`OneRttGenOk`). When that is not possible, no packet can be sent ("MUST
  stop using the connection").
* Once the integrity limit is reached, the endpoint stops using the
  connection and only sends stateless resets. The required local close at
  the crossing is represented by the receive outcome; the recommended
  proactive CONNECTION_CLOSE is sent before reaching the limit. -/
def PacketKeysOk (c : PacketSendCtx) (p : Packet) (gen : Nat) (_frames : List Frame) : Prop :=
  ∀ pt, p.packetType? = some pt →
    ConfWithin (aeadFor pt c.suite) c.smallPackets
      (c.protectedCount pt (p.keyVersion c.negotiatedVersion) (if pt = .oneRtt then gen else 0) + 1) ∧
    -- 6.6: after reaching the integrity limit the endpoint stops using the
    -- connection and only sends stateless resets. Closing at the crossing
    -- is a local terminal action, not permission to protect another packet.
    ¬ c.integrityReached

/- RFC 9001 §Appendix B, verbatim:

   The analyses that follow rely on a count of the number of block
   operations involved in producing each message.  This analysis is
   performed for packets of size up to 2^11 (l = 2^7) and 2^16 (l =
   2^12).  A size of 2^11 is expected to be a limit that matches common
   deployment patterns, whereas the 2^16 is the maximum possible size of
   a QUIC packet.  Only endpoints that strictly limit packet size can
   use the larger confidentiality and integrity limits that are derived
   using the smaller packet size.
-/
/-- RFC 9001 Appendix B: an endpoint that uses the higher limits for small
packets sends no packet larger than 2^11 bytes ("Only endpoints that
strictly limit packet size can use the larger confidentiality and integrity
limits"). -/
def SmallPacketOk (small : Bool) (wire : Bytes) : Prop := small = true → wire.length ≤ 2 ^ 11

/- RFC 9000 §17.2.2, verbatim:

   Token Length:  A variable-length integer specifying the length of the
      Token field, in bytes.  This value is 0 if no token is present.
      Initial packets sent by the server MUST set the Token Length field
      to 0; clients that receive an Initial packet with a non-zero Token
      Length field MUST either discard the packet or generate a
      connection error of type PROTOCOL_VIOLATION.
-/
/- RFC 9369 §5, verbatim:

   TLS session tickets and NEW_TOKEN tokens are specific to the QUIC
   version of the connection that provided them.  Clients MUST NOT use a
   session ticket or token from a QUIC version 1 connection to initiate
   a QUIC version 2 connection, and vice versa.  When a connection
   includes compatible version negotiation, any issued server tokens are
   considered to originate from the negotiated version, not the original
   one.
-/
/- RFC 9369 §4.1, verbatim:

   The server cannot send CRYPTO frames until it has processed the
   client's transport parameters.  The server MUST send all CRYPTO
   frames using the negotiated version.
-/
/- RFC 9000 §17.2.3, verbatim:

   A client MUST NOT send 0-RTT packets once it starts processing 1-RTT
   packets from the server.  This means that 0-RTT packets cannot
   contain any response to frames from 1-RTT packets.  For instance, a
   client cannot send an ACK frame in a 0-RTT packet, because that can
   only acknowledge a 1-RTT packet.  An acknowledgment for a 1-RTT
   packet MUST be carried in a 1-RTT packet.
-/
/- RFC 9001 §5.6, verbatim:

   Once a client has installed 1-RTT keys, it MUST NOT send any more
   0-RTT packets.
-/
/- RFC 9369 §4.1, verbatim:

   Both endpoints MUST send Handshake and 1-RTT packets using the
   negotiated version.  An endpoint MUST drop packets using any other
   version.  Endpoints have no need to generate the keying material that
   would allow them to decrypt or authenticate such packets.

   The client MUST NOT send 0-RTT packets using the negotiated version,
   even after processing a packet of that version from the server.
   Servers can accept 0-RTT and then process 0-RTT packets from the
   original version.
-/
/-- MUST rules for one packet with a packet number, given its full packet
number, the 1-RTT key generation `gen` that protects it (used only for
1-RTT), and its plaintext frames. Byte-level layout (Fixed Bit 1, type bits,
CID length limits) is in `PacketImage`. -/
def PacketSendOk (c : PacketSendCtx) (p : Packet) (fullPn gen : Nat) (frames : List Frame) : Prop :=
  PacketKeysOk c p gen frames ∧
  -- 12.3: reaching the packet number limit ends sending on the connection;
  -- each space starts at zero and numbers are never reused, including Retry.
  (∀ sp n, n ∈ c.sentPacketNumbers sp → n < pnMax) ∧
  (∀ pt, p.packetType? = some pt → fullPn < pnMax ∧
    PnSequenceOk (c.sentPacketNumbers pt.space ++ [fullPn])) ∧
  (c.role = .server → (∃ f ∈ frames, f.IsCrypto) → c.peerTransportParametersProcessed) ∧
  match p with
  | .initial v r dcid scid token pnLen pn payload =>
      -- 17.2.2.1: no Initial packets once the Initial space is abandoned.
      ¬ c.initialAbandoned ∧
      -- 7.2: subsequent Initials keep the first Source Connection ID.
      scid = c.firstScid ∧
      DcidSendOk c dcid ∧
      -- 17.2: reserved bits MUST be 0 before protection.
      r = 0 ∧
      -- 17.2.2: "Initial packets sent by the server MUST set the Token Length
      -- field to 0".
      (c.role = .server → token = []) ∧
      -- RFC 9369 5: "Clients MUST NOT use a session ticket or token from a
      -- QUIC version 1 connection to initiate a QUIC version 2 connection,
      -- and vice versa": a token or ticket only from a connection of the
      -- version this connection starts in.
      (c.role = .client → token ≠ [] → c.tokenVersion token = some c.originalVersion) ∧
      (c.role = .client → c.ticketVersion = none ∨ c.ticketVersion = some c.originalVersion) ∧
      -- RFC 9369 4.1: Initial packets are in the original version or, once
      -- known, the negotiated one; "The server MUST send all CRYPTO frames
      -- using the negotiated version."
      (v = c.originalVersion ∨ v = c.negotiatedVersion) ∧
      (c.role = .server → ¬ c.peerTransportParametersProcessed → v = c.originalVersion) ∧
      (c.role = .server → (∃ f ∈ frames, f.IsCrypto) → v = c.negotiatedVersion) ∧
      PnLenOk (c.largestAcked .initial) fullPn pnLen ∧ pn = pnTruncate fullPn pnLen ∧
      -- RFC 9001 5.4.2: enough bytes for the sample.
      pnLen + payload.length ≥ 4 + hpSampleLen
  | .zeroRtt v r dcid scid pnLen pn payload =>
      -- RFC 9000 17.2.3: only clients send 0-RTT, and "A client MUST NOT
      -- send 0-RTT packets once it starts processing 1-RTT packets from the
      -- server."
      --
      -- RFC 9001 5.6: "Once a client has installed 1-RTT keys, it MUST NOT
      -- send any more 0-RTT packets."
      c.role = .client ∧ ¬ c.processedOneRtt ∧ ¬ c.oneRttKeysInstalled ∧ r = 0 ∧
      -- 7.2: 0-RTT uses the client's first Initial Source Connection ID.
      scid = c.firstScid ∧
      DcidSendOk c dcid ∧
      -- RFC 9369 4.1: "The client MUST NOT send 0-RTT packets using the
      -- negotiated version"; 0-RTT is in the original version (the
      -- connection's version when no negotiation happened, RFC 9000 5.2).
      v = c.originalVersion ∧
      PnLenOk (c.largestAcked .appData) fullPn pnLen ∧ pn = pnTruncate fullPn pnLen ∧
      pnLen + payload.length ≥ 4 + hpSampleLen
  | .handshake v r dcid scid pnLen pn payload =>
      -- RFC 9369 4.1: "Both endpoints MUST send Handshake and 1-RTT packets
      -- using the negotiated version."
      v = c.negotiatedVersion ∧ DcidSendOk c dcid ∧
      -- 5.1.1: "The initial connection ID issued by an endpoint is sent in
      -- the Source Connection ID field of the long packet header (Section
      -- 17.2) during the handshake", at either role.
      scid = c.firstScid ∧
      r = 0 ∧ PnLenOk (c.largestAcked .handshake) fullPn pnLen ∧ pn = pnTruncate fullPn pnLen ∧
      pnLen + payload.length ≥ 4 + hpSampleLen
  | .oneRtt spin r kp dcid pnLen pn payload =>
      DcidSendOk c dcid ∧
      -- 17.3.1: reserved bits MUST be 0 before protection.
      r = 0 ∧ SpinBitOk c.role c.spinEnabled c.spinPolicy c.spinSelector c.spinEvents spin ∧
      -- 17.3.1 Key Phase, RFC 9001 section 6.
      OneRttGenOk c.keys gen ∧ kp = keyPhaseOf gen ∧
      PnLenOk (c.largestAcked .appData) fullPn pnLen ∧ pn = pnTruncate fullPn pnLen ∧
      pnLen + payload.length ≥ 4 + hpSampleLen
  -- Version Negotiation is sent only by servers (17.2.1); Retry likewise
  -- (17.2.5). Their content rules are in `VnSendOk` and `RetrySendOk`.
  | .versionNegotiation .. | .retry .. => c.role = .server

/- RFC 9000 §6.1, verbatim:

   If the version selected by the client is not acceptable to the
   server, the server responds with a Version Negotiation packet; see
   Section 17.2.1.  This includes a list of versions that the server
   will accept.  An endpoint MUST NOT send a Version Negotiation packet
   in response to receiving a Version Negotiation packet.
-/
/- RFC 9000 §17.2.1, verbatim:

   A Version Negotiation packet is not acknowledged.  It is only sent in
   response to a packet that indicates an unsupported version; see
   Section 5.2.2.
-/
/- RFC 9000 §5.2.2, verbatim:

   If a server receives a packet that indicates an unsupported version
   and if the packet is large enough to initiate a new connection for
   any supported version, the server SHOULD send a Version Negotiation
   packet as described in Section 6.1.  A server MAY limit the number of
   packets to which it responds with a Version Negotiation packet.
   Servers MUST drop smaller packets that specify unsupported versions.
-/
/- RFC 9000 §17.2.1, verbatim:

   The server MUST include the value from the Source Connection ID field
   of the packet it receives in the Destination Connection ID field.
   The value for Source Connection ID MUST be copied from the
   Destination Connection ID of the received packet, which is initially
   randomly selected by a client.  Echoing both connection IDs gives
   clients some assurance that the server received the packet and that
   the Version Negotiation packet was not generated by an entity that
   did not observe the Initial packet.

   The remainder of the Version Negotiation packet is a list of 32-bit
   versions that the server supports.
-/
/- RFC 9000 §6.3, verbatim:

   Endpoints MAY add reserved versions to any field where unknown or
   unsupported versions are ignored to test that a peer correctly
   ignores the value.  For instance, an endpoint could include a
   reserved version in a Version Negotiation packet; see Section 17.2.1.
   Endpoints MAY send packets with a reserved version to test that a
   peer correctly discards the packet.
-/
/-- 17.2.1: a Version Negotiation packet in response to a long header packet
with Version `rver` and connection IDs `rdcid`, `rscid`, which arrived in a
UDP datagram of `dgLen` bytes. Version field 0 (in `PacketImage`).
* 6.1: "An endpoint MUST NOT send a Version Negotiation packet in response
  to receiving a Version Negotiation packet" (a packet with Version 0).
* 17.2.1: "It is only sent in response to a packet that indicates an
  unsupported version."
* 5.2.2: "Servers MUST drop smaller packets that specify unsupported
  versions": the SHOULD to respond applies to a packet "large enough to
  initiate a new connection for any supported version", which for versions
  1 and 2 is a datagram of at least 1200 bytes (14.1: servers discard
  Initial packets in smaller datagrams).
* 17.2.1: "The server MUST include the value from the Source Connection ID
  field of the packet it receives in the Destination Connection ID field.
  The value for Source Connection ID MUST be copied from the Destination
  Connection ID of the received packet." -/
def VnSendOk (supported : Version → Prop) (rver dgLen : Nat) (rdcid rscid : Bytes) : Packet → Prop
  | .versionNegotiation _ dcid scid versions =>
      rver ≠ 0 ∧ ¬ VersionSupported supported rver ∧ 1200 ≤ dgLen ∧
      dcid = rscid ∧ scid = rdcid ∧
      -- 17.2.1: "The remainder of the Version Negotiation packet is a list of
      -- 32-bit versions that the server supports"; 6.1: "This includes a
      -- list of versions that the server will accept"; 6.3: an endpoint MAY
      -- add reserved versions, for instance "a reserved version in a Version
      -- Negotiation packet". Each entry is a supported or a reserved
      -- version, and at least one is supported.
      (∀ x ∈ versions, VersionSupported supported x ∨ ReservedVersion x) ∧
      (∃ x ∈ versions, VersionSupported supported x)
  | _ => False

/- RFC 9000 §5.2.2, verbatim:

   If a server receives a packet that indicates an unsupported version
   and if the packet is large enough to initiate a new connection for
   any supported version, the server SHOULD send a Version Negotiation
   packet as described in Section 6.1.  A server MAY limit the number of
   packets to which it responds with a Version Negotiation packet.
   Servers MUST drop smaller packets that specify unsupported versions.
-/
/-- What a server may do with a long header packet whose version it does
not support (5.2.2). -/
inductive UnsupportedOutcome
  | drop
  | sendVersionNegotiation

/- RFC 9000 §5.2.2, verbatim:

   If a server receives a packet that indicates an unsupported version
   and if the packet is large enough to initiate a new connection for
   any supported version, the server SHOULD send a Version Negotiation
   packet as described in Section 6.1.  A server MAY limit the number of
   packets to which it responds with a Version Negotiation packet.
   Servers MUST drop smaller packets that specify unsupported versions.
-/
/-- 5.2.2: the outcomes allowed at a server for a long header packet `wire`
of a version it does not support, in a datagram of `dgLen` bytes. Dropping
is always allowed ("A server MAY limit the number of packets to which it
responds with a Version Negotiation packet"); a Version Negotiation reply
only under the conditions of `VnSendOk` ("Servers MUST drop smaller packets
that specify unsupported versions"). -/
def UnsupportedRecvAllowed (supported : Version → Prop) (dgLen : Nat) (wire : Bytes) :
    UnsupportedOutcome → Prop
  | .drop => True
  | .sendVersionNegotiation =>
      IsLong wire ∧ longVersion wire ≠ 0 ∧ ¬ VersionSupported supported (longVersion wire) ∧
      1200 ≤ dgLen

/- RFC 9369 §5, verbatim:

   Servers MUST validate the originating version of any session ticket
   or token and not accept one issued from a different version.  A
   rejected ticket results in falling back to a full TLS handshake,
   without 0-RTT.  A rejected token results in the client address
   remaining unverified, which limits the amount of data the server can
   send.
-/
/-- RFC 9369 5: "Servers MUST validate the originating version of any
session ticket or token and not accept one issued from a different
version." A server may accept a token (count the client address as
validated, RFC 9000 8.1.3) or a session ticket (resume and accept 0-RTT)
only when it was issued from the version the connection started in
(`origVersion`, the version of the client's Initial). `issued` is the
version the server finds the token or ticket was issued from, or none when
it cannot tell, which is a rejection. -/
def ServerTokenAcceptOk (issued : Option Version) (origVersion : Version) : Prop :=
  issued = some origVersion

/- RFC 9369 §4.1, verbatim:

   If the server sends a Retry packet, it MUST use the original version.
   The client ignores Retry packets using other versions.  The client
   MUST NOT use a different version in the subsequent Initial packet
   that contains the Retry token.  The server MAY encode the QUIC
   version in its Retry token to validate that the client did not switch
   versions, and drop the packet if it switched, to enforce client
   compliance.
-/
/-- 17.2.5.1, RFC 9001 5.8, RFC 9369 4.1: a Retry in response to a client
Initial with connection IDs `cdcid`, `cscid` in version `orig`. -/
def RetrySendOk (gcm : AesGcm128) (orig : Version) (cdcid cscid : Bytes) (p : Packet) (wire : Bytes) : Prop :=
  match p with
  | .retry v _ dcid scid _ _ =>
      -- RFC 9369 4.1: "it MUST use the original version".
      v = orig ∧
      -- 17.2.5.1: DCID is the client's SCID; SCID MUST NOT equal the
      -- client's DCID.
      dcid = cscid ∧ scid ≠ cdcid ∧
      -- 17.2.5.2: "A client MUST discard a Retry packet with a zero-length
      -- Retry Token field"; no sentence forbids the server to send one.
      PacketImage 0 p wire 0 ∧
      RetryTagValid gcm v cdcid wire
  | _ => False

/- RFC 9000 §17.2.5.3, verbatim:

   Other than updating the Destination Connection ID and Token fields,
   the Initial packet sent by the client is subject to the same
   restrictions as the first Initial packet.  A client MUST use the same
   cryptographic handshake message it included in this packet.  A server
   MAY treat a packet that contains a different cryptographic handshake
   message as a connection error or discard it.  Note that including a
   Token field reduces the available space for the cryptographic
   handshake message, which might result in the client needing to send
   multiple Initial packets.
-/
/- RFC 9000 §17.2.2, verbatim:

   Note that if the server sends a TLS HelloRetryRequest (see
   Section 4.7 of [QUIC-TLS]), the client will send another series of
   Initial packets.  These Initial packets will continue the
   cryptographic handshake and will contain CRYPTO frames starting at an
   offset matching the size of the CRYPTO frames sent in the first
   flight of Initial packets.
-/
/-- CRYPTO data consistent with the handshake message `msg` (17.2.5.3: "A
client MUST use the same cryptographic handshake message it included in this
packet"): every CRYPTO byte at an offset inside `msg` (below `msg.length`)
is the byte of `msg` at that offset. Bytes at higher offsets are not
constrained: after a TLS HelloRetryRequest "the client will send another
series of Initial packets", with "CRYPTO frames starting at an offset
matching the size of the CRYPTO frames sent in the first flight" (17.2.2),
and that can follow a Retry. -/
def CryptoMatches (msg : Bytes) (frames : List Frame) : Prop :=
  ∀ off d, Frame.crypto off d ∈ frames →
    ∀ i, i < d.length → off + i < msg.length → d[i]? = msg[off + i]?

/- RFC 9000 §17.2.5.2, verbatim:

   A client sets the Destination Connection ID field of this Initial
   packet to the value from the Source Connection ID field in the Retry
   packet.  Changing the Destination Connection ID field also results in
   a change to the keys used to protect the Initial packet.  It also
   sets the Token field to the token provided in the Retry packet.  The
   client MUST NOT change the Source Connection ID because the server
   could include the connection ID as part of its token validation
   logic; see Section 8.1.4.
-/
/- RFC 9369 §4.1, verbatim:

   If the server sends a Retry packet, it MUST use the original version.
   The client ignores Retry packets using other versions.  The client
   MUST NOT use a different version in the subsequent Initial packet
   that contains the Retry token.  The server MAY encode the QUIC
   version in its Retry token to validate that the client did not switch
   versions, and drop the packet if it switched, to enforce client
   compliance.
-/
/- RFC 9000 §17.2.5.3, verbatim:

   Other than updating the Destination Connection ID and Token fields,
   the Initial packet sent by the client is subject to the same
   restrictions as the first Initial packet.  A client MUST use the same
   cryptographic handshake message it included in this packet.  A server
   MAY treat a packet that contains a different cryptographic handshake
   message as a connection error or discard it.  Note that including a
   Token field reduces the available space for the cryptographic
   handshake message, which might result in the client needing to send
   multiple Initial packets.
-/
/-- 17.2.5.2, 17.2.5.3, RFC 9369 4.1: a client Initial (with its frames)
sent after processing a Retry. `firstHello` is the cryptographic handshake
message the client's Initial packets carried before the Retry. -/
def InitialAfterRetryOk (orig : Version) (firstScid firstHello : Bytes) (retry : Packet) (p : Packet)
    (frames : List Frame) : Prop :=
  match retry, p with
  | .retry _ _ _ rscid rtoken _, .initial v _ dcid scid token _ _ _ =>
      dcid = rscid ∧ token = rtoken ∧
      -- "The client MUST NOT change the Source Connection ID".
      scid = firstScid ∧
      -- RFC 9369 4.1: "The client MUST NOT use a different version in the
      -- subsequent Initial packet that contains the Retry token."
      v = orig ∧
      -- 17.2.5.3: "A client MUST use the same cryptographic handshake
      -- message it included in this packet": the bytes of the first message
      -- are unchanged; CRYPTO data past it (a second ClientHello after a
      -- HelloRetryRequest, 17.2.2) is not restricted by this rule.
      CryptoMatches firstHello frames
  | _, _ => False

/- RFC 9000 §17.2.1, verbatim:

   A server MUST NOT send more than one Version Negotiation packet in
   response to a single UDP datagram.
-/
/-- 17.2.1 and 17.2.5.1: "A server MUST NOT send more than one Version
Negotiation packet in response to a single UDP datagram", and likewise for
Retry. `responses` are the packets a server sends in response to one
datagram. -/
def ResponsesToDatagramOk (responses : List Packet) : Prop :=
  (responses.filter fun p => match p with | .versionNegotiation .. => true | _ => false).length ≤ 1 ∧
  (responses.filter fun p => match p with | .retry .. => true | _ => false).length ≤ 1

/- RFC 9000 §17.2.2, verbatim:

   The first packet sent by a client always includes a CRYPTO frame that
   contains the start or all of the first cryptographic handshake
   message.  The first CRYPTO frame sent always begins at an offset of
   0; see Section 7.
-/
/-- 17.2.2: "The first packet sent by a client always includes a CRYPTO
frame that contains the start or all of the first cryptographic handshake
message. The first CRYPTO frame sent always begins at an offset of 0." The
frames of one packet are sent together, and 12.4 puts no order on the frames
of a payload; 7.5 has receivers buffer out-of-order CRYPTO data. So the rule
is that the first packet carries a nonempty CRYPTO frame at offset 0, at any
position among its frames: a client may send CRYPTO frames at later offsets
before it in the same packet. -/
def ClientFirstInitialOk (frames : List Frame) : Prop :=
  ∃ d, d ≠ [] ∧ Frame.crypto 0 d ∈ frames

/-- 12.4 and 17.2.2: a first Initial whose CRYPTO frame at offset 17 comes
before the one at offset 0 (as curl with ngtcp2 sends it) is allowed; one
with no CRYPTO data at offset 0 is not. -/
example : ClientFirstInitialOk [.crypto 17 [1], .padding, .crypto 0 [2]] ∧
    ¬ ClientFirstInitialOk [.crypto 17 [1], .crypto 0 []] := by
  refine ⟨⟨[2], by simp, by simp⟩, ?_⟩
  rintro ⟨d, nonempty, mem⟩
  simp at mem
  exact nonempty mem

/- RFC 9000 §12.4, verbatim:

   The payload of QUIC packets, after removing packet protection,
   consists of a sequence of complete frames, as shown in Figure 11.
   Version Negotiation, Stateless Reset, and Retry packets do not
   contain frames.
-/
/-- A packet as sent, with the frames its payload carries. -/
structure SentPacket where
  hdr : Packet
  frames : List Frame
  wire : Bytes

/- RFC 9000 §17.2.2, verbatim:

   An Initial packet uses long headers with a type value of 0x00.  It
   carries the first CRYPTO frames sent by the client and server to
   perform key exchange, and it carries ACK frames in either direction.
-/
def SentPacket.isInitial (p : SentPacket) : Prop := p.hdr.packetType? = some .initial

/- RFC 9000 §8, verbatim:

   The primary defense against amplification attacks is verifying that a
   peer is able to receive packets at the transport address that it
   claims.  Therefore, after receiving packets from an address that is
   not yet validated, an endpoint MUST limit the amount of data it sends
   to the unvalidated address to three times the amount of data received
   from that address.  This limit on the size of responses is known as
   the anti-amplification limit.
-/
/- RFC 9000 §8.1, verbatim:

   Prior to validating the client address, servers MUST NOT send more
   than three times as many bytes as the number of bytes they have
   received.  This limits the magnitude of any amplification attack that
   can be mounted using spoofed source addresses.  For the purposes of
   avoiding amplification prior to address validation, servers MUST
   count all of the payload bytes received in datagrams that are
   uniquely attributed to a single connection.  This includes datagrams
   that contain packets that are successfully processed and datagrams
   that contain packets that are all discarded.
-/
/-- What a sender knows about the path a datagram goes out on. -/
structure DatagramSendCtx where
  role : Role
  /-- The peer address on this path is not validated. 8: "after receiving
  packets from an address that is not yet validated, an endpoint MUST limit
  the amount of data it sends to the unvalidated address to three times the
  amount of data received from that address"; 8.1 and 14.1: a server before
  it validates the client address; 8.2, 9.3: either endpoint on a new path.
  (A client validates the server address with its first Initial's
  Destination Connection ID, 8.1, so it is not limited during the
  handshake.) -/
  unvalidated : Prop
  /-- Bytes received from that address that count toward the limit (8.1:
  "servers MUST count all of the payload bytes received in datagrams that
  are uniquely attributed to a single connection", including datagrams
  whose packets are all discarded). -/
  bytesReceived : Nat
  /-- Bytes already sent to that address. -/
  bytesSent : Nat
  /-- RFC 9001 Appendix B: the same flag as `PacketSendCtx.smallPackets`. -/
  smallPackets : Bool
  /-- RFC 9000 14.2: the endpoint's current maximum datagram size on this
  path ("The largest UDP payload an endpoint sends at any given time is
  referred to as the endpoint's maximum datagram size"). A datagram larger
  than it is a PMTU probe ("Both DPLPMTUD and PMTUD send datagrams that are
  larger than the current maximum datagram size, referred to as PMTU
  probes"). -/
  maxDatagramSize : Nat
  /-- RFC 9000 14.2: the endpoint "determines that the PMTU between" the
  local and remote IP addresses of this path "cannot support the smallest
  allowed maximum datagram size of 1200 bytes". -/
  pmtuTooSmall : Prop

/- RFC 9000 §8.1, verbatim:

   Prior to validating the client address, servers MUST NOT send more
   than three times as many bytes as the number of bytes they have
   received.  This limits the magnitude of any amplification attack that
   can be mounted using spoofed source addresses.  For the purposes of
   avoiding amplification prior to address validation, servers MUST
   count all of the payload bytes received in datagrams that are
   uniquely attributed to a single connection.  This includes datagrams
   that contain packets that are successfully processed and datagrams
   that contain packets that are all discarded.
-/
/-- 8, 8.1: sending `n` more bytes keeps within the anti-amplification
limit ("servers MUST NOT send more than three times as many bytes as the
number of bytes they have received"). -/
def AmpAllows (c : DatagramSendCtx) (n : Nat) : Prop :=
  c.unvalidated → c.bytesSent + n ≤ 3 * c.bytesReceived

/- RFC 9000 §19.17, verbatim:

   Endpoints can use PATH_CHALLENGE frames (type=0x1a) to check
   reachability to the peer and for path validation during connection
   migration.
-/
def SentPacket.HasPathChallenge (p : SentPacket) : Prop := ∃ d, Frame.pathChallenge d ∈ p.frames
/- RFC 9000 §19.18, verbatim:

   A PATH_RESPONSE frame (type=0x1b) is sent in response to a
   PATH_CHALLENGE frame.

   PATH_RESPONSE frames are formatted as shown in Figure 42.  The format
   of a PATH_RESPONSE frame is identical to that of the PATH_CHALLENGE
   frame; see Section 19.17.
-/
def SentPacket.HasPathResponse (p : SentPacket) : Prop := ∃ d, Frame.pathResponse d ∈ p.frames

/- RFC 9000 §12.2, verbatim:

   Receivers MAY route based on the information in the first packet
   contained in a UDP datagram.  Senders MUST NOT coalesce QUIC packets
   with different connection IDs into a single UDP datagram.  Receivers
   SHOULD ignore any subsequent packets with a different Destination
   Connection ID than the first packet in the datagram.
-/
/- RFC 9000 §14.1, verbatim:

   The server MUST also limit the number of bytes it sends before
   validating the address of the client; see Section 8.
-/
/- RFC 9000 §8.2.2, verbatim:

   An endpoint MUST expand datagrams that contain a PATH_RESPONSE frame
   to at least the smallest allowed maximum datagram size of 1200 bytes.
   This verifies that the path is able to carry datagrams of this size
   in both directions.  However, an endpoint MUST NOT expand the
   datagram containing the PATH_RESPONSE if the resulting data exceeds
   the anti-amplification limit.  This is expected to only occur if the
   received PATH_CHALLENGE was not sent in an expanded datagram.
-/
/- RFC 9000 §8.2.1, verbatim:

   An endpoint MUST expand datagrams that contain a PATH_CHALLENGE frame
   to at least the smallest allowed maximum datagram size of 1200 bytes,
   unless the anti-amplification limit for the path does not permit
   sending a datagram of this size.  Sending UDP datagrams of this size
   ensures that the network path from the endpoint to the peer can be
   used for QUIC; see Section 14.
-/
/- RFC 9000 §19.19, verbatim:

   An endpoint sends a CONNECTION_CLOSE frame (type=0x1c or 0x1d) to
   notify its peer that the connection is being closed.
-/
/-- 19.19: a CONNECTION_CLOSE frame, of either type. -/
def Frame.IsConnectionClose : Frame → Prop
  | .connectionCloseQuic .. | .connectionCloseApp .. => True
  | _ => False

/- RFC 9000 §14, verbatim:

   The maximum datagram size is defined as the largest size of UDP
   payload that can be sent across a network path using a single UDP
   datagram.  QUIC MUST NOT be used if the network path cannot support a
   maximum datagram size of at least 1200 bytes.
-/
/- RFC 9000 §14.2, verbatim:

   The PMTU is the maximum size of the entire IP packet, including the
   IP header, UDP header, and UDP payload.  The UDP payload includes one
   or more QUIC packet headers and protected payloads.  The PMTU can
   depend on path characteristics and can therefore change over time.
   The largest UDP payload an endpoint sends at any given time is
   referred to as the endpoint's maximum datagram size.

   Both DPLPMTUD and PMTUD send datagrams that are larger than the
   current maximum datagram size, referred to as PMTU probes.  All QUIC
   packets that are not sent in a PMTU probe SHOULD be sized to fit
   within the maximum datagram size to avoid the datagram being
   fragmented or dropped [RFC8085].

   If a QUIC endpoint determines that the PMTU between any pair of local
   and remote IP addresses cannot support the smallest allowed maximum
   datagram size of 1200 bytes, it MUST immediately cease sending QUIC
   packets, except for those in PMTU probes or those containing
   CONNECTION_CLOSE frames, on the affected path.  An endpoint MAY
   terminate the connection if an alternative path cannot be found.
-/
/-- 12.2, 14, 14.1, 14.2, 8, 8.2.1, 8.2.2: rules for a datagram a sender
builds from packets. -/
def DatagramSendOk (c : DatagramSendCtx) (pkts : List SentPacket) (dg : Bytes) : Prop :=
  pkts ≠ [] ∧
  dg = (pkts.map SentPacket.wire).flatten ∧
  -- 12.2: Retry and Version Negotiation are never coalesced with any packet.
  (∀ p ∈ pkts, (match p.hdr with
      | .retry .. | .versionNegotiation .. => True
      | _ => False) → pkts.length = 1) ∧
  -- 12.2: only packets with a Length field can be followed by another.
  (∀ i, i + 1 < pkts.length →
      match (pkts.getD i ⟨.oneRtt false 0 false [] 1 0 [], [], []⟩).hdr with
      | .initial .. | .zeroRtt .. | .handshake .. => True
      | _ => False) ∧
  -- 12.2: "Senders MUST NOT coalesce QUIC packets with different connection
  -- IDs into a single UDP datagram."
  (∀ p ∈ pkts, ∀ q ∈ pkts, p.hdr.dcid = q.hdr.dcid) ∧
  -- 14.1: a client expands every datagram with an Initial packet to 1200
  -- bytes; a server does so for datagrams with ack-eliciting Initials.
  (c.role = .client → (∃ p ∈ pkts, p.isInitial) → dg.length ≥ 1200) ∧
  (c.role = .server → (∃ p ∈ pkts, p.isInitial ∧ ∃ f ∈ p.frames, f.AckEliciting) → dg.length ≥ 1200) ∧
  -- 8, 8.1, 14.1 ("The server MUST also limit the number of bytes it sends
  -- before validating the address of the client"): the anti-amplification
  -- limit. 8.2.2: "an endpoint MUST NOT expand the datagram containing the
  -- PATH_RESPONSE if the resulting data exceeds the anti-amplification
  -- limit" is the case of this rule for PATH_RESPONSE.
  AmpAllows c dg.length ∧
  -- 8.2.1: "An endpoint MUST expand datagrams that contain a PATH_CHALLENGE
  -- frame to at least the smallest allowed maximum datagram size of 1200
  -- bytes, unless the anti-amplification limit for the path does not permit
  -- sending a datagram of this size."
  ((∃ p ∈ pkts, p.HasPathChallenge) → dg.length ≥ 1200 ∨ ¬ AmpAllows c 1200) ∧
  -- 8.2.2: "An endpoint MUST expand datagrams that contain a PATH_RESPONSE
  -- frame to at least the smallest allowed maximum datagram size of 1200
  -- bytes", within the anti-amplification limit.
  ((∃ p ∈ pkts, p.HasPathResponse) → dg.length ≥ 1200 ∨ ¬ AmpAllows c 1200) ∧
  -- RFC 9001 Appendix B: packet size when the higher AEAD limits are used.
  (∀ p ∈ pkts, SmallPacketOk c.smallPackets p.wire) ∧
  -- 14: "QUIC MUST NOT be used if the network path cannot support a
  -- maximum datagram size of at least 1200 bytes." 14.2: "it MUST
  -- immediately cease sending QUIC packets, except for those in PMTU probes
  -- or those containing CONNECTION_CLOSE frames, on the affected path."
  (c.pmtuTooSmall → c.maxDatagramSize < dg.length ∨
    ∀ p ∈ pkts, ∃ f ∈ p.frames, f.IsConnectionClose)
/-! ## Receiving packets -/

/- RFC 9000 §10.3.1, verbatim:

   If the last 16 bytes of the datagram are identical in value to a
   stateless reset token, the endpoint MUST enter the draining period
   and not send any further packets on this connection.
-/
/-- What a receiver may do with one packet. -/
inductive Outcome
  /-- Process the packet: its header, full packet number and frames. -/
  | accept (p : Packet) (fullPn : Nat) (frames : List Frame)
  /-- Drop it without closing the connection. -/
  | discard
  /-- RFC 9000 12.2: retain an undecryptable packet for later processing. -/
  | buffer
  /-- Close the connection with this transport error. -/
  | close (e : TransportError)
  /-- Treat the datagram as a Stateless Reset: "enter the draining period
  and not send any further packets on this connection" (10.3.1). -/
  | statelessReset

/- RFC 9000 §12.3, verbatim:

   Endpoints that track all individual packets for the purposes of
   detecting duplicates are at risk of accumulating excessive state.
   The data required for detecting duplicates can be limited by
   maintaining a minimum packet number below which all packets are
   immediately dropped.  Any minimum needs to account for large
   variations in round-trip time, which includes the possibility that a
   peer might probe network paths with much larger round-trip times; see
   Section 9.
-/
/- RFC 9001 §6.2, verbatim:

   An endpoint can defer sending the packet or acknowledgment according
   to its normal packet sending behavior; it is not necessary to
   immediately generate a packet in response to a key update.  The next
   packet sent by the endpoint will use the updated keys.  The next
   packet that contains an acknowledgment will cause the key update to
   be completed.  If an endpoint detects a second update before it has
   sent any packets with updated keys containing an acknowledgment for
   the packet that initiated the key update, it indicates that its peer
   has updated keys twice without awaiting confirmation.  An endpoint
   MAY treat such consecutive key updates as a connection error of type
   KEY_UPDATE_ERROR.
-/
/- RFC 9000 §10.3.1, verbatim:

   An endpoint MUST NOT check for any stateless reset tokens associated
   with connection IDs it has not used or for connection IDs that have
   been retired.
-/
/- RFC 9001 §6.6, verbatim:

   In addition to counting packets sent, endpoints MUST count the number
   of received packets that fail authentication during the lifetime of a
   connection.  If the total number of received packets that fail
   authentication within the connection, across all keys, exceeds the
   integrity limit for the selected AEAD, the endpoint MUST immediately
   close the connection with a connection error of type
   AEAD_LIMIT_REACHED and not process any more packets.
-/
/- RFC 9001 §6.3, verbatim:

   The process of creating new packet protection keys for receiving
   packets could reveal that a key update has occurred.  An endpoint MAY
   generate new keys as part of packet processing, but this creates a
   timing signal that could be used by an attacker to learn when key
   updates happen and thus leak the value of the Key Phase bit.
-/
/- RFC 9000 §5.2.1, verbatim:

   Due to packet reordering or loss, a client might receive packets for
   a connection that are encrypted with a key it has not yet computed.
   The client MAY drop these packets, or it MAY buffer them in
   anticipation of later packets that allow it to compute the key.
-/
/- RFC 9001 §6.3, verbatim:

   Endpoints are generally expected to have current and next receive
   packet protection keys available.  For a short period after a key
   update completes, up to the PTO, endpoints MAY defer generation of
   the next set of receive packet protection keys.  This allows
   endpoints to retain only two sets of receive keys; see Section 6.5.
-/
/- RFC 9000 §5.2, verbatim:

   Endpoints try to associate a packet with an existing connection.  If
   the packet has a non-zero-length Destination Connection ID
   corresponding to an existing connection, QUIC processes that packet
   accordingly.  Note that more than one connection ID can be associated
   with a connection; see Section 5.1.
-/
/- RFC 9000 §5.1.1, verbatim:

   When an endpoint issues a connection ID, it MUST accept packets that
   carry this connection ID for the duration of the connection or until
   its peer invalidates the connection ID via a RETIRE_CONNECTION_ID
   frame (Section 19.16).  Connection IDs that are issued and not
   retired are considered active; any active connection ID is valid for
   use with the current connection at any time, in any packet type.
   This includes the connection ID issued by the server via the
   preferred_address transport parameter.
-/
/-- Connection facts the packet-level receive rules read. -/
structure RecvConn where
  role : Role
  /-- Length of the receiver's own connection IDs (short header DCID). -/
  cidLen : Nat
  /-- Version the client first used (RFC 9369 "original version"). -/
  originalVersion : Version
  /-- Version in use for Handshake packets (RFC 9369 "negotiated version"). -/
  negotiatedVersion : Version
  /-- The DCID of the client's first Initial (17.2.5.1, RFC 9001 5.8). -/
  originalDcid : Bytes
  /-- Server: the Source Connection ID it used in its Retry, if any
  (17.2.5.1). A packet using this distinct DCID was constructed after the
  client learned the Retry, unlike a delayed pre-Retry packet. -/
  retryScid : Option Bytes
  /-- Client: it has already processed an Initial or Retry from the server
  (17.2.5.2). -/
  sawServerInitialOrRetry : Prop
  /-- Length of the UDP payload this packet arrived in (14.1). -/
  datagramLen : Nat
  /-- Next expected packet number per space (17.1). -/
  expected : Space → Nat
  /-- Packet numbers already processed per space (12.3). -/
  processed : Space → Nat → Prop
  /-- 12.3: the minimum packet number per space below which this receiver
  drops all packets ("The data required for detecting duplicates can be
  limited by maintaining a minimum packet number below which all packets
  are immediately dropped"); 0 when it keeps no minimum. -/
  dropBelow : Space → Nat
  /-- 17.2.2.1: the Initial space is abandoned (client: it sent a Handshake
  packet; server: it received one). -/
  initialAbandoned : Prop
  /-- Server: the cryptographic handshake message the client sent before
  this server's Retry, when the server knows it (17.2.5.3). -/
  helloBeforeRetry : Option Bytes
  /-- Generation of the current 1-RTT receive keys (RFC 9001 section 6). -/
  curGen : Nat
  /-- The key generation each processed 1-RTT packet was opened with. -/
  pnGen : Nat → Option Nat
  /-- RFC 9001 6.2: the latest key update was initiated by the peer and this
  endpoint has not yet "sent any packets with updated keys containing an
  acknowledgment for the packet that initiated the key update". -/
  peerUpdateUnacked : Prop
  /-- 10.3.1: the packet is the first one in its datagram. -/
  firstInDatagram : Prop
  /-- 10.3.1: another packet in this datagram was successfully processed;
  the endpoint may then omit stateless reset detection for the datagram. -/
  datagramProcessed : Prop
  /-- 10.3.1: the last 16 bytes of the datagram (all of it if shorter). -/
  datagramTail : Bytes
  /-- 10.3.1: the stateless reset tokens associated with the remote address
  the datagram came from: tokens of connection IDs this endpoint has used
  and not retired ("MUST NOT check for any stateless reset tokens associated
  with connection IDs it has not used or for connection IDs that have been
  retired"). -/
  resetTokens : List Bytes
  /-- 7.2: the Source Connection ID of the first valid Initial packet
  received from the peer (a client: from the server; a server: the client's
  first Initial); none before one is received. -/
  peerScid : Option Bytes
  /-- Server: packet numbers it received in each space before it sent a
  Retry, when it kept them (17.2.5.3); nothing when it kept no state. -/
  pnsBeforeRetry : Space → Nat → Prop
  /-- RFC 9001 6.6: "endpoints MUST count the number of received packets that
  fail authentication during the lifetime of a connection": the count so far,
  across all keys. -/
  authFailures : Nat
  /-- RFC 9001 6.6, Appendix B: this endpoint does not attempt to remove
  protection from packets larger than 2^11 bytes and uses the higher
  integrity limit for that. -/
  smallRecv : Bool
  /-- The receive keys this endpoint holds, by packet type, QUIC version and
  1-RTT key generation (0 for the other types). Keys it derives while
  processing a packet count as held (RFC 9001 6.3: "An endpoint MAY generate
  new keys as part of packet processing"). Packets protected with keys it
  does not hold cannot be opened (RFC 9000 5.2.1: "a client might receive
  packets for a connection that are encrypted with a key it has not yet
  computed. The client MAY drop these packets"). Which keys must be held is
  `RecvConnOk`. -/
  keysHeld : PacketType → Version → Nat → Prop
  /-- This endpoint has 1-RTT receive keys. -/
  oneRttKeysReady : Prop
  /-- RFC 9001 4.1.2, 6.1: the peer's handshake is confirmed. This is a
  fact about the peer, whose confirmation point can differ from ours. -/
  peerHandshakeConfirmed : Prop
  /-- RFC 9001 6.1: the peer has received an acknowledgment for a packet
  it sent with the current keys. Required only for a subsequent update. -/
  acknowledgedCurrentKeyPhase : Prop
  /-- RFC 9001 6.1: permission to initiate an update, constrained by
  `RecvConnOk` to the handshake and acknowledgment facts above. -/
  peerMayUpdate : Prop
  /-- RFC 9001 6.3: "For a short period after a key update completes, up to
  the PTO, endpoints MAY defer generation of the next set of receive packet
  protection keys": this endpoint is in that period and has deferred them. -/
  nextKeysDeferred : Prop
  /-- RFC 9000 5.2: the non-empty connection IDs that associate a packet
  with this connection ("If the packet has a non-zero-length Destination
  Connection ID corresponding to an existing connection, QUIC processes that
  packet accordingly"): those this endpoint issued (5.1.1) and, at a server,
  the Destination Connection ID the client chose for its first Initial of
  this connection (7.2). Which must be included is `RecvConnOk`. -/
  localCids : List Bytes
  /-- 5.1.1: the connection IDs this endpoint issued that the peer has not
  retired with RETIRE_CONNECTION_ID ("When an endpoint issues a connection
  ID, it MUST accept packets that carry this connection ID for the duration
  of the connection or until its peer invalidates the connection ID via a
  RETIRE_CONNECTION_ID frame"). -/
  activeIssuedCids : List Bytes
  /-- 5.1.1, 19.16: this endpoint's issued connection IDs with their
  sequence numbers, including the handshake and preferred_address IDs.
  This binds the packet context used for RETIRE_CONNECTION_ID checks. -/
  issuedCidSeqs : List (Nat × Bytes)
  /-- 5.2: this endpoint uses a zero-length connection ID for this connection
  and the addressing information of the packet (local address and port, or
  both addresses) matches the one it uses to identify the connection. -/
  addrMatches : Prop

/- RFC 9000 §5.1.1, verbatim:

   When an endpoint issues a connection ID, it MUST accept packets that
   carry this connection ID for the duration of the connection or until
   its peer invalidates the connection ID via a RETIRE_CONNECTION_ID
   frame (Section 19.16).  Connection IDs that are issued and not
   retired are considered active; any active connection ID is valid for
   use with the current connection at any time, in any packet type.
   This includes the connection ID issued by the server via the
   preferred_address transport parameter.
-/
/- RFC 9001 §6.3, verbatim:

   For this reason, endpoints MUST be able to retain two sets of packet
   protection keys for receiving packets: the current and the next.
   Retaining the previous keys in addition to these might improve
   performance, but this is not essential.
-/
/- RFC 9001 §6.2, verbatim:

   A peer is permitted to initiate a key update after receiving an
   acknowledgment of a packet in the current key phase.  An endpoint
   detects a key update when processing a packet with a key phase that
   differs from the value used to protect the last packet it sent.  To
   process this packet, the endpoint uses the next packet protection key
   and IV.  See Section 6.3 for considerations about generating these
   keys.
-/
/- RFC 9001 §6.3, verbatim:

   Endpoints responding to an apparent key update MUST NOT generate a
   timing side-channel signal that might indicate that the Key Phase bit
   was invalid (see Section 9.5).  Endpoints can use randomized packet
   protection keys in place of discarded keys when key updates are not
   yet permitted.  Using randomized keys ensures that attempting to
   remove packet protection does not result in timing variations, and
   results in packets with an invalid Key Phase bit being rejected.
-/
/- RFC 9001 §6.1, verbatim:

   An endpoint MUST retain old keys until it has successfully
   unprotected a packet sent using the new keys.  An endpoint SHOULD
   retain old keys for some time after unprotecting a packet sent using
   the new keys.  Discarding old keys too early can cause delayed
   packets to be discarded.  Discarding packets will be interpreted as
   packet loss by the peer and could adversely affect performance.
-/
/- RFC 9369 §4.1, verbatim:

   Once the client has learned the negotiated version, it SHOULD send
   subsequent Initial packets using that version.  The server MUST NOT
   discard its original version Initial receive keys until it
   successfully processes a Handshake packet with the negotiated
   version.
-/
/-- Requirements on the receiver's state, which a conforming receiver meets
whenever it processes a packet. -/
def RecvConnOk (rc : RecvConn) : Prop :=
  rc.cidLen ≤ 20 ∧ (∀ sp, rc.expected sp ≤ pnMax + 1) ∧
  -- 12.3: duplicate-history truncation cannot discard unseen future numbers.
  (∀ sp, rc.dropBelow sp ≤ rc.expected sp) ∧
  ((∃ gen, rc.keysHeld .oneRtt rc.negotiatedVersion gen) → rc.oneRttKeysReady) ∧
  (rc.peerMayUpdate ↔ rc.peerHandshakeConfirmed ∧
    (rc.curGen = 0 ∨ rc.acknowledgedCurrentKeyPhase)) ∧
  -- RFC 9001 6.3: deferral is possible only after an update completes,
  -- never for the first generation's next receive keys.
  (rc.nextKeysDeferred → 0 < rc.curGen) ∧
  -- 5.1.1: "it MUST accept packets that carry this connection ID".
  (∀ c ∈ rc.activeIssuedCids, c ∈ rc.localCids) ∧
  (∀ c ∈ rc.activeIssuedCids, ∃ n, (n, c) ∈ rc.issuedCidSeqs) ∧
  (∀ n d m, (n, d) ∈ rc.issuedCidSeqs → (m, d) ∈ rc.issuedCidSeqs → n = m) ∧
  (rc.oneRttKeysReady →
    -- RFC 9001 6.3: "endpoints MUST be able to retain two sets of packet
    -- protection keys for receiving packets: the current and the next".
    rc.keysHeld .oneRtt rc.negotiatedVersion rc.curGen ∧
    -- 6.2: on a changed Key Phase "the endpoint uses the next packet
    -- protection key and IV". 6.3: the next keys may be deferred for up to
    -- a PTO after a key update completes, and "Endpoints can use randomized
    -- packet protection keys in place of discarded keys when key updates
    -- are not yet permitted".
    (rc.peerMayUpdate → ¬ rc.nextKeysDeferred →
      rc.keysHeld .oneRtt rc.negotiatedVersion (rc.curGen + 1)) ∧
    -- 6.1: "An endpoint MUST retain old keys until it has successfully
    -- unprotected a packet sent using the new keys."
    (0 < rc.curGen → (¬ ∃ q, rc.pnGen q = some rc.curGen) →
      rc.keysHeld .oneRtt rc.negotiatedVersion (rc.curGen - 1))) ∧
  -- RFC 9369 4.1: "The server MUST NOT discard its original version Initial
  -- receive keys until it successfully processes a Handshake packet with the
  -- negotiated version" (Handshake packets of any other version are dropped,
  -- so every processed Handshake packet is of the negotiated version).
  (rc.role = .server → (¬ ∃ n, rc.processed .handshake n) →
    rc.keysHeld .initial rc.originalVersion 0)
/- RFC 9000 §5.2, verbatim:

   Incoming packets are classified on receipt.  Packets can either be
   associated with an existing connection or -- for servers --
   potentially create a new connection.

   Endpoints try to associate a packet with an existing connection.  If
   the packet has a non-zero-length Destination Connection ID
   corresponding to an existing connection, QUIC processes that packet
   accordingly.  Note that more than one connection ID can be associated
   with a connection; see Section 5.1.
-/
/-- 5.2: the packet is associated with this connection: its Destination
Connection ID is a non-empty connection ID of the connection, or it is empty
and the addressing information matches. -/
def DcidMatches (rc : RecvConn) (wire : Bytes) : Prop :=
  ∃ d, WireDcid rc.cidLen wire d ∧ ((d ≠ [] ∧ d ∈ rc.localCids) ∨ (d = [] ∧ rc.addrMatches))

/- RFC 9000 §19.16, verbatim:

   The sequence number specified in a RETIRE_CONNECTION_ID frame MUST
   NOT refer to the Destination Connection ID field of the packet in
   which the frame is contained.  The peer MAY treat this as a
   connection error of type PROTOCOL_VIOLATION.
-/
/-- 19.16: the packet's Destination Connection ID sequence is looked up
from the IDs actually issued; it cannot be freely chosen by a caller. -/
def DcidSequenceMatches (rc : RecvConn) (wire : Bytes) (seq : Option Nat) : Prop :=
  ∃ d, WireDcid rc.cidLen wire d ∧
    match seq with
    | some n => (n, d) ∈ rc.issuedCidSeqs
    | none => ¬ ∃ n, (n, d) ∈ rc.issuedCidSeqs

/- RFC 9000 §5.2.1, verbatim:

   Valid packets sent to clients always include a Destination Connection
   ID that matches a value the client selects.  Clients that choose to
   receive zero-length connection IDs can use the local address and port
   to identify a connection.  Packets that do not match an existing
   connection -- based on Destination Connection ID or, if this value is
   zero length, local IP address and port -- are discarded.
-/
/- RFC 9000 §5.2, verbatim:

   Packets that are matched to an existing connection are discarded if
   the packets are inconsistent with the state of that connection.  For
   example, packets are discarded if they indicate a different protocol
   version than that of the connection or if the removal of packet
   protection is unsuccessful once the expected keys are available.
-/
/- RFC 9369 §4.1, verbatim:

   The client MUST NOT send 0-RTT packets using the negotiated version,
   even after processing a packet of that version from the server.
   Servers can accept 0-RTT and then process 0-RTT packets from the
   original version.
-/
/- RFC 9000 §7.2, verbatim:

   Upon first receiving an Initial or Retry packet from the server, the
   client uses the Source Connection ID supplied by the server as the
   Destination Connection ID for subsequent packets, including any 0-RTT
   packets.  This means that a client might have to change the
   connection ID it sets in the Destination Connection ID field twice
   during connection establishment: once in response to a Retry packet
   and once in response to an Initial packet from the server.  Once a
   client has received a valid Initial packet from the server, it MUST
   discard any subsequent packet it receives on that connection with a
   different Source Connection ID.

   A client MUST change the Destination Connection ID it uses for
   sending packets in response to only the first received Initial or
   Retry packet.  A server MUST set the Destination Connection ID it
   uses for sending packets based on the first received Initial packet.
   Any further changes to the Destination Connection ID are only
   permitted if the values are taken from NEW_CONNECTION_ID frames; if
   subsequent Initial packets include a different Source Connection ID,
   they MUST be discarded.  This avoids unpredictable outcomes that
   might otherwise result from stateless processing of multiple Initial
   packets with different Source Connection IDs.
-/
/- RFC 9001 §Appendix B.1.2, verbatim:

   Endpoints that do not attempt to remove protection from packets
   larger than 2^11 bytes can attempt to remove protection from at most
   2^57 packets.  Endpoints that do not restrict the size of processed
   packets can attempt to remove protection from at most 2^52 packets.
-/
/-- Header-level MUST discards, decided from the protected packet bytes
`wire` before decryption. -/
def MustDiscardHeader (rc : RecvConn) (gcm : AesGcm128) (wire : Bytes) : Prop :=
  -- 5.2.1: at a client, "Packets that do not match an existing connection --
  -- based on Destination Connection ID or, if this value is zero length,
  -- local IP address and port -- are discarded". 5.2.2: at a server such a
  -- packet is not processed by this connection: it may start a new one or
  -- is dropped (`UnmatchedRecvAllowed`).
  ¬ DcidMatches rc wire ∨
  -- 17.2, 17.3.1: Fixed Bit 0 "MUST be discarded". This holds for packets
  -- of this version: short headers and long headers of version 1 or 2
  -- (Version Negotiation, version 0, has no Fixed Bit).
  (¬ FixedBit wire ∧ (¬ IsLong wire ∨ Version.ofWire? (longVersion wire) ≠ none)) ∨
  -- 17.2: a version 1 long header with a CID length above 20 MUST be dropped.
  (IsLong wire ∧ Version.ofWire? (longVersion wire) ≠ none ∧
    ((wire.getD 5 0).toNat > 20 ∨
      (∃ d s rest, LongPrefix wire (longVersion wire) d s rest ∧ s.length > 20))) ∨
  -- RFC 9369 4.1: Handshake packets in a version other than the negotiated
  -- one MUST be dropped.
  (∃ v, longTypeOf? wire = some (v, .handshake) ∧ v ≠ rc.negotiatedVersion) ∨
  -- RFC 9000 5.2: "packets are discarded if they indicate a different
  -- protocol version than that of the connection"; with RFC 9369 4.1, an
  -- Initial is in the original or the negotiated version, and 0-RTT in the
  -- original version ("Servers can accept 0-RTT and then process 0-RTT
  -- packets from the original version").
  (∃ v, longTypeOf? wire = some (v, .initial) ∧ v ≠ rc.originalVersion ∧ v ≠ rc.negotiatedVersion) ∨
  (∃ v, longTypeOf? wire = some (v, .zeroRtt) ∧ v ≠ rc.originalVersion) ∨
  -- RFC 9001 5.6, the protection rules of RFC 9000 17.2.3: clients must
  -- discard 0-RTT packets without attempting to decrypt them.
  (rc.role = .client ∧ ∃ v, longTypeOf? wire = some (v, .zeroRtt)) ∨
  -- 17.2.2.1: no Initial packets are processed once the space is abandoned.
  (rc.initialAbandoned ∧ ∃ v, longTypeOf? wire = some (v, .initial)) ∨
  -- 14.1: a server MUST discard an Initial in a datagram below 1200 bytes.
  (rc.role = .server ∧ (∃ v, longTypeOf? wire = some (v, .initial)) ∧ rc.datagramLen < 1200) ∨
  -- 7.2: "Once a client has received a valid Initial packet from the server,
  -- it MUST discard any subsequent packet it receives on that connection with
  -- a different Source Connection ID."
  (rc.role = .client ∧ ∃ s, rc.peerScid = some s ∧ IsLong wire ∧
    ∃ d s' rest, LongPrefix wire (longVersion wire) d s' rest ∧ s' ≠ s) ∨
  -- 7.2: "if subsequent Initial packets include a different Source Connection
  -- ID, they MUST be discarded."
  (∃ s, rc.peerScid = some s ∧ (∃ v, longTypeOf? wire = some (v, .initial)) ∧
    ∃ d s' rest, LongPrefix wire (longVersion wire) d s' rest ∧ s' ≠ s) ∨
  -- RFC 9001 Appendix B: an endpoint using the higher integrity limit does
  -- "not attempt to remove protection from packets larger than 2^11 bytes".
  (rc.smallRecv = true ∧ wire.length > 2 ^ 11) ∨
  -- Retry at the client: 17.2.5.1 (SCID equal to its original DCID),
  -- 17.2.5.2 (after an Initial or Retry; tag not valid; empty token),
  -- RFC 9369 4.1 (ignores Retry in another version).
  (rc.role = .client ∧ ∃ v d s token tag u, PacketImage rc.cidLen (.retry v u d s token tag) wire 0 ∧
    (s = rc.originalDcid ∨ rc.sawServerInitialOrRetry ∨ ¬ RetryTagValid gcm v rc.originalDcid wire ∨
      token = [] ∨ v ≠ rc.originalVersion))
/- RFC 9000 §17.2.5.2, verbatim:

   The client responds to a Retry packet with an Initial packet that
   includes the provided Retry token to continue connection
   establishment.
-/
/- RFC 9000 §17.2.5.3, verbatim:

   Subsequent Initial packets from the client include the connection ID
   and token values from the Retry packet.  The client copies the Source
   Connection ID field from the Retry packet to the Destination
   Connection ID field and uses this value until an Initial packet with
   an updated value is received; see Section 7.2.  The value of the
   Token field is copied to all subsequent Initial packets; see
   Section 8.1.2.
-/
/-- 17.2.5.2 and 17.2.5.3: Retry token, Source Connection ID and first
handshake message persist in subsequent Initials. Before a server Initial
arrives its Retry Source Connection ID is also the destination; afterwards
7.2 and `DcidSendOk` choose the updated destination. -/
def RetryContinuationOk (c : PacketSendCtx) (p : Packet) (frames : List Frame) : Prop :=
  c.role = .client → ∀ retry, c.retryReceived = some retry →
    match retry, p with
    | .retry _ _ _ rscid rtoken _, .initial v _ dcid scid token _ _ _ =>
        token = rtoken ∧ scid = c.firstScid ∧
        CryptoMatches c.firstHello frames ∧
        (match c.clientDcid with
         | .beforeServer _ => False
         | .afterRetry d => d = rscid ∧ dcid = rscid ∧ v = c.originalVersion
         | .established _ => True)
    | .retry .., _ => True
    | _, _ => False

/- RFC 9001 §5.3, verbatim:

   The Authenticated Encryption with Associated Data (AEAD) function
   (see [AEAD]) used for QUIC packet protection is the AEAD that is
   negotiated for use with the TLS connection.  For example, if TLS is
   using the TLS_AES_128_GCM_SHA256 cipher suite, the AEAD_AES_128_GCM
   function is used.

   When constructing packets, the AEAD function is applied prior to
   applying header protection; see Section 5.4.  The unprotected packet
   header is part of the associated data (A).  When processing packets,
   an endpoint first removes the header protection.
-/
/- RFC 9001 §5.4.1, verbatim:

   Header protection is applied after packet protection is applied (see
   Section 5.3).  The ciphertext of the packet is sampled and used as
   input to an encryption algorithm.  The algorithm used depends on the
   negotiated AEAD.
-/
/-- RFC 9000 12.1, 12.3, 12.4 and 17, RFC 9001 5.3 and 5.4: a complete
sender relation for a protected packet. The same plaintext frames are
checked, encoded, authenticated as the payload, and header-protected into
the actual wire bytes. AEAD is the external primitive already used by the
receiver; successful opening relates its ciphertext to this plaintext.
The contexts refer to the same endpoint and packet type. -/
def ProtectedPacketSendOk (c : PacketSendCtx) (fc : SendCtx) (ss : SendState)
    (P : HpPrims) (hpKey : HpKeys) (aead : AeadOpen)
    (p : Packet) (full gen : Nat) (frames : List Frame) (wire : Bytes) : Prop :=
  fc.role = c.role ∧ p.packetType? = some fc.pt ∧
  -- 19.16: the RETIRE_CONNECTION_ID check must use this packet's DCID.
  (match fc.packetDcidSeq with
   | some seq => (seq, p.dcid) ∈ c.peerIssuedCidSeqs
   | none => ¬ ∃ seq, (seq, p.dcid) ∈ c.peerIssuedCidSeqs) ∧
  (fc.confirmed ↔ c.keys.confirmed) ∧
  (fc.pt ≠ .oneRtt → gen = 0) ∧
  PacketSendOk c p full gen frames ∧ RetryContinuationOk c p frames ∧
  -- 17.2.2: the client's first packet is an Initial carrying CRYPTO.
  (c.role = .client → (∀ sp, c.sentPacketNumbers sp = []) → fc.pt = .initial) ∧
  (c.role = .client → fc.pt = .initial → c.sentPacketNumbers .initial = [] →
    ClientFirstInitialOk frames) ∧
  SmallPacketOk c.smallPackets wire ∧
  ∃ plain image pnOff,
    PayloadSendOk fc ss frames plain ∧
    PacketImage p.dcid.length p image pnOff ∧
    aead fc.pt (p.keyVersion c.negotiatedVersion) gen
      (image.take (pnOff + p.pnLen)) full p.payload = some plain ∧
    HpProtected P fc.pt c.suite (hpKey fc.pt (p.keyVersion c.negotiatedVersion))
      pnOff image wire

/- RFC 9000 §12.3, verbatim:

   This enforces cryptographic separation between the data sent in the
   different packet number spaces.  Packet numbers in each space start
   at packet number 0.  Subsequent packets sent in the same packet
   number space MUST increase the packet number by at least one.

   A QUIC endpoint MUST NOT reuse a packet number within the same packet
   number space in one connection.  If the packet number for sending
   reaches 2^62-1, the sender MUST close the connection without sending
   a CONNECTION_CLOSE frame or any further packets; an endpoint MAY send
   a Stateless Reset (Section 10.3) in response to further packets that
   it receives.
-/
/- RFC 9001 §6.4, verbatim:

   Packets with higher packet numbers MUST be protected with either the
   same or newer packet protection keys than packets with lower packet
   numbers.  An endpoint that successfully removes protection with old
   keys when newer keys were used for packets with lower packet numbers
   MUST treat this as a connection error of type KEY_UPDATE_ERROR.
-/
/-- RFC 9000 12.3 and 17.2.2.1, RFC 9001 6.4 and 6.6: sending a packet
advances the shared number-space history, key usage count and current send
generation. A client's first Handshake abandons its Initial space. -/
def PacketSendCtx.advance (c : PacketSendCtx) (p : Packet) (full gen : Nat) : PacketSendCtx :=
  match p.packetType? with
  | none => c
  | some pt =>
      { c with
        sentPacketNumbers := fun sp => if sp = pt.space then c.sentPacketNumbers sp ++ [full]
          else c.sentPacketNumbers sp
        protectedCount := fun t v g =>
          if t = pt ∧ v = p.keyVersion c.negotiatedVersion ∧ g = gen then c.protectedCount t v g + 1
          else c.protectedCount t v g
        keys := if pt = .oneRtt then { c.keys with sendGen := gen } else c.keys
        initialAbandoned := c.initialAbandoned ∨ (c.role = .client ∧ pt = .handshake) }

/- RFC 9000 §12.2, verbatim:

   Using the Length field, a sender can coalesce multiple QUIC packets
   into one UDP datagram.  This can reduce the number of UDP datagrams
   needed to complete the cryptographic handshake and start sending
   data.  This can also be used to construct Path Maximum Transmission
   Unit (PMTU) probes; see Section 14.4.1.  Receivers MUST be able to
   process coalesced packets.

   Coalescing packets in order of increasing encryption levels (Initial,
   0-RTT, Handshake, 1-RTT; see Section 4.1.4 of [QUIC-TLS]) makes it
   more likely that the receiver will be able to process all the packets
   in a single pass.  A packet with a short header does not include a
   length, so it can only be the last packet included in a UDP datagram.
   An endpoint SHOULD include multiple frames in a single packet if they
   are to be sent at the same encryption level, instead of coalescing
   multiple packets at the same encryption level.

   Receivers MAY route based on the information in the first packet
   contained in a UDP datagram.  Senders MUST NOT coalesce QUIC packets
   with different connection IDs into a single UDP datagram.  Receivers
   SHOULD ignore any subsequent packets with a different Destination
   Connection ID than the first packet in the datagram.

   Retry packets (Section 17.2.5), Version Negotiation packets
   (Section 17.2.1), and packets with a short header (Section 17.3) do
   not contain a Length field and so cannot be followed by other packets
   in the same UDP datagram.  Note also that there is no situation where
   a Retry or Version Negotiation packet is coalesced with another
   packet.
-/
/-- RFC 9000 12.2: complete protected packets in datagram order. Checking
the next packet uses the sending state left by the previous packet, so
coalescing cannot reuse numbers, reset flow accounting, or answer a path
challenge twice. TLS and peer receive events occur outside this sequence. -/
inductive ProtectedPacketsSendOk (fc : SendCtx) (P : HpPrims) (hpKey : HpKeys) (aead : AeadOpen) :
    PacketSendCtx → SendState → List (SentPacket × Nat × Nat) → Prop
  | nil {c ss} : ProtectedPacketsSendOk fc P hpKey aead c ss []
  | cons {c ss p full gen rest pt} : p.hdr.packetType? = some pt →
      ProtectedPacketSendOk c { fc with pt := pt } ss P hpKey aead p.hdr full gen p.frames p.wire →
      ProtectedPacketsSendOk fc P hpKey aead (c.advance p.hdr full gen)
        (p.frames.foldl (fun state f => state.advance fc.path f) ss) rest →
      ProtectedPacketsSendOk fc P hpKey aead c ss ((p, full, gen) :: rest)

/- RFC 9000 §14.1, verbatim:

   A client MUST expand the payload of all UDP datagrams carrying
   Initial packets to at least the smallest allowed maximum datagram
   size of 1200 bytes by adding PADDING frames to the Initial packet or
   by coalescing the Initial packet; see Section 12.2.  Initial packets
   can even be coalesced with invalid packets, which a receiver will
   discard.  Similarly, a server MUST expand the payload of all UDP
   datagrams carrying ack-eliciting Initial packets to at least the
   smallest allowed maximum datagram size of 1200 bytes.
-/
/-- RFC 9000 12.1 to 12.4, 14.1 and 17, RFC 9001 5.4: the complete
protected datagram sender relation. Datagram size and ack-eliciting tests
inspect the same frames that are encoded and authenticated in the bytes. -/
def ProtectedDatagramSendOk (dc : DatagramSendCtx) (c : PacketSendCtx) (fc : SendCtx) (ss : SendState)
    (P : HpPrims) (hpKey : HpKeys) (aead : AeadOpen)
    (packets : List (SentPacket × Nat × Nat)) (wire : Bytes) : Prop :=
  dc.role = c.role ∧ dc.smallPackets = c.smallPackets ∧
  ProtectedPacketsSendOk fc P hpKey aead c ss packets ∧
  DatagramSendOk dc (packets.map Prod.fst) wire

/- RFC 9000 §17.2.1, verbatim:

   A Version Negotiation packet is inherently not version specific.
   Upon receipt by a client, it will be identified as a Version
   Negotiation packet based on the Version field having a value of 0.

   The server MUST include the value from the Source Connection ID field
   of the packet it receives in the Destination Connection ID field.
   The value for Source Connection ID MUST be copied from the
   Destination Connection ID of the received packet, which is initially
   randomly selected by a client.  Echoing both connection IDs gives
   clients some assurance that the server received the packet and that
   the Version Negotiation packet was not generated by an entity that
   did not observe the Initial packet.
-/
/-- RFC 9000 12.2 and 17.2.1: Version Negotiation occupies its entire
datagram, whose bytes encode the checked version list and echoed IDs. -/
def VnDatagramSendOk (dc : DatagramSendCtx) (supported : Version → Prop) (offered : List Version)
    (rver dgLen : Nat) (rdcid rscid : Bytes) (p : Packet) (wire : Bytes) : Prop :=
  dc.role = .server ∧ VnSendOk supported rver dgLen rdcid rscid p ∧
  -- RFC 9368 2.1 and 5: Offered Versions can differ from Acceptable
  -- Versions during deployment, but every offered version must be listed.
  (∀ v ∈ offered, supported v) ∧
  (match p with
   | .versionNegotiation _ _ _ versions =>
       (∀ v ∈ offered, v.wire ∈ versions) ∧
       (∀ v ∈ versions, (∃ chosen ∈ offered, v = chosen.wire) ∨ ReservedVersion v)
   | _ => False) ∧
  PacketImage 0 p wire 0 ∧ DatagramSendOk dc [⟨p, [], wire⟩] wire

/- RFC 9000 §17.2.5.1, verbatim:

   A server MAY send Retry packets in response to Initial and 0-RTT
   packets.  A server can either discard or buffer 0-RTT packets that it
   receives.  A server can send multiple Retry packets as it receives
   Initial or 0-RTT packets.  A server MUST NOT send more than one Retry
   packet in response to a single UDP datagram.
-/
/- RFC 9000 §8.1, verbatim:

   Prior to validating the client address, servers MUST NOT send more
   than three times as many bytes as the number of bytes they have
   received.  This limits the magnitude of any amplification attack that
   can be mounted using spoofed source addresses.  For the purposes of
   avoiding amplification prior to address validation, servers MUST
   count all of the payload bytes received in datagrams that are
   uniquely attributed to a single connection.  This includes datagrams
   that contain packets that are successfully processed and datagrams
   that contain packets that are all discarded.
-/
/-- RFC 9000 12.2 and 17.2.5: Retry is a complete, uncoalesced datagram
subject to the same path anti-amplification limit. -/
def RetryDatagramSendOk (dc : DatagramSendCtx) (gcm : AesGcm128) (orig : Version)
    (cdcid cscid : Bytes) (p : Packet) (wire : Bytes) : Prop :=
  dc.role = .server ∧ RetrySendOk gcm orig cdcid cscid p wire ∧
  DatagramSendOk dc [⟨p, [], wire⟩] wire
/- RFC 9001 §6.3, verbatim:

   For this reason, endpoints MUST be able to retain two sets of packet
   protection keys for receiving packets: the current and the next.
   Retaining the previous keys in addition to these might improve
   performance, but this is not essential.
-/
/-- RFC 9001 section 6: the key generations a receiver may try for a packet,
among the keys it holds. For 1-RTT, the generation whose Key Phase matches
the bit: the current one, or (opposite bit) the previous or next one (6.3:
endpoints keep "the current and the next"; 6.5: previous keys may be kept for
delayed packets, and either a packet number comparison or the Key Phase bit
alone selects between them). Other packet types have no key update (6.1
note) and use generation 0. -/
def KeyGenAllowed (rc : RecvConn) (p : Packet) (pt : PacketType) (gen : Nat) : Prop :=
  rc.keysHeld pt (p.keyVersion rc.negotiatedVersion) gen ∧
  match pt with
  | .oneRtt =>
      keyPhaseOf gen = p.keyPhase ∧
      (gen = rc.curGen ∨ gen = rc.curGen + 1 ∨ gen + 1 = rc.curGen)
  | _ => gen = 0

/- RFC 9001 §6.2, verbatim:

   A peer is permitted to initiate a key update after receiving an
   acknowledgment of a packet in the current key phase.  An endpoint
   detects a key update when processing a packet with a key phase that
   differs from the value used to protect the last packet it sent.  To
   process this packet, the endpoint uses the next packet protection key
   and IV.  See Section 6.3 for considerations about generating these
   keys.
-/
/- RFC 9001 §6.5, verbatim:

   As packets protected with keys from the next key phase use the same
   Key Phase value as those protected with keys from the previous key
   phase, it is necessary to distinguish between the two if packets
   protected with old keys are to be processed.  This can be done using
   packet numbers.  A recovered packet number that is lower than any
   packet number from the current key phase uses the previous packet
   protection keys; a recovered packet number that is higher than any
   packet number from the current key phase requires the use of the next
   packet protection keys.
-/
/- RFC 9001 §6.1, verbatim:

   An endpoint MUST retain old keys until it has successfully
   unprotected a packet sent using the new keys.  An endpoint SHOULD
   retain old keys for some time after unprotecting a packet sent using
   the new keys.  Discarding old keys too early can cause delayed
   packets to be discarded.  Discarding packets will be interpreted as
   packet loss by the peer and could adversely affect performance.
-/
/- RFC 9001 §6.5, verbatim:

   For receiving packets during a key update, packets protected with
   older keys might arrive if they were delayed by the network.
   Retaining old packet protection keys allows these packets to be
   successfully processed.
-/
/-- The key generations a receiver MUST try before it may discard a packet
whose protection it cannot remove: every held key that can have protected
it, except where the packet number comparison of RFC 9001 6.5 rules one out.
* Current keys: always (6.3).
* Next keys, on a changed Key Phase: 6.2 "To process this packet, the
  endpoint uses the next packet protection key and IV". 6.5: "A recovered
  packet number that is lower than any packet number from the current key
  phase uses the previous packet protection keys", so a receiver that holds
  the previous keys may skip the next ones for such a packet.
* Previous keys, on a changed Key Phase, when held (6.1: "MUST retain old
  keys until it has successfully unprotected a packet sent using the new
  keys"; 6.5: "Retaining old packet protection keys allows these packets to be
  successfully processed"). 6.5: "a recovered packet number that is higher than any
  packet number from the current key phase requires the use of the next
  packet protection keys", so a receiver that holds the next keys may skip
  the previous ones for such a packet. -/
def MustTryGen (rc : RecvConn) (p : Packet) (pt : PacketType) (full gen : Nat) : Prop :=
  rc.keysHeld pt (p.keyVersion rc.negotiatedVersion) gen ∧
  match pt with
  | .oneRtt =>
      keyPhaseOf gen = p.keyPhase ∧
      (gen = rc.curGen ∨
        (gen = rc.curGen + 1 ∧
          ¬ (0 < rc.curGen ∧ rc.keysHeld .oneRtt rc.negotiatedVersion (rc.curGen - 1) ∧
              (∃ q, rc.pnGen q = some rc.curGen) ∧ ∀ q, rc.pnGen q = some rc.curGen → full < q)) ∨
        (gen + 1 = rc.curGen ∧
          ¬ (rc.keysHeld .oneRtt rc.negotiatedVersion (rc.curGen + 1) ∧
              (∃ q, rc.pnGen q = some rc.curGen) ∧ ∀ q, rc.pnGen q = some rc.curGen → q < full)))
  | _ => gen = 0

/- RFC 9001 §5.4.2, verbatim:

   The header protection algorithm uses both the header protection key
   and a sample of the ciphertext from the packet Payload field.

   The same number of bytes are always sampled, but an allowance needs
   to be made for the removal of protection by a receiving endpoint,
   which will not know the length of the Packet Number field.  The
   sample of ciphertext is taken starting from an offset of 4 bytes
   after the start of the Packet Number field.  That is, in sampling
   packet ciphertext for header protection, the Packet Number field is
   assumed to be 4 bytes long (its maximum possible encoded length).

   An endpoint MUST discard packets that are not long enough to contain
   a complete sample.

   To ensure that sufficient data is available for sampling, packets are
   padded so that the combined lengths of the encoded packet number and
   protected payload is at least 4 bytes longer than the sample required
   for header protection.  The cipher suites defined in [TLS13] -- other
   than TLS_AES_128_CCM_8_SHA256, for which a header protection scheme
   is not defined in this document -- have 16-byte expansions and
   16-byte header protection samples.  This results in needing at least
   3 bytes of frames in the unprotected payload if the packet number is
   encoded on a single byte, or 2 bytes of frames for a 2-byte packet
   number encoding.

   The sampled ciphertext can be determined by the following pseudocode:

   # pn_offset is the start of the Packet Number field.
   sample_offset = pn_offset + 4
   sample = packet[sample_offset..sample_offset+sample_length]

   Where the packet number offset of a short header packet can be
   calculated as:

   pn_offset = 1 + len(connection_id)

   And the packet number offset of a long header packet can be
   calculated as:

   pn_offset = 7 + len(destination_connection_id) +
                   len(source_connection_id) +
                   len(payload_length)
   if packet_type == Initial:
       pn_offset += len(token_length) +
                    len(token)

   For example, for a packet with a short header, an 8-byte connection
   ID, and protected with AEAD_AES_128_GCM, the sample takes bytes 13 to
   28 inclusive (using zero-based indexing).

   Multiple QUIC packets might be included in the same UDP datagram.
   Each packet is handled separately.
-/
/- RFC 9001 §5.3, verbatim:

   When constructing packets, the AEAD function is applied prior to
   applying header protection; see Section 5.4.  The unprotected packet
   header is part of the associated data (A).  When processing packets,
   an endpoint first removes the header protection.
-/
/-- Header protection removed from `wire` with the key for its packet type
and version (the cipher of `hpCipherFor`, RFC 9001 5.4.1, with a key of that
cipher's length), giving packet `p` of type `pt` whose full packet number is
`full`; the AEAD with the keys of generation `gen`, which the receiver
holds, then returns `opened`. A packet too short for the header protection
sample has no such reading (RFC 9001 5.4.2). -/
def Decoded (rc : RecvConn) (P : HpPrims) (suite : Aead) (hpKey : HpKeys) (aead : AeadOpen)
    (wire : Bytes) (p : Packet) (pt : PacketType) (full gen : Nat) (opened : Option Bytes) : Prop :=
  let v := p.keyVersion rc.negotiatedVersion
  (hpKey pt v).length = (hpCipherFor pt suite).keyLen ∧
  ∃ pnOff, PnOffsetOf rc.cidLen wire pnOff ∧ SampleComplete pnOff wire ∧
    PacketImage rc.cidLen p (hpUnprotect P (hpCipherFor pt suite) (hpKey pt v) pnOff wire) pnOff ∧
    p.packetType? = some pt ∧
    PnDecode (rc.expected pt.space) p.pnLen p.truncPn full ∧
    -- RFC 9000 section 12.3: the raw Appendix A.3 candidate can reach
    -- 2^62 at exhaustion; it must not become a decoded packet number.
    full < 2 ^ 62 ∧
    KeyGenAllowed rc p pt gen ∧
    -- The associated data is the header through the packet number, after
    -- header protection is removed (RFC 9001 5.3).
    aead pt v gen ((hpUnprotect P (hpCipherFor pt suite) (hpKey pt v) pnOff wire).take (pnOff + p.pnLen))
      full p.payload = opened

/- RFC 9000 §12.3, verbatim:

   The packet number is an integer in the range 0 to 2^62-1.  This
   number is used in determining the cryptographic nonce for packet
   protection.  Each endpoint maintains a separate packet number for
   sending and receiving.
-/
theorem decoded_number_bound
    (decoded : Decoded rc P suite hpKey aead wire p pt full gen opened) : full < 2 ^ 62 := by
  obtain ⟨_, _, _, _, _, _, _, bounded, _⟩ := decoded
  exact bounded

#print axioms decoded_number_bound

/- RFC 9000 §12.3, verbatim:

   A receiver MUST discard a newly unprotected packet unless it is
   certain that it has not processed another packet with the same packet
   number from the same packet number space.  Duplicate suppression MUST
   happen after removing packet protection for the reasons described in
   Section 9.5 of [QUIC-TLS].
-/
/-- 12.3: "A receiver MUST discard a newly unprotected packet unless it is
certain that it has not processed another packet with the same packet number
from the same packet number space." The receiver is certain when the number
is not processed and not below its kept minimum. -/
def CertainNew (rc : RecvConn) (sp : Space) (n : Nat) : Prop :=
  ¬ rc.processed sp n ∧ rc.dropBelow sp ≤ n

/- RFC 9001 §6.4, verbatim:

   Packets with higher packet numbers MUST be protected with either the
   same or newer packet protection keys than packets with lower packet
   numbers.  An endpoint that successfully removes protection with old
   keys when newer keys were used for packets with lower packet numbers
   MUST treat this as a connection error of type KEY_UPDATE_ERROR.
-/
/-- RFC 9001 6.4: "An endpoint that successfully removes protection with old
keys when newer keys were used for packets with lower packet numbers MUST
treat this as a connection error of type KEY_UPDATE_ERROR." -/
def OldKeysAfterNew (rc : RecvConn) (full gen : Nat) : Prop :=
  ∃ q h, q < full ∧ rc.pnGen q = some h ∧ h > gen

/- RFC 9001 §6.2, verbatim:

   An endpoint can defer sending the packet or acknowledgment according
   to its normal packet sending behavior; it is not necessary to
   immediately generate a packet in response to a key update.  The next
   packet sent by the endpoint will use the updated keys.  The next
   packet that contains an acknowledgment will cause the key update to
   be completed.  If an endpoint detects a second update before it has
   sent any packets with updated keys containing an acknowledgment for
   the packet that initiated the key update, it indicates that its peer
   has updated keys twice without awaiting confirmation.  An endpoint
   MAY treat such consecutive key updates as a connection error of type
   KEY_UPDATE_ERROR.
-/
/-- RFC 9001 6.2: "If an endpoint detects a second update before it has sent
any packets with updated keys containing an acknowledgment for the packet
that initiated the key update ... An endpoint MAY treat such consecutive key
updates as a connection error of type KEY_UPDATE_ERROR." -/
def ConsecutiveUpdate (rc : RecvConn) (gen : Nat) : Prop :=
  gen > rc.curGen ∧ rc.peerUpdateUnacked

/- RFC 9000 §17.2.5.3, verbatim:

   Other than updating the Destination Connection ID and Token fields,
   the Initial packet sent by the client is subject to the same
   restrictions as the first Initial packet.  A client MUST use the same
   cryptographic handshake message it included in this packet.  A server
   MAY treat a packet that contains a different cryptographic handshake
   message as a connection error or discard it.  Note that including a
   Token field reduces the available space for the cryptographic
   handshake message, which might result in the client needing to send
   multiple Initial packets.
-/
/-- 17.2.5.3: "A server MAY treat a packet that contains a different
cryptographic handshake message as a connection error or discard it." A
different message is a CRYPTO byte inside the range of the first message
that differs from it (`CryptoMatches`); data past that range, such as a
second ClientHello after a HelloRetryRequest (17.2.2), is not a change. -/
def HelloChanged (rc : RecvConn) (pt : PacketType) (plain : Bytes) : Prop :=
  rc.role = .server ∧ pt = .initial ∧
  ∃ h items, rc.helloBeforeRetry = some h ∧ PrefixParse plain items [] ∧
    ¬ CryptoMatches h (items.map Prod.fst)

/- RFC 9000 §14.1, verbatim:

   A server MUST discard an Initial packet that is carried in a UDP
   datagram with a payload that is smaller than the smallest allowed
   maximum datagram size of 1200 bytes.  A server MAY also immediately
   close the connection by sending a CONNECTION_CLOSE frame with an
   error code of PROTOCOL_VIOLATION; see Section 10.2.3.
-/
/-- 14.1: a server MAY also close with PROTOCOL_VIOLATION on an Initial in a
datagram below 1200 bytes (in place of only discarding it). -/
def SmallInitialCloseAllowed (rc : RecvConn) (wire : Bytes) : Prop :=
  rc.role = .server ∧ (∃ v, longTypeOf? wire = some (v, .initial)) ∧ rc.datagramLen < 1200

/- RFC 9000 §10.3.1, verbatim:

   If the last 16 bytes of the datagram are identical in value to a
   stateless reset token, the endpoint MUST enter the draining period
   and not send any further packets on this connection.
-/
/- RFC 9000 §10.3, verbatim:

   Endpoints MUST send Stateless Resets formatted as a packet with a
   short header.  However, endpoints MUST treat any packet ending in a
   valid stateless reset token as a Stateless Reset, as other QUIC
   versions might allow the use of a long header.
-/
/-- 10.3.1: "If the last 16 bytes of the datagram are identical in value to
a stateless reset token, the endpoint MUST enter the draining period";
"endpoints MUST treat any packet ending in a valid stateless reset token as
a Stateless Reset" (10.3). -/
def TailIsResetToken (rc : RecvConn) : Prop :=
  rc.datagramTail.length = 16 ∧ rc.datagramTail ∈ rc.resetTokens

/- RFC 9000 §10.3.1, verbatim:

   This comparison can be performed for every inbound datagram.
   Endpoints MAY skip this check if any packet from a datagram is
   successfully processed.  However, the comparison MUST be performed
   when the first packet in an incoming datagram either cannot be
   associated with a connection or cannot be decrypted.
-/
/-- 10.3.1: "the comparison MUST be performed when the first packet in an
incoming datagram either cannot be associated with a connection or cannot be
decrypted" ("Endpoints MAY skip this check if any packet from a datagram is
successfully processed"). When it is performed and matches, only the
Stateless Reset outcome is allowed. -/
def MustTreatAsReset (rc : RecvConn) (gcm : AesGcm128) (P : HpPrims) (suite : Aead)
    (hpKey : HpKeys) (aead : AeadOpen) (wire : Bytes) : Prop :=
  rc.firstInDatagram ∧ ¬ rc.datagramProcessed ∧ TailIsResetToken rc ∧
  ¬ (¬ MustDiscardHeader rc gcm wire ∧
      ∃ p pt full gen plain, Decoded rc P suite hpKey aead wire p pt full gen (some plain))

/- RFC 9000 §17.2.5.3, verbatim:

   A client MUST NOT reset the packet number for any packet number space
   after processing a Retry packet.  In particular, 0-RTT packets
   contain confidential information that will most likely be
   retransmitted on receiving a Retry packet.  The keys used to protect
   these new 0-RTT packets will not change as a result of responding to
   a Retry packet.  However, the data sent in these packets could be
   different than what was sent earlier.  Sending these new packets with
   the same packet number is likely to compromise the packet protection
   for those packets because the same key and nonce could be used to
   protect different content.  A server MAY abort the connection if it
   detects that the client reset the packet number.
-/
/-- 17.2.5.3: "A client MUST NOT reset the packet number for any packet
number space after processing a Retry packet"; "A server MAY abort the
connection if it detects that the client reset the packet number". A
packet authenticated with the distinct Retry destination proves it was
constructed afterwards; its number must exceed all pre-Retry numbers.
Merely receiving a delayed or duplicated pre-Retry packet is no evidence
of resetting (12.3). -/
def PnResetAfterRetry (rc : RecvConn) (p : Packet) (pt : PacketType) (full : Nat) : Prop :=
  rc.role = .server ∧
  -- A delayed pre-Retry packet can legitimately have a lower number.
  -- 7.2 and 17.2.5.1 establish that this distinct destination was learned
  -- from Retry, so this authenticated packet was made afterwards.
  (∃ d, rc.retryScid = some d ∧ d ≠ rc.originalDcid ∧ p.dcid = d) ∧
  ∃ q, rc.pnsBeforeRetry pt.space q ∧ full ≤ q

/- RFC 9001 §6.6, verbatim:

   In addition to counting packets sent, endpoints MUST count the number
   of received packets that fail authentication during the lifetime of a
   connection.  If the total number of received packets that fail
   authentication within the connection, across all keys, exceeds the
   integrity limit for the selected AEAD, the endpoint MUST immediately
   close the connection with a connection error of type
   AEAD_LIMIT_REACHED and not process any more packets.
-/
/-- RFC 9001 6.6: the packet `wire` fails authentication: it is not
discarded on its header, it decodes, and removing packet protection fails
with every key tried. -/
def AuthFails (rc : RecvConn) (gcm : AesGcm128) (P : HpPrims) (suite : Aead)
    (hpKey : HpKeys) (aead : AeadOpen) (wire : Bytes) : Prop :=
  ¬ MustDiscardHeader rc gcm wire ∧
  (∃ p pt full gen, Decoded rc P suite hpKey aead wire p pt full gen none) ∧
  ¬ ∃ p pt full gen plain, Decoded rc P suite hpKey aead wire p pt full gen (some plain)

/- RFC 9001 §6.6, verbatim:

   In addition to counting packets sent, endpoints MUST count the number
   of received packets that fail authentication during the lifetime of a
   connection.  If the total number of received packets that fail
   authentication within the connection, across all keys, exceeds the
   integrity limit for the selected AEAD, the endpoint MUST immediately
   close the connection with a connection error of type
   AEAD_LIMIT_REACHED and not process any more packets.
-/
/-- RFC 9001 6.6: the integrity limit is exceeded, counting this packet
when it fails authentication. -/
def IntegrityExceeded (rc : RecvConn) (gcm : AesGcm128) (P : HpPrims) (suite : Aead)
    (hpKey : HpKeys) (aead : AeadOpen) (wire : Bytes) : Prop :=
  ¬ IntegWithin suite rc.smallRecv rc.authFailures ∨
  (AuthFails rc gcm P suite hpKey aead wire ∧ ¬ IntegWithin suite rc.smallRecv (rc.authFailures + 1))

/- RFC 9001 §6.6, verbatim:

   In addition to counting packets sent, endpoints MUST count the number
   of received packets that fail authentication during the lifetime of a
   connection.  If the total number of received packets that fail
   authentication within the connection, across all keys, exceeds the
   integrity limit for the selected AEAD, the endpoint MUST immediately
   close the connection with a connection error of type
   AEAD_LIMIT_REACHED and not process any more packets.
-/
/-- RFC 9001 6.6: this packet is the failure that takes the count past the
integrity limit. "If the total number of received packets that fail
authentication within the connection, across all keys, exceeds the
integrity limit for the selected AEAD, the endpoint MUST immediately close
the connection with a connection error of type AEAD_LIMIT_REACHED and not
process any more packets." -/
def IntegrityCrossed (rc : RecvConn) (gcm : AesGcm128) (P : HpPrims) (suite : Aead)
    (hpKey : HpKeys) (aead : AeadOpen) (wire : Bytes) : Prop :=
  AuthFails rc gcm P suite hpKey aead wire ∧ IntegWithin suite rc.smallRecv rc.authFailures ∧
  ¬ IntegWithin suite rc.smallRecv (rc.authFailures + 1)

/- RFC 9000 §5.2, verbatim:

   Packets that are matched to an existing connection are discarded if
   the packets are inconsistent with the state of that connection.  For
   example, packets are discarded if they indicate a different protocol
   version than that of the connection or if the removal of packet
   protection is unsuccessful once the expected keys are available.
-/
/- RFC 9000 §10.3.1, verbatim:

   If the last 16 bytes of the datagram are identical in value to a
   stateless reset token, the endpoint MUST enter the draining period
   and not send any further packets on this connection.
-/
/- RFC 9000 §17.2.5.3, verbatim:

   A client MUST NOT reset the packet number for any packet number space
   after processing a Retry packet.  In particular, 0-RTT packets
   contain confidential information that will most likely be
   retransmitted on receiving a Retry packet.  The keys used to protect
   these new 0-RTT packets will not change as a result of responding to
   a Retry packet.  However, the data sent in these packets could be
   different than what was sent earlier.  Sending these new packets with
   the same packet number is likely to compromise the packet protection
   for those packets because the same key and nonce could be used to
   protect different content.  A server MAY abort the connection if it
   detects that the client reset the packet number.
-/
/- RFC 9001 §6.6, verbatim:

   In addition to counting packets sent, endpoints MUST count the number
   of received packets that fail authentication during the lifetime of a
   connection.  If the total number of received packets that fail
   authentication within the connection, across all keys, exceeds the
   integrity limit for the selected AEAD, the endpoint MUST immediately
   close the connection with a connection error of type
   AEAD_LIMIT_REACHED and not process any more packets.
-/
/-- The outcomes allowed for one packet with a packet number (Initial,
0-RTT, Handshake, 1-RTT), received as `wire`. `suite` is the AEAD of the
cipher suite TLS selected (Initial packets use AES-128 header protection
regardless); `hpKey` gives the header protection key per packet type and
version. The receiver's state must meet `RecvConnOk` (`RecvAllowed`). -/
def RecvOutcomeExact (rc : RecvConn) (gcm : AesGcm128) (P : HpPrims) (suite : Aead)
    (hpKey : HpKeys) (aead : AeadOpen) (st : RecvState) (dcidSeq : Option Nat)
    (wire : Bytes) : Outcome → Prop
  | .statelessReset => TailIsResetToken rc
  | .buffer =>
      -- 12.2 permits retaining packets that cannot yet be decrypted, but
      -- does not waive required header discards or the complete sample.
      ¬ MustDiscardHeader rc gcm wire ∧
      ¬ MustTreatAsReset rc gcm P suite hpKey aead wire ∧
      ¬ IntegrityExceeded rc gcm P suite hpKey aead wire ∧
      -- The complete long-header Length must delimit this packet even
      -- before its protected packet number can be read (12.2).
      FirstPacket wire wire [] ∧
      (∃ pnOff, PnOffsetOf rc.cidLen wire pnOff ∧ SampleComplete pnOff wire) ∧
      ¬ ∃ p pt full gen plain, Decoded rc P suite hpKey aead wire p pt full gen (some plain)
  | .discard =>
      ¬ MustTreatAsReset rc gcm P suite hpKey aead wire ∧
      -- RFC 9001 6.6: the failure that crosses the integrity limit closes.
      ¬ IntegrityCrossed rc gcm P suite hpKey aead wire ∧
      (MustDiscardHeader rc gcm wire ∨
        -- No packet decodes (malformed header, or too short for the sample:
        -- RFC 9001 5.4.2 MUST discard).
        (¬ ∃ p pt full gen o, Decoded rc P suite hpKey aead wire p pt full gen o) ∨
        -- Removing packet protection fails (RFC 9000 5.2: "the removal of
        -- packet protection is unsuccessful once the expected keys are
        -- available"; 12.2) with every key the receiver must try (RFC 9001
        -- 6.1, 6.2, 6.3, 6.5; `MustTryGen`). A receiver that has not yet the
        -- keys for a packet has no reading of it (`KeyGenAllowed`) and falls
        -- under the case above.
        (∃ p pt full, (∃ gen, Decoded rc P suite hpKey aead wire p pt full gen none) ∧
          ∀ gen o, MustTryGen rc p pt full gen → Decoded rc P suite hpKey aead wire p pt full gen o →
            o = none) ∨
        (∃ p pt full gen plain, Decoded rc P suite hpKey aead wire p pt full gen (some plain) ∧
          -- 12.3: not certain the packet number is new: MUST discard.
          (¬ CertainNew rc pt.space full ∨
            -- 17.2.2: a client receiving an Initial with a token may discard.
            (rc.role = .client ∧ pt = .initial ∧ p.token ≠ []) ∨
            -- 17.2.5.3: a changed handshake message after Retry.
            HelloChanged rc pt plain ∨
            -- RFC 9000 5.2 and 17.2.2: an invalid Initial MAY be discarded.
            (pt = .initial ∧
              (p.reserved? ≠ some 0 ∨ ∃ e, PayloadErrorAllowed ⟨pt, dcidSeq, gen⟩ st plain e)))))
  | .close e =>
      -- 10.3.1: when the datagram must be treated as a Stateless Reset, the
      -- endpoint "MUST enter the draining period and not send any further
      -- packets", so it may not send this CONNECTION_CLOSE.
      (¬ MustTreatAsReset rc gcm P suite hpKey aead wire ∧
        SmallInitialCloseAllowed rc wire ∧ e = .protocolViolation) ∨
      -- RFC 9001 6.6: AEAD_LIMIT_REACHED once the integrity limit is
      -- exceeded.
      (¬ MustTreatAsReset rc gcm P suite hpKey aead wire ∧
        IntegrityExceeded rc gcm P suite hpKey aead wire ∧ e = .aeadLimitReached) ∨
      -- 17.2.5.3: "A server MAY abort the connection if it detects that the
      -- client reset the packet number" (the RFC names no error code).
      (¬ MustDiscardHeader rc gcm wire ∧ IntegWithin suite rc.smallRecv rc.authFailures ∧
        ∃ p pt full gen plain, Decoded rc P suite hpKey aead wire p pt full gen (some plain) ∧
          PnResetAfterRetry rc p pt full) ∨
      (¬ MustDiscardHeader rc gcm wire ∧
        -- RFC 9001 6.6: no packets are processed past the integrity limit.
        IntegWithin suite rc.smallRecv rc.authFailures ∧
        ∃ p pt full gen plain, Decoded rc P suite hpKey aead wire p pt full gen (some plain) ∧
          CertainNew rc pt.space full ∧
          -- 17.2 and 17.3.1: non-zero reserved bits after removing both
          -- protections MUST be a PROTOCOL_VIOLATION.
          ((p.reserved? ≠ some 0 ∧ e = .protocolViolation) ∨
            -- 17.2.2: non-zero Token Length at a client: PROTOCOL_VIOLATION.
            (rc.role = .client ∧ pt = .initial ∧ p.token ≠ [] ∧ e = .protocolViolation) ∨
            -- RFC 9001 6.4 (MUST) and 6.2 (MAY): KEY_UPDATE_ERROR.
            (pt = .oneRtt ∧ OldKeysAfterNew rc full gen ∧ e = .keyUpdateError) ∨
            (pt = .oneRtt ∧ ConsecutiveUpdate rc gen ∧ e = .keyUpdateError) ∨
            -- 17.2.5.3: "a connection error" (the RFC names no code).
            HelloChanged rc pt plain ∨
            PayloadErrorAllowed ⟨pt, dcidSeq, gen⟩ st plain e))
  | .accept p full frames =>
      ¬ MustDiscardHeader rc gcm wire ∧
      -- RFC 9001 6.6: "not process any more packets" past the integrity limit.
      IntegWithin suite rc.smallRecv rc.authFailures ∧
      ∃ pt gen plain, Decoded rc P suite hpKey aead wire p pt full gen (some plain) ∧
        CertainNew rc pt.space full ∧
        p.reserved? = some 0 ∧
        -- 17.2.2: a client MUST discard or close on an Initial with a token.
        ¬ (rc.role = .client ∧ pt = .initial ∧ p.token ≠ []) ∧
        -- RFC 9001 6.4: a MUST error.
        ¬ (pt = .oneRtt ∧ OldKeysAfterNew rc full gen) ∧
        PayloadAcceptAllowed ⟨pt, dcidSeq, gen⟩ st plain frames

/- RFC 9000 §11, verbatim:

   The most appropriate error code (Section 20) SHOULD be included in
   the frame that signals the error.  Where this specification
   identifies error conditions, it also identifies the error code that
   is used; though these are worded as requirements, different
   implementation strategies might lead to different errors being
   reported.  In particular, an endpoint MAY use any applicable error
   code when it detects an error condition; a generic error code (such
   as PROTOCOL_VIOLATION or INTERNAL_ERROR) can always be used in place
   of specific error codes.
-/
/-- RFC 9000 section 11: a generic connection error may replace a
specific error. This choice changes only the reported close code, never
the conditions under which a packet can be accepted. -/
def RecvOutcomeOk (rc : RecvConn) (gcm : AesGcm128) (P : HpPrims) (suite : Aead)
    (hpKey : HpKeys) (aead : AeadOpen) (st : RecvState) (dcidSeq : Option Nat)
    (wire : Bytes) (o : Outcome) : Prop :=
  match o with
  | .close reported => reported.Valid ∧ ∃ specified, ErrorCodeAllowed specified reported ∧
      RecvOutcomeExact rc gcm P suite hpKey aead st dcidSeq wire (.close specified)
  | _ => RecvOutcomeExact rc gcm P suite hpKey aead st dcidSeq wire o

/- RFC 9000 §12.4, verbatim:

   The payload of a packet that contains frames MUST contain at least
   one frame, and MAY contain multiple frames and multiple frame types.
   An endpoint MUST treat receipt of a packet containing no frames as a
   connection error of type PROTOCOL_VIOLATION.  Frames always fit
   within a single QUIC packet and cannot span multiple packets.
-/
/- RFC 9000 §12.3, verbatim:

   A receiver MUST discard a newly unprotected packet unless it is
   certain that it has not processed another packet with the same packet
   number from the same packet number space.  Duplicate suppression MUST
   happen after removing packet protection for the reasons described in
   Section 9.5 of [QUIC-TLS].
-/
/-- What a receiver may do with one packet with a packet number: its state
meets the requirements of `RecvConnOk` (the keys it must hold, the
connection IDs it must accept), and the outcome is one `RecvOutcomeOk`
allows. -/
def RecvAllowed (rc : RecvConn) (gcm : AesGcm128) (P : HpPrims) (suite : Aead)
    (hpKey : HpKeys) (aead : AeadOpen) (st : RecvState) (dcidSeq : Option Nat)
    (wire : Bytes) (o : Outcome) : Prop :=
  RecvConnOk rc ∧ RecvStateOk st ∧ st.role = rc.role ∧
  (DcidMatches rc wire → DcidSequenceMatches rc wire dcidSeq) ∧
  RecvOutcomeOk rc gcm P suite hpKey aead st dcidSeq wire o

/- RFC 9000 §8.2.1, verbatim:

   Unlike other cases where datagrams are expanded, endpoints MUST NOT
   discard datagrams that appear to be too small when they contain
   PATH_CHALLENGE or PATH_RESPONSE.
-/
/-- 8.2.1: "Unlike other cases where datagrams are expanded, endpoints MUST
NOT discard datagrams that appear to be too small when they contain
PATH_CHALLENGE or PATH_RESPONSE." The only datagram size rule in
`RecvAllowed` is the 14.1 rule for Initial packets, and PATH_CHALLENGE and
PATH_RESPONSE are never permitted in Initial packets (12.4, `Frame.pkts`).
So for every packet that is not an Initial, the datagram length does not
change whether discarding it is allowed. -/
theorem discard_ignores_datagram_len (rc : RecvConn) (n : Nat) (gcm : AesGcm128) (P : HpPrims)
    (suite : Aead) (hpKey : HpKeys) (aead : AeadOpen) (st : RecvState)
    (dcidSeq : Option Nat) (wire : Bytes) (h : ¬ ∃ v, longTypeOf? wire = some (v, .initial)) :
    RecvAllowed { rc with datagramLen := n } gcm P suite hpKey aead st dcidSeq wire .discard ↔
      RecvAllowed rc gcm P suite hpKey aead st dcidSeq wire .discard := by
  have hm : MustDiscardHeader { rc with datagramLen := n } gcm wire ↔ MustDiscardHeader rc gcm wire := by
    simp only [MustDiscardHeader, h, false_and, and_false, false_or]
    exact Iff.rfl
  simp only [RecvAllowed, RecvOutcomeOk, RecvOutcomeExact, MustTreatAsReset, IntegrityCrossed, AuthFails, hm]
  exact Iff.rfl

/- RFC 9000 §17.2.5.2, verbatim:

   A client MUST accept and process at most one Retry packet for each
   connection attempt.  After the client has received and processed an
   Initial or Retry packet from the server, it MUST discard any
   subsequent Retry packets that it receives.
-/
/-- A client keeps a Retry exactly when none of the discard rules of
17.2.5.1, 17.2.5.2 and RFC 9369 4.1 applies (`MustDiscardHeader`). -/
def RetryAccepted (rc : RecvConn) (gcm : AesGcm128) (wire : Bytes) (p : Packet) : Prop :=
  rc.role = .client ∧ ¬ MustDiscardHeader rc gcm wire ∧
  (∃ v u d s token tag, p = .retry v u d s token tag) ∧ PacketImage rc.cidLen p wire 0
/- RFC 9000 §12.2, verbatim:

   Every QUIC packet that is coalesced into a single UDP datagram is
   separate and complete.  The receiver of coalesced QUIC packets MUST
   individually process each QUIC packet and separately acknowledge
   them, as if they were received as the payload of different UDP
   datagrams.  For example, if decryption fails (because the keys are
   not available or for any other reason), the receiver MAY either
   discard or buffer the packet for later processing and MUST attempt to
   process the remaining packets.
-/
/-- RFC 9000 12.2 and 12.4: state after the outcome of one packet. A
successful payload advances frame state in order; a discarded or buffered
packet has no frame effects. Closing or reset terminates frame processing. -/
def RecvState.afterOutcome (st : RecvState) : Outcome → RecvState
  | .accept p _ frames =>
      match p.packetType? with
      | some pt => frames.foldl (fun state f => state.advance pt.space f) st
      | none => st
  | .close _ | .statelessReset => { st with connectionClosed := true }
  | .discard | .buffer => st

/- RFC 9000 §17.1, verbatim:

   At a receiver, protection of the packet number is removed prior to
   recovering the full packet number.  The full packet number is then
   reconstructed based on the number of significant bits present, the
   value of those bits, and the largest packet number received in a
   successfully authenticated packet.  Recovering the full packet number
   is necessary to successfully complete the removal of packet
   protection.

   Once header protection is removed, the packet number is decoded by
   finding the packet number value that is closest to the next expected
   packet.  The next expected packet is the highest received packet
   number plus one.  Pseudocode and an example for packet number
   decoding can be found in Appendix A.3.
-/
/-- RFC 9000 12.2, 12.3 and 17.1: packet-number state between two packet
attempts. TLS-owned keys can become available between attempts, but the
number history cannot be reset when moving to the next coalesced packet. -/
def CoalescedNumberProgress (before after : RecvConn) (outcome : Outcome) : Prop :=
  before.role = after.role ∧ before.originalVersion = after.originalVersion ∧
  before.originalDcid = after.originalDcid ∧
  (∀ sp, before.dropBelow sp ≤ after.dropBelow sp) ∧
  match outcome with
  | .accept p n _ =>
      ∃ pt, p.packetType? = some pt ∧
        (∀ sp q, after.processed sp q ↔ before.processed sp q ∨ (sp = pt.space ∧ q = n)) ∧
        (after.initialAbandoned ↔ before.initialAbandoned ∨ (before.role = .server ∧ pt = .handshake))
  | _ => (∀ sp q, after.processed sp q ↔ before.processed sp q) ∧
      (after.initialAbandoned ↔ before.initialAbandoned)

/- RFC 9000 §5.1.1, verbatim:

   When an endpoint issues a connection ID, it MUST accept packets that
   carry this connection ID for the duration of the connection or until
   its peer invalidates the connection ID via a RETIRE_CONNECTION_ID
   frame (Section 19.16).  Connection IDs that are issued and not
   retired are considered active; any active connection ID is valid for
   use with the current connection at any time, in any packet type.
   This includes the connection ID issued by the server via the
   preferred_address transport parameter.
-/
/-- RFC 9000 5.1.1, 7.2, 12.2 and 19.16: processing a coalesced packet
cannot make later packets unmatched by forgetting connection IDs. Only
received RETIRE_CONNECTION_ID frames permit removing issued IDs here. -/
def CoalescedIdentityProgress (before after : RecvConn) (outcome : Outcome) : Prop :=
  before.cidLen = after.cidLen ∧ (before.addrMatches ↔ after.addrMatches) ∧
  (before.oneRttKeysReady → after.oneRttKeysReady ∧ before.negotiatedVersion = after.negotiatedVersion) ∧
  (before.peerHandshakeConfirmed → after.peerHandshakeConfirmed) ∧
  (before.curGen = after.curGen → before.acknowledgedCurrentKeyPhase → after.acknowledgedCurrentKeyPhase) ∧
  before.issuedCidSeqs = after.issuedCidSeqs ∧ before.resetTokens = after.resetTokens ∧
  (after.peerScid = match outcome with
    | .accept (.initial _ _ _ scid _ _ _ _) _ _ => before.peerScid.or (some scid)
    | _ => before.peerScid) ∧
  (after.sawServerInitialOrRetry ↔ before.sawServerInitialOrRetry ∨
    (before.role = .client ∧ ∃ v r d s token len pn payload full frames,
      outcome = .accept (.initial v r d s token len pn payload) full frames)) ∧
  let frames := match outcome with | .accept _ _ fs => fs | _ => []
  let retired := fun d => ∃ seq, .retireConnectionId seq ∈ frames ∧ (seq, d) ∈ before.issuedCidSeqs
  (∀ d ∈ before.localCids, ¬ retired d → d ∈ after.localCids) ∧
  (∀ d ∈ after.localCids, d ∈ before.localCids) ∧
  (∀ d, d ∈ after.activeIssuedCids ↔ d ∈ before.activeIssuedCids ∧ ¬ retired d) ∧
  -- RFC 9369 4.1: a client also learns the version from a differing long
  -- header carrying only ACKs; once learned, it does not change.
  ((¬ ∃ f ∈ frames, f.IsCrypto) → before.negotiatedVersion = after.negotiatedVersion ∨
    before.role = .client ∧ ∃ v r d s len pn payload full,
      v ≠ before.originalVersion ∧ after.negotiatedVersion = v ∧
      (outcome = .accept (.initial v r d s [] len pn payload) full frames ∨
       outcome = .accept (.handshake v r d s len pn payload) full frames))

/- RFC 9000 §17.1, verbatim:

   At a receiver, protection of the packet number is removed prior to
   recovering the full packet number.  The full packet number is then
   reconstructed based on the number of significant bits present, the
   value of those bits, and the largest packet number received in a
   successfully authenticated packet.  Recovering the full packet number
   is necessary to successfully complete the removal of packet
   protection.
-/
/-- RFC 9000 17.1: reconstruction tracks successfully authenticated packet
numbers, even if an authenticated Initial is subsequently discarded for an
invalid payload. This differs from the processed-packet duplicate set. -/
def CoalescedExpectedProgress (gcm : AesGcm128) (P : HpPrims) (suite : Aead)
    (hpKey : HpKeys) (aead : AeadOpen) (before after : RecvConn) (wire : Bytes) : Prop :=
  (MustDiscardHeader before gcm wire ∧ after.expected = before.expected) ∨
  (¬ MustDiscardHeader before gcm wire ∧
    ((∃ p pt n gen plain, Decoded before P suite hpKey aead wire p pt n gen (some plain) ∧
      ∀ sp, after.expected sp = if sp = pt.space then max (before.expected sp) (n + 1)
        else before.expected sp) ∨
    ((¬ ∃ p pt n gen plain, Decoded before P suite hpKey aead wire p pt n gen (some plain)) ∧
      after.expected = before.expected)))

/- RFC 9000 §12.2, verbatim:

   Every QUIC packet that is coalesced into a single UDP datagram is
   separate and complete.  The receiver of coalesced QUIC packets MUST
   individually process each QUIC packet and separately acknowledge
   them, as if they were received as the payload of different UDP
   datagrams.  For example, if decryption fails (because the keys are
   not available or for any other reason), the receiver MAY either
   discard or buffer the packet for later processing and MUST attempt to
   process the remaining packets.
-/
/-- RFC 9000 12.2: one actual packet-processing attempt, with the keys
available at that point. The context is not a replacement for processing:
the trace below requires the wire outcome and serial state transitions. -/
structure ReceiveAttempt where
  conn : RecvConn
  dcidSeq : Option Nat
  outcome : Outcome

/- RFC 9001 §6.2, verbatim:

   If a packet is successfully processed using the next key and IV, then
   the peer has initiated a key update.  The endpoint MUST update its
   send keys to the corresponding key phase in response, as described in
   Section 6.1.  Sending keys MUST be updated before sending an
   acknowledgment for the packet that was received with updated keys.
   By acknowledging the packet that triggered the key update in a packet
   protected with the updated keys, the endpoint signals that the key
   update is complete.
-/
/- RFC 9001 §6.4, verbatim:

   Packets with higher packet numbers MUST be protected with either the
   same or newer packet protection keys than packets with lower packet
   numbers.  An endpoint that successfully removes protection with old
   keys when newer keys were used for packets with lower packet numbers
   MUST treat this as a connection error of type KEY_UPDATE_ERROR.
-/
/-- RFC 9001 6.2 and 6.4: successful packets retain the authenticated
generation and advance receive keys monotonically across a datagram. -/
def CoalescedKeyProgress (P : HpPrims) (suite : Aead) (hpKey : HpKeys) (aead : AeadOpen)
    (before after : RecvConn) (wire : Bytes) (outcome : Outcome) : Prop :=
  match outcome with
  | .accept p full _ =>
      ∃ pt gen plain, Decoded before P suite hpKey aead wire p pt full gen (some plain) ∧
        (if pt = .oneRtt then
          after.curGen = max before.curGen gen ∧
          after.pnGen = (fun q => if q = full then some gen else before.pnGen q)
        else after.curGen = before.curGen ∧ after.pnGen = before.pnGen)
  | _ => after.curGen = before.curGen ∧ after.pnGen = before.pnGen

/- RFC 9000 §12.2, verbatim:

   Receivers MAY route based on the information in the first packet
   contained in a UDP datagram.  Senders MUST NOT coalesce QUIC packets
   with different connection IDs into a single UDP datagram.  Receivers
   SHOULD ignore any subsequent packets with a different Destination
   Connection ID than the first packet in the datagram.

   Every QUIC packet that is coalesced into a single UDP datagram is
   separate and complete.  The receiver of coalesced QUIC packets MUST
   individually process each QUIC packet and separately acknowledge
   them, as if they were received as the payload of different UDP
   datagrams.  For example, if decryption fails (because the keys are
   not available or for any other reason), the receiver MAY either
   discard or buffer the packet for later processing and MUST attempt to
   process the remaining packets.
-/
/-- RFC 9000 12.2 and RFC 9001 6.6: each packet is attempted independently,
including after failed decryption. Frame effects, duplicate suppression,
and authentication-failure counting carry across attempts. Different DCIDs
may be ignored as permitted by 12.2. TLS key availability is a per-attempt
environment input, since TLS message processing is a separate protocol. -/
inductive CoalescedChecks (gcm : AesGcm128) (P : HpPrims) (suite : Aead)
    (hpKey : HpKeys) (aead : AeadOpen) (firstDcid : Bytes) :
    RecvState → List Bytes → List ReceiveAttempt → Prop
  | nil {st} : CoalescedChecks gcm P suite hpKey aead firstDcid st [] []
  | cons {st wire wires attempt attempts} :
      (if st.connectionClosed then attempt.outcome = .discard else
        RecvAllowed attempt.conn gcm P suite hpKey aead st attempt.dcidSeq wire attempt.outcome ∨
        (attempt.outcome = .discard ∧ ∃ d, WireDcid attempt.conn.cidLen wire d ∧ d ≠ firstDcid)) →
      (∀ next rest, attempts = next :: rest →
        CoalescedNumberProgress attempt.conn next.conn attempt.outcome ∧
        CoalescedIdentityProgress attempt.conn next.conn attempt.outcome ∧
        CoalescedKeyProgress P suite hpKey aead attempt.conn next.conn wire attempt.outcome ∧
        (CoalescedExpectedProgress gcm P suite hpKey aead attempt.conn next.conn wire ∨
          (next.conn.expected = attempt.conn.expected ∧
            (st.connectionClosed = true ∨ (attempt.outcome = .discard ∧
              ∃ d, WireDcid attempt.conn.cidLen wire d ∧ d ≠ firstDcid)))) ∧
        ((next.conn.authFailures = attempt.conn.authFailures ∧
            (st.connectionClosed = true ∨ (attempt.outcome = .discard ∧
              ∃ d, WireDcid attempt.conn.cidLen wire d ∧ d ≠ firstDcid))) ∨
          (AuthFails attempt.conn gcm P suite hpKey aead wire ∧
            next.conn.authFailures = attempt.conn.authFailures + 1) ∨
          (¬ AuthFails attempt.conn gcm P suite hpKey aead wire ∧
            next.conn.authFailures = attempt.conn.authFailures))) →
      CoalescedChecks gcm P suite hpKey aead firstDcid
        (st.afterOutcome attempt.outcome) wires attempts →
      CoalescedChecks gcm P suite hpKey aead firstDcid st (wire :: wires) (attempt :: attempts)

/- RFC 9000 §12.2, verbatim:

   Every QUIC packet that is coalesced into a single UDP datagram is
   separate and complete.  The receiver of coalesced QUIC packets MUST
   individually process each QUIC packet and separately acknowledge
   them, as if they were received as the payload of different UDP
   datagrams.  For example, if decryption fails (because the keys are
   not available or for any other reason), the receiver MAY either
   discard or buffer the packet for later processing and MUST attempt to
   process the remaining packets.
-/
/- RFC 9000 §10.3.1, verbatim:

   An endpoint detects a potential Stateless Reset using the trailing 16
   bytes of the UDP datagram.  An endpoint remembers all stateless reset
   tokens associated with the connection IDs and remote addresses for
   datagrams it has recently sent.  This includes Stateless Reset Token
   field values from NEW_CONNECTION_ID frames and the server's transport
   parameters but excludes stateless reset tokens associated with
   connection IDs that are either unused or retired.  The endpoint
   identifies a received datagram as a Stateless Reset by comparing the
   last 16 bytes of the datagram with all stateless reset tokens
   associated with the remote address on which the datagram was
   received.
-/
/-- RFC 9000 12.2 and 10.3.1: a complete protected-datagram receive trace.
Every slice has an outcome. Datagram length, reset suffix, and the exception
for a successfully processed coalesced packet are derived from this same
datagram and trace, not independently chosen inputs. Retry and Version
Negotiation have their own receive relations. -/
def CoalescedRecvAllowed (gcm : AesGcm128) (P : HpPrims) (suite : Aead)
    (hpKey : HpKeys) (aead : AeadOpen) (st : RecvState) (wire : Bytes)
    (attempts : List ReceiveAttempt) : Prop :=
  ∃ packets first firstDcid,
    DatagramSlices wire packets ∧ packets.head? = some first ∧
    (∃ a, attempts.head? = some a ∧
      (WireDcid a.conn.cidLen first firstDcid ∨
        (firstDcid = [] ∧ ¬ ∃ d, WireDcid a.conn.cidLen first d))) ∧
    CoalescedChecks gcm P suite hpKey aead firstDcid st packets attempts ∧
    (∀ i a, attempts[i]? = some a →
      a.conn.datagramLen = wire.length ∧
      a.conn.datagramTail = wire.drop (wire.length - 16) ∧
      (a.conn.firstInDatagram ↔ i = 0) ∧
      (a.conn.datagramProcessed ↔ ∃ b ∈ attempts, ∃ p n frames, b.outcome = .accept p n frames))

/- RFC 9000 §5.2.2, verbatim:

   If a server receives a packet that indicates an unsupported version
   and if the packet is large enough to initiate a new connection for
   any supported version, the server SHOULD send a Version Negotiation
   packet as described in Section 6.1.  A server MAY limit the number of
   packets to which it responds with a Version Negotiation packet.
   Servers MUST drop smaller packets that specify unsupported versions.

   Servers MUST drop incoming packets under all other circumstances.
-/
/-- What an endpoint may do with a packet of a supported version (or a short
header) that matches no existing connection (5.2: by Destination Connection
ID, or by addressing information for a zero-length one). -/
inductive UnmatchedOutcome
  | drop
  /-- Server: start a new connection with this Initial (5.2.2, section 7).
  The packet is then processed by that connection (`RecvAllowed`). -/
  | newConnection
  /-- Server: buffer a 0-RTT packet for a late Initial (5.2.2). -/
  | buffer

/- RFC 9000 §5.2.1, verbatim:

   Valid packets sent to clients always include a Destination Connection
   ID that matches a value the client selects.  Clients that choose to
   receive zero-length connection IDs can use the local address and port
   to identify a connection.  Packets that do not match an existing
   connection -- based on Destination Connection ID or, if this value is
   zero length, local IP address and port -- are discarded.
-/
/- RFC 9000 §5.2.2, verbatim:

   If the packet is an Initial packet fully conforming with the
   specification, the server proceeds with the handshake (Section 7).
   This commits the server to the version that the client selected.
-/
/- RFC 9000 §14.1, verbatim:

   A server MUST discard an Initial packet that is carried in a UDP
   datagram with a payload that is smaller than the smallest allowed
   maximum datagram size of 1200 bytes.  A server MAY also immediately
   close the connection by sending a CONNECTION_CLOSE frame with an
   error code of PROTOCOL_VIOLATION; see Section 10.2.3.
-/
/- RFC 9000 §5.2.2, verbatim:

   If the packet is a 0-RTT packet, the server MAY buffer a limited
   number of these packets in anticipation of a late-arriving Initial
   packet.  Clients are not able to send Handshake packets prior to
   receiving a server response, so servers SHOULD ignore any such
   packets.

   Servers MUST drop incoming packets under all other circumstances.
-/
/-- 5.2.1 and 5.2.2: the outcomes allowed for a packet `wire`, in a datagram
of `dgLen` bytes, that matches no existing connection and is not a long
header of an unsupported version (those are `UnsupportedRecvAllowed`).
Dropping is always allowed: at a client, packets that "do not match an
existing connection ... are discarded" (5.2.1); at a server, a refused
connection, a 0-RTT packet not buffered, and every other packet are dropped.
Sending a Stateless Reset for such a packet is also allowed (5.2, 10.3:
`StatelessResetSendOk`).
* 5.2.2: "If the packet is an Initial packet fully conforming with the
  specification, the server proceeds with the handshake". It must be in a
  datagram of at least 1200 bytes (14.1: "A server MUST discard an Initial
  packet that is carried in a UDP datagram with a payload that is smaller
  than the smallest allowed maximum datagram size of 1200 bytes").
* 5.2.2: "If the packet is a 0-RTT packet, the server MAY buffer a limited
  number of these packets in anticipation of a late-arriving Initial packet."
* 5.2.2: Handshake packets for no connection: "servers SHOULD ignore any
  such packets"; "Servers MUST drop incoming packets under all other
  circumstances." -/
def UnmatchedRecvAllowed (role : Role) (supported : Version → Prop) (dgLen : Nat) (wire : Bytes) :
    UnmatchedOutcome → Prop
  | .drop => True
  | .newConnection =>
      role = .server ∧ 1200 ≤ dgLen ∧ ∃ v, longTypeOf? wire = some (v, .initial) ∧ supported v
  | .buffer =>
      role = .server ∧ ∃ v, longTypeOf? wire = some (v, .zeroRtt) ∧ supported v
/- RFC 9000 §6.2, verbatim:

   A client that supports only this version of QUIC MUST abandon the
   current connection attempt if it receives a Version Negotiation
   packet, with the following two exceptions.  A client MUST discard any
   Version Negotiation packet if it has received and successfully
   processed any other packet, including an earlier Version Negotiation
   packet.  A client MUST discard a Version Negotiation packet that
   lists the QUIC version selected by the client.
-/
/-- What a client may do with a Version Negotiation packet. -/
inductive VnOutcome
  | discard
  /-- 6.2: "abandon the current connection attempt". -/
  | abandon
  /-- Handle it by a version negotiation procedure of another document (RFC
  9368), which only a client supporting more than one version has. -/
  | negotiate

/- RFC 9000 §6.2, verbatim:

   A client that supports only this version of QUIC MUST abandon the
   current connection attempt if it receives a Version Negotiation
   packet, with the following two exceptions.  A client MUST discard any
   Version Negotiation packet if it has received and successfully
   processed any other packet, including an earlier Version Negotiation
   packet.  A client MUST discard a Version Negotiation packet that
   lists the QUIC version selected by the client.
-/
/- RFC 9000 §5.2.1, verbatim:

   Valid packets sent to clients always include a Destination Connection
   ID that matches a value the client selects.  Clients that choose to
   receive zero-length connection IDs can use the local address and port
   to identify a connection.  Packets that do not match an existing
   connection -- based on Destination Connection ID or, if this value is
   zero length, local IP address and port -- are discarded.
-/
/- RFC 9368 §2.1, verbatim:

   Clients will ignore a Version Negotiation packet if it contains the
   Original Version attempted by the client, as required by Section 4.
   The client also ignores a Version Negotiation packet that contains
   incorrect connection ID fields, as required by Section 6 of
   [QUIC-INVARIANTS].
-/
/- RFC 8999 §6, verbatim:

   After the Source Connection ID field, the Version Negotiation packet
   contains a list of Supported Version fields, each identifying a
   version that the endpoint sending the packet supports.  A Version
   Negotiation packet contains no other fields.  An endpoint MUST ignore
   a packet that contains no Supported Version fields or contains a
   truncated Supported Version value.
-/
/-- 6.2: "A client MUST discard any Version Negotiation packet if it has
received and successfully processed any other packet, including an earlier
Version Negotiation packet. A client MUST discard a Version Negotiation
packet that lists the QUIC version selected by the client." 5.2.1: "Valid
packets sent to clients always include a Destination Connection ID that
matches a value the client selects"; packets that "do not match an existing
connection -- based on Destination Connection ID or, if this value is zero
length, local IP address and port -- are discarded". `dcidMatches d`: the
Destination Connection ID `d` matches the connection attempt in that sense
(17.2.1: the server copies the client's Source Connection ID into it).
RFC 8999 section 6 and RFC 9368 section 2.1 also require the echoed Source
Connection ID to equal the client's first Destination Connection ID (RFC
9368 2.1: "The client also ignores a Version Negotiation packet that
contains incorrect connection ID fields, as required by Section 6 of
[QUIC-INVARIANTS]"). RFC 8999 section 6: "An endpoint MUST ignore a packet
that contains no Supported Version fields or contains a truncated Supported
Version value": a packet with an empty list is discarded here; one with a
truncated value has no `VnDecode` reading, and `VnRecvAllowed` allows only
discarding it. -/
def VnMustDiscard (processedAny : Prop) (selected : Version) (dcidMatches : Bytes → Prop)
    (firstDcid : Bytes) :
    Packet → Prop
  | .versionNegotiation _ dcid scid versions =>
      versions = [] ∨
      processedAny ∨ selected.wire ∈ versions ∨ ¬ dcidMatches dcid ∨ scid ≠ firstDcid
  | _ => True

/- RFC 9368 §2.1, verbatim:

   Upon receiving the Version Negotiation packet, the client SHALL
   search for a version it supports in the list provided by the server.
   If it doesn't find one, it SHALL abort the connection attempt.
   Otherwise, it SHALL select a mutually supported version and send a
   new first flight with that version -- this version is now the
   Negotiated Version.
-/
/-- RFC 9368 2.1: the Version Negotiation packet lists a version the client
supports. -/
def VnListsSupported (supported : Version → Prop) : Packet → Prop
  | .versionNegotiation _ _ _ versions => ∃ v, supported v ∧ v.wire ∈ versions
  | _ => False

/- RFC 9000 §6.2, verbatim:

   A client that supports only this version of QUIC MUST abandon the
   current connection attempt if it receives a Version Negotiation
   packet, with the following two exceptions.  A client MUST discard any
   Version Negotiation packet if it has received and successfully
   processed any other packet, including an earlier Version Negotiation
   packet.  A client MUST discard a Version Negotiation packet that
   lists the QUIC version selected by the client.
-/
/- RFC 9368 §2.1, verbatim:

   Upon receiving the Version Negotiation packet, the client SHALL
   search for a version it supports in the list provided by the server.
   If it doesn't find one, it SHALL abort the connection attempt.
   Otherwise, it SHALL select a mutually supported version and send a
   new first flight with that version -- this version is now the
   Negotiated Version.
-/
/- RFC 9369 §4, verbatim:

   Any QUIC endpoint that supports QUIC version 2 MUST send, process,
   and validate the version_information transport parameter specified in
   [QUIC-VN] to prevent version downgrade attacks.
-/
/-- 6.2: the outcomes allowed for `wire` at a client. `processedAny`: the
client has received and successfully processed any other packet, or this
attempt was restarted after Version Negotiation (RFC 9368 section 4).
Version Negotiation is sent only by servers (17.2.1), so only a client acts
on one. "A client that supports only this version of QUIC MUST abandon the
current connection attempt if it receives a Version Negotiation packet",
outside the discard cases of `VnMustDiscard`: such a client supports no
version the packet lists (the packet would list the selected version, which
`VnMustDiscard` discards), so the rule below leaves it only `.abandon`
(`vn_single_version_abandons`). A client supporting more versions follows
RFC 9368 2.1, which RFC 9369 4 makes every version 2 endpoint support ("Any
QUIC endpoint that supports QUIC version 2 MUST send, process, and validate
the version_information transport parameter specified in [QUIC-VN]"). RFC
9368 2.1: "the client SHALL search for a version it supports in the list
provided by the server. If it doesn't find one, it SHALL abort the connection
attempt. Otherwise, it SHALL select a mutually supported version and send a
new first flight with that version". `supported`: the versions the client
supports. -/
def VnRecvAllowed (role : Role) (processedAny : Prop) (selected : Version)
    (supported : Version → Prop) (dcidMatches : Bytes → Prop) (firstDcid : Bytes)
    (wire : Bytes) : VnOutcome → Prop
  | .discard =>
      role = .server ∨ (¬ ∃ p, VnDecode wire p) ∨
      ∃ p, VnDecode wire p ∧ VnMustDiscard processedAny selected dcidMatches firstDcid p
  | .abandon =>
      role = .client ∧ ∃ p, VnDecode wire p ∧ ¬ VnMustDiscard processedAny selected dcidMatches firstDcid p ∧
        ¬ VnListsSupported supported p
  | .negotiate =>
      role = .client ∧
      ∃ p, VnDecode wire p ∧ ¬ VnMustDiscard processedAny selected dcidMatches firstDcid p ∧
        VnListsSupported supported p
/- RFC 9000 §10.3, verbatim:

   A stateless reset is provided as an option of last resort for an
   endpoint that does not have access to the state of a connection.  A
   crash or outage might result in peers continuing to send data to an
   endpoint that is unable to properly continue the connection.  An
   endpoint MAY send a Stateless Reset in response to receiving a packet
   that it cannot associate with an active connection.

   A stateless reset is not appropriate for indicating errors in active
   connections.  An endpoint that wishes to communicate a fatal
   connection error MUST use a CONNECTION_CLOSE frame if it is able.

   A stateless reset token is specific to a connection ID.  An endpoint
   issues a stateless reset token by including the value in the
   Stateless Reset Token field of a NEW_CONNECTION_ID frame.  Servers
   can also issue a stateless_reset_token transport parameter during the
   handshake that applies to the connection ID that it selected during
   the handshake.  These exchanges are protected by encryption, so only
   client and server know their value.  Note that clients cannot use the
   stateless_reset_token transport parameter because their transport
   parameters do not have confidentiality protection.

   An endpoint MUST NOT send a Stateless Reset that is three times or
   more larger than the packet it receives to avoid being used for
   amplification.  Section 10.3.3 describes additional limits on
   Stateless Reset size.
-/
/- RFC 9000 §10.3.3, verbatim:

   An endpoint MUST ensure that every Stateless Reset that it sends is
   smaller than the packet that triggered it, unless it maintains state
   sufficient to prevent looping.  In the event of a loop, this results
   in packets eventually being too small to trigger a response.
-/
/-- 10.3, 10.3.3: a Stateless Reset `dg` sent in response to the datagram
`trigger`.
* 10.3: "An endpoint MAY send a Stateless Reset in response to receiving a
  packet that it cannot associate with an active connection" (`unassociated`);
  "An endpoint that wishes to communicate a fatal connection error MUST use
  a CONNECTION_CLOSE frame if it is able."
* `token` is the stateless reset token of the connection ID the trigger
  carries (10.3: "A stateless reset token is specific to a connection ID").
* 10.3: "An endpoint MUST NOT send a Stateless Reset that is three times or
  more larger than the packet it receives".
* 10.3.3: "An endpoint MUST ensure that every Stateless Reset that it sends
  is smaller than the packet that triggered it, unless it maintains state
  sufficient to prevent looping" (`loopState`). -/
def StatelessResetSendOk (unassociated loopState : Prop) (trigger token dg : Bytes) : Prop :=
  unassociated ∧ StatelessResetEnc token dg ∧
  dg.length < 3 * trigger.length ∧
  (¬ loopState → dg.length < trigger.length)
/- RFC 9368 §3, verbatim:

   During the handshake, endpoints will exchange Version Information,
   which consists of a Chosen Version and a list of Available Versions.
   Any version of QUIC that supports this mechanism MUST provide a
   mechanism to exchange Version Information in both directions during
   the handshake, such that this data is authenticated.

   In QUIC version 1, the Version Information is transmitted using a new
   version_information transport parameter (see Section 7.4 of [QUIC]).
   The contents of Version Information are shown below (using the
   notation from Section 1.3 of [QUIC]):

   Version Information {
     Chosen Version (32),
     Available Versions (32) ...,
   }

                    Figure 2: Version Information Format

   The content of each field is described below:

   Chosen Version:  The version that the sender has chosen to use for
      this connection.  In most cases, this field will be equal to the
      value of the Version field in the long header that carries this
      data; however, future versions or extensions can choose to set
      different values in the long header Version field.

   The contents of the Available Versions field depend on whether it is
   sent by the client or by the server.

   Client-Sent Available Versions:  When sent by a client, the Available
      Versions field lists all the versions that this first flight is
      compatible with, ordered by descending preference.  Note that the
      version in the Chosen Version field MUST be included in this list
      to allow the client to communicate the Chosen Version's
      preference.  Note that this preference is only advisory; servers
      MAY choose to use their own preference instead.
   Server-Sent Available Versions:  When sent by a server, the Available
      Versions field lists all the Fully Deployed Versions of this
      server deployment (see Section 5).  The ordering of the versions
      in this field does not carry any semantics.  Note that the version
      in the Chosen Version field is not necessarily included in this
      list, because the server operator could be in the process of
      removing support for this version.  For the same reason, the
      Available Versions field MAY be empty.

   Clients and servers MAY both include versions following the pattern
   0x?a?a?a?a in their Available Versions list.  Those versions are
   reserved to exercise version negotiation (see Section 15 of [QUIC])
   and will never be selected when choosing a version to use.
-/
/- RFC 9369 §4, verbatim:

   Any QUIC endpoint that supports QUIC version 2 MUST send, process,
   and validate the version_information transport parameter specified in
   [QUIC-VN] to prevent version downgrade attacks.

   Note that version 2 meets the definition in [QUIC-VN] of a compatible
   version with version 1, and version 1 is compatible with version 2.
   Therefore, servers can use compatible negotiation to switch a
   connection between the two versions.  Endpoints that support both
   versions SHOULD support compatible version negotiation to avoid a
   round trip.
-/
/-- RFC 9368 section 3 and RFC 9369 section 4: the sender's boundary
obligation. Server availability names exactly its fully deployed versions,
with optional reserved values. Client availability is its chosen ordered
offer of compatible versions; versions 1 and 2 are mutually compatible
(RFC 9369 section 4), and reserving an entry does not offer that version. -/
def VersionInformationSendOk (role : Role) (supportsV2 : Bool)
    (firstFlight negotiated : Version) (fullyDeployed : List Version)
    (parameter : Option Bytes) : Prop :=
  (supportsV2 = true → parameter.isSome = true) ∧
  ∀ payload, parameter = some payload → ∃ info,
    VersionInformationParsed role info payload ∧
    info.chosen = (if role = .client then firstFlight.wire else negotiated.wire) ∧
    (role = .client → ∀ v ∈ info.available,
      Version.ofWire? v ≠ none ∨ ReservedVersion v) ∧
    (role = .server →
      (∀ v, v ∈ fullyDeployed ↔ v.wire ∈ info.available) ∧
      (∀ v ∈ info.available, (∃ version ∈ fullyDeployed, v = version.wire) ∨ ReservedVersion v))

/- RFC 9368 §4, verbatim:

   A version downgrade is an attack where a malicious entity manages to
   make the QUIC endpoints negotiate a QUIC version different from the
   one they would have negotiated in the absence of the attack.  The
   mechanism described in this document is designed to prevent downgrade
   attacks.

   Clients MUST ignore any received Version Negotiation packets that
   contain the Original Version.  A client that makes a connection
   attempt based on information received from a Version Negotiation
   packet MUST ignore any Version Negotiation packets it receives in
   response to that connection attempt.

   Both endpoints MUST parse their peer's Version Information during the
   handshake.  If that leads to a parsing failure (for example, if it is
   too short or if its length is not divisible by four), then the
   endpoint MUST close the connection; if the connection was using QUIC
   version 1, that connection closure MUST use a transport error of type
   TRANSPORT_PARAMETER_ERROR.  If an endpoint receives a Chosen Version
   equal to zero, or any Available Version equal to zero, it MUST treat
   it as a parsing failure.  If a server receives Version Information
   where the Chosen Version is not included in Available Versions, it
   MUST treat it as a parsing failure.

   Every QUIC version that supports version negotiation MUST define a
   method for closing the connection with a version negotiation error.
   For QUIC version 1, version negotiation errors are signaled using a
   transport error of type VERSION_NEGOTIATION_ERROR (see Section 10.2).

   When a server receives a client's first flight, the server will first
   establish which QUIC version is in use for this connection in order
   to properly parse the first flight.  This may involve examining data
   that is not part of the handshake transcript, such as parts of the
   packet header.  When the server then processes the client's Version
   Information, the server MUST validate that the client's Chosen
   Version matches the version in use for the connection.  If the two
   differ, the server MUST close the connection with a version
   negotiation error.

   In the specific case of QUIC version 1, the server determines that
   version 1 is in use by observing that the Version field of the first
   Long Header packet it receives is set to 0x00000001.  Subsequently,
   if the server receives the client's Version Information over QUIC
   version 1 (as indicated by the Version field of the Long Header
   packets that carried the transport parameters) and the client's
   Chosen Version is not set to 0x00000001, the server MUST close the
   connection with a version negotiation error.

   Servers MAY complete the handshake even if the Version Information is
   missing.  Clients MUST NOT complete the handshake if they are
   reacting to a Version Negotiation packet and the Version Information
   is missing, but MAY do so otherwise.

   If a client receives Version Information where the server's Chosen
   Version was not sent by the client as part of its Available Versions,
   the client MUST close the connection with a version negotiation
   error.  If a client has reacted to a Version Negotiation packet and
   the server's Version Information was missing, the client MUST close
   the connection with a version negotiation error.

   If the client received and acted on a Version Negotiation packet, the
   client MUST validate the server's Available Versions field.  The
   Available Versions field is validated by confirming that the client
   would have attempted the same version with knowledge of the versions
   the server supports.  That is, the client would have selected the
   same version if it received a Version Negotiation packet that listed
   the versions in the server's Available Versions field, plus the
   Negotiated Version.  If the client would have selected a different
   version, the client MUST close the connection with a version
   negotiation error.  In particular, if the client reacted to a Version
   Negotiation packet and the server's Available Versions field is
   empty, the client MUST close the connection with a version
   negotiation error.  These connection closures prevent an attacker
   from being able to use forged Version Negotiation packets to force a
   version downgrade.

   As an example, let's assume a client supports hypothetical QUIC
   versions 10, 12, and 14 with a preference for higher versions.  The
   client initiates a connection attempt with version 12.  Let's explore
   two independent example scenarios:

   *  In the first scenario, the server supports versions 10, 13, and
      14, but only 13 and 14 are Fully Deployed (see Section 5).  The
      server sends a Version Negotiation packet with versions 10, 13,
      and 14.  This triggers an incompatible version negotiation, and
      the client initiates a new connection with version 14.  Then, the
      server's Available Versions field contains 13 and 14.  In that
      scenario, the client would have also picked 14 if it had received
      a Version Negotiation packet with versions 13 and 14; therefore,
      the handshake succeeds using Negotiated Version 14.

   *  In the second scenario, the server supports versions 10, 13, and
      14, and they are all Fully Deployed.  However, the attacker forges
      a Version Negotiation packet with versions 10 and 13.  This
      triggers an incompatible version negotiation, and the client
      initiates a new connection with version 10.  Then, the server's
      Available Versions field contains 10, 13, and 14.  In that
      scenario, the client would have picked 14 instead of 10 if it had
      received a Version Negotiation packet with versions 10, 13, and
      14; therefore, the client aborts the handshake with a version
      negotiation error.

   This validation of Available Versions is not sufficient to prevent
   downgrade.  Downgrade prevention also depends on the client ignoring
   Version Negotiation packets that contain the Original Version (see
   Section 2.1).

   After the process of version negotiation described in this document
   completes, the version in use for the connection is the version that
   the server sent in the Chosen Version field of its Version
   Information.  That remains true even if other versions were used in
   the Version field of long headers at any point in the lifetime of the
   connection.  In particular, since the client can be made aware of the
   Negotiated Version by the QUIC long header version during compatible
   version negotiation (see Section 2.3), clients MUST validate that the
   server's Chosen Version is equal to the Negotiated Version; if they
   do not match, the client MUST close the connection with a version
   negotiation error.  This prevents an attacker's ability to influence
   version negotiation by forging the long header Version field.
-/
/-- RFC 9368 section 4: observations used for downgrade validation. The
selection policy is the same actual client policy used when acting on the
Version Negotiation packet, not a separate validation decision. Original
means the first attempt before incompatible negotiation; firstFlight is
the selected version of this attempt (RFC 9368 2.1). -/
structure VersionInformationCtx where
  role : Role
  original : Version
  firstFlight : Version
  negotiated : Version
  clientAvailable : List Nat
  actedOnVn : Option (List Nat)
  supported : Version → Prop
  selectVersion : List Nat → Option Version

/- RFC 9368 §2.1, verbatim:

   The server starts incompatible version negotiation by sending a
   Version Negotiation packet.  This packet SHALL include each entry
   from the server's set of Offered Versions (see Section 5) in a
   Supported Version field.  The server MAY add reserved versions (as
   defined in Section 6.3 of [QUIC]) in Supported Version fields.

   Clients will ignore a Version Negotiation packet if it contains the
   Original Version attempted by the client, as required by Section 4.
   The client also ignores a Version Negotiation packet that contains
   incorrect connection ID fields, as required by Section 6 of
   [QUIC-INVARIANTS].

   Upon receiving the Version Negotiation packet, the client SHALL
   search for a version it supports in the list provided by the server.
   If it doesn't find one, it SHALL abort the connection attempt.
   Otherwise, it SHALL select a mutually supported version and send a
   new first flight with that version -- this version is now the
   Negotiated Version.

   The new first flight will allow the endpoints to establish a
   connection using the Negotiated Version.  The handshake of the
   Negotiated Version will exchange Version Information (see Section 3)
   that is required to ensure that version negotiation was genuine,
   i.e., that no attacker injected packets in order to influence the
   version negotiation process (see Section 4).

   Only servers can start incompatible version negotiation.  Clients
   MUST NOT send Version Negotiation packets and servers MUST ignore all
   received Version Negotiation packets.
-/
/-- RFC 9368 sections 2.1 and 4: selection only chooses a supported listed
version. A list containing Original cannot cause a switch. The policy is
also checked against the actual Version Negotiation packet and actual
subsequent first flight, so validation cannot substitute another policy. -/
def VersionSelectionOk (c : VersionInformationCtx) : Prop :=
  (∀ offered selected, c.selectVersion offered = some selected →
    c.supported selected ∧ selected.wire ∈ offered) ∧
  -- RFC 9368 2.1: select a mutually supported version when one exists;
  -- otherwise abort. Returning none cannot fabricate a downgrade error.
  (∀ offered, (∃ v, c.supported v ∧ v.wire ∈ offered) ↔
    ∃ v, c.selectVersion offered = some v) ∧
  -- RFC 9368 3: server Available Versions ordering has no semantics;
  -- reserved and unsupported entries cannot affect the selected version.
  (∀ left right, (∀ v : Version, c.supported v →
      (v.wire ∈ left ↔ v.wire ∈ right)) →
    c.selectVersion left = c.selectVersion right) ∧
  (∀ offered, c.original.wire ∈ offered → c.selectVersion offered = some c.original) ∧
  match c.actedOnVn with
  | none => c.firstFlight = c.original
  | some versions => c.original.wire ∉ versions ∧
      c.selectVersion versions = some c.firstFlight

/- RFC 9368 §8, verbatim:

   Because QUIC version 1 was the only QUIC version that was published
   on the IETF Standards Track before this document, it is handled
   specially as follows: if a client is starting a QUIC version 1
   connection in response to a received Version Negotiation packet and
   the version_information transport parameter is missing from the
   server's transport parameters, then the client SHALL proceed as if
   the server's transport parameters contained a version_information
   transport parameter with a Chosen Version set to 0x00000001 and an
   Available Version list containing exactly one version set to
   0x00000001.  This allows version negotiation to work with servers
   that only support QUIC version 1.  Note that implementations that
   wish to use version negotiation to negotiate versions other than QUIC
   version 1 MUST implement the version negotiation mechanism defined in
   this document.
-/
/-- RFC 9368 section 8: a client that acted on Version Negotiation and
started this attempt in version 1 substitutes the legacy singleton when
the server omits the parameter. A present but malformed payload is never
replaced by this exception. -/
def EffectiveVersionInformation (c : VersionInformationCtx) (parameter : Option Bytes)
    (info : VersionInformation) : Prop :=
  (∃ payload, parameter = some payload ∧
    VersionInformationParsed (if c.role = .client then .server else .client) info payload) ∨
  (parameter = none ∧ c.role = .client ∧ c.actedOnVn.isSome = true ∧ c.firstFlight = .v1 ∧
    info = ⟨Version.v1.wire, [Version.v1.wire]⟩)

/- RFC 9368 §4, verbatim:

   A version downgrade is an attack where a malicious entity manages to
   make the QUIC endpoints negotiate a QUIC version different from the
   one they would have negotiated in the absence of the attack.  The
   mechanism described in this document is designed to prevent downgrade
   attacks.

   Clients MUST ignore any received Version Negotiation packets that
   contain the Original Version.  A client that makes a connection
   attempt based on information received from a Version Negotiation
   packet MUST ignore any Version Negotiation packets it receives in
   response to that connection attempt.

   Both endpoints MUST parse their peer's Version Information during the
   handshake.  If that leads to a parsing failure (for example, if it is
   too short or if its length is not divisible by four), then the
   endpoint MUST close the connection; if the connection was using QUIC
   version 1, that connection closure MUST use a transport error of type
   TRANSPORT_PARAMETER_ERROR.  If an endpoint receives a Chosen Version
   equal to zero, or any Available Version equal to zero, it MUST treat
   it as a parsing failure.  If a server receives Version Information
   where the Chosen Version is not included in Available Versions, it
   MUST treat it as a parsing failure.

   Every QUIC version that supports version negotiation MUST define a
   method for closing the connection with a version negotiation error.
   For QUIC version 1, version negotiation errors are signaled using a
   transport error of type VERSION_NEGOTIATION_ERROR (see Section 10.2).

   When a server receives a client's first flight, the server will first
   establish which QUIC version is in use for this connection in order
   to properly parse the first flight.  This may involve examining data
   that is not part of the handshake transcript, such as parts of the
   packet header.  When the server then processes the client's Version
   Information, the server MUST validate that the client's Chosen
   Version matches the version in use for the connection.  If the two
   differ, the server MUST close the connection with a version
   negotiation error.

   In the specific case of QUIC version 1, the server determines that
   version 1 is in use by observing that the Version field of the first
   Long Header packet it receives is set to 0x00000001.  Subsequently,
   if the server receives the client's Version Information over QUIC
   version 1 (as indicated by the Version field of the Long Header
   packets that carried the transport parameters) and the client's
   Chosen Version is not set to 0x00000001, the server MUST close the
   connection with a version negotiation error.

   Servers MAY complete the handshake even if the Version Information is
   missing.  Clients MUST NOT complete the handshake if they are
   reacting to a Version Negotiation packet and the Version Information
   is missing, but MAY do so otherwise.

   If a client receives Version Information where the server's Chosen
   Version was not sent by the client as part of its Available Versions,
   the client MUST close the connection with a version negotiation
   error.  If a client has reacted to a Version Negotiation packet and
   the server's Version Information was missing, the client MUST close
   the connection with a version negotiation error.

   If the client received and acted on a Version Negotiation packet, the
   client MUST validate the server's Available Versions field.  The
   Available Versions field is validated by confirming that the client
   would have attempted the same version with knowledge of the versions
   the server supports.  That is, the client would have selected the
   same version if it received a Version Negotiation packet that listed
   the versions in the server's Available Versions field, plus the
   Negotiated Version.  If the client would have selected a different
   version, the client MUST close the connection with a version
   negotiation error.  In particular, if the client reacted to a Version
   Negotiation packet and the server's Available Versions field is
   empty, the client MUST close the connection with a version
   negotiation error.  These connection closures prevent an attacker
   from being able to use forged Version Negotiation packets to force a
   version downgrade.

   As an example, let's assume a client supports hypothetical QUIC
   versions 10, 12, and 14 with a preference for higher versions.  The
   client initiates a connection attempt with version 12.  Let's explore
   two independent example scenarios:

   *  In the first scenario, the server supports versions 10, 13, and
      14, but only 13 and 14 are Fully Deployed (see Section 5).  The
      server sends a Version Negotiation packet with versions 10, 13,
      and 14.  This triggers an incompatible version negotiation, and
      the client initiates a new connection with version 14.  Then, the
      server's Available Versions field contains 13 and 14.  In that
      scenario, the client would have also picked 14 if it had received
      a Version Negotiation packet with versions 13 and 14; therefore,
      the handshake succeeds using Negotiated Version 14.

   *  In the second scenario, the server supports versions 10, 13, and
      14, and they are all Fully Deployed.  However, the attacker forges
      a Version Negotiation packet with versions 10 and 13.  This
      triggers an incompatible version negotiation, and the client
      initiates a new connection with version 10.  Then, the server's
      Available Versions field contains 10, 13, and 14.  In that
      scenario, the client would have picked 14 instead of 10 if it had
      received a Version Negotiation packet with versions 10, 13, and
      14; therefore, the client aborts the handshake with a version
      negotiation error.

   This validation of Available Versions is not sufficient to prevent
   downgrade.  Downgrade prevention also depends on the client ignoring
   Version Negotiation packets that contain the Original Version (see
   Section 2.1).

   After the process of version negotiation described in this document
   completes, the version in use for the connection is the version that
   the server sent in the Chosen Version field of its Version
   Information.  That remains true even if other versions were used in
   the Version field of long headers at any point in the lifetime of the
   connection.  In particular, since the client can be made aware of the
   Negotiated Version by the QUIC long header version during compatible
   version negotiation (see Section 2.3), clients MUST validate that the
   server's Chosen Version is equal to the Negotiated Version; if they
   do not match, the client MUST close the connection with a version
   negotiation error.  This prevents an attacker's ability to influence
   version negotiation by forging the long header Version field.
-/
/-- RFC 9368 sections 4 and 8, required by RFC 9369 section 4: concrete
parsing and downgrade errors. Version 2 inherits the version 1 error codes
(RFC 9369 section 3). -/
inductive VersionInformationViolation (c : VersionInformationCtx) (parameter : Option Bytes) :
    TransportError → Prop
  | malformed {payload} : parameter = some payload →
      (¬ ∃ info, VersionInformationParsed
        (if c.role = .client then .server else .client) info payload) →
      VersionInformationViolation c parameter .transportParameterError
  | serverChosen {info} : c.role = .server → EffectiveVersionInformation c parameter info →
      info.chosen ≠ c.firstFlight.wire →
      VersionInformationViolation c parameter .versionNegotiationError
  | clientChosen {info} : c.role = .client → EffectiveVersionInformation c parameter info →
      info.chosen ≠ c.negotiated.wire →
      VersionInformationViolation c parameter .versionNegotiationError
  | clientNotOffered {info} : c.role = .client → EffectiveVersionInformation c parameter info →
      info.chosen ∉ c.clientAvailable →
      VersionInformationViolation c parameter .versionNegotiationError
  | clientDowngrade {info} : c.role = .client → c.actedOnVn.isSome = true →
      EffectiveVersionInformation c parameter info →
      (info.available = [] ∨
        c.selectVersion (info.available ++ [c.negotiated.wire]) ≠ some c.firstFlight) →
      VersionInformationViolation c parameter .versionNegotiationError
  | missingAfterVn : c.role = .client → c.actedOnVn.isSome = true →
      parameter = none → c.firstFlight ≠ .v1 →
      VersionInformationViolation c parameter .versionNegotiationError

/- RFC 9368 §4, verbatim:

   Every QUIC version that supports version negotiation MUST define a
   method for closing the connection with a version negotiation error.
   For QUIC version 1, version negotiation errors are signaled using a
   transport error of type VERSION_NEGOTIATION_ERROR (see Section 10.2).
-/
/- RFC 9000 §11, verbatim:

   The most appropriate error code (Section 20) SHOULD be included in
   the frame that signals the error.  Where this specification
   identifies error conditions, it also identifies the error code that
   is used; though these are worded as requirements, different
   implementation strategies might lead to different errors being
   reported.  In particular, an endpoint MAY use any applicable error
   code when it detects an error condition; a generic error code (such
   as PROTOCOL_VIOLATION or INTERNAL_ERROR) can always be used in place
   of specific error codes.
-/
/-- RFC 9368 section 4 with RFC 9000 section 11: allowed reported errors
for the authenticated transport parameter. -/
def VersionInformationErrorAllowed (c : VersionInformationCtx) (parameter : Option Bytes)
    (reported : TransportError) : Prop :=
  ∃ specified, VersionInformationViolation c parameter specified ∧ ErrorCodeAllowed specified reported

/- RFC 9368 §4, verbatim:

   A version downgrade is an attack where a malicious entity manages to
   make the QUIC endpoints negotiate a QUIC version different from the
   one they would have negotiated in the absence of the attack.  The
   mechanism described in this document is designed to prevent downgrade
   attacks.

   Clients MUST ignore any received Version Negotiation packets that
   contain the Original Version.  A client that makes a connection
   attempt based on information received from a Version Negotiation
   packet MUST ignore any Version Negotiation packets it receives in
   response to that connection attempt.

   Both endpoints MUST parse their peer's Version Information during the
   handshake.  If that leads to a parsing failure (for example, if it is
   too short or if its length is not divisible by four), then the
   endpoint MUST close the connection; if the connection was using QUIC
   version 1, that connection closure MUST use a transport error of type
   TRANSPORT_PARAMETER_ERROR.  If an endpoint receives a Chosen Version
   equal to zero, or any Available Version equal to zero, it MUST treat
   it as a parsing failure.  If a server receives Version Information
   where the Chosen Version is not included in Available Versions, it
   MUST treat it as a parsing failure.

   Every QUIC version that supports version negotiation MUST define a
   method for closing the connection with a version negotiation error.
   For QUIC version 1, version negotiation errors are signaled using a
   transport error of type VERSION_NEGOTIATION_ERROR (see Section 10.2).

   When a server receives a client's first flight, the server will first
   establish which QUIC version is in use for this connection in order
   to properly parse the first flight.  This may involve examining data
   that is not part of the handshake transcript, such as parts of the
   packet header.  When the server then processes the client's Version
   Information, the server MUST validate that the client's Chosen
   Version matches the version in use for the connection.  If the two
   differ, the server MUST close the connection with a version
   negotiation error.

   In the specific case of QUIC version 1, the server determines that
   version 1 is in use by observing that the Version field of the first
   Long Header packet it receives is set to 0x00000001.  Subsequently,
   if the server receives the client's Version Information over QUIC
   version 1 (as indicated by the Version field of the Long Header
   packets that carried the transport parameters) and the client's
   Chosen Version is not set to 0x00000001, the server MUST close the
   connection with a version negotiation error.

   Servers MAY complete the handshake even if the Version Information is
   missing.  Clients MUST NOT complete the handshake if they are
   reacting to a Version Negotiation packet and the Version Information
   is missing, but MAY do so otherwise.

   If a client receives Version Information where the server's Chosen
   Version was not sent by the client as part of its Available Versions,
   the client MUST close the connection with a version negotiation
   error.  If a client has reacted to a Version Negotiation packet and
   the server's Version Information was missing, the client MUST close
   the connection with a version negotiation error.

   If the client received and acted on a Version Negotiation packet, the
   client MUST validate the server's Available Versions field.  The
   Available Versions field is validated by confirming that the client
   would have attempted the same version with knowledge of the versions
   the server supports.  That is, the client would have selected the
   same version if it received a Version Negotiation packet that listed
   the versions in the server's Available Versions field, plus the
   Negotiated Version.  If the client would have selected a different
   version, the client MUST close the connection with a version
   negotiation error.  In particular, if the client reacted to a Version
   Negotiation packet and the server's Available Versions field is
   empty, the client MUST close the connection with a version
   negotiation error.  These connection closures prevent an attacker
   from being able to use forged Version Negotiation packets to force a
   version downgrade.

   As an example, let's assume a client supports hypothetical QUIC
   versions 10, 12, and 14 with a preference for higher versions.  The
   client initiates a connection attempt with version 12.  Let's explore
   two independent example scenarios:

   *  In the first scenario, the server supports versions 10, 13, and
      14, but only 13 and 14 are Fully Deployed (see Section 5).  The
      server sends a Version Negotiation packet with versions 10, 13,
      and 14.  This triggers an incompatible version negotiation, and
      the client initiates a new connection with version 14.  Then, the
      server's Available Versions field contains 13 and 14.  In that
      scenario, the client would have also picked 14 if it had received
      a Version Negotiation packet with versions 13 and 14; therefore,
      the handshake succeeds using Negotiated Version 14.

   *  In the second scenario, the server supports versions 10, 13, and
      14, and they are all Fully Deployed.  However, the attacker forges
      a Version Negotiation packet with versions 10 and 13.  This
      triggers an incompatible version negotiation, and the client
      initiates a new connection with version 10.  Then, the server's
      Available Versions field contains 10, 13, and 14.  In that
      scenario, the client would have picked 14 instead of 10 if it had
      received a Version Negotiation packet with versions 10, 13, and
      14; therefore, the client aborts the handshake with a version
      negotiation error.

   This validation of Available Versions is not sufficient to prevent
   downgrade.  Downgrade prevention also depends on the client ignoring
   Version Negotiation packets that contain the Original Version (see
   Section 2.1).

   After the process of version negotiation described in this document
   completes, the version in use for the connection is the version that
   the server sent in the Chosen Version field of its Version
   Information.  That remains true even if other versions were used in
   the Version field of long headers at any point in the lifetime of the
   connection.  In particular, since the client can be made aware of the
   Negotiated Version by the QUIC long header version during compatible
   version negotiation (see Section 2.3), clients MUST validate that the
   server's Chosen Version is equal to the Negotiated Version; if they
   do not match, the client MUST close the connection with a version
   negotiation error.  This prevents an attacker's ability to influence
   version negotiation by forging the long header Version field.
-/
/-- RFC 9368 sections 4 and 8: the endpoint may finish version validation
only if none of the concrete required errors applies. Missing information
without incompatible negotiation is permitted by section 4. -/
def VersionInformationAcceptAllowed (c : VersionInformationCtx) (parameter : Option Bytes) : Prop :=
  ∀ e, ¬ VersionInformationViolation c parameter e

/- RFC 9368 §4, verbatim:

   Both endpoints MUST parse their peer's Version Information during the
   handshake.  If that leads to a parsing failure (for example, if it is
   too short or if its length is not divisible by four), then the
   endpoint MUST close the connection; if the connection was using QUIC
   version 1, that connection closure MUST use a transport error of type
   TRANSPORT_PARAMETER_ERROR.  If an endpoint receives a Chosen Version
   equal to zero, or any Available Version equal to zero, it MUST treat
   it as a parsing failure.  If a server receives Version Information
   where the Chosen Version is not included in Available Versions, it
   MUST treat it as a parsing failure.
-/
/-- RFC 9369 section 4 and RFC 9368 sections 3, 4 and 8: a complete
authenticated exchange boundary. The client offer used by receive checks
is extracted from the actual client parameter, and both endpoints' send
obligations are checked. RFC 9368 section 4: "Both endpoints MUST parse
their peer's Version Information during the handshake", so the client
validates the server's parameter whether or not it sent one itself or acted
on Version Negotiation; a missing server parameter is an error only after
Version Negotiation (`VersionInformationViolation.missingAfterVn`). No
separate "validation succeeded" input is accepted. The TLS layer must supply
the authenticated parameter payloads. -/
def VersionInformationExchangeOk (c : VersionInformationCtx)
    (clientSupportsV2 serverSupportsV2 : Bool) (fullyDeployed : List Version)
    (clientParameter serverParameter : Option Bytes) : Prop :=
  VersionSelectionOk c ∧
  (clientSupportsV2 = true ↔ c.supported .v2) ∧
  (c.negotiated = .v2 ∨ .v2 ∈ fullyDeployed → serverSupportsV2 = true) ∧
  VersionInformationSendOk .client clientSupportsV2 c.firstFlight c.negotiated [] clientParameter ∧
  VersionInformationSendOk .server serverSupportsV2 c.firstFlight c.negotiated fullyDeployed serverParameter ∧
  (match clientParameter with
   | none => c.clientAvailable = []
   | some payload => ∃ info, VersionInformationParsed .client info payload ∧
       c.clientAvailable = info.available) ∧
  (∀ v : Version, v.wire ∈ c.clientAvailable → c.supported v) ∧
  (c.negotiated ≠ c.firstFlight → c.negotiated.wire ∈ c.clientAvailable) ∧
  VersionInformationAcceptAllowed { c with role := .server } clientParameter ∧
  VersionInformationAcceptAllowed { c with role := .client } serverParameter
example : VnMustDiscard False .v1 (fun _ => True) [0]
    (.versionNegotiation 0 [] [1] [Version.v2.wire]) := by
  exact .inr (.inr (.inr (.inr (by decide))))

/- RFC 8999 §6, verbatim:

   After the Source Connection ID field, the Version Negotiation packet
   contains a list of Supported Version fields, each identifying a
   version that the endpoint sending the packet supports.  A Version
   Negotiation packet contains no other fields.  An endpoint MUST ignore
   a packet that contains no Supported Version fields or contains a
   truncated Supported Version value.
-/
/-- RFC 8999 section 6: a Version Negotiation packet with no Supported
Version field is ignored, whatever else holds: a client that supports one
version may not abandon its attempt on it. -/
theorem vn_without_versions_discarded {role : Role} {processedAny : Prop}
    {selected : Version} {supported : Version → Prop} {dcidMatches : Bytes → Prop}
    {firstDcid wire : Bytes}
    {outcome : VnOutcome}
    (empty : ∀ p, VnDecode wire p → ∃ unused dcid scid, p = .versionNegotiation unused dcid scid [])
    (allowed : VnRecvAllowed role processedAny selected supported dcidMatches
      firstDcid wire outcome) :
    outcome = .discard := by
  cases outcome with
  | discard => rfl
  | abandon =>
      obtain ⟨_, p, reading, keep, _⟩ := allowed
      obtain ⟨_, _, _, rfl⟩ := empty p reading
      exact absurd (.inl rfl) keep
  | negotiate =>
      obtain ⟨_, p, reading, keep, _⟩ := allowed
      obtain ⟨_, _, _, rfl⟩ := empty p reading
      exact absurd (.inl rfl) keep

#print axioms vn_without_versions_discarded

/-- RFC 9000 6.2: "A client that supports only this version of QUIC MUST
abandon the current connection attempt if it receives a Version Negotiation
packet, with the following two exceptions": a client whose only supported
version is the one it selected, receiving a Version Negotiation packet it
may not discard, can only abandon. -/
theorem vn_single_version_abandons {processedAny : Prop} {selected : Version}
    {dcidMatches : Bytes → Prop} {firstDcid wire : Bytes} {outcome : VnOutcome}
    (allowed : VnRecvAllowed .client processedAny selected (fun v => v = selected) dcidMatches
      firstDcid wire outcome)
    (decodes : ∃ p, VnDecode wire p)
    (kept : ∀ p, VnDecode wire p → ¬ VnMustDiscard processedAny selected dcidMatches firstDcid p) :
    outcome = .abandon := by
  have unlisted : ∀ p, ¬ VnMustDiscard processedAny selected dcidMatches firstDcid p →
      ¬ VnListsSupported (fun v => v = selected) p := by
    intro p keep listed
    cases p with
    | versionNegotiation unused dcid scid versions =>
      obtain ⟨v, rfl, m⟩ := listed
      exact keep (.inr (.inr (.inl m)))
    | _ => exact listed
  cases outcome with
  | abandon => rfl
  | discard =>
    rcases allowed with server | nodec | ⟨p, reading, must⟩
    · cases server
    · exfalso
      exact nodec decodes
    · exact absurd must (kept p reading)
  | negotiate =>
    obtain ⟨_, p, _, keep, listed⟩ := allowed
    exact absurd listed (unlisted p keep)

#print axioms vn_single_version_abandons

/- RFC 9000 §17.2, verbatim:

   Long Header Packet {
     Header Form (1) = 1,
     Fixed Bit (1) = 1,
     Long Packet Type (2),
     Type-Specific Bits (4),
     Version (32),
     Destination Connection ID Length (8),
     Destination Connection ID (0..160),
     Source Connection ID Length (8),
     Source Connection ID (0..160),
     Type-Specific Payload (..),
   }

   Long Packet Type:  The next two bits (those with a mask of 0x30) of
      byte 0 contain a packet type.  Packet types are listed in Table 5.
-/
/- RFC 9000 §17.3.1, verbatim:

   1-RTT Packet {
     Header Form (1) = 0,
     Fixed Bit (1) = 1,
     Spin Bit (1),
     Reserved Bits (2),
     Key Phase (1),
     Packet Number Length (2),
     Destination Connection ID (0..160),
     Packet Number (8..32),
     Packet Payload (8..),
   }

   Header Form:  The most significant bit (0x80) of byte 0 is set to 0
      for the short header.
-/
/-- The packet type the protected bytes `wire` show before any key is used:
a long header's type, or 1-RTT for a short header (17.2, 17.3.1). -/
def WirePacketType (wire : Bytes) (pt : PacketType) : Prop :=
  (¬ IsLong wire ∧ pt = .oneRtt) ∨
  ∃ v, (longTypeOf? wire = some (v, .initial) ∧ pt = .initial) ∨
    (longTypeOf? wire = some (v, .zeroRtt) ∧ pt = .zeroRtt) ∨
    (longTypeOf? wire = some (v, .handshake) ∧ pt = .handshake)

/-! ## Side channels (RFC 9001 6.3 and 9.5; RFC 9000 10.3.1)

The relations above say which results a packet may have. These rules say
what an observer may learn from how the result is computed. A Lean function
has no running time, so the implementation supplies what an observer of it
can measure (its duration, the memory it reads) as a function, and the rule
is that this measure does not depend on the secret. -/

/- RFC 9001 §9.5, verbatim:

   An attacker could guess values for packet numbers or Key Phase and
   have an endpoint confirm guesses through timing side channels.
   Similarly, guesses for the packet number length can be tried and
   exposed.  If the recipient of a packet discards packets with
   duplicate packet numbers without attempting to remove packet
   protection, they could reveal through timing side channels that the
   packet number matches a received packet.  For authentication to be
   free from side channels, the entire process of header protection
   removal, packet number recovery, and packet protection removal MUST
   be applied together without timing and other side channels.

   For the sending of packets, construction and protection of packet
   payloads and packet numbers MUST be free from side channels that
   would reveal the packet number or its encoded size.

   During a key update, the time taken to generate new keys could reveal
   through timing side channels that a key update has occurred.
   Alternatively, where an attacker injects packets, this side channel
   could reveal the value of the Key Phase on injected packets.  After
   receiving a key update, an endpoint SHOULD generate and save the next
   set of receive packet protection keys, as described in Section 6.3.
   By generating new keys before a key update is received, receipt of
   packets will not create timing signals that leak the value of the Key
   Phase.

   This depends on not doing this key generation during packet
   processing, and it can require that endpoints maintain three sets of
   packet protection keys for receiving: for the previous key phase, for
   the current key phase, and for the next key phase.  Endpoints can
   instead choose to defer generation of the next receive packet
   protection keys until they discard old keys so that only two sets of
   receive keys need to be retained at any point in time.
-/
/-- What an observer can measure of the packet protection code, besides the
packets on the wire. `opening rc wire`: of the receive path on the protected
packet `wire` (header protection removal, packet number recovery, packet
protection removal, RFC 9001 9.5). `sealing pt full pnLen plain`: of building
and protecting a packet of type `pt` with packet number `full`, encoded in
`pnLen` bytes, and plaintext payload `plain`. `tokenCompare stored tail`: of
comparing a datagram's last 16 bytes with a stored stateless reset token
(RFC 9000 10.3.1). -/
structure ProtectionCost where
  opening : RecvConn → Bytes → Nat
  sealing : PacketType → Nat → Nat → Bytes → Nat
  tokenCompare : Bytes → Bytes → Nat

/- RFC 9001 §9.5, verbatim:

   An attacker could guess values for packet numbers or Key Phase and
   have an endpoint confirm guesses through timing side channels.
   Similarly, guesses for the packet number length can be tried and
   exposed.  If the recipient of a packet discards packets with
   duplicate packet numbers without attempting to remove packet
   protection, they could reveal through timing side channels that the
   packet number matches a received packet.  For authentication to be
   free from side channels, the entire process of header protection
   removal, packet number recovery, and packet protection removal MUST
   be applied together without timing and other side channels.

   For the sending of packets, construction and protection of packet
   payloads and packet numbers MUST be free from side channels that
   would reveal the packet number or its encoded size.

   During a key update, the time taken to generate new keys could reveal
   through timing side channels that a key update has occurred.
   Alternatively, where an attacker injects packets, this side channel
   could reveal the value of the Key Phase on injected packets.  After
   receiving a key update, an endpoint SHOULD generate and save the next
   set of receive packet protection keys, as described in Section 6.3.
   By generating new keys before a key update is received, receipt of
   packets will not create timing signals that leak the value of the Key
   Phase.

   This depends on not doing this key generation during packet
   processing, and it can require that endpoints maintain three sets of
   packet protection keys for receiving: for the previous key phase, for
   the current key phase, and for the next key phase.  Endpoints can
   instead choose to defer generation of the next receive packet
   protection keys until they discard old keys so that only two sets of
   receive keys need to be retained at any point in time.
-/
/-- The packet `wire` is not discarded on its header and no key the receiver
may try opens it: it fails in header protection removal, packet number
recovery or packet protection removal. -/
def OpeningFails (rc : RecvConn) (gcm : AesGcm128) (P : HpPrims) (suite : Aead)
    (hpKey : HpKeys) (aead : AeadOpen) (wire : Bytes) : Prop :=
  ¬ MustDiscardHeader rc gcm wire ∧
  ¬ ∃ p pt full gen plain, Decoded rc P suite hpKey aead wire p pt full gen (some plain)

/- RFC 9001 §9.5, verbatim:

   An attacker could guess values for packet numbers or Key Phase and
   have an endpoint confirm guesses through timing side channels.
   Similarly, guesses for the packet number length can be tried and
   exposed.  If the recipient of a packet discards packets with
   duplicate packet numbers without attempting to remove packet
   protection, they could reveal through timing side channels that the
   packet number matches a received packet.  For authentication to be
   free from side channels, the entire process of header protection
   removal, packet number recovery, and packet protection removal MUST
   be applied together without timing and other side channels.
-/
/- RFC 9001 §6.3, verbatim:

   Endpoints responding to an apparent key update MUST NOT generate a
   timing side-channel signal that might indicate that the Key Phase bit
   was invalid (see Section 9.5).  Endpoints can use randomized packet
   protection keys in place of discarded keys when key updates are not
   yet permitted.  Using randomized keys ensures that attempting to
   remove packet protection does not result in timing variations, and
   results in packets with an invalid Key Phase bit being rejected.
-/
/- RFC 9001 §9.5, verbatim:

   For the sending of packets, construction and protection of packet
   payloads and packet numbers MUST be free from side channels that
   would reveal the packet number or its encoded size.
-/
/- RFC 9000 §10.3.1, verbatim:

   When comparing a datagram to stateless reset token values, endpoints
   MUST perform the comparison without leaking information about the
   value of the token.  For example, performing this comparison in
   constant time protects the value of individual stateless reset tokens
   from information leakage through timing side channels.  Another
   approach would be to store and compare the transformed values of
   stateless reset tokens instead of the raw token values, where the
   transformation is defined as a cryptographically secure pseudorandom
   function using a secret key (e.g., block cipher, Hashed Message
   Authentication Code (HMAC) [RFC2104]).  An endpoint is not expected
   to protect information about whether a packet was successfully
   decrypted or the number of valid stateless reset tokens.
-/
/-- RFC 9001 9.5: "For authentication to be free from side channels, the
entire process of header protection removal, packet number recovery, and
packet protection removal MUST be applied together without timing and other
side channels."

RFC 9001 6.3: "Endpoints responding to an apparent key
update MUST NOT generate a timing side-channel signal that might indicate
that the Key Phase bit was invalid". Two packets of one length and one type
(`WirePacketType`, read from unprotected bits) that both fail to open cost
the same, whichever stage failed, whatever packet number or Key Phase bit
header protection removal gave, and whichever keys were tried.

RFC 9001 9.5: "For the sending of packets, construction and protection of
packet payloads and packet numbers MUST be free from side channels that
would reveal the packet number or its encoded size." Sealing two packets of
one type whose packet number field and payload together have one length
costs the same, whatever the packet numbers and their encoded sizes.

RFC 9000 10.3.1: "When comparing a datagram to stateless reset token values,
endpoints MUST perform the comparison without leaking information about the
value of the token." Comparing a datagram tail costs
the same against any two stored tokens of one length. -/
def SideChannelFree (cost : ProtectionCost) (gcm : AesGcm128) (P : HpPrims) (suite : Aead)
    (hpKey : HpKeys) (aead : AeadOpen) : Prop :=
  (∀ rc first second pt, first.length = second.length →
    WirePacketType first pt → WirePacketType second pt →
    OpeningFails rc gcm P suite hpKey aead first →
    OpeningFails rc gcm P suite hpKey aead second →
    cost.opening rc first = cost.opening rc second) ∧
  (∀ pt firstPn firstLen firstPlain secondPn secondLen secondPlain,
    firstLen + firstPlain.length = secondLen + secondPlain.length →
    cost.sealing pt firstPn firstLen firstPlain = cost.sealing pt secondPn secondLen secondPlain) ∧
  (∀ stored other tail, stored.length = other.length →
    cost.tokenCompare stored tail = cost.tokenCompare other tail)

/- RFC 9001 §6.3, verbatim:

   Endpoints responding to an apparent key update MUST NOT generate a
   timing side-channel signal that might indicate that the Key Phase bit
   was invalid (see Section 9.5).  Endpoints can use randomized packet
   protection keys in place of discarded keys when key updates are not
   yet permitted.  Using randomized keys ensures that attempting to
   remove packet protection does not result in timing variations, and
   results in packets with an invalid Key Phase bit being rejected.
-/
/-- RFC 9001 6.3: under `SideChannelFree`, a 1-RTT packet that fails with
the current Key Phase bit and one that fails with the other bit cost the
same to reject, so the cost does not say whether the bit was valid. -/
theorem key_phase_cost_same {cost : ProtectionCost} {gcm : AesGcm128} {P : HpPrims}
    {suite : Aead} {hpKey : HpKeys} {aead : AeadOpen}
    (free : SideChannelFree cost gcm P suite hpKey aead)
    {rc : RecvConn} {current other : Bytes} (length : current.length = other.length)
    (short : ¬ IsLong current) (shortOther : ¬ IsLong other)
    (fails : OpeningFails rc gcm P suite hpKey aead current)
    (failsOther : OpeningFails rc gcm P suite hpKey aead other) :
    cost.opening rc current = cost.opening rc other :=
  free.1 rc current other .oneRtt length (.inl ⟨short, rfl⟩) (.inl ⟨shortOther, rfl⟩) fails failsOther

#print axioms key_phase_cost_same

/-! ## 0-RTT and remembered transport parameters (RFC 9000 7.4.1) -/

/- RFC 9000 §7.4.1, verbatim:

   A client that attempts to send 0-RTT data MUST remember all other
   transport parameters used by the server that it is able to process.
   The server can remember these transport parameters or can store an
   integrity-protected copy of the values in the ticket and recover the
   information when accepting 0-RTT data.  A server uses the transport
   parameters in determining whether to accept 0-RTT data.

   When sending frames in 0-RTT packets, a client MUST only use
   remembered transport parameters; importantly, it MUST NOT use updated
   values that it learns from the server's updated transport parameters
   or from frames received in 1-RTT packets.  Updated values of
   transport parameters from the handshake apply only to 1-RTT packets.
   For instance, flow control limits from remembered transport
   parameters apply to all 0-RTT packets even if those values are
   increased by the handshake or by frames sent in 1-RTT packets.  A
   server MAY treat the use of updated transport parameters in 0-RTT as
   a connection error of type PROTOCOL_VIOLATION.
-/
/-- 7.4.1: "When sending frames in 0-RTT packets, a client MUST only use
remembered transport parameters; importantly, it MUST NOT use updated values
that it learns from the server's updated transport parameters or from frames
received in 1-RTT packets." The limits the frames of a 0-RTT packet are
checked against (`FrameSendOk`) are exactly the remembered ones: not raised
by the new handshake's parameters or by MAX_DATA, MAX_STREAM_DATA or
MAX_STREAMS frames. `remembered` is what the client stored with the session
ticket ("A client that attempts to send 0-RTT data MUST remember all other
transport parameters used by the server that it is able to process"). -/
def ZeroRttSendCtxOk (remembered : ZeroRttLimits) (c : SendCtx) : Prop :=
  c.pt = .zeroRtt →
    c.role = .client ∧
    c.peerMaxData = remembered.initialMaxData ∧
    (∀ s, c.peerMaxStreamData s = remembered.streamData s) ∧
    (∀ d, c.peerStreamLimit d = remembered.streams d) ∧
    c.peerActiveCidLimit = remembered.activeConnectionIdLimit

/- RFC 9000 §7.4.1, verbatim:

   If 0-RTT data is accepted by the server, the server MUST NOT reduce
   any limits or alter any values that might be violated by the client
   with its 0-RTT data.  In particular, a server that accepts 0-RTT data
   MUST NOT set values for the following parameters (Section 18.2) that
   are smaller than the remembered values of the parameters.
-/
/-- 7.4.1: "If 0-RTT data is accepted by the server, the server MUST NOT
reduce any limits or alter any values that might be violated by the client
with its 0-RTT data. In particular, a server that accepts 0-RTT data MUST NOT
set values for the following parameters (Section 18.2) that are smaller than
the remembered values of the parameters." `current` holds the values the
server sets in this handshake. -/
def ZeroRttLimitsKept (remembered current : ZeroRttLimits) : Prop :=
  remembered.activeConnectionIdLimit ≤ current.activeConnectionIdLimit ∧
  remembered.initialMaxData ≤ current.initialMaxData ∧
  remembered.initialMaxStreamDataBidiLocal ≤ current.initialMaxStreamDataBidiLocal ∧
  remembered.initialMaxStreamDataBidiRemote ≤ current.initialMaxStreamDataBidiRemote ∧
  remembered.initialMaxStreamDataUni ≤ current.initialMaxStreamDataUni ∧
  remembered.initialMaxStreamsBidi ≤ current.initialMaxStreamsBidi ∧
  remembered.initialMaxStreamsUni ≤ current.initialMaxStreamsUni

/- RFC 9000 §7.4.1, verbatim:

   A server MUST reject 0-RTT data if the restored values for transport
   parameters cannot be supported.
-/
/-- 7.4.1: whether a server may accept 0-RTT. "A server MUST reject 0-RTT
data if the restored values for transport parameters cannot be supported":
it accepts only when it recovered the remembered values (`restored`; none
when it kept or recovered nothing) and keeps every limit. -/
def ZeroRttAcceptOk (restored : Option ZeroRttLimits) (current : ZeroRttLimits)
    (accepted : Bool) : Prop :=
  accepted = true → ∃ remembered, restored = some remembered ∧ ZeroRttLimitsKept remembered current

/- RFC 9000 §7.4.1, verbatim:

   A client MUST NOT use remembered values for the following parameters:
   ack_delay_exponent, max_ack_delay, initial_source_connection_id,
   original_destination_connection_id, preferred_address,
   retry_source_connection_id, and stateless_reset_token.  The client
   MUST use the server's new values in the handshake instead; if the
   server does not provide new values, the default values are used.
-/
/-- 7.4.1: the transport parameters a client takes only from the handshake
in progress: "A client MUST NOT use remembered values for the following
parameters: ack_delay_exponent, max_ack_delay, initial_source_connection_id,
original_destination_connection_id, preferred_address,
retry_source_connection_id, and stateless_reset_token." Each is the value
the server sent, or none when it sent none. -/
structure HandshakeOnlyParameters where
  ackDelayExponent : Option Nat
  maxAckDelay : Option Nat
  initialSourceConnectionId : Option Bytes
  originalDestinationConnectionId : Option Bytes
  preferredAddress : Option Bytes
  retrySourceConnectionId : Option Bytes
  statelessResetToken : Option Bytes

/- RFC 9000 §7.4.1, verbatim:

   A client MUST NOT use remembered values for the following parameters:
   ack_delay_exponent, max_ack_delay, initial_source_connection_id,
   original_destination_connection_id, preferred_address,
   retry_source_connection_id, and stateless_reset_token.  The client
   MUST use the server's new values in the handshake instead; if the
   server does not provide new values, the default values are used.
-/
/-- 7.4.1: "The client MUST use the server's new values in the handshake
instead; if the server does not provide new values, the default values are
used." `used` is what the client applies in the new connection and `sent`
what the server's transport parameters of this handshake hold; no value from
an earlier connection is an input. 18.2: the default ack_delay_exponent is
3 and the default max_ack_delay is 25 milliseconds; the other five have no
default and are absent when not sent. -/
def HandshakeOnlyParametersOk (sent used : HandshakeOnlyParameters) : Prop :=
  used.ackDelayExponent = some (sent.ackDelayExponent.getD 3) ∧
  used.maxAckDelay = some (sent.maxAckDelay.getD 25) ∧
  used.initialSourceConnectionId = sent.initialSourceConnectionId ∧
  used.originalDestinationConnectionId = sent.originalDestinationConnectionId ∧
  used.preferredAddress = sent.preferredAddress ∧
  used.retrySourceConnectionId = sent.retrySourceConnectionId ∧
  used.statelessResetToken = sent.statelessResetToken

/-- 7.4.1: a server that raises a remembered limit keeps 0-RTT; one that
lowers any of them cannot accept it. -/
example :
    ZeroRttAcceptOk (some ⟨2, 100, 10, 10, 10, 4, 4⟩) ⟨2, 200, 10, 10, 10, 4, 4⟩ true ∧
    ¬ ZeroRttAcceptOk (some ⟨2, 100, 10, 10, 10, 4, 4⟩) ⟨2, 99, 10, 10, 10, 4, 4⟩ true ∧
    ¬ ZeroRttAcceptOk none ⟨2, 100, 10, 10, 10, 4, 4⟩ true := by
  refine ⟨fun _ => ⟨_, rfl, by simp [ZeroRttLimitsKept]⟩, ?_, ?_⟩
  · intro h
    obtain ⟨r, eq, kept⟩ := h rfl
    cases eq
    simp [ZeroRttLimitsKept] at kept
  · intro h
    obtain ⟨_, eq, _⟩ := h rfl
    cases eq

/-! ## Rules the RFCs state with SHOULD, SHOULD NOT or RECOMMENDED

The relations above give every MUST and the outcomes a MAY or SHOULD leaves
open. The definitions below state the sender-side SHOULD, SHOULD NOT and
RECOMMENDED sentences of the sections in scope, as the RFC writes them. An
endpoint that does not follow one is still within the MUST relations. -/

/- RFC 9000 §8.2.1, verbatim:

   An endpoint MAY send multiple PATH_CHALLENGE frames to guard against
   packet loss.  However, an endpoint SHOULD NOT send multiple
   PATH_CHALLENGE frames in a single packet.
-/
/-- 8.2.1: "An endpoint MAY send multiple PATH_CHALLENGE frames to guard
against packet loss. However, an endpoint SHOULD NOT send multiple
PATH_CHALLENGE frames in a single packet." -/
def OnePathChallenge (frames : List Frame) : Prop :=
  (frames.filter fun f => match f with | .pathChallenge _ => true | _ => false).length ≤ 1

/- RFC 9000 §8.2.1, verbatim:

   An endpoint SHOULD NOT probe a new path with packets containing a
   PATH_CHALLENGE frame more frequently than it would send an Initial
   packet.  This ensures that connection migration is no more load on a
   new path than establishing a new connection.
-/
/-- RFC 9000 8.2.1: "An endpoint SHOULD NOT probe a new path with packets containing
a PATH_CHALLENGE frame more frequently than it would send an Initial packet.
This ensures that connection migration is no more load on a new path than
establishing a new connection." `times` are the times this endpoint sent a
packet with a PATH_CHALLENGE frame on the path, oldest first, and
`initialGap i` is the time it would wait between its `i`-th and next
transmission of an Initial packet (RFC 9002 6.2: the probe timeout, doubled
at each expiry). -/
def PathProbeSpacingOk (initialGap : Nat → Nat) (times : List Nat) : Prop :=
  ∀ i earlier later, times[i]? = some earlier → times[i + 1]? = some later →
    earlier + initialGap i ≤ later

/- RFC 9000 §12.2, verbatim:

   Coalescing packets in order of increasing encryption levels (Initial,
   0-RTT, Handshake, 1-RTT; see Section 4.1.4 of [QUIC-TLS]) makes it
   more likely that the receiver will be able to process all the packets
   in a single pass.  A packet with a short header does not include a
   length, so it can only be the last packet included in a UDP datagram.
   An endpoint SHOULD include multiple frames in a single packet if they
   are to be sent at the same encryption level, instead of coalescing
   multiple packets at the same encryption level.
-/
/-- 12.2: "An endpoint SHOULD include multiple frames in a single packet if
they are to be sent at the same encryption level, instead of coalescing
multiple packets at the same encryption level": a datagram holds at most one
packet of each type. -/
def OnePacketPerLevel (pkts : List SentPacket) : Prop :=
  (pkts.filterMap fun p => p.hdr.packetType?).Nodup

/- RFC 9001 §4, verbatim:

   Because packets could be reordered on the wire, QUIC uses the packet
   type to indicate which keys were used to protect a given packet, as
   shown in Table 1.  When packets of different types need to be sent,
   endpoints SHOULD use coalesced packets to send them in the same UDP
   datagram.
-/
/-- RFC 9001 section 4: "When packets of different types need to be sent,
endpoints SHOULD use coalesced packets to send them in the same UDP
datagram." `flight` is the datagrams an endpoint sends on one path at one
time, in order, and `limit` the largest datagram it may send there. A
packet that starts the next datagram either could not follow the earlier
datagram's packets (they do not all carry a Length field, 12.2; it repeats
one of their types; its Destination Connection ID differs, 12.2) or does
not fit with them. -/
def CoalescesWhenPossible (limit : Nat) (flight : List (List SentPacket)) : Prop :=
  ∀ i earlier later first, flight[i]? = some earlier → flight[i + 1]? = some later →
    later.head? = some first →
    (∀ p ∈ earlier, match p.hdr with
      | .initial .. | .zeroRtt .. | .handshake .. => True
      | _ => False) →
    (∀ p ∈ earlier, p.hdr.packetType? ≠ first.hdr.packetType?) →
    (∀ p ∈ earlier, p.hdr.dcid = first.hdr.dcid) →
    limit < (earlier.map fun p => p.wire.length).sum + first.wire.length

/- RFC 9000 §10.3, verbatim:

   The resulting minimum size of 21 bytes does not guarantee that a
   Stateless Reset is difficult to distinguish from other packets if the
   recipient requires the use of a connection ID.  To achieve that end,
   the endpoint SHOULD ensure that all packets it sends are at least 22
   bytes longer than the minimum connection ID length that it requests
   the peer to include in its packets, adding PADDING frames as
   necessary.  This ensures that any Stateless Reset sent by the peer is
   indistinguishable from a valid packet sent to the endpoint.  An
   endpoint that sends a Stateless Reset in response to a packet that is
   43 bytes or shorter SHOULD send a Stateless Reset that is one byte
   shorter than the packet it responds to.
-/
/-- 10.3: "the endpoint SHOULD ensure that all packets it sends are at least
22 bytes longer than the minimum connection ID length that it requests the
peer to include in its packets, adding PADDING frames as necessary. This
ensures that any Stateless Reset sent by the peer is indistinguishable from
a valid packet sent to the endpoint." `minCidLen` is the length of the
shortest connection ID this endpoint has issued and the peer has not
retired. -/
def ResetCoverSizeOk (minCidLen : Nat) (wire : Bytes) : Prop := minCidLen + 22 ≤ wire.length

/- RFC 9000 §10.3, verbatim:

   The resulting minimum size of 21 bytes does not guarantee that a
   Stateless Reset is difficult to distinguish from other packets if the
   recipient requires the use of a connection ID.  To achieve that end,
   the endpoint SHOULD ensure that all packets it sends are at least 22
   bytes longer than the minimum connection ID length that it requests
   the peer to include in its packets, adding PADDING frames as
   necessary.  This ensures that any Stateless Reset sent by the peer is
   indistinguishable from a valid packet sent to the endpoint.  An
   endpoint that sends a Stateless Reset in response to a packet that is
   43 bytes or shorter SHOULD send a Stateless Reset that is one byte
   shorter than the packet it responds to.
-/
/-- 10.3: "An endpoint that sends a Stateless Reset in response to a packet
that is 43 bytes or shorter SHOULD send a Stateless Reset that is one byte
shorter than the packet it responds to." -/
def StatelessResetShortTriggerOk (trigger dg : Bytes) : Prop :=
  trigger.length ≤ 43 → dg.length + 1 = trigger.length

/- RFC 9000 §10.3, verbatim:

   The resulting minimum size of 21 bytes does not guarantee that a
   Stateless Reset is difficult to distinguish from other packets if the
   recipient requires the use of a connection ID.  To achieve that end,
   the endpoint SHOULD ensure that all packets it sends are at least 22
   bytes longer than the minimum connection ID length that it requests
   the peer to include in its packets, adding PADDING frames as
   necessary.  This ensures that any Stateless Reset sent by the peer is
   indistinguishable from a valid packet sent to the endpoint.  An
   endpoint that sends a Stateless Reset in response to a packet that is
   43 bytes or shorter SHOULD send a Stateless Reset that is one byte
   shorter than the packet it responds to.
-/
/-- 10.3: a Stateless Reset that also follows the size recommendation. A
trigger of 21 bytes or fewer then gets no Stateless Reset: the reset would
be shorter than the 21 bytes `StatelessResetEnc` needs. -/
def StatelessResetSendRecommended (unassociated loopState : Prop) (trigger token dg : Bytes) : Prop :=
  StatelessResetSendOk unassociated loopState trigger token dg ∧
  StatelessResetShortTriggerOk trigger dg

/- RFC 9000 §10.3, verbatim:

   The resulting minimum size of 21 bytes does not guarantee that a
   Stateless Reset is difficult to distinguish from other packets if the
   recipient requires the use of a connection ID.  To achieve that end,
   the endpoint SHOULD ensure that all packets it sends are at least 22
   bytes longer than the minimum connection ID length that it requests
   the peer to include in its packets, adding PADDING frames as
   necessary.  This ensures that any Stateless Reset sent by the peer is
   indistinguishable from a valid packet sent to the endpoint.  An
   endpoint that sends a Stateless Reset in response to a packet that is
   43 bytes or shorter SHOULD send a Stateless Reset that is one byte
   shorter than the packet it responds to.

   Endpoints MUST discard packets that are too small to be valid QUIC
   packets.  To give an example, with the set of AEAD functions defined
   in [QUIC-TLS], short header packets that are smaller than 21 bytes
   are never valid.
-/
theorem short_trigger_gets_no_reset {unassociated loopState : Prop} {trigger token dg : Bytes}
    (short : trigger.length ≤ 21)
    (sent : StatelessResetSendRecommended unassociated loopState trigger token dg) : False := by
  obtain ⟨⟨_, ⟨_, least, _⟩, _⟩, size⟩ := sent
  have := size (by omega)
  omega

#print axioms short_trigger_gets_no_reset

/- RFC 9000 §5.1.2, verbatim:

   Endpoints SHOULD NOT issue updates of the Retire Prior To field
   before receiving RETIRE_CONNECTION_ID frames that retire all
   connection IDs indicated by the previous Retire Prior To value.
-/
/-- 5.1.2: "Endpoints SHOULD NOT issue updates of the Retire Prior To field
before receiving RETIRE_CONNECTION_ID frames that retire all connection IDs
indicated by the previous Retire Prior To value." `retiredByPeer seq`: a
RETIRE_CONNECTION_ID frame for sequence number `seq` was received. -/
def RetirePriorToUpdateOk (ss : SendState) (retiredByPeer : Nat → Prop) : Frame → Prop
  | .newConnectionId _ rpt _ _ =>
      ss.rptSent < rpt → ∀ p ∈ ss.cidsIssued, p.1 < ss.rptSent → retiredByPeer p.1
  | _ => True

/- RFC 9000 §3.5, verbatim:

   If an application is no longer interested in the data it is receiving
   on a stream, it can abort reading the stream and specify an
   application error code.

   If the stream is in the "Recv" or "Size Known" state, the transport
   SHOULD signal this by sending a STOP_SENDING frame to prompt closure
   of the stream in the opposite direction.  This typically indicates
   that the receiving application is no longer reading data it receives
   from the stream, but it is not a guarantee that incoming data will be
   ignored.
-/
/-- 3.5: "If an application is no longer interested in the data it is
receiving on a stream, it can abort reading the stream and specify an
application error code. If the stream is in the "Recv" or "Size Known"
state, the transport SHOULD signal this by sending a STOP_SENDING frame to
prompt closure of the stream in the opposite direction." The frame owed
when the application aborts reading stream `s` with `code`. -/
def AbortReadingDue (c : SendCtx) (s code : Nat) (f : Frame) : Prop :=
  (c.recvPhase s = .recv ∨ c.recvPhase s = .sizeKnown) ∧ f = .stopSending s code

/- RFC 9000 §17.2.3, verbatim:

   After a client receives a Retry packet, 0-RTT packets are likely to
   have been lost or discarded by the server.  A client SHOULD attempt
   to resend data in 0-RTT packets after it sends a new Initial packet.
   New packet numbers MUST be used for any new packets that are sent; as
   described in Section 17.2.5.3, reusing packet numbers could
   compromise packet protection.
-/
/-- 17.2.3: "A client SHOULD attempt to resend data in 0-RTT packets after
it sends a new Initial packet. New packet numbers MUST be used for any new
packets that are sent" (the second sentence is `PnSequenceOk`). `sentBefore`
and `sentAfter` are the stream bytes the client's 0-RTT packets carried
before and after the new Initial, by stream and offset: every byte sent
before is sent again, unchanged. -/
def ZeroRttResent (sentBefore sentAfter : Nat → Nat → Option UInt8) : Prop :=
  ∀ s offset b, sentBefore s offset = some b → sentAfter s offset = some b

/- RFC 9001 §4.1.4, verbatim:

   However, a TLS implementation could perform some of its processing
   asynchronously.  In particular, the process of validating a
   certificate can take some time.  While waiting for TLS processing to
   complete, an endpoint SHOULD buffer received packets if they might be
   processed using keys that are not yet available.  These packets can
   be processed once keys are provided by TLS.  An endpoint SHOULD
   continue to respond to packets that can be processed during this
   time.
-/
/-- RFC 9001 4.1.4: "While waiting for TLS processing to complete, an
endpoint SHOULD buffer received packets if they might be processed using
keys that are not yet available. These packets can be processed once keys
are provided by TLS." `keysComing pt`: TLS has not yet provided the receive
keys of packet type `pt` and can still provide them (they are neither held
nor discarded). A packet of such a type that may be buffered
(`RecvOutcomeExact`) is buffered, not dropped. -/
def BufferWhileKeysComing (rc : RecvConn) (gcm : AesGcm128) (P : HpPrims) (suite : Aead)
    (hpKey : HpKeys) (aead : AeadOpen) (st : RecvState) (dcidSeq : Option Nat)
    (keysComing : PacketType → Prop) (wire : Bytes) (o : Outcome) : Prop :=
  RecvOutcomeExact rc gcm P suite hpKey aead st dcidSeq wire .buffer →
  (∃ pt, WirePacketType wire pt ∧ keysComing pt) → o = .buffer

end QuicSpec
