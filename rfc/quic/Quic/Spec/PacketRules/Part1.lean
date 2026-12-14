import Quic.Spec.PathValidation

section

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

end QuicSpec

end
