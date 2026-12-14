import Http3.Spec.colState.Part2

section

namespace Http3Spec

/- RFC 9114 §6.1, verbatim:

   All client-initiated bidirectional streams are used for HTTP requests
   and responses.  A bidirectional stream ensures that the response can
   be readily correlated with the request.  These streams are referred
   to as request streams.

   This means that the client's first request occurs on QUIC stream 0,
   with subsequent requests on streams 4, 8, and so on.  In order to
   permit these streams to open, an HTTP/3 server SHOULD configure non-
   zero minimum values for the number of permitted streams and the
   initial stream flow-control window.  So as to not unnecessarily limit
   parallelism, at least 100 request streams SHOULD be permitted at a
   time.

   HTTP/3 does not use server-initiated bidirectional streams, though an
   extension could define a use for these streams.  Clients MUST treat
   receipt of a server-initiated bidirectional stream as a connection
   error of type H3_STREAM_CREATION_ERROR unless such an extension has
   been negotiated.
-/

/-- The state of a request stream a client has just opened: it reads a response (§6.1). -/
def StreamState.newRequest : StreamState := .response {}

/- RFC 9114 §6.2, verbatim:

   Each endpoint needs to create at least one unidirectional stream for
   the HTTP control stream.  QPACK requires two additional
   unidirectional streams, and other extensions might require further
   streams.  Therefore, the transport parameters sent by both clients
   and servers MUST allow the peer to create at least three
   unidirectional streams.  These transport parameters SHOULD also
   provide at least 1,024 bytes of flow-control credit to each
   unidirectional stream.

   Note that an endpoint is not required to grant additional credits to
   create more unidirectional streams if its peer consumes all the
   initial credits before creating the critical unidirectional streams.
   Endpoints SHOULD create the HTTP control stream as well as the
   unidirectional streams required by mandatory extensions (such as the
   QPACK encoder and decoder streams) first, and then create additional
   streams as allowed by their peer.

   If the stream header indicates a stream type that is not supported by
   the recipient, the remainder of the stream cannot be consumed as the
   semantics are unknown.  Recipients of unknown stream types MUST
   either abort reading of the stream or discard incoming data without
   further processing.  If reading is aborted, the recipient SHOULD use
   the H3_STREAM_CREATION_ERROR error code or a reserved error code
   (Section 8.1).  The recipient MUST NOT consider unknown stream types
   to be a connection error of any kind.

   As certain stream types can affect connection state, a recipient
   SHOULD NOT discard data from incoming unidirectional streams prior to
   reading the stream type.

   Implementations MAY send stream types before knowing whether the peer
   supports them.  However, stream types that could modify the state or
   semantics of existing protocol components, including QPACK or other
   extensions, MUST NOT be sent until the peer is known to support them.

   A sender can close or reset a unidirectional stream unless otherwise
   specified.  A receiver MUST tolerate unidirectional streams being
   closed or reset prior to the reception of the unidirectional stream
   header.
-/

/- RFC 9114 §6.2.2, verbatim:

   Server push is an optional feature introduced in HTTP/2 that allows a
   server to initiate a response before a request has been made.  See
   Section 4.6 for more details.

   A push stream is indicated by a stream type of 0x01, followed by the
   push ID of the promise that it fulfills, encoded as a variable-length
   integer.  The remaining data on this stream consists of HTTP/3
   frames, as defined in Section 7.2, and fulfills a promised server
   push by zero or more interim HTTP responses followed by a single
   final HTTP response, as defined in Section 4.1.  Server push and push
   IDs are described in Section 4.6.

   Only servers can push; if a server receives a client-initiated push
   stream, this MUST be treated as a connection error of type
   H3_STREAM_CREATION_ERROR.

   Push Stream Header {
     Stream Type (i) = 0x01,
     Push ID (i),
   }

                        Figure 2: Push Stream Header

   A client SHOULD NOT abort reading on a push stream prior to reading
   the push stream header, as this could lead to disagreement between
   client and server on which push IDs have already been consumed.

   Each push ID MUST only be used once in a push stream header.  If a
   client detects that a push stream header includes a push ID that was
   used in another push stream header, the client MUST treat this as a
   connection error of type H3_ID_ERROR.
-/

/- RFC 9114 §7.1, verbatim:

   All frames have the following format:

   HTTP/3 Frame Format {
     Type (i),
     Length (i),
     Frame Payload (..),
   }

                       Figure 3: HTTP/3 Frame Format

   A frame includes the following fields:

   Type:  A variable-length integer that identifies the frame type.

   Length:  A variable-length integer that describes the length in bytes
      of the Frame Payload.

   Frame Payload:  A payload, the semantics of which are determined by
      the Type field.

   Each frame's payload MUST contain exactly the fields identified in
   its description.  A frame payload that contains additional bytes
   after the identified fields or a frame payload that terminates before
   the end of the identified fields MUST be treated as a connection
   error of type H3_FRAME_ERROR.  In particular, redundant length
   encodings MUST be verified to be self-consistent; see Section 10.8.

   When a stream terminates cleanly, if the last frame on the stream was
   truncated, this MUST be treated as a connection error of type
   H3_FRAME_ERROR.  Streams that terminate abruptly may be reset at any
   point in a frame.
-/

/-- What a receiver sees on a stream.

The events of a stream come from its bytes: a peer-initiated unidirectional stream
starts with its type (`decodeVarint`, §6.2), a push stream then has its push ID
(`decodeVarint`, §6.2.2), and the rest is frames (`splitFrames`, §7.1). -/
inductive Event where
  /-- The local server passed request data to an application layer (§4.1.1). -/
  | processedRequest (streamId : Nat)
  /-- The peer opened a bidirectional stream with this stream ID (§6.1). -/
  | newBidi (streamId : Nat)
  /-- The peer opened a unidirectional stream (§6.2). -/
  | newUni
  /-- The stream type at the start of a unidirectional stream (§6.2). -/
  | streamType (type : Nat)
  /-- The push ID following stream type 0x01 (§6.2.2). -/
  | pushId (id : Nat)
  /-- A complete frame. `fields` is the field list QPACK decompressed from the
  frame's field section; it is read only for HEADERS and PUSH_PROMISE. -/
  | frame (r : RawFrame) (fields : FieldList)
  /-- Actual decoded QPACK fields, with their metadata and the receiver's
  optional recovery choice. Preparation and owner decisions are computed. -/
  | decodedFrame (r : RawFrame) (fields : List Qpack.FieldLine) (recover : Bool)
  /-- The peer ended the stream cleanly; `leftover` is what remained after the last
  complete frame (§7.1). -/
  | finish (leftover : Bytes)
  /-- The peer reset the stream with this error code (§8, RFC 9000 §2.4, §19.4). -/
  | reset (code : Nat)
  /-- The peer asked this endpoint to stop sending on the stream, with this error code
  (STOP_SENDING, RFC 9000 §19.5). -/
  | stopSending (code : Nat)
  /-- The sending part of this endpoint's own stream closed, cleanly or by reset,
  whatever the cause (RFC 9000 §3.1). -/
  | sendClosed
  /-- This endpoint reset the sending part of this stream with this error code
  (RESET_STREAM, RFC 9000 §19.4; RFC 9114 §4.1.1: "an implementation resets the
  sending parts of streams"). -/
  | localReset (code : Nat)
  /-- This endpoint aborted reading the receiving part of this stream with this error
  code (STOP_SENDING, RFC 9000 §19.5; RFC 9114 §4.1.1: "and aborts reading on the
  receiving parts of streams"). QPACK reads this as abandoning the stream (RFC 9204
  §2.2.2.2). -/
  | abortReading (code : Nat)
  /-- This endpoint sent a HEADERS frame on this request stream, with this
  decompressed field list: the client's request header (which gives the method its
  response answers) or the server's response (which completes CONNECT when 2xx,
  §4.4). -/
  | sentHeaders (fields : FieldList)
  /-- The peer closed the connection with this application error code
  (CONNECTION_CLOSE, RFC 9000 §19.19; §8). Delivered to any stream. -/
  | connClose (code : Nat)
  /-- This endpoint sent frame `f` on some stream; `fields` is the decompressed field
  list of a PUSH_PROMISE. It records the sender's side of the push ID and GOAWAY
  state that the receiving rules check (§5.2, §7.2.3, §7.2.5, §7.2.7). Delivered to
  any stream. -/
  | sent (f : Frame) (fields : FieldList)
  deriving Repr

/- RFC 9114 §6, verbatim:

   A QUIC stream provides reliable in-order delivery of bytes, but makes
   no guarantees about order of delivery with regard to bytes on other
   streams.  In version 1 of QUIC, the stream data containing HTTP
   frames is carried by QUIC STREAM frames, but this framing is
   invisible to the HTTP framing layer.  The transport layer buffers and
   orders received stream data, exposing a reliable byte stream to the
   application.  Although QUIC permits out-of-order delivery within a
   stream, HTTP/3 does not make use of this feature.

   QUIC streams can be either unidirectional, carrying data only from
   initiator to receiver, or bidirectional, carrying data in both
   directions.  Streams can be initiated by either the client or the
   server.  For more detail on QUIC streams, see Section 2 of
   [QUIC-TRANSPORT].

   When HTTP fields and data are sent over QUIC, the QUIC layer handles
   most of the stream management.  HTTP does not need to do any separate
   multiplexing when using QUIC: data sent over a QUIC stream always
   maps to a particular HTTP transaction or to the entire HTTP/3
   connection context.
-/

/- RFC 9114 §7, verbatim:

   HTTP frames are carried on QUIC streams, as described in Section 6.
   HTTP/3 defines three stream types: control stream, request stream,
   and push stream.  This section describes HTTP/3 frame formats and
   their permitted stream types; see Table 1 for an overview.  A
   comparison between HTTP/2 and HTTP/3 frames is provided in
   Appendix A.2.

   +==============+================+================+========+=========+
   | Frame        | Control Stream | Request        | Push   | Section |
   |              |                | Stream         | Stream |         |
   +==============+================+================+========+=========+
   | DATA         | No             | Yes            | Yes    | Section |
   |              |                |                |        | 7.2.1   |
   +--------------+----------------+----------------+--------+---------+
   | HEADERS      | No             | Yes            | Yes    | Section |
   |              |                |                |        | 7.2.2   |
   +--------------+----------------+----------------+--------+---------+
   | CANCEL_PUSH  | Yes            | No             | No     | Section |
   |              |                |                |        | 7.2.3   |
   +--------------+----------------+----------------+--------+---------+
   | SETTINGS     | Yes (1)        | No             | No     | Section |
   |              |                |                |        | 7.2.4   |
   +--------------+----------------+----------------+--------+---------+
   | PUSH_PROMISE | No             | Yes            | No     | Section |
   |              |                |                |        | 7.2.5   |
   +--------------+----------------+----------------+--------+---------+
   | GOAWAY       | Yes            | No             | No     | Section |
   |              |                |                |        | 7.2.6   |
   +--------------+----------------+----------------+--------+---------+
   | MAX_PUSH_ID  | Yes            | No             | No     | Section |
   |              |                |                |        | 7.2.7   |
   +--------------+----------------+----------------+--------+---------+
   | Reserved     | Yes            | Yes            | Yes    | Section |
   |              |                |                |        | 7.2.8   |
   +--------------+----------------+----------------+--------+---------+

              Table 1: HTTP/3 Frames and Stream Type Overview

   The SETTINGS frame can only occur as the first frame of a Control
   stream; this is indicated in Table 1 with a (1).  Specific guidance
   is provided in the relevant section.

   Note that, unlike QUIC frames, HTTP/3 frames can span multiple
   packets.
-/

/- RFC 9114 §8, verbatim:

   When a stream cannot be completed successfully, QUIC allows the
   application to abruptly terminate (reset) that stream and communicate
   a reason; see Section 2.4 of [QUIC-TRANSPORT].  This is referred to
   as a "stream error".  An HTTP/3 implementation can decide to close a
   QUIC stream and communicate the type of error.  Wire encodings of
   error codes are defined in Section 8.1.  Stream errors are distinct
   from HTTP status codes that indicate error conditions.  Stream errors
   indicate that the sender did not transfer or consume the full request
   or response, while HTTP status codes indicate the result of a request
   that was successfully received.

   If an entire connection needs to be terminated, QUIC similarly
   provides mechanisms to communicate a reason; see Section 5.3 of
   [QUIC-TRANSPORT].  This is referred to as a "connection error".
   Similar to stream errors, an HTTP/3 implementation can terminate a
   QUIC connection and communicate the reason using an error code from
   Section 8.1.

   Although the reasons for closing streams and connections are called
   "errors", these actions do not necessarily indicate a problem with
   the connection or either implementation.  For example, a stream can
   be reset if the requested resource is no longer needed.

   An endpoint MAY choose to treat a stream error as a connection error
   under certain circumstances, closing the entire connection in
   response to a condition on a single stream.  Implementations need to
   consider the impact on outstanding requests before making this
   choice.

   Because new error codes can be defined without negotiation (see
   Section 9), use of an error code in an unexpected context or receipt
   of an unknown error code MUST be treated as equivalent to
   H3_NO_ERROR.  However, closing a stream can have other effects
   regardless of the error code; for example, see Section 4.1.
-/

/-- What a receiver does with one event (§6, §7, §8). -/
inductive Outcome where
  /-- Process the event and continue (for an unknown stream type: discard its data). -/
  | ok
  /-- Close the connection with this error (§8). -/
  | connError (e : H3Error)
  /-- Reset or abort this stream with this error (§8). -/
  | streamError (e : H3Error)
  /-- A deferred error on the indicated push, whose promise can arrive on a different
  request stream (§4.6, §4.1.2, §8). -/
  | pushError (pushId : Nat) (e : H3Error)
  /-- Reset both the current stream and affected pushes without promoting their
  errors to a connection error (§8, §4.1.2). -/
  | streamErrors (current : Option H3Error) (pushes : List (Nat × H3Error))
  /-- Stop reading an unknown unidirectional stream with this wire code (§6.2). -/
  | abortReading (code : Nat)
  /-- Do not process the request or push this stream carries: pass none of its data to
  a higher layer (§4.1.1, "rejected"; §5.2). With `some n`, also cancel it now by
  aborting the stream with wire code n, whose choice `CanSendCode` governs (a server
  "SHOULD abort its response stream with the error code H3_REQUEST_REJECTED",
  §4.1.1); with `none`, leave the stream (a later cancel is advice only, §5.2:
  "SHOULD explicitly cancel"). The stream is then `.discarded`. -/
  | reject (code : Option Nat)
  deriving DecidableEq, Repr

/- RFC 9114 §6, verbatim:

   A QUIC stream provides reliable in-order delivery of bytes, but makes
   no guarantees about order of delivery with regard to bytes on other
   streams.  In version 1 of QUIC, the stream data containing HTTP
   frames is carried by QUIC STREAM frames, but this framing is
   invisible to the HTTP framing layer.  The transport layer buffers and
   orders received stream data, exposing a reliable byte stream to the
   application.  Although QUIC permits out-of-order delivery within a
   stream, HTTP/3 does not make use of this feature.

   QUIC streams can be either unidirectional, carrying data only from
   initiator to receiver, or bidirectional, carrying data in both
   directions.  Streams can be initiated by either the client or the
   server.  For more detail on QUIC streams, see Section 2 of
   [QUIC-TRANSPORT].

   When HTTP fields and data are sent over QUIC, the QUIC layer handles
   most of the stream management.  HTTP does not need to do any separate
   multiplexing when using QUIC: data sent over a QUIC stream always
   maps to a particular HTTP transaction or to the entire HTTP/3
   connection context.
-/

/- RFC 9114 §7, verbatim:

   HTTP frames are carried on QUIC streams, as described in Section 6.
   HTTP/3 defines three stream types: control stream, request stream,
   and push stream.  This section describes HTTP/3 frame formats and
   their permitted stream types; see Table 1 for an overview.  A
   comparison between HTTP/2 and HTTP/3 frames is provided in
   Appendix A.2.

   +==============+================+================+========+=========+
   | Frame        | Control Stream | Request        | Push   | Section |
   |              |                | Stream         | Stream |         |
   +==============+================+================+========+=========+
   | DATA         | No             | Yes            | Yes    | Section |
   |              |                |                |        | 7.2.1   |
   +--------------+----------------+----------------+--------+---------+
   | HEADERS      | No             | Yes            | Yes    | Section |
   |              |                |                |        | 7.2.2   |
   +--------------+----------------+----------------+--------+---------+
   | CANCEL_PUSH  | Yes            | No             | No     | Section |
   |              |                |                |        | 7.2.3   |
   +--------------+----------------+----------------+--------+---------+
   | SETTINGS     | Yes (1)        | No             | No     | Section |
   |              |                |                |        | 7.2.4   |
   +--------------+----------------+----------------+--------+---------+
   | PUSH_PROMISE | No             | Yes            | No     | Section |
   |              |                |                |        | 7.2.5   |
   +--------------+----------------+----------------+--------+---------+
   | GOAWAY       | Yes            | No             | No     | Section |
   |              |                |                |        | 7.2.6   |
   +--------------+----------------+----------------+--------+---------+
   | MAX_PUSH_ID  | Yes            | No             | No     | Section |
   |              |                |                |        | 7.2.7   |
   +--------------+----------------+----------------+--------+---------+
   | Reserved     | Yes            | Yes            | Yes    | Section |
   |              |                |                |        | 7.2.8   |
   +--------------+----------------+----------------+--------+---------+

              Table 1: HTTP/3 Frames and Stream Type Overview

   The SETTINGS frame can only occur as the first frame of a Control
   stream; this is indicated in Table 1 with a (1).  Specific guidance
   is provided in the relevant section.

   Note that, unlike QUIC frames, HTTP/3 frames can span multiple
   packets.
-/

/- RFC 9114 §8, verbatim:

   When a stream cannot be completed successfully, QUIC allows the
   application to abruptly terminate (reset) that stream and communicate
   a reason; see Section 2.4 of [QUIC-TRANSPORT].  This is referred to
   as a "stream error".  An HTTP/3 implementation can decide to close a
   QUIC stream and communicate the type of error.  Wire encodings of
   error codes are defined in Section 8.1.  Stream errors are distinct
   from HTTP status codes that indicate error conditions.  Stream errors
   indicate that the sender did not transfer or consume the full request
   or response, while HTTP status codes indicate the result of a request
   that was successfully received.

   If an entire connection needs to be terminated, QUIC similarly
   provides mechanisms to communicate a reason; see Section 5.3 of
   [QUIC-TRANSPORT].  This is referred to as a "connection error".
   Similar to stream errors, an HTTP/3 implementation can terminate a
   QUIC connection and communicate the reason using an error code from
   Section 8.1.

   Although the reasons for closing streams and connections are called
   "errors", these actions do not necessarily indicate a problem with
   the connection or either implementation.  For example, a stream can
   be reset if the requested resource is no longer needed.

   An endpoint MAY choose to treat a stream error as a connection error
   under certain circumstances, closing the entire connection in
   response to a condition on a single stream.  Implementations need to
   consider the impact on outstanding requests before making this
   choice.

   Because new error codes can be defined without negotiation (see
   Section 9), use of an error code in an unexpected context or receipt
   of an unknown error code MUST be treated as equivalent to
   H3_NO_ERROR.  However, closing a stream can have other effects
   regardless of the error code; for example, see Section 4.1.
-/

/-- The rules for one event: required and permitted errors, whether aborting the read
is permitted, whether the request or push on the stream must not be processed
(`mustReject`) or may be cancelled (`cancelOk`), the decoded frame (when the event is a
frame with a valid layout), the meanings the receiver may give an error code the event
carries (`codeMeanings`; empty when the event carries none), and the state after a
successful step (§6, §7, §8). -/
structure Verdict where
  must : List Err := []
  may : List Err := []
  /-- Deferred message errors belong to the push, not the request stream carrying
  its later promise (§4.6, §4.1.2). -/
  pushMust : List (Nat × H3Error) := []
  pushMay : List (Nat × H3Error) := []
  abortOk : Bool := false
  mustReject : Bool := false
  cancelOk : Bool := false
  /-- Context for an outgoing cancellation code (§4.1.1, §8). -/
  rejectRole : Role := .client
  rejectProcessed : Bool := false
  rejectAsked : Bool := false
  rejectSite : CodeSite := .resetStream .request
  frame : Option Frame := none
  peerCodes : List H3Error := []
  next : ConnState × StreamState
  deriving Repr

/- RFC 9114 §4.1, verbatim:

   A server can send a complete response prior to the client sending an
   entire request if the response does not depend on any portion of the
   request that has not been sent and received.  When the server does
   not need to receive the remainder of the request, it MAY abort
   reading the request stream, send a complete response, and cleanly
   close the sending part of the stream.  The error code H3_NO_ERROR
   SHOULD be used when requesting that the client stop sending on the
   request stream.  Clients MUST NOT discard complete responses as a
   result of having their request terminated abruptly, though clients
   can always discard responses at their discretion for other reasons.
   If the server sends a partial or complete response but does not abort
   reading the request, clients SHOULD continue sending the content of
   the request and close the stream normally.
-/

/- RFC 9114 §4.1.1, verbatim:

   Once a request stream has been opened, the request MAY be cancelled
   by either endpoint.  Clients cancel requests if the response is no
   longer of interest; servers cancel requests if they are unable to or
   choose not to respond.  When possible, it is RECOMMENDED that servers
   send an HTTP response with an appropriate status code rather than
   cancelling a request it has already begun processing.
-/

/- RFC 9114 §4.1.1, verbatim:

   Implementations SHOULD cancel requests by abruptly terminating any
   directions of a stream that are still open.  To do so, an
   implementation resets the sending parts of streams and aborts reading
   on the receiving parts of streams; see Section 2.4 of
   [QUIC-TRANSPORT].
-/

/- RFC 9114 §4.1.1, verbatim:

   When the server cancels a request without performing any application
   processing, the request is considered "rejected".  The server SHOULD
   abort its response stream with the error code H3_REQUEST_REJECTED.
   In this context, "processed" means that some data from the stream was
   passed to some higher layer of software that might have taken some
   action as a result.  The client can treat requests rejected by the
   server as though they had never been sent at all, thereby allowing
   them to be retried later.
-/

/- RFC 9114 §4.1.1, verbatim:

   Servers MUST NOT use the H3_REQUEST_REJECTED error code for requests
   that were partially or fully processed.  When a server abandons a
   response after partial processing, it SHOULD abort its response
   stream with the error code H3_REQUEST_CANCELLED.
-/

/- RFC 9114 §4.1.1, verbatim:

   Client SHOULD use the error code H3_REQUEST_CANCELLED to cancel
   requests.  Upon receipt of this error code, a server MAY abruptly
   terminate the response using the error code H3_REQUEST_REJECTED if no
   processing was performed.  Clients MUST NOT use the
   H3_REQUEST_REJECTED error code, except when a server has requested
   closure of the request stream with this error code.
-/

/- RFC 9114 §4.1.2, verbatim:

   Intermediaries that process HTTP requests or responses (i.e., any
   intermediary not acting as a tunnel) MUST NOT forward a malformed
   request or response.  Malformed requests or responses that are
   detected MUST be treated as a stream error of type H3_MESSAGE_ERROR.
-/

/- RFC 9114 §6.2, verbatim:

   If the stream header indicates a stream type that is not supported by
   the recipient, the remainder of the stream cannot be consumed as the
   semantics are unknown.  Recipients of unknown stream types MUST
   either abort reading of the stream or discard incoming data without
   further processing.  If reading is aborted, the recipient SHOULD use
   the H3_STREAM_CREATION_ERROR error code or a reserved error code
   (Section 8.1).  The recipient MUST NOT consider unknown stream types
   to be a connection error of any kind.
-/

/- RFC 9114 §7.2.5, verbatim:

   A server MUST NOT use a push ID that is larger than the client has
   provided in a MAX_PUSH_ID frame (Section 7.2.7).  A client MUST treat
   receipt of a PUSH_PROMISE frame that contains a larger push ID than
   the client has advertised as a connection error of H3_ID_ERROR.
-/

/- RFC 9114 §8, verbatim:

   An endpoint MAY choose to treat a stream error as a connection error
   under certain circumstances, closing the entire connection in
   response to a condition on a single stream.  Implementations need to
   consider the impact on outstanding requests before making this
   choice.
-/

/-- Which outcomes a receiver may produce.

* `ok` only when no MUST rule is broken and the request or push need not be rejected.
* A connection error with any listed code, required or permitted. A listed stream
  error may also be raised as a connection error: "An endpoint MAY choose to treat a
  stream error as a connection error" (§8).
  H3_GENERAL_PROTOCOL_ERROR may replace a more specific error when the endpoint
  declines to use that code (§8.1); this does not change the required error scope.
* A stream error only with a listed stream-error code, and only when no connection
  error is required. §8 lets an endpoint raise a stream error as a connection error,
  never the reverse, so a required connection error (for example "A client MUST treat
  receipt of a PUSH_PROMISE frame that contains a larger push ID ... as a connection
  error of type H3_ID_ERROR", §7.2.5) cannot be met by resetting one stream.
* Aborting the read only where the verdict allows it (§6.2).
* Rejecting the request or push when it must be rejected (§5.2), or where the request
  or push may be cancelled: "Once a request stream has been opened, the request MAY
  be cancelled by either endpoint" (§4.1.1), and a client may cancel a push (§4.6,
  §7.2.3). -/
def Allowed (v : Verdict) : Outcome → Prop
  | .ok => v.must = [] ∧ v.pushMust = [] ∧ v.mustReject = false
  | .connError e =>
    Err.conn e ∈ v.must ++ v.may ∨ Err.stream e ∈ v.must ++ v.may ∨
    (∃ pid, (pid, e) ∈ v.pushMust ++ v.pushMay) ∨
    (e = .generalProtocolError ∧
      (v.must ++ v.may ≠ [] ∨ v.pushMust ++ v.pushMay ≠ []))
  | .streamError e =>
    (Err.stream e ∈ v.must ++ v.may ∨
      (e = .generalProtocolError ∧ ∃ specific, Err.stream specific ∈ v.must ++ v.may)) ∧
    v.must.any Err.isConn = false ∧ v.pushMust = []
  | .pushError pid e =>
    ((pid, e) ∈ v.pushMust ++ v.pushMay ∨
      (e = .generalProtocolError ∧ ∃ specific, (pid, specific) ∈ v.pushMust ++ v.pushMay)) ∧
    v.must = [] ∧ ∀ other specific, (other, specific) ∈ v.pushMust → other = pid
  | .streamErrors current pushes =>
    v.must.any Err.isConn = false ∧
    (current ≠ none ∨ pushes ≠ []) ∧
    (v.must ≠ [] → current ≠ none) ∧
    (∀ e, current = some e →
      Err.stream e ∈ v.must ++ v.may ∨
      (e = .generalProtocolError ∧ ∃ specific, Err.stream specific ∈ v.must ++ v.may)) ∧
    (∀ pid e, (pid, e) ∈ pushes →
      (pid, e) ∈ v.pushMust ++ v.pushMay ∨
      (e = .generalProtocolError ∧ ∃ specific, (pid, specific) ∈ v.pushMust ++ v.pushMay)) ∧
    (∀ pid e, (pid, e) ∈ v.pushMust → ∃ chosen, (pid, chosen) ∈ pushes)
  | .abortReading code =>
    v.abortOk = true ∧ code ≤ varintMax ∧ v.must = [] ∧ v.pushMust = [] ∧
    ∀ e, knownErrorCode code = some e →
      CanSendCode v.rejectRole (.stopSending .other) false false e
  | .reject code =>
    v.must = [] ∧ v.pushMust = [] ∧ (v.mustReject = true ∨ v.cancelOk = true) ∧
    (∀ n, code = some n → n ≤ varintMax ∧
      ∀ e, knownErrorCode n = some e →
        CanSendCode v.rejectRole v.rejectSite v.rejectProcessed v.rejectAsked e)

/- RFC 9114 §6.2, verbatim:

   If the stream header indicates a stream type that is not supported by
   the recipient, the remainder of the stream cannot be consumed as the
   semantics are unknown.  Recipients of unknown stream types MUST
   either abort reading of the stream or discard incoming data without
   further processing.  If reading is aborted, the recipient SHOULD use
   the H3_STREAM_CREATION_ERROR error code or a reserved error code
   (Section 8.1).  The recipient MUST NOT consider unknown stream types
   to be a connection error of any kind.
-/

/- RFC 9114 §10.5, verbatim:

   An endpoint that does not monitor such behavior exposes itself to a
   risk of denial-of-service attack.  Implementations SHOULD track the
   use of these features and set limits on their use.  An endpoint MAY
   treat activity that is suspicious as a connection error of type
   H3_EXCESSIVE_LOAD, but false positives will result in disrupting
   valid connections and requests.
-/

/-- §10.5: "Implementations SHOULD track the use of these features and set
limits on their use. An endpoint MAY treat activity that is suspicious as a
connection error of type H3_EXCESSIVE_LOAD". The features named there include
unknown frame and stream types (§9, §10.5). The resource-limit close is an
alternative only for input the protocol otherwise accepts; it never replaces
a required error, and its code is exactly H3_EXCESSIVE_LOAD. -/
def ResourceLimitClose (v : Verdict) (e : H3Error) : Prop :=
  Allowed v .ok ∧ e = .excessiveLoad

/- RFC 9114 §6.2, verbatim:

   If the stream header indicates a stream type that is not supported by
   the recipient, the remainder of the stream cannot be consumed as the
   semantics are unknown.  Recipients of unknown stream types MUST
   either abort reading of the stream or discard incoming data without
   further processing.  If reading is aborted, the recipient SHOULD use
   the H3_STREAM_CREATION_ERROR error code or a reserved error code
   (Section 8.1).  The recipient MUST NOT consider unknown stream types
   to be a connection error of any kind.
-/

/-- The code for aborting the read of a stream of unknown type (§6.2): "If reading is
aborted, the recipient SHOULD use the H3_STREAM_CREATION_ERROR error code or a
reserved error code (Section 8.1)." `Allowed` holds the MUST rules for the abort
(it is permitted, it is never a connection error, and a known code keeps its own
sending rules); this is the recommended choice of code, stated apart from them like
`withinPeerFieldLimit`. -/
def UnknownStreamAbortCode (code : Nat) : Prop :=
  code = H3Error.streamCreationError.code ∨ isGrease code = true

/- RFC 9114 §4.6, verbatim:

   The push ID space begins at zero and ends at a maximum value set by
   the MAX_PUSH_ID frame.  In particular, a server is not able to push
   until after the client sends a MAX_PUSH_ID frame.  A client sends
   MAX_PUSH_ID frames to control the number of pushes that a server can
   promise.  A server SHOULD use push IDs sequentially, beginning from
   zero.  A client MUST treat receipt of a push stream as a connection
   error of type H3_ID_ERROR when no MAX_PUSH_ID frame has been sent or
   when the stream references a push ID that is greater than the maximum
   push ID.
-/

/-- A push ID is beyond the current maximum: no MAX_PUSH_ID yet, or larger than it
(§4.6, §7.2.3, §7.2.5, §7.2.7). -/
def beyondMaxPushId (max : Option Nat) (v : Nat) : Bool :=
  match max with
  | none => true
  | some m => decide (m < v)

end Http3Spec

end
