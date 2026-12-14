import Http3.Spec.colState.Part7

section

namespace Http3Spec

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

/-- Sender snapshots arise from a single connection history (§6, §7), and sending
a PUSH_PROMISE changes that history before the next frame can be checked. -/
def MessageConnectionHistory (s : SendState) : List SentFrame → Prop
  | [] => True
  | sf :: rest =>
    SendTransitions s sf.before sf.state ∧
    MessageConnectionHistory (sf.state.afterFrame sf.frame sf.fields) rest

/- RFC 9114 §4.1, verbatim:

   A client sends an HTTP request on a request stream, which is a
   client-initiated bidirectional QUIC stream; see Section 6.1.  A
   client MUST send only a single request on a given stream.  A server
   sends zero or more interim HTTP responses on the same stream as the
   request, followed by a single final HTTP response, as detailed below.
   See Section 15 of [HTTP] for a description of interim and final HTTP
   responses.

   On a given stream, receipt of multiple requests or receipt of an
   additional HTTP response following a final HTTP response MUST be
   treated as malformed.

   Receipt of an invalid sequence of frames MUST be treated as a
   connection error of type H3_FRAME_UNEXPECTED.  In particular, a DATA
   frame before any HEADERS frame, or a HEADERS or DATA frame after the
   trailing HEADERS frame, is considered invalid.  Other frame types,
   especially unknown frame types, might be permitted subject to their
   own rules; see Section 9.

   A server MAY send one or more PUSH_PROMISE frames before, after, or
   interleaved with the frames of a response message.  These
   PUSH_PROMISE frames are not part of the response; see Section 4.6 for
   more details.  PUSH_PROMISE frames are not permitted on push streams;
   a pushed response that includes PUSH_PROMISE frames MUST be treated
   as a connection error of type H3_FRAME_UNEXPECTED.

   Frames of unknown types (Section 9), including reserved frames
   (Section 7.2.8) MAY be sent on a request or push stream before,
   after, or interleaved with other frames described in this section.

   Transfer codings (see Section 7 of [HTTP/1.1]) are not defined for
   HTTP/3; the Transfer-Encoding header field MUST NOT be used.

   A response MAY consist of multiple messages when and only when one or
   more interim responses (1xx; see Section 15.2 of [HTTP]) precede a
   final response to the same request.  Interim responses do not contain
   content or trailer sections.

   An HTTP request/response exchange fully consumes a client-initiated
   bidirectional QUIC stream.  After sending a request, a client MUST
   close the stream for sending.  Unless using the CONNECT method (see
   Section 4.4), clients MUST NOT make stream closure dependent on
   receiving a response to their request.  After sending a final
   response, the server MUST close the stream for sending.  At this
   point, the QUIC stream is fully closed.

   When a stream is closed, this indicates the end of the final HTTP
   message.  Because some messages are large or unbounded, endpoints
   SHOULD begin processing partial HTTP messages once enough of the
   message has been received to make progress.  If a client-initiated
   stream terminates without enough of the HTTP message to provide a
   complete response, the server SHOULD abort its response stream with
   the error code H3_REQUEST_INCOMPLETE.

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

/- RFC 9114 §4.4, verbatim:

   A CONNECT request MUST be constructed as follows:

   *  The :method pseudo-header field is set to "CONNECT"

   *  The :scheme and :path pseudo-header fields are omitted

   *  The :authority pseudo-header field contains the host and port to
      connect to (equivalent to the authority-form of the request-target
      of CONNECT requests; see Section 7.1 of [HTTP]).

   Once the CONNECT method has completed, only DATA frames are permitted
   to be sent on the stream.  Extension frames MAY be used if
   specifically permitted by the definition of the extension.  Receipt
   of any other known frame type MUST be treated as a connection error
   of type H3_FRAME_UNEXPECTED.

   The TCP connection can be closed by either peer.  When the client
   ends the request stream (that is, the receive stream at the proxy
   enters the "Data Recvd" state), the proxy will set the FIN bit on its
   connection to the TCP server.  When the proxy receives a packet with
   the FIN bit set, it will close the send stream that it sends to the
   client.  TCP connections that remain half closed in a single
   direction are not invalid, but are often handled poorly by servers,
   so clients SHOULD NOT close a stream for sending while they still
   expect to receive data from the target of the CONNECT.

   Correspondingly, if a proxy detects an error with the stream or the
   QUIC connection, it MUST close the TCP connection.  If the proxy
   detects that the client has reset the stream or aborted reading from
   the stream, it MUST close the TCP connection.  If the stream is reset
   or reading is aborted by the client, a proxy SHOULD perform the same
   operation on the other direction in order to ensure that both
   directions of the stream are cancelled.  In all these cases, if the
   underlying TCP implementation permits it, the proxy SHOULD send a TCP
   segment with the RST bit set.

   Since CONNECT creates a tunnel to an arbitrary server, proxies that
   support CONNECT SHOULD restrict its use to a set of known ports or a
   list of safe request targets; see Section 9.3.6 of [HTTP] for more
   details.
-/

/-- Whether the first final response is successful (§4.1, §4.4). Interim responses
may precede it; a later 2xx cannot turn a failed final response into CONNECT success.
Once completed, later frames cannot undo the tunnel transition. -/
def receivedConnectComplete : List FieldList → Bool
  | [] => false
  | fields :: rest =>
    if (responseHeaderCheck fields).must then false
    else match statusOf fields with
      | some status => if status < 200 then receivedConnectComplete rest else status < 300
      | none => false

/- RFC 9114 §4.4, verbatim:

   A CONNECT request MUST be constructed as follows:

   *  The :method pseudo-header field is set to "CONNECT"

   *  The :scheme and :path pseudo-header fields are omitted

   *  The :authority pseudo-header field contains the host and port to
      connect to (equivalent to the authority-form of the request-target
      of CONNECT requests; see Section 7.1 of [HTTP]).

   Once the CONNECT method has completed, only DATA frames are permitted
   to be sent on the stream.  Extension frames MAY be used if
   specifically permitted by the definition of the extension.  Receipt
   of any other known frame type MUST be treated as a connection error
   of type H3_FRAME_UNEXPECTED.

   The TCP connection can be closed by either peer.  When the client
   ends the request stream (that is, the receive stream at the proxy
   enters the "Data Recvd" state), the proxy will set the FIN bit on its
   connection to the TCP server.  When the proxy receives a packet with
   the FIN bit set, it will close the send stream that it sends to the
   client.  TCP connections that remain half closed in a single
   direction are not invalid, but are often handled poorly by servers,
   so clients SHOULD NOT close a stream for sending while they still
   expect to receive data from the target of the CONNECT.

   Correspondingly, if a proxy detects an error with the stream or the
   QUIC connection, it MUST close the TCP connection.  If the proxy
   detects that the client has reset the stream or aborted reading from
   the stream, it MUST close the TCP connection.  If the stream is reset
   or reading is aborted by the client, a proxy SHOULD perform the same
   operation on the other direction in order to ensure that both
   directions of the stream are cancelled.  In all these cases, if the
   underlying TCP implementation permits it, the proxy SHOULD send a TCP
   segment with the RST bit set.

   Since CONNECT creates a tunnel to an arbitrary server, proxies that
   support CONNECT SHOULD restrict its use to a set of known ports or a
   list of safe request targets; see Section 9.3.6 of [HTTP] for more
   details.
-/

/- RFC 9114 §4.1, verbatim:

   A client sends an HTTP request on a request stream, which is a
   client-initiated bidirectional QUIC stream; see Section 6.1.  A
   client MUST send only a single request on a given stream.  A server
   sends zero or more interim HTTP responses on the same stream as the
   request, followed by a single final HTTP response, as detailed below.
   See Section 15 of [HTTP] for a description of interim and final HTTP
   responses.

   On a given stream, receipt of multiple requests or receipt of an
   additional HTTP response following a final HTTP response MUST be
   treated as malformed.

   Receipt of an invalid sequence of frames MUST be treated as a
   connection error of type H3_FRAME_UNEXPECTED.  In particular, a DATA
   frame before any HEADERS frame, or a HEADERS or DATA frame after the
   trailing HEADERS frame, is considered invalid.  Other frame types,
   especially unknown frame types, might be permitted subject to their
   own rules; see Section 9.

   A server MAY send one or more PUSH_PROMISE frames before, after, or
   interleaved with the frames of a response message.  These
   PUSH_PROMISE frames are not part of the response; see Section 4.6 for
   more details.  PUSH_PROMISE frames are not permitted on push streams;
   a pushed response that includes PUSH_PROMISE frames MUST be treated
   as a connection error of type H3_FRAME_UNEXPECTED.

   Frames of unknown types (Section 9), including reserved frames
   (Section 7.2.8) MAY be sent on a request or push stream before,
   after, or interleaved with other frames described in this section.

   Transfer codings (see Section 7 of [HTTP/1.1]) are not defined for
   HTTP/3; the Transfer-Encoding header field MUST NOT be used.

   A response MAY consist of multiple messages when and only when one or
   more interim responses (1xx; see Section 15.2 of [HTTP]) precede a
   final response to the same request.  Interim responses do not contain
   content or trailer sections.

   An HTTP request/response exchange fully consumes a client-initiated
   bidirectional QUIC stream.  After sending a request, a client MUST
   close the stream for sending.  Unless using the CONNECT method (see
   Section 4.4), clients MUST NOT make stream closure dependent on
   receiving a response to their request.  After sending a final
   response, the server MUST close the stream for sending.  At this
   point, the QUIC stream is fully closed.

   When a stream is closed, this indicates the end of the final HTTP
   message.  Because some messages are large or unbounded, endpoints
   SHOULD begin processing partial HTTP messages once enough of the
   message has been received to make progress.  If a client-initiated
   stream terminates without enough of the HTTP message to provide a
   complete response, the server SHOULD abort its response stream with
   the error code H3_REQUEST_INCOMPLETE.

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

/-- CONNECT completion is evidenced by the first final response received on the
same request stream (§4.4). A server's own response is handled by `msgFrame`.
The response history starts at the beginning of the request stream (§4.1). -/
def ConnectWitness (method : Option Bytes) (frames : List SentFrame) : Prop :=
  method = some (lit "CONNECT") ∧
  receivedConnectComplete (frames.flatMap (·.peerHeaders)) = true

/- RFC 9114 §4.4, verbatim:

   A CONNECT request MUST be constructed as follows:

   *  The :method pseudo-header field is set to "CONNECT"

   *  The :scheme and :path pseudo-header fields are omitted

   *  The :authority pseudo-header field contains the host and port to
      connect to (equivalent to the authority-form of the request-target
      of CONNECT requests; see Section 7.1 of [HTTP]).

   Once the CONNECT method has completed, only DATA frames are permitted
   to be sent on the stream.  Extension frames MAY be used if
   specifically permitted by the definition of the extension.  Receipt
   of any other known frame type MUST be treated as a connection error
   of type H3_FRAME_UNEXPECTED.

   The TCP connection can be closed by either peer.  When the client
   ends the request stream (that is, the receive stream at the proxy
   enters the "Data Recvd" state), the proxy will set the FIN bit on its
   connection to the TCP server.  When the proxy receives a packet with
   the FIN bit set, it will close the send stream that it sends to the
   client.  TCP connections that remain half closed in a single
   direction are not invalid, but are often handled poorly by servers,
   so clients SHOULD NOT close a stream for sending while they still
   expect to receive data from the target of the CONNECT.

   Correspondingly, if a proxy detects an error with the stream or the
   QUIC connection, it MUST close the TCP connection.  If the proxy
   detects that the client has reset the stream or aborted reading from
   the stream, it MUST close the TCP connection.  If the stream is reset
   or reading is aborted by the client, a proxy SHOULD perform the same
   operation on the other direction in order to ensure that both
   directions of the stream are cancelled.  In all these cases, if the
   underlying TCP implementation permits it, the proxy SHOULD send a TCP
   segment with the RST bit set.

   Since CONNECT creates a tunnel to an arbitrary server, proxies that
   support CONNECT SHOULD restrict its use to a set of known ports or a
   list of safe request targets; see Section 9.3.6 of [HTTP] for more
   details.
-/

/-- A message state with witnessed peer CONNECT completion added (§4.4). -/
def MsgState.withConnect (m : MsgState) (done : Bool) : MsgState :=
  { m with tunnel := m.tunnel || done }

/- RFC 9114 §4.1, verbatim:

   A client sends an HTTP request on a request stream, which is a
   client-initiated bidirectional QUIC stream; see Section 6.1.  A
   client MUST send only a single request on a given stream.  A server
   sends zero or more interim HTTP responses on the same stream as the
   request, followed by a single final HTTP response, as detailed below.
   See Section 15 of [HTTP] for a description of interim and final HTTP
   responses.

   On a given stream, receipt of multiple requests or receipt of an
   additional HTTP response following a final HTTP response MUST be
   treated as malformed.

   Receipt of an invalid sequence of frames MUST be treated as a
   connection error of type H3_FRAME_UNEXPECTED.  In particular, a DATA
   frame before any HEADERS frame, or a HEADERS or DATA frame after the
   trailing HEADERS frame, is considered invalid.  Other frame types,
   especially unknown frame types, might be permitted subject to their
   own rules; see Section 9.

   A server MAY send one or more PUSH_PROMISE frames before, after, or
   interleaved with the frames of a response message.  These
   PUSH_PROMISE frames are not part of the response; see Section 4.6 for
   more details.  PUSH_PROMISE frames are not permitted on push streams;
   a pushed response that includes PUSH_PROMISE frames MUST be treated
   as a connection error of type H3_FRAME_UNEXPECTED.

   Frames of unknown types (Section 9), including reserved frames
   (Section 7.2.8) MAY be sent on a request or push stream before,
   after, or interleaved with other frames described in this section.

   Transfer codings (see Section 7 of [HTTP/1.1]) are not defined for
   HTTP/3; the Transfer-Encoding header field MUST NOT be used.

   A response MAY consist of multiple messages when and only when one or
   more interim responses (1xx; see Section 15.2 of [HTTP]) precede a
   final response to the same request.  Interim responses do not contain
   content or trailer sections.

   An HTTP request/response exchange fully consumes a client-initiated
   bidirectional QUIC stream.  After sending a request, a client MUST
   close the stream for sending.  Unless using the CONNECT method (see
   Section 4.4), clients MUST NOT make stream closure dependent on
   receiving a response to their request.  After sending a final
   response, the server MUST close the stream for sending.  At this
   point, the QUIC stream is fully closed.

   When a stream is closed, this indicates the end of the final HTTP
   message.  Because some messages are large or unbounded, endpoints
   SHOULD begin processing partial HTTP messages once enough of the
   message has been received to make progress.  If a client-initiated
   stream terminates without enough of the HTTP message to provide a
   complete response, the server SHOULD abort its response stream with
   the error code H3_REQUEST_INCOMPLETE.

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

/- RFC 9114 §4.4, verbatim:

   A CONNECT request MUST be constructed as follows:

   *  The :method pseudo-header field is set to "CONNECT"

   *  The :scheme and :path pseudo-header fields are omitted

   *  The :authority pseudo-header field contains the host and port to
      connect to (equivalent to the authority-form of the request-target
      of CONNECT requests; see Section 7.1 of [HTTP]).

   Once the CONNECT method has completed, only DATA frames are permitted
   to be sent on the stream.  Extension frames MAY be used if
   specifically permitted by the definition of the extension.  Receipt
   of any other known frame type MUST be treated as a connection error
   of type H3_FRAME_UNEXPECTED.

   The TCP connection can be closed by either peer.  When the client
   ends the request stream (that is, the receive stream at the proxy
   enters the "Data Recvd" state), the proxy will set the FIN bit on its
   connection to the TCP server.  When the proxy receives a packet with
   the FIN bit set, it will close the send stream that it sends to the
   client.  TCP connections that remain half closed in a single
   direction are not invalid, but are often handled poorly by servers,
   so clients SHOULD NOT close a stream for sending while they still
   expect to receive data from the target of the CONNECT.

   Correspondingly, if a proxy detects an error with the stream or the
   QUIC connection, it MUST close the TCP connection.  If the proxy
   detects that the client has reset the stream or aborted reading from
   the stream, it MUST close the TCP connection.  If the stream is reset
   or reading is aborted by the client, a proxy SHOULD perform the same
   operation on the other direction in order to ensure that both
   directions of the stream are cancelled.  In all these cases, if the
   underlying TCP implementation permits it, the proxy SHOULD send a TCP
   segment with the RST bit set.

   Since CONNECT creates a tunnel to an arbitrary server, proxies that
   support CONNECT SHOULD restrict its use to a set of known ports or a
   list of safe request targets; see Section 9.3.6 of [HTTP] for more
   details.
-/

/-- The message state on a request or push stream after the sender sent `frames`, by
`msgFrame` (§4.1, §4.4). -/
def sentMsg (k : MsgKind) : MsgState → List SentFrame → MsgState
  | m, [] => m
  | m, sf :: rest =>
    sentMsg k (msgFrame k (m.withConnect sf.connectDone) sf.frame.type sf.frame.dataLen
      sf.fields).2.2 rest

/- RFC 9000 §3.1, verbatim:

   An endpoint MAY send a RESET_STREAM as the first frame that mentions
   a stream; this causes the sending part of that stream to open and
   then immediately transition to the "Reset Sent" state.
-/

/-- How the sending part of a stream ends: cleanly (FIN) or by RESET_STREAM with a wire
error code (RFC 9000 §3.1). -/
inductive SendEnd where
  | fin
  | reset (code : Nat)
  deriving DecidableEq, Repr

/- RFC 9114 §4.1, verbatim:

   A client sends an HTTP request on a request stream, which is a
   client-initiated bidirectional QUIC stream; see Section 6.1.  A
   client MUST send only a single request on a given stream.  A server
   sends zero or more interim HTTP responses on the same stream as the
   request, followed by a single final HTTP response, as detailed below.
   See Section 15 of [HTTP] for a description of interim and final HTTP
   responses.
-/

/- RFC 9114 §4.1, verbatim:

   An HTTP request/response exchange fully consumes a client-initiated
   bidirectional QUIC stream.  After sending a request, a client MUST
   close the stream for sending.  Unless using the CONNECT method (see
   Section 4.4), clients MUST NOT make stream closure dependent on
   receiving a response to their request.  After sending a final
   response, the server MUST close the stream for sending.  At this
   point, the QUIC stream is fully closed.
-/

/- RFC 9114 §5.3, verbatim:

   If there are open streams that have not been explicitly closed, they
   are implicitly closed when the connection is closed; see Section 10.2
   of [QUIC-TRANSPORT].
-/

/-- The rules for the whole sending part of a request stream (`k = .request` for the
client's request, `.response` for the server's response) or a push stream
(`k = .push`). `init` is the message state before the first frame: for `.response`
its `method` is the method of the request answered, for `.push` that of the promised
request. Every other initial message field has its fresh value. The method may be
unknown for an error response to a malformed request (§4.1.2).
`frames` are the frames sent on it in order; `close` is how it ended, or
`none` when the connection closed first (open streams "are implicitly closed when the
connection is closed", §5.3).
`streamId` identifies the actual request for processing checks; `closingActions`
records connection actions between the last frame and closure. `peerCloseCodes`
contains actual RESET_STREAM and STOP_SENDING codes received on this stream before
the local close, not codes the sender may choose as witnesses (§4.1.1, §8).

* Each frame obeys `CanSendMessageFrame` in the message state the frames before it
  reached, under the sender state at the moment it was sent.
* "After sending a request, a client MUST close the stream for sending" and "After
  sending a final response, the server MUST close the stream for sending" (§4.1):
  while the connection lives, the sending part ends, so `close` is `none` only when the
  connection closed.
* A clean end comes only after a complete message: a client "MUST send only a single
  request", a server sends "zero or more interim HTTP responses ... followed by a
  single final HTTP response" (§4.1, and §6.2.2 for push streams). A FIN in the header
  phase (no header section yet, or only interim responses) ends the stream without
  one, which the receiver treats as incomplete or malformed (`messageFinish`). A FIN
  in the content ends the message, so the DATA lengths equal the Content-Length
  (§4.1.2), unless CONNECT completed (§4.4).
* A reset may come at any point (§4.1.1); its code obeys `CanSendCode` using recorded
  application processing and actual peer closure codes.
* Nothing is sent after the end: `frames` is all there is. -/
def MessageSendHistoryOk (k : MsgKind) (init : MsgState) (frames : List SentFrame)
    (close : Option SendEnd) (connClosed : Bool) (streamId : Nat := 0)
    (closingActions : List SendAction := []) (peerCloseCodes : List Nat := []) : Prop :=
  init = { method := init.method } ∧
  (k = .request → init.method = none) ∧
  (k = .push → ∃ method, init.method = some method ∧ isToken method = true) ∧
  (∃ initial final, InitialSendState initial ∧
    (match k with | .request => initial.role = .client | _ => initial.role = .server) ∧
    MessageConnectionHistory initial frames ∧
    SendTransitions
      (match frames.getLast? with
       | some sf => sf.state.afterFrame sf.frame sf.fields
       | none => initial) closingActions final ∧
    (∀ code, close = some (.reset code) → code ≤ varintMax ∧
      ∀ e, knownErrorCode code = some e →
        CanSendCode final.role (.resetStream (if k == .push then .push else .request))
          (final.processedRequests.contains streamId)
          (peerCloseCodes.contains H3Error.requestRejected.code) e)) ∧
  (∀ pre sf post, frames = pre ++ sf :: post →
    (sf.connectDone = true ↔
      k = .request ∧ ConnectWitness (sentMsg k init pre).method (pre ++ [sf]))) ∧
  (∀ pre sf post, frames = pre ++ sf :: post →
    CanSendMessageFrame sf.state k ((sentMsg k init pre).withConnect sf.connectDone)
      sf.frame sf.fields) ∧
  (close = none → connClosed = true) ∧
  (close = some .fin →
    (match (sentMsg k init frames).phase with
     | .header _ => False
     | _ => True) ∧
    ((sentMsg k init frames).tunnel = false → (sentMsg k init frames).phase = .body →
      endOfMessage (sentMsg k init frames) = ([], [])))

/- RFC 9114 §4.5, verbatim:

4.5.  HTTP Upgrade
-/

/- RFC 9114 §6.1, verbatim:

   This means that the client's first request occurs on QUIC stream 0,
   with subsequent requests on streams 4, 8, and so on.  In order to
   permit these streams to open, an HTTP/3 server SHOULD configure non-
   zero minimum values for the number of permitted streams and the
   initial stream flow-control window.  So as to not unnecessarily limit
   parallelism, at least 100 request streams SHOULD be permitted at a
   time.
-/

/- RFC 9114 §6.2, verbatim:

   Each endpoint needs to create at least one unidirectional stream for
   the HTTP control stream.  QPACK requires two additional
   unidirectional streams, and other extensions might require further
   streams.  Therefore, the transport parameters sent by both clients
   and servers MUST allow the peer to create at least three
   unidirectional streams.  These transport parameters SHOULD also
   provide at least 1,024 bytes of flow-control credit to each
   unidirectional stream.
-/

/-- "Therefore, the transport parameters sent by both clients and servers MUST allow the
peer to create at least three unidirectional streams" (RFC 9114 §6.2);
`initialMaxStreamsUni` is the QUIC initial_max_streams_uni transport parameter (RFC
9000 §18.2). -/
def TransportParamsOk (initialMaxStreamsUni : Nat) : Prop := 3 ≤ initialMaxStreamsUni

/-! ## 9a. Recommendations, and rules whose facts come from other layers

`Allowed`, the `Can...` rules and the history rules above hold the wire rules. The
definitions here state the SHOULD rules of RFC 9114 that those rules leave to the
endpoint's choice, and the MUST rules whose facts are established by TLS, the URI
layer, the HTTP cache or the content coding. Each takes those facts as arguments; a
recommendation is stated apart from the MUST rules, like `withinPeerFieldLimit`. -/

/- RFC 9114 §6.1, verbatim:

   This means that the client's first request occurs on QUIC stream 0,
   with subsequent requests on streams 4, 8, and so on.  In order to
   permit these streams to open, an HTTP/3 server SHOULD configure non-
   zero minimum values for the number of permitted streams and the
   initial stream flow-control window.  So as to not unnecessarily limit
   parallelism, at least 100 request streams SHOULD be permitted at a
   time.
-/

/- RFC 9114 §6.2, verbatim:

   Each endpoint needs to create at least one unidirectional stream for
   the HTTP control stream.  QPACK requires two additional
   unidirectional streams, and other extensions might require further
   streams.  Therefore, the transport parameters sent by both clients
   and servers MUST allow the peer to create at least three
   unidirectional streams.  These transport parameters SHOULD also
   provide at least 1,024 bytes of flow-control credit to each
   unidirectional stream.
-/

/-- RFC 9114 §6.1: "an HTTP/3 server SHOULD configure non-
zero minimum values for the number of permitted streams and the initial stream
flow-control window. So as to not unnecessarily limit parallelism, at least 100
request streams SHOULD be permitted at a time". RFC 9114 §6.2: the transport
parameters "SHOULD also provide at least 1,024 bytes of flow-control credit to each
unidirectional stream." The arguments are the QUIC
transport parameters initial_max_streams_bidi, initial_max_stream_data_bidi_remote
and initial_max_stream_data_uni (RFC 9000 §18.2). -/
def TransportParamsRecommended (role : Role) (initialMaxStreamsBidi
    initialMaxStreamDataBidiRemote initialMaxStreamDataUni : Nat) : Prop :=
  (role = .server → 100 ≤ initialMaxStreamsBidi ∧ 0 < initialMaxStreamDataBidiRemote) ∧
  1024 ≤ initialMaxStreamDataUni

/- RFC 9114 §6.2, verbatim:

   Note that an endpoint is not required to grant additional credits to
   create more unidirectional streams if its peer consumes all the
   initial credits before creating the critical unidirectional streams.
   Endpoints SHOULD create the HTTP control stream as well as the
   unidirectional streams required by mandatory extensions (such as the
   QPACK encoder and decoder streams) first, and then create additional
   streams as allowed by their peer.
-/

/-- §6.2: "Endpoints SHOULD create the HTTP control stream as well as the
unidirectional streams required by mandatory extensions (such as the QPACK encoder
and decoder streams) first, and then create additional streams as allowed by their
peer." The condition for creating an additional unidirectional stream. -/
def CriticalStreamsFirst (s : SendState) (qpackStreamsOpened : Bool) : Prop :=
  s.controlOpened = true ∧ qpackStreamsOpened = true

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

/-- §4.6: "A server SHOULD use push IDs sequentially, beginning from zero." A push ID
is one already promised (a promise may be repeated on another request stream) or
the next unused one; `promised` holds each promised push ID once. -/
def PushIdSequential (s : SendState) (v : Nat) : Prop :=
  (∃ fs, (v, fs) ∈ s.promised) ∨ v = s.promised.length

/- RFC 9114 §10.5, verbatim:

   The number of PUSH_PROMISE frames is constrained in a similar
   fashion.  A client that accepts server push SHOULD limit the number
   of push IDs it issues at a time.
-/

/-- §10.5: "A client that accepts server push SHOULD limit the number of push IDs it
issues at a time." `outstanding` counts the push IDs a MAX_PUSH_ID would leave issued
and not yet consumed, and `limit` is the client's chosen bound. -/
def PushIdsLimited (limit outstanding : Nat) : Prop := outstanding ≤ limit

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

/-- §4.1: a server that "does not need to receive the remainder of the request ... MAY
abort reading the request stream"; "The error code H3_NO_ERROR SHOULD be used when
requesting that the client stop sending on the request stream." -/
def RequestStopCodeRecommended (code : Nat) : Prop := code = H3Error.noError.code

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

/-- The code for cancelling a request (§4.1.1). A server that cancels "without
performing any application processing ... SHOULD abort its response stream with the
error code H3_REQUEST_REJECTED"; "When a server abandons a response after partial
processing, it SHOULD abort its response stream with the error code
H3_REQUEST_CANCELLED". "Client SHOULD use the error code H3_REQUEST_CANCELLED to
cancel requests"; it uses H3_REQUEST_REJECTED only "when a server has requested
closure of the request stream with this error code" (`asked`; the MUST half is in
`CanSendCode`). -/
def CancelCodeRecommended (role : Role) (processed asked : Bool) (code : Nat) : Prop :=
  match role with
  | .server =>
    code = if processed then H3Error.requestCancelled.code else H3Error.requestRejected.code
  | .client =>
    code = H3Error.requestCancelled.code ∨
      (asked = true ∧ code = H3Error.requestRejected.code)

/- RFC 9114 §4.1.1, verbatim:

   If a stream is cancelled after receiving a complete response, the
   client MAY ignore the cancellation and use the response.  However, if
   a stream is cancelled after receiving a partial response, the
   response SHOULD NOT be used.  Only idempotent actions such as GET,
   PUT, or DELETE can be safely retried; a client SHOULD NOT
   automatically retry a request with a non-idempotent method unless it
   has some means to know that the request semantics are idempotent
   independent of the method or some means to detect that the original
   request was never applied.  See Section 9.2.2 of [HTTP] for more
   details.
-/

/-- §4.1.1: "if a stream is cancelled after receiving a partial response, the response
SHOULD NOT be used." -/
def CanUseResponse (complete cancelled : Bool) : Prop := cancelled = true → complete = true

/- RFC 9114 §4.1.1, verbatim:

   If a stream is cancelled after receiving a complete response, the
   client MAY ignore the cancellation and use the response.  However, if
   a stream is cancelled after receiving a partial response, the
   response SHOULD NOT be used.  Only idempotent actions such as GET,
   PUT, or DELETE can be safely retried; a client SHOULD NOT
   automatically retry a request with a non-idempotent method unless it
   has some means to know that the request semantics are idempotent
   independent of the method or some means to detect that the original
   request was never applied.  See Section 9.2.2 of [HTTP] for more
   details.
-/

/-- §4.1.1: "a client SHOULD NOT automatically retry a request with a non-idempotent
method unless it has some means to know that the request semantics are idempotent
independent of the method or some means to detect that the original request was
never applied." -/
def AutomaticRetryRecommended (idempotentMethod knownIdempotent knownNeverApplied : Bool) :
    Prop :=
  idempotentMethod = true ∨ knownIdempotent = true ∨ knownNeverApplied = true

/- RFC 9114 §4.4, verbatim:

   The TCP connection can be closed by either peer.  When the client
   ends the request stream (that is, the receive stream at the proxy
   enters the "Data Recvd" state), the proxy will set the FIN bit on its
   connection to the TCP server.  When the proxy receives a packet with
   the FIN bit set, it will close the send stream that it sends to the
   client.  TCP connections that remain half closed in a single
   direction are not invalid, but are often handled poorly by servers,
   so clients SHOULD NOT close a stream for sending while they still
   expect to receive data from the target of the CONNECT.
-/

/-- §4.4: "clients SHOULD NOT close a stream for sending while they still expect to
receive data from the target of the CONNECT." -/
def CanCloseTunnelSending (expectsTargetData : Bool) : Prop := expectsTargetData = false

end Http3Spec

end
