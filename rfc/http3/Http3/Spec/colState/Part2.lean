import Http3.Spec.colState.Part1

section

namespace Http3Spec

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

   The push ID is used in one or more PUSH_PROMISE frames that carry the
   control data and header fields of the request message.  These frames
   are sent on the request stream that generated the push.  This allows
   the server push to be associated with a client request.  When the
   same push ID is promised on multiple request streams, the
   decompressed request field sections MUST contain the same fields in
   the same order, and both the name and the value in each field MUST be
   identical.

   Not all requests can be pushed.  A server MAY push requests that have
   the following properties:

   *  cacheable; see Section 9.2.3 of [HTTP]

   *  safe; see Section 9.2.1 of [HTTP]

   *  does not include request content or a trailer section

   The server MUST include a value in the :authority pseudo-header field
   for which the server is authoritative.  If the client has not yet
   validated the connection for the origin indicated by the pushed
   request, it MUST perform the same verification process it would do
   before sending a request for that origin on the connection; see
   Section 3.3.  If this verification fails, the client MUST NOT
   consider the server authoritative for that origin.

   Clients SHOULD send a CANCEL_PUSH frame upon receipt of a
   PUSH_PROMISE frame carrying a request that is not cacheable, is not
   known to be safe, that indicates the presence of request content, or
   for which it does not consider the server authoritative.  Any
   corresponding responses MUST NOT be used or cached.

   Each pushed response is associated with one or more client requests.
   The push is associated with the request stream on which the
   PUSH_PROMISE frame was received.  The same server push can be
   associated with additional client requests using a PUSH_PROMISE frame
   with the same push ID on multiple request streams.  These
   associations do not affect the operation of the protocol, but they
   MAY be considered by user agents when deciding how to use pushed
   resources.

   Ordering of a PUSH_PROMISE frame in relation to certain parts of the
   response is important.  The server SHOULD send PUSH_PROMISE frames
   prior to sending HEADERS or DATA frames that reference the promised
   responses.  This reduces the chance that a client requests a resource
   that will be pushed by the server.

   Due to reordering, push stream data can arrive before the
   corresponding PUSH_PROMISE frame.  When a client receives a new push
   stream with an as-yet-unknown push ID, both the associated client
   request and the pushed request header fields are unknown.  The client
   can buffer the stream data in expectation of the matching
   PUSH_PROMISE.  The client can use stream flow control (Section 4.1 of
   [QUIC-TRANSPORT]) to limit the amount of data a server may commit to
   the pushed stream.  Clients SHOULD abort reading and discard data
   already read from push streams if no corresponding PUSH_PROMISE frame
   is processed in a reasonable amount of time.

   Pushed responses that are not cacheable MUST NOT be stored by any
   HTTP cache.  They MAY be made available to the application
   separately.
-/

/- RFC 9114 §4.1.2, verbatim:

   A malformed request or response is one that is an otherwise valid
   sequence of frames but is invalid due to:

   *  the presence of prohibited fields or pseudo-header fields,

   *  the absence of mandatory pseudo-header fields,

   *  invalid values for pseudo-header fields,

   *  pseudo-header fields after fields,

   *  an invalid sequence of HTTP messages,

   *  the inclusion of uppercase field names, or

   *  the inclusion of invalid characters in field names or values.

   A request or response that is defined as having content when it
   contains a Content-Length header field (Section 8.6 of [HTTP]) is
   malformed if the value of the Content-Length header field does not
   equal the sum of the DATA frame lengths received.  A response that is
   defined as never having content, even when a Content-Length is
   present, can have a non-zero Content-Length header field even though
   no content is included in DATA frames.

   Intermediaries that process HTTP requests or responses (i.e., any
   intermediary not acting as a tunnel) MUST NOT forward a malformed
   request or response.  Malformed requests or responses that are
   detected MUST be treated as a stream error of type H3_MESSAGE_ERROR.

   For malformed requests, a server MAY send an HTTP response indicating
   the error prior to closing or resetting the stream.  Clients MUST NOT
   accept a malformed response.  Note that these requirements are
   intended to protect against several types of common attacks against
   HTTP; they are deliberately strict because being permissive can
   expose implementations to these vulnerabilities.
-/

/-- A pushed response retained across stream reordering (§4.6). A completed response
still needs method-dependent validation if its PUSH_PROMISE arrives later (§4.1.2).
The message state and clean end are recorded from received events, not supplied
as a separate assertion by the receiver. -/
structure PushReception where
  id : Nat
  message : MsgState
  ended : Bool := false
  deriving Repr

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

   The push ID is used in one or more PUSH_PROMISE frames that carry the
   control data and header fields of the request message.  These frames
   are sent on the request stream that generated the push.  This allows
   the server push to be associated with a client request.  When the
   same push ID is promised on multiple request streams, the
   decompressed request field sections MUST contain the same fields in
   the same order, and both the name and the value in each field MUST be
   identical.

   Not all requests can be pushed.  A server MAY push requests that have
   the following properties:

   *  cacheable; see Section 9.2.3 of [HTTP]

   *  safe; see Section 9.2.1 of [HTTP]

   *  does not include request content or a trailer section

   The server MUST include a value in the :authority pseudo-header field
   for which the server is authoritative.  If the client has not yet
   validated the connection for the origin indicated by the pushed
   request, it MUST perform the same verification process it would do
   before sending a request for that origin on the connection; see
   Section 3.3.  If this verification fails, the client MUST NOT
   consider the server authoritative for that origin.

   Clients SHOULD send a CANCEL_PUSH frame upon receipt of a
   PUSH_PROMISE frame carrying a request that is not cacheable, is not
   known to be safe, that indicates the presence of request content, or
   for which it does not consider the server authoritative.  Any
   corresponding responses MUST NOT be used or cached.

   Each pushed response is associated with one or more client requests.
   The push is associated with the request stream on which the
   PUSH_PROMISE frame was received.  The same server push can be
   associated with additional client requests using a PUSH_PROMISE frame
   with the same push ID on multiple request streams.  These
   associations do not affect the operation of the protocol, but they
   MAY be considered by user agents when deciding how to use pushed
   resources.

   Ordering of a PUSH_PROMISE frame in relation to certain parts of the
   response is important.  The server SHOULD send PUSH_PROMISE frames
   prior to sending HEADERS or DATA frames that reference the promised
   responses.  This reduces the chance that a client requests a resource
   that will be pushed by the server.

   Due to reordering, push stream data can arrive before the
   corresponding PUSH_PROMISE frame.  When a client receives a new push
   stream with an as-yet-unknown push ID, both the associated client
   request and the pushed request header fields are unknown.  The client
   can buffer the stream data in expectation of the matching
   PUSH_PROMISE.  The client can use stream flow control (Section 4.1 of
   [QUIC-TRANSPORT]) to limit the amount of data a server may commit to
   the pushed stream.  Clients SHOULD abort reading and discard data
   already read from push streams if no corresponding PUSH_PROMISE frame
   is processed in a reasonable amount of time.

   Pushed responses that are not cacheable MUST NOT be stored by any
   HTTP cache.  They MAY be made available to the application
   separately.
-/

/- RFC 9114 §4.1.2, verbatim:

   A malformed request or response is one that is an otherwise valid
   sequence of frames but is invalid due to:

   *  the presence of prohibited fields or pseudo-header fields,

   *  the absence of mandatory pseudo-header fields,

   *  invalid values for pseudo-header fields,

   *  pseudo-header fields after fields,

   *  an invalid sequence of HTTP messages,

   *  the inclusion of uppercase field names, or

   *  the inclusion of invalid characters in field names or values.

   A request or response that is defined as having content when it
   contains a Content-Length header field (Section 8.6 of [HTTP]) is
   malformed if the value of the Content-Length header field does not
   equal the sum of the DATA frame lengths received.  A response that is
   defined as never having content, even when a Content-Length is
   present, can have a non-zero Content-Length header field even though
   no content is included in DATA frames.

   Intermediaries that process HTTP requests or responses (i.e., any
   intermediary not acting as a tunnel) MUST NOT forward a malformed
   request or response.  Malformed requests or responses that are
   detected MUST be treated as a stream error of type H3_MESSAGE_ERROR.

   For malformed requests, a server MAY send an HTTP response indicating
   the error prior to closing or resetting the stream.  Clients MUST NOT
   accept a malformed response.  Note that these requirements are
   intended to protect against several types of common attacks against
   HTTP; they are deliberately strict because being permissive can
   expose implementations to these vulnerabilities.
-/

/-- Recheck a pushed response once its promised method is known (§4.6, §4.1.2).
The saved final fields determine whether Content-Length applies. A completed body
or trailers require the exact length; an unfinished body may report excess early. -/
def deferredPushCheck (promised : List (Nat × FieldList)) (p : PushReception) :
    List Err × List Err :=
  match promisedMethod promised p.id, p.message.finalFields with
  | some method, some fields =>
    let (bad, len, strict) := contentLengthRule
      (definedWithContent .push (some method) (statusOf fields)) (contentLengthOf fields)
    let m := { p.message with method := some method, contentLength := len, clStrict := strict }
    let (must, may) :=
      if p.ended || m.phase == .trailers then endOfMessage m
      else ([], match len with
                | some n => errIf (decide (n < m.dataLen)) msgErr
                | none => [])
    (errIf bad.must msgErr ++ must, errIf bad.may msgErr ++ may)
  | _, _ => ([], [])

/-! ## 7. Receiving: connection and stream state -/

/- RFC 9000 §2.1, verbatim:

   Streams can be unidirectional or bidirectional.  Unidirectional
   streams carry data in one direction: from the initiator of the stream
   to its peer.  Bidirectional streams allow for data to be sent in both
   directions.

   Streams are identified within a connection by a numeric value,
   referred to as the stream ID.  A stream ID is a 62-bit integer (0 to
   2^62-1) that is unique for all streams on a connection.  Stream IDs
   are encoded as variable-length integers; see Section 16.  A QUIC
   endpoint MUST NOT reuse a stream ID within a connection.

   The least significant bit (0x01) of the stream ID identifies the
   initiator of the stream.  Client-initiated streams have even-numbered
   stream IDs (with the bit set to 0), and server-initiated streams have
   odd-numbered stream IDs (with the bit set to 1).

   The second least significant bit (0x02) of the stream ID
   distinguishes between bidirectional streams (with the bit set to 0)
   and unidirectional streams (with the bit set to 1).

   The two least significant bits from a stream ID therefore identify a
   stream as one of four types, as summarized in Table 1.

                +======+==================================+
                | Bits | Stream Type                      |
                +======+==================================+
                | 0x00 | Client-Initiated, Bidirectional  |
                +------+----------------------------------+
                | 0x01 | Server-Initiated, Bidirectional  |
                +------+----------------------------------+
                | 0x02 | Client-Initiated, Unidirectional |
                +------+----------------------------------+
                | 0x03 | Server-Initiated, Unidirectional |
                +------+----------------------------------+

                          Table 1: Stream ID Types

   The stream space for each type begins at the minimum value (0x00
   through 0x03, respectively); successive streams of each type are
   created with numerically increasing stream IDs.  A stream ID that is
   used out of order results in all streams of that type with lower-
   numbered stream IDs also being opened.
-/

/-- Stream ID types by the two low bits (RFC 9000 §2.1 Table 1): 0x0 client-initiated
bidirectional, 0x1 server-initiated bidirectional, 0x2 client-initiated
unidirectional, 0x3 server-initiated unidirectional. -/
def isClientBidi (sid : Nat) : Bool := sid % 4 == 0

/- RFC 9000 §2.1, verbatim:

   Streams can be unidirectional or bidirectional.  Unidirectional
   streams carry data in one direction: from the initiator of the stream
   to its peer.  Bidirectional streams allow for data to be sent in both
   directions.

   Streams are identified within a connection by a numeric value,
   referred to as the stream ID.  A stream ID is a 62-bit integer (0 to
   2^62-1) that is unique for all streams on a connection.  Stream IDs
   are encoded as variable-length integers; see Section 16.  A QUIC
   endpoint MUST NOT reuse a stream ID within a connection.

   The least significant bit (0x01) of the stream ID identifies the
   initiator of the stream.  Client-initiated streams have even-numbered
   stream IDs (with the bit set to 0), and server-initiated streams have
   odd-numbered stream IDs (with the bit set to 1).

   The second least significant bit (0x02) of the stream ID
   distinguishes between bidirectional streams (with the bit set to 0)
   and unidirectional streams (with the bit set to 1).

   The two least significant bits from a stream ID therefore identify a
   stream as one of four types, as summarized in Table 1.

                +======+==================================+
                | Bits | Stream Type                      |
                +======+==================================+
                | 0x00 | Client-Initiated, Bidirectional  |
                +------+----------------------------------+
                | 0x01 | Server-Initiated, Bidirectional  |
                +------+----------------------------------+
                | 0x02 | Client-Initiated, Unidirectional |
                +------+----------------------------------+
                | 0x03 | Server-Initiated, Unidirectional |
                +------+----------------------------------+

                          Table 1: Stream ID Types

   The stream space for each type begins at the minimum value (0x00
   through 0x03, respectively); successive streams of each type are
   created with numerically increasing stream IDs.  A stream ID that is
   used out of order results in all streams of that type with lower-
   numbered stream IDs also being opened.
-/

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

/-- Server bidirectional stream classification (RFC 9000 §2.1; §6.1). -/
def isServerBidi (sid : Nat) : Bool := sid % 4 == 1

/- RFC 9114 §4.3.1, verbatim:

   ":authority":  Contains the authority portion of the target URI
      (Section 3.2 of [URI]).  The authority MUST NOT include the
      deprecated userinfo subcomponent for URIs of scheme "http" or
      "https".

      To ensure that the HTTP/1.1 request line can be reproduced
      accurately, this pseudo-header field MUST be omitted when
      translating from an HTTP/1.1 request that has a request target in
      a method-specific form; see Section 7.1 of [HTTP].  Clients that
      generate HTTP/3 requests directly SHOULD use the :authority
      pseudo-header field instead of the Host header field.  An
      intermediary that converts an HTTP/3 request to HTTP/1.1 MUST
      create a Host field if one is not present in a request by copying
      the value of the :authority pseudo-header field.

      This pseudo-header field MUST NOT be empty for "http" or "https"
      URIs; "http" or "https" URIs that do not contain a path component
      MUST include a value of / (ASCII 0x2f).  An OPTIONS request that
      does not include a path component includes the value * (ASCII
      0x2a) for the :path pseudo-header field; see Section 7.1 of
      [HTTP].

   All HTTP/3 requests MUST include exactly one value for the :method,
   :scheme, and :path pseudo-header fields, unless the request is a
   CONNECT request; see Section 4.4.

   If the :scheme pseudo-header field identifies a scheme that has a
   mandatory authority component (including "http" and "https"), the
   request MUST contain either an :authority pseudo-header field or a
   Host header field.  If these fields are present, they MUST NOT be
   empty.  If both fields are present, they MUST contain the same value.
   If the scheme does not have a mandatory authority component and none
   is provided in the request target, the request MUST NOT contain the
   :authority pseudo-header or Host header fields.
-/

/-- RFC 9114 section 4.3.1: supported extension schemes carry their
authority requirements. The label identifies the policy in diagnostics;
the executable predicate is intentionally opaque when printed. -/
structure SchemeRules where
  label : String := "base"
  mandatoryAuthority : Bytes → Bool := fun _ => false

instance : Repr SchemeRules where
  reprPrec rules _ := repr rules.label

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

/-- Connection state the receiving rules depend on (§6, §7, §8). -/
structure ConnState where
  role : Role
  schemes : SchemeRules := {}
  pushRules : PushRules := {}
  /-- Requests whose data has reached an application layer (§4.1.1). -/
  processedRequests : List Nat := []
  /-- Whether the peer has opened its control stream (§6.2.1). -/
  peerControlOpened : Bool := false
  /-- Whether the peer has opened its QPACK encoder stream, and its QPACK decoder
  stream (RFC 9204 §4.2: "Receipt of a second instance of either stream type MUST be
  treated as a connection error of type H3_STREAM_CREATION_ERROR"). -/
  peerQpackEncoderOpened : Bool := false
  peerQpackDecoderOpened : Bool := false
  /-- The peer's SETTINGS parameters, once received (§7.2.4). -/
  peerSettings : Option (List Setting) := none
  /-- The local receive field-section limit (sections 4.2.2 and 10.5.1).
  Exceeding the advisory setting may be treated as malformed; it does not
  make the frame's wire encoding invalid. -/
  receiveFieldLimit : Option Nat := none
  /-- The current maximum push ID. For a client, the largest value it has sent in
  MAX_PUSH_ID (recorded by `step` on a `.sent` event); for a server, the largest it
  has received. `none` until the first MAX_PUSH_ID: "The maximum push ID is unset
  when an HTTP/3 connection is created" (§7.2.7). -/
  maxPushId : Option Nat := none
  /-- Push IDs promised so far, with the decompressed request field list. For a
  server, the promises it has sent (§7.2.3), recorded by `step` on a `.sent` event;
  for a client, the promises it has received (§7.2.5). -/
  promised : List (Nat × FieldList) := []
  /-- Actual HTTP-owner decisions for promises processed through decoded-field
  input. Raw promised fields remain available for exact duplicate comparison. -/
  pushUsability : List (Nat × Bool) := []
  /-- Client: push IDs already seen in a push stream header (§6.2.2). -/
  pushStreamIds : List Nat := []
  /-- Received push message progress, including clean completion before the promise
  arrives (§4.6, §4.1.2). -/
  receivedPushes : List PushReception := []
  /-- Completed pushes the client has consumed and discarded. Later promises
  for these IDs are ignored (section 7.2.5); QPACK is still processed. -/
  discardedPushIds : List Nat := []
  /-- The identifier in the last GOAWAY received (§5.2). Since a GOAWAY may never carry
  a larger identifier than an earlier one, this is the smallest received. -/
  lastGoaway : Option Nat := none
  /-- The smallest identifier this endpoint has sent in a GOAWAY (§5.2), recorded by
  `step` on a `.sent` event: a stream ID from a server, a push ID from a client. -/
  sentGoaway : Option Nat := none
  /-- Client: the settings it complied with for 0-RTT, when the server accepted its
  0-RTT data (§7.2.4.2). -/
  zeroRttAccepted : Option (List Setting) := none
  deriving Repr

/- RFC 9114 §7.2.5, verbatim:

   The PUSH_PROMISE frame (type=0x05) is used to carry a promised
   request header section from server to client on a request stream.

   PUSH_PROMISE Frame {
     Type (i) = 0x05,
     Length (i),
     Push ID (i),
     Encoded Field Section (..),
   }

                        Figure 8: PUSH_PROMISE Frame

   The payload consists of:

   Push ID:  A variable-length integer that identifies the server push
      operation.  A push ID is used in push stream headers (Section 4.6)
      and CANCEL_PUSH frames.

   Encoded Field Section:  QPACK-encoded request header fields for the
      promised response.  See [QPACK] for more details.

   A server MUST NOT use a push ID that is larger than the client has
   provided in a MAX_PUSH_ID frame (Section 7.2.7).  A client MUST treat
   receipt of a PUSH_PROMISE frame that contains a larger push ID than
   the client has advertised as a connection error of H3_ID_ERROR.

   A server MAY use the same push ID in multiple PUSH_PROMISE frames.
   If so, the decompressed request header sets MUST contain the same
   fields in the same order, and both the name and the value in each
   field MUST be exact matches.  Clients SHOULD compare the request
   header sections for resources promised multiple times.  If a client
   receives a push ID that has already been promised and detects a
   mismatch, it MUST respond with a connection error of type
   H3_GENERAL_PROTOCOL_ERROR.  If the decompressed field sections match
   exactly, the client SHOULD associate the pushed content with each
   stream on which a PUSH_PROMISE frame was received.

   Allowing duplicate references to the same push ID is primarily to
   reduce duplication caused by concurrent requests.  A server SHOULD
   avoid reusing a push ID over a long period.  Clients are likely to
   consume server push responses and not retain them for reuse over
   time.  Clients that see a PUSH_PROMISE frame that uses a push ID that
   they have already consumed and discarded are forced to ignore the
   promise.

   If a PUSH_PROMISE frame is received on the control stream, the client
   MUST respond with a connection error of type H3_FRAME_UNEXPECTED.

   A client MUST NOT send a PUSH_PROMISE frame.  A server MUST treat the
   receipt of a PUSH_PROMISE frame as a connection error of type
   H3_FRAME_UNEXPECTED.

   See Section 4.6 for a description of the overall server push
   mechanism.
-/

/-- Section 7.2.5 allows a client to discard a consumed push. Completion
comes from a recorded receive transition, not a new wire assertion. -/
def CanDiscardPush (c : ConnState) (id : Nat) : Prop :=
  c.role = .client ∧ ∃ received ∈ c.receivedPushes,
    received.id = id ∧ received.ended = true

def discardPush (c : ConnState) (id : Nat) : ConnState :=
  { c with
    discardedPushIds := id :: c.discardedPushIds.filter (fun old => old != id)
    receivedPushes := c.receivedPushes.filter (fun received => received.id != id) }

/-- This local lifecycle action consumes retained response progress.
The raw promise history remains available for connection rules. -/
def DiscardPushTransition (before : ConnState) (id : Nat) (after : ConnState) : Prop :=
  CanDiscardPush before id ∧ after = discardPush before id

/- RFC 9114 §5.2, verbatim:

   Even when a connection is not idle, either endpoint can decide to
   stop using the connection and initiate a graceful connection close.
   Endpoints initiate the graceful shutdown of an HTTP/3 connection by
   sending a GOAWAY frame.  The GOAWAY frame contains an identifier that
   indicates to the receiver the range of requests or pushes that were
   or might be processed in this connection.  The server sends a client-
   initiated bidirectional stream ID; the client sends a push ID.
   Requests or pushes with the indicated identifier or greater are
   rejected (Section 4.1.1) by the sender of the GOAWAY.  This
   identifier MAY be zero if no requests or pushes were processed.
-/

/-- Whether a request or push is at or above the identifier of a GOAWAY `g` (§5.2):
"Requests or pushes with the indicated identifier or greater are rejected (Section
4.1.1) by the sender of the GOAWAY." -/
def goawayCovers (g : Option Nat) (id : Nat) : Bool :=
  match g with
  | some n => decide (n ≤ id)
  | none => false

/- RFC 9114 §5.2, verbatim:

   Even when a connection is not idle, either endpoint can decide to
   stop using the connection and initiate a graceful connection close.
   Endpoints initiate the graceful shutdown of an HTTP/3 connection by
   sending a GOAWAY frame.  The GOAWAY frame contains an identifier that
   indicates to the receiver the range of requests or pushes that were
   or might be processed in this connection.  The server sends a client-
   initiated bidirectional stream ID; the client sends a push ID.
   Requests or pushes with the indicated identifier or greater are
   rejected (Section 4.1.1) by the sender of the GOAWAY.  This
   identifier MAY be zero if no requests or pushes were processed.

   The information in the GOAWAY frame enables a client and server to
   agree on which requests or pushes were accepted prior to the shutdown
   of the HTTP/3 connection.  Upon sending a GOAWAY frame, the endpoint
   SHOULD explicitly cancel (see Sections 4.1.1 and 7.2.3) any requests
   or pushes that have identifiers greater than or equal to the one
   indicated, in order to clean up transport state for the affected
   streams.  The endpoint SHOULD continue to do so as more requests or
   pushes arrive.

   Endpoints MUST NOT initiate new requests or promise new pushes on the
   connection after receipt of a GOAWAY frame from the peer.  Clients
   MAY establish a new connection to send additional requests.

      Servers MAY reject individual requests on streams below the
      indicated ID if these requests were not processed.

   *  If a server receives a GOAWAY frame after having promised pushes
      with a push ID greater than or equal to the identifier contained
      in the GOAWAY frame, those pushes will not be accepted.

   Servers SHOULD send a GOAWAY frame when the closing of a connection
   is known in advance, even if the advance notice is small, so that the
   remote peer can know whether or not a request has been partially
   processed.  For example, if an HTTP client sends a POST at the same
   time that a server closes a QUIC connection, the client cannot know
   if the server started to process that POST request if the server does
   not send a GOAWAY frame to indicate what streams it might have acted
   on.

   An endpoint MAY send multiple GOAWAY frames indicating different
   identifiers, but the identifier in each frame MUST NOT be greater
   than the identifier in any previous frame, since clients might
   already have retried unprocessed requests on another HTTP connection.
   Receiving a GOAWAY containing a larger identifier than previously
   received MUST be treated as a connection error of type H3_ID_ERROR.

   A client has more flexibility in the value it chooses for the Push ID
   field in a GOAWAY that it sends.  A value of 2^62-1 indicates that
   the server can continue fulfilling pushes that have already been
   promised.  A smaller value indicates the client will reject pushes
   with push IDs greater than or equal to this value.  Like the server,
   the client MAY send subsequent GOAWAY frames so long as the specified
   push ID is no greater than any previously sent value.

   Once all accepted requests and pushes have been processed, the
   endpoint can permit the connection to become idle, or it MAY initiate
   an immediate closure of the connection.  An endpoint that completes a
   graceful shutdown SHOULD use the H3_NO_ERROR error code when closing
   the connection.
-/

/- RFC 9114 §5.4, verbatim:

   For various reasons, the QUIC transport could indicate to the
   application layer that the connection has terminated.  This might be
   due to an explicit closure by the peer, a transport-level error, or a
   change in network topology that interrupts connectivity.

   If a connection terminates without a GOAWAY frame, clients MUST
   assume that any request that was sent, whether in whole or in part,
   might have been processed.
-/

/-- What the peer's GOAWAY says about one of this endpoint's requests (a client, by
stream ID) or pushes (a server, by push ID) (§5.2, §5.4). -/
inductive GoawayFate where
  /-- At or above the identifier: rejected by the peer. For a request, "those requests
  will not be processed. Clients can safely retry unprocessed requests on a different
  HTTP connection"; for a push, "those pushes will not be accepted". -/
  | rejected
  /-- Below the identifier, or no GOAWAY received: "Requests on stream IDs less than
  the stream ID in a GOAWAY frame from the server might have been processed"; "If a
  connection terminates without a GOAWAY frame, clients MUST assume that any request
  that was sent, whether in whole or in part, might have been processed" (§5.4). -/
  | mightBeProcessed
  deriving DecidableEq, Repr

/- RFC 9114 §5.4, verbatim:

   If a connection terminates without a GOAWAY frame, clients MUST
   assume that any request that was sent, whether in whole or in part,
   might have been processed.
-/

/-- See `GoawayFate`. A later GOAWAY with a lower identifier, a reset with
H3_REQUEST_REJECTED (`codeMeanings`) or a response settles a request below the
identifier (§5.2). -/
def goawayFate (c : ConnState) (id : Nat) : GoawayFate :=
  if goawayCovers c.lastGoaway id then .rejected else .mightBeProcessed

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

/-- What a receiver is reading on one stream (§6). -/
inductive StreamState where
  /-- A stream the receiver has not seen yet. -/
  | fresh
  /-- A peer-initiated unidirectional stream whose type has not been read (§6.2). -/
  | awaitingType
  /-- Client: a push stream whose push ID has not been read (§6.2.2). -/
  | awaitingPushId
  /-- The peer's control stream; `settingsSeen` once its first frame was SETTINGS
  (§6.2.1). -/
  | control (settingsSeen : Bool)
  /-- Server: request stream `sid`, reading the request (§6.1, §4.1). `askedRejected`
  once the server closed a direction of this stream with H3_REQUEST_REJECTED
  (§4.1.1). -/
  | request (sid : Nat) (m : MsgState) (askedRejected : Bool)
  /-- Client: one of its request streams, reading the response (§4.1). -/
  | response (m : MsgState)
  /-- Client: a push stream for `pushId`, reading the pushed response (§6.2.2, §4.1). -/
  | push (pushId : Nat) (m : MsgState)
  /-- The peer's QPACK encoder or decoder stream; its content is RFC 9204's, and its
  closure is a connection error (RFC 9204 §4.2). -/
  | qpack
  /-- A unidirectional stream of unknown type being discarded (§6.2), or a request or
  push stream the receiver rejected or cancelled. -/
  | discarded
  /-- A unidirectional stream this endpoint opened, of kind `k`: its control stream,
  a push stream (server), a QPACK stream or a reserved one. The receiver sees only the
  peer's STOP_SENDING on it and the closing of its sending part. -/
  | own (k : AbortStream)
  deriving DecidableEq, Repr

end Http3Spec

end
