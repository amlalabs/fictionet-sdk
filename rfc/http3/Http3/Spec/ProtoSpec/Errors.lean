import Http3.Spec.ProtoSpec.Streams

section

namespace Http3Spec

/-! ## 3. Error codes (§8, §8.1, §11.2.3 Table 4) -/

/- RFC 9114 §8.1, verbatim:

   Error codes of the format 0x1f * N + 0x21 for non-negative integer
   values of N are reserved to exercise the requirement that unknown
   error codes be treated as equivalent to H3_NO_ERROR (Section 9).
   Implementations SHOULD select an error code from this space with some
   probability when they would have sent H3_NO_ERROR.
-/

/-- The HTTP/3 error codes (§8.1). -/
inductive H3Error where
  /-- H3_NO_ERROR: no error. -/
  | noError
  /-- H3_GENERAL_PROTOCOL_ERROR: protocol violation with no more specific code. -/
  | generalProtocolError
  /-- H3_INTERNAL_ERROR: internal error in the HTTP stack. -/
  | internalError
  /-- H3_STREAM_CREATION_ERROR: the peer created a stream that will not be accepted. -/
  | streamCreationError
  /-- H3_CLOSED_CRITICAL_STREAM: a stream required by the connection was closed or reset. -/
  | closedCriticalStream
  /-- H3_FRAME_UNEXPECTED: a frame not permitted in the current state or on the stream. -/
  | frameUnexpected
  /-- H3_FRAME_ERROR: a frame that fails the layout requirements or has an invalid size. -/
  | frameError
  /-- H3_EXCESSIVE_LOAD: the peer behaves in a way that might generate excessive load. -/
  | excessiveLoad
  /-- H3_ID_ERROR: a stream ID or push ID was used incorrectly. -/
  | idError
  /-- H3_SETTINGS_ERROR: an error in the payload of a SETTINGS frame. -/
  | settingsError
  /-- H3_MISSING_SETTINGS: no SETTINGS frame at the beginning of the control stream. -/
  | missingSettings
  /-- H3_REQUEST_REJECTED: request rejected without application processing. -/
  | requestRejected
  /-- H3_REQUEST_CANCELLED: the request or its response is cancelled. -/
  | requestCancelled
  /-- H3_REQUEST_INCOMPLETE: the client's stream ended without a full request. -/
  | requestIncomplete
  /-- H3_MESSAGE_ERROR: a malformed HTTP message. -/
  | messageError
  /-- H3_CONNECT_ERROR: the TCP connection for a CONNECT request was reset or closed. -/
  | connectError
  /-- H3_VERSION_FALLBACK: the operation cannot be served over HTTP/3. -/
  | versionFallback
  deriving DecidableEq, Repr

/- RFC 9114 §8.1, verbatim:

   Error codes of the format 0x1f * N + 0x21 for non-negative integer
   values of N are reserved to exercise the requirement that unknown
   error codes be treated as equivalent to H3_NO_ERROR (Section 9).
   Implementations SHOULD select an error code from this space with some
   probability when they would have sent H3_NO_ERROR.
-/

/- RFC 9114 §11.2.3, verbatim:

   Registrations for error codes are required to include a description
   of the error code.  An expert reviewer is advised to examine new
   registrations for possible duplication with existing error codes.
   Use of existing registrations is to be encouraged, but not mandated.
   Use of values that are registered in the "HTTP/2 Error Code" registry
   is discouraged, and expert reviewers MAY reject such registrations.

   In addition to common fields as described in Section 11.2, this
   registry includes two additional fields.  Permanent registrations in
   this registry MUST include the following field:

   Each code of the format 0x1f * N + 0x21 for non-negative integer
   values of N (that is, 0x21, 0x40, ..., through 0x3ffffffffffffffe)
   MUST NOT be assigned by IANA and MUST NOT appear in the listing of
   assigned values.
-/

/-- The wire value of each error code (§8.1, §11.2.3 Table 4). -/
def H3Error.code : H3Error → Nat
  | .noError => 0x0100
  | .generalProtocolError => 0x0101
  | .internalError => 0x0102
  | .streamCreationError => 0x0103
  | .closedCriticalStream => 0x0104
  | .frameUnexpected => 0x0105
  | .frameError => 0x0106
  | .excessiveLoad => 0x0107
  | .idError => 0x0108
  | .settingsError => 0x0109
  | .missingSettings => 0x010a
  | .requestRejected => 0x010b
  | .requestCancelled => 0x010c
  | .requestIncomplete => 0x010d
  | .messageError => 0x010e
  | .connectError => 0x010f
  | .versionFallback => 0x0110

/- RFC 9114 §8.1, verbatim:

   Error codes of the format 0x1f * N + 0x21 for non-negative integer
   values of N are reserved to exercise the requirement that unknown
   error codes be treated as equivalent to H3_NO_ERROR (Section 9).
   Implementations SHOULD select an error code from this space with some
   probability when they would have sent H3_NO_ERROR.
-/

/-- All error codes, in code order (§8.1). -/
def H3Error.all : List H3Error :=
  [.noError, .generalProtocolError, .internalError, .streamCreationError,
   .closedCriticalStream, .frameUnexpected, .frameError, .excessiveLoad, .idError,
   .settingsError, .missingSettings, .requestRejected, .requestCancelled,
   .requestIncomplete, .messageError, .connectError, .versionFallback]

/- RFC 9114 §8.1, verbatim:

   Error codes of the format 0x1f * N + 0x21 for non-negative integer
   values of N are reserved to exercise the requirement that unknown
   error codes be treated as equivalent to H3_NO_ERROR (Section 9).
   Implementations SHOULD select an error code from this space with some
   probability when they would have sent H3_NO_ERROR.
-/

/-- The error code a wire value names, if it is one this document defines (§8.1). The
reserved codes 0x1f * N + 0x21 are not defined codes (§8.1). -/
def knownErrorCode (n : Nat) : Option H3Error := H3Error.all.find? (fun e => e.code == n)

/- RFC 9114 §8, verbatim:

   Because new error codes can be defined without negotiation (see
   Section 9), use of an error code in an unexpected context or receipt
   of an unknown error code MUST be treated as equivalent to
   H3_NO_ERROR.  However, closing a stream can have other effects
   regardless of the error code; for example, see Section 4.1.
-/

/-- The meaning of a received error code taken alone. "... receipt of an unknown error
code MUST be treated as equivalent to H3_NO_ERROR" (§8). The context rule is in
`codeMeanings`. -/
def interpretErrorCode (n : Nat) : H3Error :=
  match knownErrorCode n with
  | some e => e
  | none => .noError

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

/- RFC 9114 §6.2.1, verbatim:

   A control stream is indicated by a stream type of 0x00.  Data on this
   stream consists of HTTP/3 frames, as defined in Section 7.2.

   Each side MUST initiate a single control stream at the beginning of
   the connection and send its SETTINGS frame as the first frame on this
   stream.  If the first frame of the control stream is any other frame
   type, this MUST be treated as a connection error of type
   H3_MISSING_SETTINGS.  Only one control stream per peer is permitted;
   receipt of a second stream claiming to be a control stream MUST be
   treated as a connection error of type H3_STREAM_CREATION_ERROR.  The
   sender MUST NOT close the control stream, and the receiver MUST NOT
   request that the sender close the control stream.  If either control
   stream is closed at any point, this MUST be treated as a connection
   error of type H3_CLOSED_CRITICAL_STREAM.  Connection errors are
   described in Section 8.

   Because the contents of the control stream are used to manage the
   behavior of other streams, endpoints SHOULD provide enough flow-
   control credit to keep the peer's control stream from becoming
   blocked.

   A pair of unidirectional streams is used rather than a single
   bidirectional stream.  This allows either peer to send data as soon
   as it is able.  Depending on whether 0-RTT is available on the QUIC
   connection, either client or server might be able to send stream data
   first.
-/

/- RFC 9204 §4.2, verbatim:

   QPACK defines two unidirectional stream types:

   *  An encoder stream is a unidirectional stream of type 0x02.  It
      carries an unframed sequence of encoder instructions from encoder
      to decoder.

   *  A decoder stream is a unidirectional stream of type 0x03.  It
      carries an unframed sequence of decoder instructions from decoder
      to encoder.

   HTTP/3 endpoints contain a QPACK encoder and decoder.  Each endpoint
   MUST initiate, at most, one encoder stream and, at most, one decoder
   stream.  Receipt of a second instance of either stream type MUST be
   treated as a connection error of type H3_STREAM_CREATION_ERROR.

   The sender MUST NOT close either of these streams, and the receiver
   MUST NOT request that the sender close either of these streams.
   Closure of either unidirectional stream type MUST be treated as a
   connection error of type H3_CLOSED_CRITICAL_STREAM.

   An endpoint MAY avoid creating an encoder stream if it will not be
   used (for example, if its encoder does not wish to use the dynamic
   table or if the maximum size of the dynamic table permitted by the
   peer is zero).

   An endpoint MAY avoid creating a decoder stream if its decoder sets
   the maximum capacity of the dynamic table to zero.

   An endpoint MUST allow its peer to create an encoder stream and a
   decoder stream even if the connection's settings prevent their use.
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

/-- The kind of stream an error code on RESET_STREAM or STOP_SENDING refers to: a request
stream (§6.1), a push stream (§6.2.2), a control stream (§6.2.1), a QPACK stream (RFC
9204 §4.2), or another unidirectional stream (unknown or reserved type, or one whose
type was not read yet, §6.2). -/
inductive AbortStream where
  | request
  | push
  | control
  | qpack
  | other
  deriving DecidableEq, Repr

/- RFC 9114 §8.1, verbatim:

   The following error codes are defined for use when abruptly
   terminating streams, aborting reading of streams, or immediately
   closing HTTP/3 connections.
-/

/-- Where an endpoint receives or sends an HTTP/3 error code (RFC 9114 §8, §8.1:
codes are used "when abruptly terminating streams, aborting reading of streams, or
immediately closing HTTP/3 connections"): in a CONNECTION_CLOSE frame (RFC 9000 §19.19), on a
RESET_STREAM (RFC 9000 §19.4) or on a STOP_SENDING (RFC 9000 §19.5) for a stream. -/
inductive CodeSite where
  | connClose
  | resetStream (k : AbortStream)
  | stopSending (k : AbortStream)
  deriving DecidableEq, Repr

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

/-- Whether a site is an abort of a request stream, in either direction (§8, §6.1). -/
def CodeSite.onRequest : CodeSite → Bool
  | .resetStream .request | .stopSending .request => true
  | _ => false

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

/-- Whether a site is an abort of a request or push stream (§8, §6.1, §6.2.2). -/
def CodeSite.onMessage : CodeSite → Bool
  | .resetStream .request | .stopSending .request
  | .resetStream .push | .stopSending .push => true
  | _ => false

/- RFC 9114 §4.1.1, verbatim:

   Client SHOULD use the error code H3_REQUEST_CANCELLED to cancel
   requests.  Upon receipt of this error code, a server MAY abruptly
   terminate the response using the error code H3_REQUEST_REJECTED if no
   processing was performed.  Clients MUST NOT use the
   H3_REQUEST_REJECTED error code, except when a server has requested
   closure of the request stream with this error code.
-/

/- RFC 9114 §8, verbatim:

   Because new error codes can be defined without negotiation (see
   Section 9), use of an error code in an unexpected context or receipt
   of an unknown error code MUST be treated as equivalent to
   H3_NO_ERROR.  However, closing a stream can have other effects
   regardless of the error code; for example, see Section 4.1.
-/

/- RFC 9114 §8.1, verbatim:

   H3_REQUEST_INCOMPLETE (0x010d):  The client's stream terminated
      without containing a fully formed request.
-/

/- RFC 9114 §8.1, verbatim:

   H3_VERSION_FALLBACK (0x0110):  The requested operation cannot be
      served over HTTP/3.  The peer should retry over HTTP/1.1.
-/

/-- A known code that arrives in a context the RFC rules out for it. `role` is the
receiver; `askedRejected` says the receiver (a server) had itself closed a direction
of this request stream with H3_REQUEST_REJECTED.

* H3_REQUEST_REJECTED received by a server on a request stream: "Clients MUST NOT use
  the H3_REQUEST_REJECTED error code, except when a server has requested closure of
  the request stream with this error code" (§4.1.1). The RFC does not say which frame
  the server's request is, so both a STOP_SENDING and a RESET_STREAM by the server with
  that code count.
* H3_REQUEST_INCOMPLETE received by a server: the code means "The client's stream
  terminated without containing a fully formed request" (§8.1), the server's complaint
  about the client's request stream (§4.1).
* H3_VERSION_FALLBACK received by a server: "The peer should retry over HTTP/1.1"
  (§8.1); retrying a request is the client's act, so only a server sends it.
* H3_MISSING_SETTINGS, H3_SETTINGS_ERROR and H3_CLOSED_CRITICAL_STREAM on a stream
  abort: they name conditions of the control streams and SETTINGS (§8.1), which the
  RFC makes connection errors only (§6.2.1, §7.2.4, §7.2.4.1, §7.2.4.2). -/
def unexpectedCode (role : Role) (site : CodeSite) (askedRejected : Bool) : H3Error → Bool
  | .requestRejected => role == .server && site.onRequest && !askedRejected
  | .requestIncomplete => role == .server
  | .versionFallback => role == .server
  | .missingSettings | .settingsError | .closedCriticalStream => site != .connClose
  | _ => false

/- RFC 9114 §4.1, verbatim:

   When a stream is closed, this indicates the end of the final HTTP
   message.  Because some messages are large or unbounded, endpoints
   SHOULD begin processing partial HTTP messages once enough of the
   message has been received to make progress.  If a client-initiated
   stream terminates without enough of the HTTP message to provide a
   complete response, the server SHOULD abort its response stream with
   the error code H3_REQUEST_INCOMPLETE.
-/

/- RFC 9114 §4.1.1, verbatim:

   Client SHOULD use the error code H3_REQUEST_CANCELLED to cancel
   requests.  Upon receipt of this error code, a server MAY abruptly
   terminate the response using the error code H3_REQUEST_REJECTED if no
   processing was performed.  Clients MUST NOT use the
   H3_REQUEST_REJECTED error code, except when a server has requested
   closure of the request stream with this error code.
-/

/- RFC 9114 §4.4, verbatim:

   A TCP connection error is signaled by abruptly terminating the
   stream.  A proxy treats any error in the TCP connection, which
   includes receiving a TCP segment with the RST bit set, as a stream
   error of type H3_CONNECT_ERROR.
-/

/- RFC 9114 §8, verbatim:

   An endpoint MAY choose to treat a stream error as a connection error
   under certain circumstances, closing the entire connection in
   response to a condition on a single stream.  Implementations need to
   consider the impact on outstanding requests before making this
   choice.
-/

/- RFC 9114 §8.1, verbatim:

   H3_NO_ERROR (0x0100):  No error.  This is used when the connection or
      stream needs to be closed, but there is no error to signal.
-/

/-- A known code in a context where the RFC itself uses it.

* H3_NO_ERROR anywhere: "used when the connection or stream needs to be closed, but
  there is no error to signal" (§8.1).
* H3_REQUEST_CANCELLED on a request or push stream abort, in either direction (§4.1.1,
  §4.6, §7.2.3).
* H3_REQUEST_REJECTED received by a client on a request stream abort, in either
  direction (§4.1.1: the server "SHOULD abort its response stream" with it, and a
  server may also request "closure of the request stream with this error code",
  which is a STOP_SENDING), and received by a server that had asked for it (§4.1.1).
* H3_REQUEST_INCOMPLETE received by a client on a request stream abort (§4.1).
* H3_MESSAGE_ERROR on a request or push stream abort (§4.1.2).
* H3_CONNECT_ERROR received by a client on a request stream abort, in either
  direction: "A TCP connection error is signaled by abruptly terminating the stream"
  (§4.4), which resets the sending part and aborts reading (§4.1.1).
* The stream-error codes H3_REQUEST_INCOMPLETE (received by a client, §4.1),
  H3_MESSAGE_ERROR (§4.1.2) and H3_CONNECT_ERROR (received by a client, §4.4) in a
  connection close: "An endpoint MAY choose to treat a stream error as a connection
  error" (§8).
* H3_STREAM_CREATION_ERROR in a connection close (§6.1, §6.2.1, §6.2.2) and on a
  STOP_SENDING for an unknown unidirectional stream (§6.2).
* The codes of the connection errors of §4 to §7 and §8.1 (H3_GENERAL_PROTOCOL_ERROR,
  H3_INTERNAL_ERROR, H3_CLOSED_CRITICAL_STREAM, H3_FRAME_UNEXPECTED, H3_FRAME_ERROR,
  H3_EXCESSIVE_LOAD, H3_ID_ERROR, H3_SETTINGS_ERROR, H3_MISSING_SETTINGS) in a
  connection close.
* H3_VERSION_FALLBACK received by a client (§8.1). -/
def expectedCode (role : Role) (site : CodeSite) (askedRejected : Bool) : H3Error → Bool
  | .noError => true
  | .requestCancelled => site.onMessage || site == .connClose
  | .requestRejected =>
    (role == .client && (site.onRequest || site == .connClose)) ||
    (role == .server && site.onRequest && askedRejected)
  | .requestIncomplete => role == .client && (site.onRequest || site == .connClose)
  | .messageError => site.onMessage || site == .connClose
  | .connectError => role == .client && (site.onRequest || site == .connClose)
  | .streamCreationError => site == .connClose || site == .stopSending .other
  | .generalProtocolError | .internalError | .excessiveLoad => true
  | .closedCriticalStream | .frameUnexpected
  | .frameError | .idError | .settingsError | .missingSettings =>
    site == .connClose
  | .versionFallback => role == .client && (site.onRequest || site == .connClose)

/- RFC 9114 §8, verbatim:

   Because new error codes can be defined without negotiation (see
   Section 9), use of an error code in an unexpected context or receipt
   of an unknown error code MUST be treated as equivalent to
   H3_NO_ERROR.  However, closing a stream can have other effects
   regardless of the error code; for example, see Section 4.1.
-/

/-- The meanings a receiver may give a received error code (§8): "use of an error code in
an unexpected context or receipt of an unknown error code MUST be treated as
equivalent to H3_NO_ERROR".

* An unknown code (the reserved codes 0x1f * N + 0x21 included): H3_NO_ERROR only.
* A known code in a context the RFC rules out (`unexpectedCode`): H3_NO_ERROR only.
* A known code in a context where the RFC uses it (`expectedCode`): that code only.
* Any other known code: H3_NO_ERROR, since its context does not match the condition
  it describes (§8, §8.1). General protocol, internal and load errors can arise on
  streams as well as connections; request-specific codes cannot describe an
  unrelated unidirectional stream.

"However, closing a stream can have other effects regardless of the error code"
(§8): the meaning of the code does not undo the reset or the close.

The optional CONNECT context is absent when the caller has no request
metadata. A known non-CONNECT request cannot give H3_CONNECT_ERROR its TCP
tunnel meaning. Stateful HTTP/3 receivers supply their actual method. -/
def codeMeanings (role : Role) (site : CodeSite) (askedRejected : Bool) (n : Nat)
    (connectRequest : Option Bool := none) :
    List H3Error :=
  match knownErrorCode n with
  | none => [.noError]
  | some e =>
    if e = .connectError ∧ connectRequest = some false then [.noError]
    else if unexpectedCode role site askedRejected e then [.noError]
    else if expectedCode role site askedRejected e then [e]
    else [.noError]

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

/-- The rules on which code an endpoint may send at a site (§4.1.1). `processed` says
the server passed some data of the request "to some higher layer of software that
might have taken some action as a result" (§4.1.1); `peerAskedRejected` says the
server closed a direction of this request stream with H3_REQUEST_REJECTED.

* "Servers MUST NOT use the H3_REQUEST_REJECTED error code for requests that were
  partially or fully processed."
* "Clients MUST NOT use the H3_REQUEST_REJECTED error code, except when a server has
  requested closure of the request stream with this error code." -/
def CanSendCode (role : Role) (site : CodeSite) (processed peerAskedRejected : Bool)
    (e : H3Error) : Prop :=
  e = .requestRejected →
    (role = .server → processed = false) ∧
    (role = .client → site.onRequest = true ∧ peerAskedRejected = true)

/- RFC 9114 §6.2.3, verbatim:

   The payload and length of the stream are selected in any manner the
   sending implementation chooses.  When sending a reserved stream type,
   the implementation MAY either terminate the stream cleanly or reset
   it.  When resetting the stream, either the H3_NO_ERROR error code or
   a reserved error code (Section 8.1) SHOULD be used.
-/

/- RFC 9114 §8.1, verbatim:

   Error codes of the format 0x1f * N + 0x21 for non-negative integer
   values of N are reserved to exercise the requirement that unknown
   error codes be treated as equivalent to H3_NO_ERROR (Section 9).
   Implementations SHOULD select an error code from this space with some
   probability when they would have sent H3_NO_ERROR.
-/

/-- The codes an endpoint may put on the wire when it means H3_NO_ERROR: 0x0100 itself
or a reserved code, which "Implementations SHOULD select ... with some probability
when they would have sent H3_NO_ERROR" (§8.1). -/
def NoErrorCodeChoice (n : Nat) : Prop := n = H3Error.noError.code ∨ (isGrease n = true ∧ n ≤ varintMax)


end Http3Spec

end
