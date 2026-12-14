import Http3.Spec.colState.Part4

section

namespace Http3Spec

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

/- RFC 9114 §4.6, verbatim:

   Clients SHOULD send a CANCEL_PUSH frame upon receipt of a
   PUSH_PROMISE frame carrying a request that is not cacheable, is not
   known to be safe, that indicates the presence of request content, or
   for which it does not consider the server authoritative.  Any
   corresponding responses MUST NOT be used or cached.
-/

/- RFC 9114 §5.2, verbatim:

   The information in the GOAWAY frame enables a client and server to
   agree on which requests or pushes were accepted prior to the shutdown
   of the HTTP/3 connection.  Upon sending a GOAWAY frame, the endpoint
   SHOULD explicitly cancel (see Sections 4.1.1 and 7.2.3) any requests
   or pushes that have identifiers greater than or equal to the one
   indicated, in order to clean up transport state for the affected
   streams.  The endpoint SHOULD continue to do so as more requests or
   pushes arrive.
-/

/- RFC 9114 §5.2, verbatim:

   Some requests or pushes might already be in transit:

   *  Upon receipt of a GOAWAY frame, if the client has already sent
      requests with a stream ID greater than or equal to the identifier
      contained in the GOAWAY frame, those requests will not be
      processed.  Clients can safely retry unprocessed requests on a
      different HTTP connection.  A client that is unable to retry
      requests loses all requests that are in flight when the server
      closes the connection.
-/

/- RFC 9114 §5.2, verbatim:

   A client has more flexibility in the value it chooses for the Push ID
   field in a GOAWAY that it sends.  A value of 2^62-1 indicates that
   the server can continue fulfilling pushes that have already been
   promised.  A smaller value indicates the client will reject pushes
   with push IDs greater than or equal to this value.  Like the server,
   the client MAY send subsequent GOAWAY frames so long as the specified
   push ID is no greater than any previously sent value.
-/

/- RFC 9114 §6.1, verbatim:

   HTTP/3 does not use server-initiated bidirectional streams, though an
   extension could define a use for these streams.  Clients MUST treat
   receipt of a server-initiated bidirectional stream as a connection
   error of type H3_STREAM_CREATION_ERROR unless such an extension has
   been negotiated.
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

/- RFC 9114 §6.2, verbatim:

   As certain stream types can affect connection state, a recipient
   SHOULD NOT discard data from incoming unidirectional streams prior to
   reading the stream type.
-/

/- RFC 9114 §6.2, verbatim:

   A sender can close or reset a unidirectional stream unless otherwise
   specified.  A receiver MUST tolerate unidirectional streams being
   closed or reset prior to the reception of the unidirectional stream
   header.
-/

/- RFC 9114 §6.2.1, verbatim:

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
-/

/- RFC 9114 §6.2.2, verbatim:

   Only servers can push; if a server receives a client-initiated push
   stream, this MUST be treated as a connection error of type
   H3_STREAM_CREATION_ERROR.
-/

/- RFC 9114 §6.2.2, verbatim:

   A client SHOULD NOT abort reading on a push stream prior to reading
   the push stream header, as this could lead to disagreement between
   client and server on which push IDs have already been consumed.
-/

/- RFC 9114 §6.2.2, verbatim:

   Each push ID MUST only be used once in a push stream header.  If a
   client detects that a push stream header includes a push ID that was
   used in another push stream header, the client MUST treat this as a
   connection error of type H3_ID_ERROR.
-/

/- RFC 9114 §6.2.3, verbatim:

   Stream types of the format 0x1f * N + 0x21 for non-negative integer
   values of N are reserved to exercise the requirement that unknown
   types be ignored.  These streams have no semantics, and they can be
   sent when application-layer padding is desired.  They MAY also be
   sent on connections where no data is currently being transferred.
   Endpoints MUST NOT consider these streams to have any meaning upon
   receipt.
-/

/- RFC 9114 §7.1, verbatim:

   When a stream terminates cleanly, if the last frame on the stream was
   truncated, this MUST be treated as a connection error of type
   H3_FRAME_ERROR.  Streams that terminate abruptly may be reset at any
   point in a frame.
-/

/- RFC 9114 §9, verbatim:

   Implementations MUST ignore unknown or unsupported values in all
   extensible protocol elements.  Implementations MUST discard data or
   abort reading on unidirectional streams that have unknown or
   unsupported types.  This means that any of these extension points can
   be safely used by extensions without prior arrangement or
   negotiation.  However, where a known frame type is required to be in
   a specific location, such as the SETTINGS frame as the first frame of
   the control stream (see Section 6.2.1), an unknown frame type does
   not satisfy that requirement and SHOULD be treated as an error.
-/

/- RFC 9204 §4.2, verbatim:

   HTTP/3 endpoints contain a QPACK encoder and decoder.  Each endpoint
   MUST initiate, at most, one encoder stream and, at most, one decoder
   stream.  Receipt of a second instance of either stream type MUST be
   treated as a connection error of type H3_STREAM_CREATION_ERROR.

   The sender MUST NOT close either of these streams, and the receiver
   MUST NOT request that the sender close either of these streams.
   Closure of either unidirectional stream type MUST be treated as a
   connection error of type H3_CLOSED_CRITICAL_STREAM.
-/

/-- One receiving step on one stream (§5.2, §6, §7, §8).

New streams:
* A server-initiated bidirectional stream received by a client: H3_STREAM_CREATION_ERROR
  (§6.1). A client-initiated one received by a server is a request stream (§6.1); if
  its stream ID is at or above a GOAWAY the server sent, the request "will not be
  processed" and is rejected (§5.2), on this and every later event of the stream.
* Stream type 0x00: the peer's control stream; a second one is H3_STREAM_CREATION_ERROR
  (§6.2.1).
* Stream type 0x01 received by a server: H3_STREAM_CREATION_ERROR (§6.2.2). Received by
  a client: a push stream; its push ID is next.
* Stream types 0x02, 0x03: QPACK streams; their content is RFC 9204's. A second
  stream of either type is H3_STREAM_CREATION_ERROR (RFC 9204 §4.2).
* Any other type, the reserved ones included: unknown. "Recipients of unknown stream
  types MUST either abort reading of the stream or discard incoming data without
  further processing" and "MUST NOT consider unknown stream types to be a connection
  error of any kind" (§6.2). Both choices are allowed; the abort code is the
  recipient's choice (SHOULD be H3_STREAM_CREATION_ERROR or a reserved code).
* A push ID with no MAX_PUSH_ID sent or beyond the maximum: H3_ID_ERROR (§4.6). A push
  ID already used in another push stream header: "If a client detects that a push
  stream header includes a push ID that was used in another push stream header, the
  client MUST treat this as a connection error of type H3_ID_ERROR" (§6.2.2); the
  receiver keeps every push ID seen, so it always detects the reuse, and the error is
  required. A push ID at or above a GOAWAY the client sent is rejected (§5.2: "the
  client will reject pushes with push IDs greater than or equal to this value"). A
  push whose promise has arrived and carries a request that is not cacheable, not
  known to be safe or indicates request content is rejected on every event of its
  push stream: "Any corresponding responses MUST NOT be used" (§4.6,
  `pushUnusable`). The promise may arrive after the push stream (§4.6), so each event
  checks the promises received so far.
* "A receiver MUST tolerate unidirectional streams being closed or reset prior to the
  reception of the unidirectional stream header" (§6.2).

The control streams: frames per `controlFrame`. "If either control stream is closed
at any point, this MUST be treated as a connection error of type
H3_CLOSED_CRITICAL_STREAM" (§6.2.1): for the peer's control stream, a clean end and a
reset alike (a clean end inside a frame also breaks §7.1); for this endpoint's own
control stream, the closing of its sending part for any cause, and a STOP_SENDING
from the peer, since "the receiver MUST NOT request that the sender close the control
stream" (RFC 9114 §6.2.1) and the request closes it (RFC 9000 §3.5). The QPACK encoder and decoder
streams alike: "Closure of either unidirectional stream type MUST be treated as a
connection error of type H3_CLOSED_CRITICAL_STREAM" (RFC 9204 §4.2).

Request and push streams: per `messageFrame` and `messageFinish`; a reset by the peer
is a cancellation, not an error (§4.1.1). The HEADERS this endpoint sends on a request
stream give the client its request's method and complete CONNECT on the server
(`openTunnel`).

Error codes: a reset, a STOP_SENDING and a connection close carry a code, whose
allowed meanings are given by `codeMeanings` (§8). -/
noncomputable def streamStep (c : ConnState) (s : StreamState) (ev : Event) : Verdict :=
  match s, ev with
  | .fresh, .newBidi sid =>
    match c.role with
    | .client =>
      { must := errIf (isServerBidi sid) (.conn .streamCreationError), next := (c, .discarded) }
    | .server =>
      if isClientBidi sid then
        { mustReject := goawayCovers c.sentGoaway sid
          cancelOk := true
          next := (c, .request sid {} false) }
      else { next := (c, .discarded) }
  | .fresh, .newUni => { next := (c, .awaitingType) }
  | .awaitingType, .streamType t =>
    if t == StreamType.control then
      { must := errIf c.peerControlOpened (.conn .streamCreationError)
        next := ({ c with peerControlOpened := true }, .control false) }
    else if t == StreamType.push then
      match c.role with
      | .server => { must := [.conn .streamCreationError], next := (c, .discarded) }
      | .client => { next := (c, .awaitingPushId) }
    else if t == StreamType.qpackEncoder then
      { must := errIf c.peerQpackEncoderOpened (.conn .streamCreationError)
        next := ({ c with peerQpackEncoderOpened := true }, .qpack) }
    else if t == StreamType.qpackDecoder then
      { must := errIf c.peerQpackDecoderOpened (.conn .streamCreationError)
        next := ({ c with peerQpackDecoderOpened := true }, .qpack) }
    else
      { abortOk := true, next := (c, .discarded) }
  | .awaitingPushId, .pushId v =>
    { must := errIf (beyondMaxPushId c.maxPushId v) (.conn .idError) ++
              errIf (c.pushStreamIds.contains v) (.conn .idError)
      mustReject := goawayCovers c.sentGoaway v || pushUnusable c.promised v c.pushUsability
      cancelOk := true
      next := ({ c with pushStreamIds := c.pushStreamIds ++ [v] },
               .push v { method := promisedMethod c.promised v }) }
  | .awaitingType, .finish _ => { next := (c, .discarded) }
  | .awaitingType, .reset code =>
    { peerCodes := codeMeanings c.role (.resetStream .other) false code (some false), next := (c, .discarded) }
  | .awaitingPushId, .finish _ => { next := (c, .discarded) }
  | .awaitingPushId, .reset code =>
    { peerCodes := codeMeanings c.role (.resetStream .push) false code (some false), next := (c, .discarded) }
  | .control seen, .frame r _ => controlFrame c seen r
  | .control seen, .decodedFrame r _ _ => controlFrame c seen r
  | .control seen, .finish leftover =>
    { must := .conn .closedCriticalStream :: errIf (!leftover.isEmpty) (.conn .frameError)
      next := (c, .control seen) }
  | .control seen, .reset code =>
    { must := [.conn .closedCriticalStream]
      peerCodes := codeMeanings c.role (.resetStream .control) false code (some false)
      next := (c, .control seen) }
  | .own .control, .stopSending code =>
    { must := [.conn .closedCriticalStream]
      peerCodes := codeMeanings c.role (.stopSending .control) false code (some false)
      next := (c, .own .control) }
  | .own .control, .sendClosed =>
    { must := [.conn .closedCriticalStream], next := (c, .own .control) }
  | .qpack, .finish _ =>
    { must := [.conn .closedCriticalStream], next := (c, .qpack) }
  | .qpack, .reset code =>
    { must := [.conn .closedCriticalStream]
      peerCodes := codeMeanings c.role (.resetStream .qpack) false code (some false)
      next := (c, .qpack) }
  | .own .qpack, .stopSending code =>
    { must := [.conn .closedCriticalStream]
      peerCodes := codeMeanings c.role (.stopSending .qpack) false code (some false)
      next := (c, .own .qpack) }
  | .own .qpack, .sendClosed =>
    { must := [.conn .closedCriticalStream], next := (c, .own .qpack) }
  | .request sid m a, .frame r fs =>
    messageFrame c .request m (goawayCovers c.sentGoaway sid) (fun m => .request sid m a) r fs
  | .response m, .frame r fs => messageFrame c .response m false .response r fs
  | .request sid m a, .decodedFrame r fs recover =>
    decodedMessageFrame c .request m (goawayCovers c.sentGoaway sid) (fun m => .request sid m a) r fs recover
  | .response m, .decodedFrame r fs recover =>
    decodedMessageFrame c .response m false .response r fs recover
  | .push pid m, .decodedFrame r fs recover =>
    decodedMessageFrame c .push m (goawayCovers c.sentGoaway pid || pushUnusable c.promised pid c.pushUsability)
      (.push pid) r fs recover
  | .push pid m, .frame r fs =>
    messageFrame c .push m (goawayCovers c.sentGoaway pid || pushUnusable c.promised pid c.pushUsability)
      (.push pid) r fs
  | .request sid m a, .finish l =>
    messageFinish c .request m (goawayCovers c.sentGoaway sid) (fun m => .request sid m a) l
  | .response m, .finish l => messageFinish c .response m false .response l
  | .push pid m, .finish l =>
    messageFinish c .push m (goawayCovers c.sentGoaway pid || pushUnusable c.promised pid c.pushUsability)
      (.push pid) l
  | .request sid m a, .localReset code =>
    { next := (c, .request sid m (a || code == H3Error.requestRejected.code)) }
  | .request sid m a, .abortReading code =>
    { next := (c, .request sid m (a || code == H3Error.requestRejected.code)) }
  | .request sid m a, .sentHeaders fs => { next := (c, .request sid (openTunnel m fs) a) }
  | .response m, .sentHeaders fs =>
    { next := (c, .response (match m.method with
                             | none => { m with method := (valuesOf fs ":method").head? }
                             | some _ => m)) }
  | .response m, .reset code =>
    { peerCodes := codeMeanings c.role (.resetStream .request) false code
        (some (m.method == some (lit "CONNECT")))
      next := (c, .response { m with
        peerAskedRejected := m.peerAskedRejected || code == H3Error.requestRejected.code }) }
  | .response m, .stopSending code =>
    { peerCodes := codeMeanings c.role (.stopSending .request) false code
        (some (m.method == some (lit "CONNECT")))
      next := (c, .response { m with
        peerAskedRejected := m.peerAskedRejected || code == H3Error.requestRejected.code }) }
  | s, .reset code =>
    { peerCodes := codeMeanings c.role (.resetStream s.kind) s.askedRejected code
        (some s.connectRequest), next := (c, s) }
  | s, .stopSending code =>
    { peerCodes := codeMeanings c.role (.stopSending s.kind) s.askedRejected code
        (some s.connectRequest), next := (c, s) }
  | s, _ => { next := (c, s) }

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

/-- One receiving step (§6, §7, §8): events for the whole connection (a connection
close, a frame this endpoint sent) first, then `streamStep`. A connection close's code
has the meanings `codeMeanings` gives for a CONNECTION_CLOSE (§8). -/
noncomputable def step (c : ConnState) (s : StreamState) (ev : Event) : Verdict :=
  match ev with
  | .reset code =>
    match s with
    | .push pid _ =>
      { peerCodes := codeMeanings c.role (.resetStream .push) false code (some false)
        next := ({ c with receivedPushes := c.receivedPushes.filter (fun p => p.id != pid) },
                 .discarded) }
    | _ => streamStep c s ev
  | .abortReading _ =>
    match s with
    | .push pid _ =>
      { next := ({ c with receivedPushes := c.receivedPushes.filter (fun p => p.id != pid) },
                 .discarded) }
    | _ => streamStep c s ev
  | .processedRequest sid =>
    { next := ({ c with processedRequests := sid :: c.processedRequests }, s) }
  | .connClose code => { peerCodes := codeMeanings c.role .connClose false code, next := (c, s) }
  | .sent f fields => { next := (recordSent c f fields, s) }
  | _ =>
    let s := match s with
      | .push pid m =>
        let method := promisedMethod c.promised pid
        match method, m.finalFields with
        | some _, some fields =>
          let (_, len, strict) := contentLengthRule
            (definedWithContent .push method (statusOf fields)) (contentLengthOf fields)
          .push pid { m with method := method, contentLength := len, clStrict := strict }
        | some _, none => .push pid { m with method := method }
        | _, _ => s
      | _ => s
    let v := { streamStep c s ev with
      rejectRole := c.role
      rejectProcessed := match s with
        | .request sid _ _ => c.processedRequests.contains sid
        | _ => false
      rejectAsked := match s with
        | .response m => m.peerAskedRejected
        | _ => s.askedRejected
      rejectSite := .resetStream s.kind }
    match v.next.2 with
    | .push pid m =>
      let ended := (match ev with | .finish _ => true | _ => false) ||
        (c.receivedPushes.any (fun old => old.id == pid && old.ended))
      let p : PushReception := ⟨pid, m, ended⟩
      let (must, may) := deferredPushCheck v.next.1.promised p
      { v with
        must := v.must ++ must
        may := v.may ++ may
        next := ({ v.next.1 with receivedPushes :=
                    p :: v.next.1.receivedPushes.filter (fun old => old.id != pid) }, v.next.2) }
    | _ => v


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

/-- State the sending rules depend on (§6, §7). -/
structure SendState where
  role : Role
  /-- Whether this endpoint has opened its control stream (§6.2.1). -/
  controlOpened : Bool := false
  /-- Frames sent so far on its control stream, oldest first. -/
  controlSent : List Frame := []
  /-- The current maximum push ID: for a client the largest MAX_PUSH_ID it sent, for a
  server the largest it received (§7.2.7). -/
  maxPushId : Option Nat := none
  /-- Server: push IDs promised so far and their decompressed request field lists
  (§7.2.5). -/
  promised : List (Nat × FieldList) := []
  /-- Server: push IDs used in push stream headers so far (§6.2.2). -/
  pushStreamIds : List Nat := []
  /-- Server: push IDs the client cancelled with CANCEL_PUSH (§7.2.3). -/
  peerCancelledPushes : List Nat := []
  /-- Client: the PUSH_PROMISE frames it has received, as push ID and decompressed
  request field list. A server must treat CANCEL_PUSH for a push ID "that has not yet
  been mentioned by a PUSH_PROMISE frame" as H3_ID_ERROR (§7.2.3), so these are the push IDs a client
  can cancel; the field lists decide which pushed responses it may use (§4.6). -/
  receivedPromises : List (Nat × FieldList) := []
  /-- The identifier of the last GOAWAY received from the peer, if any (§5.2). -/
  peerGoaway : Option Nat := none
  /-- Server: the stream IDs of the requests it has processed, in the sense of §4.1.1
  (some data "passed to some higher layer of software that might have taken some
  action as a result"). -/
  processedRequests : List Nat := []
  /-- Client: the push IDs of the pushes it has accepted (processed a pushed response
  for) (§5.2). -/
  acceptedPushes : List Nat := []
  /-- Server: the authorities it is authoritative for (§4.6, RFC 9110 §4.3). -/
  authoritative : List Bytes := []
  /-- Scheme knowledge for requests submitted with their actual decoded fields. -/
  schemes : SchemeRules := {}
  /-- Actual HTTP-owner knowledge for a locally promised request (§4.6). -/
  pushRules : PushRules := {}
  /-- The endpoint's current settings, the values its SETTINGS frame advertises
  (§7.2.4.1, §7.2.4.2). -/
  settings : SettingsValues := {}
  /-- Server: `some r` once it accepted the client's 0-RTT data, where `r` is what it
  knows of the settings the client remembered (see `rememberedCompatible`) (§7.2.4.2). -/
  zeroRttAccepted : Option (Option (List Setting)) := none
  /-- The parameters of the SETTINGS frame received from the peer, once it arrived
  (§7.2.4.2). -/
  peerSettingsReceived : Option (List Setting) := none
  /-- Client: `some stored` when it is attempting 0-RTT, where `stored` is the server
  settings it stored with the resumption information, or `none` when it stored none
  (§7.2.4.2: clients "MAY opt not to store settings in certain cases"). -/
  zeroRttStored : Option (Option (List Setting)) := none
  /-- Client: TLS accepted the attempted early data (§7.2.4.2). Attempting early
  data alone does not impose the accepted-0-RTT compatibility check. -/
  peerAcceptedZeroRtt : Bool := false

/- RFC 9114 §7.2.4.2, verbatim:

   An HTTP implementation MUST NOT send frames or requests that would be
   invalid based on its current understanding of the peer's settings.
-/

/- RFC 9114 §7.2.4.2, verbatim:

   All settings begin at an initial value.  Each endpoint SHOULD use
   these initial values to send messages before the peer's SETTINGS
   frame has arrived, as packets carrying the settings can be lost or
   delayed.  When the SETTINGS frame arrives, any settings are changed
   to their new values.
-/

/- RFC 9114 §7.2.4.2, verbatim:

   For servers, the initial value of each client setting is the default
   value.
-/

/- RFC 9114 §7.2.4.2, verbatim:

   For clients using a 1-RTT QUIC connection, the initial value of each
   server setting is the default value.  1-RTT keys will always become
   available prior to the packet containing SETTINGS being processed by
   QUIC, even if the server sends SETTINGS immediately.  Clients SHOULD
   NOT wait indefinitely for SETTINGS to arrive before sending requests,
   but they SHOULD process received datagrams in order to increase the
   likelihood of processing SETTINGS before sending the first request.
-/

/- RFC 9114 §7.2.4.2, verbatim:

   When a 0-RTT QUIC connection is being used, the initial value of each
   server setting is the value used in the previous session.  Clients
   SHOULD store the settings the server provided in the HTTP/3
   connection where resumption information was provided, but they MAY
   opt not to store settings in certain cases (e.g., if the session
   ticket is received before the SETTINGS frame).  A client MUST comply
   with stored settings -- or default values if no values are stored --
   when attempting 0-RTT.  Once a server has provided new settings,
   clients MUST comply with those values.
-/

/-- The sender's "current understanding of the peer's settings" (§7.2.4.2). Once the
peer's SETTINGS frame has arrived, its values: "When the SETTINGS frame arrives, any
settings are changed to their new values", and "Once a server has provided new
settings, clients MUST comply with those values". Before that, the initial values:
"For servers, the initial value of each client setting is the default value"; "For
clients using a 1-RTT QUIC connection, the initial value of each server setting is
the default value"; for a client attempting 0-RTT, "the initial value of each server
setting is the value used in the previous session", and "A client MUST comply with
stored settings -- or default values if no values are stored -- when attempting
0-RTT". -/
def SendState.peerSettings (s : SendState) : SettingsValues :=
  match s.peerSettingsReceived with
  | some ps => SettingsValues.ofParams ps
  | none =>
    match s.role, s.zeroRttStored with
    | .client, some (some ps) => SettingsValues.ofParams ps
    | _, _ => {}

/- RFC 9114 §4.2.2, verbatim:

   If an implementation wishes to advise its peer of this limit, it can
   be conveyed as a number of bytes in the
   SETTINGS_MAX_FIELD_SECTION_SIZE parameter.  An implementation that
   has received this parameter SHOULD NOT send an HTTP message header
   that exceeds the indicated size, as the peer will likely refuse to
   process it.  However, an HTTP message can traverse one or more
   intermediaries before reaching the origin server; see Section 3.7 of
   [HTTP].  Because this limit is applied separately by each
   implementation that processes the message, messages below this limit
   are not guaranteed to be accepted.
-/

/-- Whether a field section follows the peer's advertised size advice (§4.2.2).
SETTINGS_MAX_FIELD_SECTION_SIZE is explicitly a SHOULD NOT, not a wire validity
condition. The general compliance rule of §7.2.4.2 does not change the setting's
defined semantics. This predicate records the advice separately from mandatory
frame validity; the peer can refuse an oversized message (§4.2.2). -/
def withinPeerFieldLimit (peer : SettingsValues) (fields : FieldList) : Bool :=
  match peer.maxFieldSectionSize with
  | some n => decide (fieldListSize fields ≤ n)
  | none => true

/- RFC 9114 §6.2.1, verbatim:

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
-/

/-- "Each side MUST initiate a single control stream" (§6.2.1): never a second one. -/
def CanOpenControlStream (s : SendState) : Prop := s.controlOpened = false

/- RFC 9114 §6.2, verbatim:

   Implementations MAY send stream types before knowing whether the peer
   supports them.  However, stream types that could modify the state or
   semantics of existing protocol components, including QPACK or other
   extensions, MUST NOT be sent until the peer is known to support them.
-/

/- RFC 9114 §9, verbatim:

   Extensions that could change the semantics of existing protocol
   components MUST be negotiated before being used.  For example, an
   extension that changes the layout of the HEADERS frame cannot be used
   until the peer has given a positive signal that this is acceptable.
   Coordinating when such a revised layout comes into effect could prove
   complex.  As such, allocating new identifiers for new definitions of
   existing protocol elements is likely to be more effective.
-/

/-- Unknown unidirectional types may be sent before support is known, except types
whose definition changes existing protocol state or semantics (§6.2). The two
Boolean facts describe the extension definition and the negotiated peer support;
they are not choices made for each transmitted stream. Reserved types have no
semantics (§6.2.3). QPACK is required by HTTP/3 and is handled separately. -/
def CanOpenUnknownStream (t : Nat) (changesExisting peerSupports : Bool) : Prop :=
  t ≤ varintMax ∧ t ≠ StreamType.control ∧ t ≠ StreamType.push ∧
  t ≠ StreamType.qpackEncoder ∧ t ≠ StreamType.qpackDecoder ∧
  (isGrease t = true → changesExisting = false) ∧
  (changesExisting = true → peerSupports = true)

/- RFC 9114 §6.2, verbatim:

   Implementations MAY send stream types before knowing whether the peer
   supports them.  However, stream types that could modify the state or
   semantics of existing protocol components, including QPACK or other
   extensions, MUST NOT be sent until the peer is known to support them.
-/

/- RFC 9114 §9, verbatim:

   Extensions that could change the semantics of existing protocol
   components MUST be negotiated before being used.  For example, an
   extension that changes the layout of the HEADERS frame cannot be used
   until the peer has given a positive signal that this is acceptable.
   Coordinating when such a revised layout comes into effect could prove
   complex.  As such, allocating new identifiers for new definitions of
   existing protocol elements is likely to be more effective.
-/

/-- Extension frame types (§9): "Extensions that could change the semantics of
existing protocol components MUST be negotiated before being used." An undefined
frame type is a reserved type or an extension's type (§7.2.8, §9); it is never one of
this document's types or a reserved HTTP/2 type, which "MUST NOT be sent" (§7.2.8).
As for stream types (`CanOpenUnknownStream`), the two Boolean facts describe the
extension's definition and the negotiated peer support. Reserved types "do not have
semantics" (§7.2.8), so they change nothing. -/
def CanSendExtensionFrame (t : Nat) (changesExisting peerSupports : Bool) : Prop :=
  isDefinedFrameType t = false ∧ isReservedH2FrameType t = false ∧
  (isGrease t = true → changesExisting = false) ∧
  (changesExisting = true → peerSupports = true)

/- RFC 9114 §3.2, verbatim:

   While connection-level options pertaining to the core QUIC protocol
   are set in the initial crypto handshake, settings specific to HTTP/3
   are conveyed in the SETTINGS frame.  After the QUIC connection is
   established, a SETTINGS frame MUST be sent by each endpoint as the
   initial frame of their respective HTTP control stream.
-/

/- RFC 9114 §6.2.1, verbatim:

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
-/

/- RFC 9114 §7.2.4, verbatim:

   SETTINGS frames always apply to an entire HTTP/3 connection, never a
   single stream.  A SETTINGS frame MUST be sent as the first frame of
   each control stream (see Section 6.2.1) by each peer, and it MUST NOT
   be sent subsequently.  If an endpoint receives a second SETTINGS
   frame on the control stream, the endpoint MUST respond with a
   connection error of type H3_FRAME_UNEXPECTED.
-/

/-- The obligation half of §6.2.1 and §7.2.4: "Each side MUST initiate a single control
stream at the beginning of the connection and send its SETTINGS frame as the first
frame on this stream"; "A SETTINGS frame MUST be sent as the first frame of each
control stream ... by each peer". This is the required state after transport first
permits sending; `SettingsWithoutPeerData` binds it to every actual send opportunity.
A connection that closes before the transport is ready has no such opportunity. -/
def ConnectionSendOk (s : SendState) : Prop :=
  s.controlOpened = true ∧ ∃ ps rest, s.controlSent = Frame.settings ps :: rest

end Http3Spec

end
