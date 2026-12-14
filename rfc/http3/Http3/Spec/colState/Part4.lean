import Http3.Spec.colState.Part3

section

namespace Http3Spec

/- RFC 9114 §5.2, verbatim:

   An endpoint MAY send multiple GOAWAY frames indicating different
   identifiers, but the identifier in each frame MUST NOT be greater
   than the identifier in any previous frame, since clients might
   already have retried unprocessed requests on another HTTP connection.
   Receiving a GOAWAY containing a larger identifier than previously
   received MUST be treated as a connection error of type H3_ID_ERROR.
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

/- RFC 9114 §7, verbatim:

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
-/

/- RFC 9114 §7, verbatim:

   The SETTINGS frame can only occur as the first frame of a Control
   stream; this is indicated in Table 1 with a (1).  Specific guidance
   is provided in the relevant section.
-/

/- RFC 9114 §7.2.1, verbatim:

   DATA frames MUST be associated with an HTTP request or response.  If
   a DATA frame is received on a control stream, the recipient MUST
   respond with a connection error of type H3_FRAME_UNEXPECTED.
-/

/- RFC 9114 §7.2.2, verbatim:

   HEADERS frames can only be sent on request streams or push streams.
   If a HEADERS frame is received on a control stream, the recipient
   MUST respond with a connection error of type H3_FRAME_UNEXPECTED.
-/

/- RFC 9114 §7.2.3, verbatim:

   The CANCEL_PUSH frame carries a push ID encoded as a variable-length
   integer.  The Push ID field identifies the server push that is being
   cancelled; see Section 4.6.  If a CANCEL_PUSH frame is received that
   references a push ID greater than currently allowed on the
   connection, this MUST be treated as a connection error of type
   H3_ID_ERROR.
-/

/- RFC 9114 §7.2.3, verbatim:

   If the client receives a CANCEL_PUSH frame, that frame might identify
   a push ID that has not yet been mentioned by a PUSH_PROMISE frame due
   to reordering.  If a server receives a CANCEL_PUSH frame for a push
   ID that has not yet been mentioned by a PUSH_PROMISE frame, this MUST
   be treated as a connection error of type H3_ID_ERROR.
-/

/- RFC 9114 §7.2.4, verbatim:

   SETTINGS frames always apply to an entire HTTP/3 connection, never a
   single stream.  A SETTINGS frame MUST be sent as the first frame of
   each control stream (see Section 6.2.1) by each peer, and it MUST NOT
   be sent subsequently.  If an endpoint receives a second SETTINGS
   frame on the control stream, the endpoint MUST respond with a
   connection error of type H3_FRAME_UNEXPECTED.
-/

/- RFC 9114 §7.2.4.2, verbatim:

   A server MAY accept 0-RTT and subsequently provide different settings
   in its SETTINGS frame.  If 0-RTT data is accepted by the server, its
   SETTINGS frame MUST NOT reduce any limits or alter any values that
   might be violated by the client with its 0-RTT data.  The server MUST
   include all settings that differ from their default values.  If a
   server accepts 0-RTT but then sends settings that are not compatible
   with the previously specified settings, this MUST be treated as a
   connection error of type H3_SETTINGS_ERROR.  If a server accepts
   0-RTT but then sends a SETTINGS frame that omits a setting value that
   the client understands (apart from reserved setting identifiers) that
   was previously specified to have a non-default value, this MUST be
   treated as a connection error of type H3_SETTINGS_ERROR.
-/

/- RFC 9114 §7.2.5, verbatim:

   If a PUSH_PROMISE frame is received on the control stream, the client
   MUST respond with a connection error of type H3_FRAME_UNEXPECTED.
-/

/- RFC 9114 §7.2.6, verbatim:

   The GOAWAY frame is always sent on the control stream.  In the
   server-to-client direction, it carries a QUIC stream ID for a client-
   initiated bidirectional stream encoded as a variable-length integer.
   A client MUST treat receipt of a GOAWAY frame containing a stream ID
   of any other type as a connection error of type H3_ID_ERROR.
-/

/- RFC 9114 §7.2.7, verbatim:

   A server MUST NOT send a MAX_PUSH_ID frame.  A client MUST treat the
   receipt of a MAX_PUSH_ID frame as a connection error of type
   H3_FRAME_UNEXPECTED.
-/

/- RFC 9114 §7.2.7, verbatim:

   The MAX_PUSH_ID frame carries a single variable-length integer that
   identifies the maximum value for a push ID that the server can use;
   see Section 4.6.  A MAX_PUSH_ID frame cannot reduce the maximum push
   ID; receipt of a MAX_PUSH_ID frame that contains a smaller value than
   previously received MUST be treated as a connection error of type
   H3_ID_ERROR.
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

/-- A frame on the peer's control stream (§6.2.1, §7.2, Table 1).

* First frame not SETTINGS: H3_MISSING_SETTINGS (§6.2.1). This holds for every other
  type, unknown ones included; §9 adds that an unknown type "does not satisfy that
  requirement".
* A second SETTINGS: H3_FRAME_UNEXPECTED (§7.2.4).
* DATA, HEADERS, PUSH_PROMISE: H3_FRAME_UNEXPECTED (§7.2.1, §7.2.2, §7.2.5).
* MAX_PUSH_ID received by a client: H3_FRAME_UNEXPECTED (§7.2.7).
* CANCEL_PUSH beyond the current maximum push ID: H3_ID_ERROR (§7.2.3). Received by a
  server for a push ID not yet promised: H3_ID_ERROR (§7.2.3). A client may receive
  one for a push ID it has not seen promised (§7.2.3, reordering).
* GOAWAY received by a client that is not a client-initiated bidirectional stream ID:
  H3_ID_ERROR (§7.2.6). Larger than an earlier GOAWAY: H3_ID_ERROR (§5.2). Its meaning
  for this endpoint's requests or pushes is `goawayFate` over the recorded
  identifier.
* MAX_PUSH_ID received by a server smaller than an earlier one: H3_ID_ERROR (§7.2.7).
* SETTINGS received by a client whose 0-RTT data was accepted, incompatible with the
  remembered settings: H3_SETTINGS_ERROR (§7.2.4.2).
* Unknown and reserved types: ignored (§7.2.8, §9). -/
def controlFrame (c : ConnState) (settingsSeen : Bool) (r : RawFrame) : Verdict :=
  let pc := checkPayload r
  let missing := errIf (!settingsSeen && r.type != FrameType.settings) (.conn .missingSettings)
  let placement :=
    errIf (r.type == FrameType.data || r.type == FrameType.headers ||
           r.type == FrameType.pushPromise) (.conn .frameUnexpected) ++
    errIf (r.type == FrameType.settings && settingsSeen) (.conn .frameUnexpected) ++
    errIf (r.type == FrameType.maxPushId && c.role == .client) (.conn .frameUnexpected)
  let (valueErrs, c') : List Err × ConnState :=
    match pc.frame with
    | some (.cancelPush v) =>
      (errIf (beyondMaxPushId c.maxPushId v) (.conn .idError) ++
       errIf (c.role == .server && !(c.promised.any (fun p => p.1 == v))) (.conn .idError), c)
    | some (.goaway v) =>
      (errIf (c.role == .client && !isClientBidi v) (.conn .idError) ++
       errIf (match c.lastGoaway with | some p => decide (p < v) | none => false) (.conn .idError),
       { c with lastGoaway := some v })
    | some (.maxPushId v) =>
      if c.role == .server then
        (errIf (match c.maxPushId with | some p => decide (v < p) | none => false) (.conn .idError),
         { c with maxPushId := some v })
      else ([], c)
    | some (.settings ps) =>
      if settingsSeen then ([], c)
      else
        (errIf (c.role == .client &&
                 (match c.zeroRttAccepted with
                  | some rem => zeroRttSettingsViolation rem ps
                  | none => false)) (.conn .settingsError),
         { c with peerSettings := some ps })
    | _ => ([], c)
  { must := pc.must ++ missing ++ placement ++ valueErrs
    may := pc.may
    frame := pc.frame
    next := (c', .control true) }

/- RFC 9114 §4.1, verbatim:

   A server MAY send one or more PUSH_PROMISE frames before, after, or
   interleaved with the frames of a response message.  These
   PUSH_PROMISE frames are not part of the response; see Section 4.6 for
   more details.  PUSH_PROMISE frames are not permitted on push streams;
   a pushed response that includes PUSH_PROMISE frames MUST be treated
   as a connection error of type H3_FRAME_UNEXPECTED.
-/

/- RFC 9114 §7.2.3, verbatim:

   A CANCEL_PUSH frame is sent on the control stream.  Receiving a
   CANCEL_PUSH frame on a stream other than the control stream MUST be
   treated as a connection error of type H3_FRAME_UNEXPECTED.
-/

/- RFC 9114 §7.2.4, verbatim:

   SETTINGS frames MUST NOT be sent on any stream other than the control
   stream.  If an endpoint receives a SETTINGS frame on a different
   stream, the endpoint MUST respond with a connection error of type
   H3_FRAME_UNEXPECTED.
-/

/- RFC 9114 §7.2.5, verbatim:

   A server MUST NOT use a push ID that is larger than the client has
   provided in a MAX_PUSH_ID frame (Section 7.2.7).  A client MUST treat
   receipt of a PUSH_PROMISE frame that contains a larger push ID than
   the client has advertised as a connection error of H3_ID_ERROR.
-/

/- RFC 9114 §7.2.5, verbatim:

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
-/

/- RFC 9114 §7.2.5, verbatim:

   Allowing duplicate references to the same push ID is primarily to
   reduce duplication caused by concurrent requests.  A server SHOULD
   avoid reusing a push ID over a long period.  Clients are likely to
   consume server push responses and not retain them for reuse over
   time.  Clients that see a PUSH_PROMISE frame that uses a push ID that
   they have already consumed and discarded are forced to ignore the
   promise.
-/

/- RFC 9114 §7.2.5, verbatim:

   A client MUST NOT send a PUSH_PROMISE frame.  A server MUST treat the
   receipt of a PUSH_PROMISE frame as a connection error of type
   H3_FRAME_UNEXPECTED.
-/

/- RFC 9114 §7.2.6, verbatim:

   The GOAWAY frame applies to the entire connection, not a specific
   stream.  A client MUST treat a GOAWAY frame on a stream other than
   the control stream as a connection error of type H3_FRAME_UNEXPECTED.
-/

/- RFC 9114 §7.2.7, verbatim:

   The MAX_PUSH_ID frame is always sent on the control stream.  Receipt
   of a MAX_PUSH_ID frame on any other stream MUST be treated as a
   connection error of type H3_FRAME_UNEXPECTED.
-/

/-- A frame on a request stream or push stream (§4.1, §4.4, §7.2, Table 1). `rej` says
the request or push must not be processed: it is at or above this endpoint's GOAWAY
identifier (§5.2), or it is a push whose promised request makes its response one that
"MUST NOT be used" (§4.6, `pushUnusable`).

* CANCEL_PUSH, SETTINGS, GOAWAY, MAX_PUSH_ID: H3_FRAME_UNEXPECTED (§7.2.3, §7.2.4,
  §7.2.6 with Table 1, §7.2.7).
* PUSH_PROMISE received by a server: H3_FRAME_UNEXPECTED (§7.2.5). On a push stream:
  H3_FRAME_UNEXPECTED (§4.1). Received by a client on a request stream: allowed
  anywhere in the response (§4.1) until CONNECT completes (§4.4, in `msgFrame`); a
  push ID beyond the maximum the client has sent, or with no MAX_PUSH_ID sent, is
  H3_ID_ERROR (§7.2.5, §4.6); a push ID already promised with a different decompressed
  field list is H3_GENERAL_PROTOCOL_ERROR when the client compares them, which it
  SHOULD but need not do (§7.2.5). The promised field section is a request header
  section, so a malformed one is H3_MESSAGE_ERROR (§4.1.2, `requestHeaderCheck`); the
  RFC does not say which stream the stream error applies to.
* DATA and HEADERS, and every frame once CONNECT has completed: see `msgFrame`.
* Unknown and reserved types: allowed anywhere, ignored (§4.1, §7.2.8, §9). -/
abbrev messageFrameCore (c : ConnState) (k : MsgKind) (m : MsgState) (rej : Bool)
    (mk : MsgState → StreamState) (r : RawFrame) (fields : FieldList)
    (prepared : Option FieldList := none) (pushDecision : Option Bool := none) : Verdict :=
  let semanticFields := prepared.getD fields
  let pc := checkPayload r
  let controlOnly :=
    errIf (r.type == FrameType.cancelPush || r.type == FrameType.settings ||
           r.type == FrameType.goaway || r.type == FrameType.maxPushId) (.conn .frameUnexpected)
  let promiseErr := errIf (r.type == FrameType.pushPromise && k != .response) (.conn .frameUnexpected)
  let sizeErr := errIf ((r.type == FrameType.headers || r.type == FrameType.pushPromise) &&
    (match c.receiveFieldLimit with
     | none => false
     | some maximum => maximum < fieldListSize fields)) msgErr
  let (seqMust, seqMay, m') := msgFrame k m r.type r.payload.length semanticFields c.schemes.mandatoryAuthority
  let (pushMust, pushMay, c') : List Err × List Err × ConnState :=
    match k, pc.frame with
    | .response, some (.pushPromise v _) =>
      if c.role == .client && c.discardedPushIds.contains v then
        (errIf (beyondMaxPushId c.maxPushId v) (.conn .idError), [], c)
      else
      let earlier := c.promised.find? (fun p => p.1 == v)
      let (requestMust, requestMay, _) := headerSection .request {} semanticFields c.schemes.mandatoryAuthority
      let recorded := match earlier with
        | some _ => c
        | none => { c with promised := c.promised ++ [(v, fields)] }
      let decided := match pushDecision with
        | none => recorded
        | some usable => { recorded with pushUsability :=
            (v, usable) :: recorded.pushUsability.filter (fun choice => choice.1 != v) }
      (errIf (beyondMaxPushId c.maxPushId v) (.conn .idError) ++ requestMust,
       errIf (match earlier with | some (_, fs) => fs != fields | none => false)
         (.conn .generalProtocolError) ++ requestMay,
       decided)
    | _, _ => ([], [], c)
  let deferred : List (Nat × List Err × List Err) :=
    match k, pc.frame with
    | .response, some (.pushPromise pid _) =>
      if c.role == .client && c.discardedPushIds.contains pid then []
      else (c.receivedPushes.filter (fun p => p.id == pid)).map (fun p =>
          let (must, may) := deferredPushCheck c'.promised p
          (pid, must, may))
    | _, _ => []
  { must := pc.must ++ controlOnly ++ promiseErr ++ seqMust ++ pushMust
    may := pc.may ++ seqMay ++ pushMay ++ sizeErr
    pushMust := deferred.flatMap (fun (pid, must, _) =>
      must.filterMap (fun e => match e with | .stream code => some (pid, code) | _ => none))
    pushMay := deferred.flatMap (fun (pid, _, may) =>
      may.filterMap (fun e => match e with | .stream code => some (pid, code) | _ => none))
    mustReject := rej
    cancelOk := true
    rejectRole := c.role
    rejectProcessed := match mk m with
      | .request sid _ _ => c.processedRequests.contains sid
      | _ => false
    rejectAsked := m.peerAskedRejected
    rejectSite := .resetStream (if k == .push then .push else .request)
    frame := pc.frame
    next := (c', mk m') }

/-- The raw-pair compatibility path uses exactly the supplied field list.
Decoded QPACK input uses decodedMessageFrame to compute its preparation. -/
def messageFrame (c : ConnState) (k : MsgKind) (m : MsgState) (rej : Bool)
    (mk : MsgState → StreamState) (r : RawFrame) (fields : FieldList) : Verdict :=
  messageFrameCore c k m rej mk r fields

/- RFC 9114 §4.1.2, verbatim:

   For malformed requests, a server MAY send an HTTP response indicating
   the error prior to closing or resetting the stream.  Clients MUST NOT
   accept a malformed response.  Note that these requirements are
   intended to protect against several types of common attacks against
   HTTP; they are deliberately strict because being permissive can
   expose implementations to these vulnerabilities.
-/

/-- The joint HTTP/QPACK input path computes both field views from the same
decoded list. Wire size and duplicate identity use raw values; message checks
and HTTP-owner callbacks use the permitted chosen preparation. -/
noncomputable def decodedMessageFrame (c : ConnState) (k : MsgKind) (m : MsgState) (rej : Bool)
    (mk : MsgState → StreamState) (r : RawFrame) (fields : List Qpack.FieldLine)
    (recover : Bool) : Verdict :=
  let prepared := Fields.prepare fields recover
  messageFrameCore c k m rej mk r (Fields.pairs fields) (some (Fields.pairs prepared))
    (some (pushFieldsUsable c.pushRules prepared))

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

   When a stream is closed, this indicates the end of the final HTTP
   message.  Because some messages are large or unbounded, endpoints
   SHOULD begin processing partial HTTP messages once enough of the
   message has been received to make progress.  If a client-initiated
   stream terminates without enough of the HTTP message to provide a
   complete response, the server SHOULD abort its response stream with
   the error code H3_REQUEST_INCOMPLETE.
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
-/

/- RFC 9114 §4.1.2, verbatim:

   Intermediaries that process HTTP requests or responses (i.e., any
   intermediary not acting as a tunnel) MUST NOT forward a malformed
   request or response.  Malformed requests or responses that are
   detected MUST be treated as a stream error of type H3_MESSAGE_ERROR.
-/

/- RFC 9114 §4.1.2, verbatim:

   For malformed requests, a server MAY send an HTTP response indicating
   the error prior to closing or resetting the stream.  Clients MUST NOT
   accept a malformed response.  Note that these requirements are
   intended to protect against several types of common attacks against
   HTTP; they are deliberately strict because being permissive can
   expose implementations to these vulnerabilities.
-/

/- RFC 9114 §7.1, verbatim:

   When a stream terminates cleanly, if the last frame on the stream was
   truncated, this MUST be treated as a connection error of type
   H3_FRAME_ERROR.  Streams that terminate abruptly may be reset at any
   point in a frame.
-/

/-- The clean end of a request or push stream. A truncated last frame is
H3_FRAME_ERROR (§7.1). A request stream that ends before a complete request permits
H3_REQUEST_INCOMPLETE on the response stream (§4.1, SHOULD). A response or push
stream that ends before a final response breaks "followed by a single final HTTP
response" (§4.1, §6.2.2): it is an invalid sequence of HTTP messages, so the
response is malformed (§4.1.2). At the clean end the client always sees this, and
"Malformed requests or responses that are detected MUST be treated as a stream error
of type H3_MESSAGE_ERROR" and "Clients MUST NOT accept a malformed response"
(§4.1.2), so H3_MESSAGE_ERROR is required. A clean end in the content ends the
message, so the Content-Length check applies (`endOfMessage`, §4.1.2: "When a stream
is closed, this indicates the end of the final HTTP message", §4.1); a tunnel carries
no content (§4.4). -/
def messageFinish (c : ConnState) (k : MsgKind) (m : MsgState) (rej : Bool)
    (mk : MsgState → StreamState) (leftover : Bytes) : Verdict :=
  let incomplete := match m.phase with | .header _ => true | _ => false
  let (clMust, clMay) : List Err × List Err :=
    match m.tunnel, m.phase with
    | false, .body => endOfMessage m
    | _, _ => ([], [])
  { must := errIf (!leftover.isEmpty) (.conn .frameError) ++
            errIf (incomplete && k != .request) msgErr ++ clMust
    may := errIf (incomplete && k == .request) (.stream .requestIncomplete) ++ clMay
    mustReject := rej
    cancelOk := true
    rejectRole := c.role
    rejectProcessed := match mk m with
      | .request sid _ _ => c.processedRequests.contains sid
      | _ => false
    rejectAsked := m.peerAskedRejected
    rejectSite := .resetStream (if k == .push then .push else .request)
    next := (c, mk m) }

/- RFC 9114 §8.1, verbatim:

   Error codes of the format 0x1f * N + 0x21 for non-negative integer
   values of N are reserved to exercise the requirement that unknown
   error codes be treated as equivalent to H3_NO_ERROR (Section 9).
   Implementations SHOULD select an error code from this space with some
   probability when they would have sent H3_NO_ERROR.
-/

/-- The kind of stream a stream state belongs to, for reading error codes (§8.1). -/
def StreamState.kind : StreamState → AbortStream
  | .request _ _ _ | .response _ => .request
  | .awaitingPushId | .push _ _ => .push
  | .control _ => .control
  | .qpack => .qpack
  | .own k => k
  | .fresh | .awaitingType | .discarded => .other

/- RFC 9114 §4.1.1, verbatim:

   Once a request stream has been opened, the request MAY be cancelled
   by either endpoint.  Clients cancel requests if the response is no
   longer of interest; servers cancel requests if they are unable to or
   choose not to respond.  When possible, it is RECOMMENDED that servers
   send an HTTP response with an appropriate status code rather than
   cancelling a request it has already begun processing.

   Implementations SHOULD cancel requests by abruptly terminating any
   directions of a stream that are still open.  To do so, an
   implementation resets the sending parts of streams and aborts reading
   on the receiving parts of streams; see Section 2.4 of
   [QUIC-TRANSPORT].

   When the server cancels a request without performing any application
   processing, the request is considered "rejected".  The server SHOULD
   abort its response stream with the error code H3_REQUEST_REJECTED.
   In this context, "processed" means that some data from the stream was
   passed to some higher layer of software that might have taken some
   action as a result.  The client can treat requests rejected by the
   server as though they had never been sent at all, thereby allowing
   them to be retried later.

   Servers MUST NOT use the H3_REQUEST_REJECTED error code for requests
   that were partially or fully processed.  When a server abandons a
   response after partial processing, it SHOULD abort its response
   stream with the error code H3_REQUEST_CANCELLED.

   Client SHOULD use the error code H3_REQUEST_CANCELLED to cancel
   requests.  Upon receipt of this error code, a server MAY abruptly
   terminate the response using the error code H3_REQUEST_REJECTED if no
   processing was performed.  Clients MUST NOT use the
   H3_REQUEST_REJECTED error code, except when a server has requested
   closure of the request stream with this error code.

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

/-- Whether the receiver (a server) closed a direction of this request stream with
H3_REQUEST_REJECTED (§4.1.1). -/
def StreamState.askedRejected : StreamState → Bool
  | .request _ _ a => a
  | _ => false

/-- Error-code context comes from the request associated with this message,
including before a successful CONNECT switches the stream to tunnel mode. -/
def StreamState.connectRequest : StreamState → Bool
  | .request _ m _ | .response m => m.method == some (lit "CONNECT")
  | _ => false

/- RFC 9114 §7.2.3, verbatim:

   If the client receives a CANCEL_PUSH frame, that frame might identify
   a push ID that has not yet been mentioned by a PUSH_PROMISE frame due
   to reordering.  If a server receives a CANCEL_PUSH frame for a push
   ID that has not yet been mentioned by a PUSH_PROMISE frame, this MUST
   be treated as a connection error of type H3_ID_ERROR.
-/

/-- Recording a frame this endpoint sent, for the rules the receiver checks: a
server's PUSH_PROMISE adds a promise, against which a client's CANCEL_PUSH is judged
(§7.2.3, "a push ID that has not yet been mentioned by a PUSH_PROMISE frame"); a
client's MAX_PUSH_ID sets the maximum push ID, against which push IDs from the
server are judged (§4.6, §7.2.5, §7.2.7); a GOAWAY sets the identifier at and above
which this endpoint rejects requests (a server) or pushes (a client) (§5.2). -/
def recordSent (c : ConnState) (f : Frame) (fields : FieldList) : ConnState :=
  match c.role, f with
  | .server, .pushPromise v _ =>
    if c.promised.any (fun p => p.1 == v) then c
    else { c with promised := c.promised ++ [(v, fields)] }
  | .client, .maxPushId v =>
    { c with maxPushId := some (match c.maxPushId with | some p => max p v | none => v) }
  | _, .goaway v =>
    { c with sentGoaway := some (match c.sentGoaway with | some p => min p v | none => v) }
  | _, _ => c

end Http3Spec

end
