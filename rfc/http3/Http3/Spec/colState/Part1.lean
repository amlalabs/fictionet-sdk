import Http3.Spec.FieldPreparationRules

section

/-! Stateful rules and their RFC checks, using the protocol wire definitions. -/

namespace Http3Spec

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

/-- 0-RTT settings check (§7.2.4.2), for a client whose 0-RTT data the server accepted
and that complied with `remembered` (the stored settings, or defaults if none were
stored). The server's new SETTINGS "MUST NOT reduce any limits or alter any values
that might be violated by the client with its 0-RTT data", and omitting "a setting
value that the client understands (apart from reserved setting identifiers) that
was previously specified to have a non-default value" is also an error; both are
H3_SETTINGS_ERROR. For SETTINGS_MAX_FIELD_SECTION_SIZE (default unlimited): going
from unlimited to a limit reduces it, a smaller limit reduces it, and dropping a
stored limit is an omission. SETTINGS_QPACK_BLOCKED_STREAMS and
SETTINGS_QPACK_MAX_TABLE_CAPACITY are understood limits too (RFC 9204 section 5,
both default zero): a client complying with the remembered value may block that
many streams (RFC 9204 section 2.1.2) and set that table capacity (RFC 9204
section 3.2.3), so a smaller value reduces a limit the 0-RTT data might violate,
and omitting a remembered nonzero value does the same. RFC 9204 section 3.2.3
gives the table capacity a further rule with its own error code
(`Qpack.zeroRttSettingOk`: a remembered nonzero capacity must be repeated exactly,
QPACK_DECODER_STREAM_ERROR); a reduced or omitted capacity breaks both rules, and
either RFC's connection error answers it. -/
def zeroRttSettingsViolation (remembered new : List Setting) : Bool :=
  let fields := match lookupSetting remembered SettingId.maxFieldSectionSize,
        lookupSetting new SettingId.maxFieldSectionSize with
  | none, none => false
  | none, some _ => true
  | some _, none => true
  | some a, some b => b < a
  fields ||
    (lookupSetting new SettingId.qpackBlockedStreams).getD 0 <
      (lookupSetting remembered SettingId.qpackBlockedStreams).getD 0 ||
    (lookupSetting new SettingId.qpackMaxTableCapacity).getD 0 <
      (lookupSetting remembered SettingId.qpackMaxTableCapacity).getD 0

/- RFC 9114 §7.2.4.2, verbatim:

   A server can remember the settings that it advertised or store an
   integrity-protected copy of the values in the ticket and recover the
   information when accepting 0-RTT data.  A server uses the HTTP/3
   settings values in determining whether to accept 0-RTT data.  If the
   server cannot determine that the settings remembered by a client are
   compatible with its current settings, it MUST NOT accept 0-RTT data.
   Remembered settings are compatible if a client complying with those
   settings would not violate the server's current settings.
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

/-- Whether a server can determine that the settings a client remembered are compatible
with its current settings `cur` (§7.2.4.2): "Remembered settings are compatible if a
client complying with those settings would not violate the server's current
settings." `remembered` is what the server knows of them: `some ps` when it stored
or recovered the settings it advertised, `none` when it has no record, in which
case the client may comply with any stored values or with the defaults.

* SETTINGS_MAX_FIELD_SECTION_SIZE: a server with no limit is compatible with any
  client; a server with a limit `c` needs a known remembered limit no larger than `c`
  (a client complying with "unlimited" may send any size).
* SETTINGS_QPACK_BLOCKED_STREAMS and SETTINGS_QPACK_MAX_TABLE_CAPACITY (RFC 9204
  section 5): a client complying with a remembered value `a` may use all of it, so
  the server's current value must be at least `a`. With no record the client may
  have stored any value, so only the largest value is known to be enough. -/
def rememberedCompatible (remembered : Option (List Setting)) (cur : SettingsValues) : Bool :=
  (match cur.maxFieldSectionSize with
   | none => true
   | some c =>
     match remembered with
     | none => false
     | some ps =>
       match lookupSetting ps SettingId.maxFieldSectionSize with
       | some a => decide (a ≤ c)
       | none => false) &&
  (match remembered with
   | none =>
     decide (varintMax ≤ cur.qpackBlockedStreams) && decide (varintMax ≤ cur.qpackMaxTableCapacity)
   | some ps =>
     decide ((lookupSetting ps SettingId.qpackBlockedStreams).getD 0 ≤ cur.qpackBlockedStreams) &&
     decide ((lookupSetting ps SettingId.qpackMaxTableCapacity).getD 0 ≤ cur.qpackMaxTableCapacity))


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

/-- The progress of one HTTP message on a request or push stream (§4.1): waiting for
the header section (`sawInterim` records an interim response already received),
inside the content, or after the trailer section. -/
inductive MsgPhase where
  | header (sawInterim : Bool)
  | body
  | trailers
  deriving DecidableEq, Repr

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

/-- The state of an HTTP message on one direction of a request or push stream (§4.1). -/
structure MsgState where
  phase : MsgPhase := .header false
  /-- The method of the request this message is or answers: read from the request's
  own header section, or for a response the method of the request it answers (known
  to the client that sent it, and to the server from the request), or for a pushed
  response the method of the promised request. `none` while unknown. -/
  method : Option Bytes := none
  /-- The Content-Length the DATA lengths must add up to, when the message is (or may
  be) defined as having content and declares one (`contentLengthRule`). -/
  contentLength : Option Nat := none
  /-- Whether a Content-Length mismatch is a required error (`contentLengthRule`). -/
  clStrict : Bool := false
  /-- The sum of the DATA frame lengths so far (§4.1.2). -/
  dataLen : Nat := 0
  /-- Whether the CONNECT method has completed on this stream, so the stream is a
  tunnel (§4.4): the request was CONNECT and a 2xx final response was sent. -/
  tunnel : Bool := false
  /-- The final response fields, retained when a push arrives before its promise
  so method-dependent checks can be completed later (§4.6, §4.1.2). -/
  finalFields : Option FieldList := none
  /-- The server requested closure with H3_REQUEST_REJECTED, allowing a client to
  echo that code (§4.1.1). -/
  peerAskedRejected : Bool := false
  deriving DecidableEq, Repr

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

/-- The stream error for a malformed message (§4.1.2). -/
def msgErr : Err := .stream .messageError

/- RFC 9114 §4.1.2, verbatim:

   A request or response that is defined as having content when it
   contains a Content-Length header field (Section 8.6 of [HTTP]) is
   malformed if the value of the Content-Length header field does not
   equal the sum of the DATA frame lengths received.  A response that is
   defined as never having content, even when a Content-Length is
   present, can have a non-zero Content-Length header field even though
   no content is included in DATA frames.
-/

/-- The Content-Length check at the end of a message (§4.1.2): the DATA lengths must
equal the declared Content-Length. Returns the required and permitted errors. -/
def endOfMessage (m : MsgState) : List Err × List Err :=
  match m.contentLength with
  | some n =>
    if m.dataLen == n then ([], [])
    else if m.clStrict then ([msgErr], []) else ([], [msgErr])
  | none => ([], [])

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

   A response MAY consist of multiple messages when and only when one or
   more interim responses (1xx; see Section 15.2 of [HTTP]) precede a
   final response to the same request.  Interim responses do not contain
   content or trailer sections.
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

/- RFC 9114 §4.4, verbatim:

   A proxy that supports CONNECT establishes a TCP connection
   ([RFC0793]) to the server identified in the :authority pseudo-header
   field.  Once this connection is successfully established, the proxy
   sends a HEADERS frame containing a 2xx series status code to the
   client, as defined in Section 15.3 of [HTTP].
-/

/-- A header section (the HEADERS frame in the header phase): the field checks for its
kind, the Content-Length rule, and the next state. An interim response (status 1xx)
keeps the header phase (§4.1, "zero or more interim HTTP responses ... followed by a
single final HTTP response"). A 2xx final response to CONNECT completes the CONNECT
method (§4.4: "Once this connection is successfully established, the proxy sends a
HEADERS frame containing a 2xx series status code"). -/
def headerSection (k : MsgKind) (m : MsgState) (fs : FieldList)
    (otherMandatory : Bytes → Bool := fun _ => false) :
    List Err × List Err × MsgState :=
  match k with
  | .request =>
    let c := requestHeaderCheckWith (fun _ => false) otherMandatory fs
    let method := (valuesOf fs ":method").head?
    let (cl, len, strict) := contentLengthRule (definedWithContent .request method none)
      (contentLengthOf fs)
    (errIf (c.must || cl.must) msgErr, errIf (c.may || cl.may) msgErr,
     { m with phase := .body, method := method, contentLength := len, clStrict := strict })
  | .response | .push =>
    let c := responseHeaderCheck fs
    let st := statusOf fs
    let interim := match st with | some s => decide (s < 200) | none => false
    if interim then (errIf c.must msgErr, errIf c.may msgErr, { m with phase := .header true })
    else
      let (cl, len, strict) := contentLengthRule (definedWithContent k m.method st)
        (contentLengthOf fs)
      let tunnel := k == .response && m.method == some (lit "CONNECT") &&
        (match st with | some s => 200 ≤ s && s < 300 | none => false)
      (errIf (c.must || cl.must) msgErr, errIf (c.may || cl.may) msgErr,
       { m with phase := .body, contentLength := len, clStrict := strict, tunnel := tunnel,
                finalFields := some fs })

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

   On a given stream, receipt of multiple requests or receipt of an
   additional HTTP response following a final HTTP response MUST be
   treated as malformed.
-/

/- RFC 9114 §4.1, verbatim:

   1.  the header section, including message control data, sent as a
       single HEADERS frame,
-/

/- RFC 9114 §4.1, verbatim:

   2.  optionally, the content, if present, sent as a series of DATA
       frames, and
-/

/- RFC 9114 §4.1, verbatim:

   3.  optionally, the trailer section, if present, sent as a single
       HEADERS frame.
-/

/- RFC 9114 §4.1, verbatim:

   Receipt of an invalid sequence of frames MUST be treated as a
   connection error of type H3_FRAME_UNEXPECTED.  In particular, a DATA
   frame before any HEADERS frame, or a HEADERS or DATA frame after the
   trailing HEADERS frame, is considered invalid.  Other frame types,
   especially unknown frame types, might be permitted subject to their
   own rules; see Section 9.
-/

/- RFC 9114 §4.1, verbatim:

   A response MAY consist of multiple messages when and only when one or
   more interim responses (1xx; see Section 15.2 of [HTTP]) precede a
   final response to the same request.  Interim responses do not contain
   content or trailer sections.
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

/- RFC 9114 §4.4, verbatim:

   Once the CONNECT method has completed, only DATA frames are permitted
   to be sent on the stream.  Extension frames MAY be used if
   specifically permitted by the definition of the extension.  Receipt
   of any other known frame type MUST be treated as a connection error
   of type H3_FRAME_UNEXPECTED.
-/

/-- One frame of type `type` (payload length `len`, decompressed fields `fields` for
HEADERS) in an HTTP message (§4.1, §4.1.2, §4.4). Returns the required errors, the
permitted errors and the next state. Frames of other types do not change the message.

Frame sequence (§4.1): "the header section ... sent as a single HEADERS frame",
"optionally, the content ... as a series of DATA frames", "optionally, the trailer
section ... as a single HEADERS frame"; interim responses "do not contain content or
trailer sections". "Receipt of an invalid sequence of frames MUST be treated as a
connection error of type H3_FRAME_UNEXPECTED. In particular, a DATA frame before any
HEADERS frame, or a HEADERS or DATA frame after the trailing HEADERS frame, is
considered invalid." A HEADERS after the trailers is named there as an invalid
sequence of frames, so it requires H3_FRAME_UNEXPECTED alone: a malformed message
(H3_MESSAGE_ERROR) is "an otherwise valid sequence of frames" (§4.1.2), which this is
not. Content after an interim response is a DATA frame after a header section, a
valid sequence of frames by frame type, made invalid only by the interim status: read
as an invalid frame sequence it is H3_FRAME_UNEXPECTED, read as an invalid sequence of
HTTP messages it is malformed (§4.1.2); the RFC does not pick one, so either code is
allowed.

Field sections: the header section per `headerSection`, the trailer section per
`trailersCheck`, which also ends the content and so applies the Content-Length check
(`endOfMessage`). DATA lengths add up; once they exceed the Content-Length the message
is malformed, which a receiver may report at once (`may`) and must report by the end
of the message.

CONNECT (§4.4): "Once the CONNECT method has completed, only DATA frames are permitted
to be sent on the stream. ... Receipt of any other known frame type MUST be treated as
a connection error of type H3_FRAME_UNEXPECTED." The known frame types are those this
document defines (the reserved HTTP/2 types are an error anywhere, §7.2.8); unknown
types stay allowed. DATA in a tunnel is tunnel data, not content. -/
def msgFrame (k : MsgKind) (m : MsgState) (type len : Nat) (fields : FieldList)
    (otherMandatory : Bytes → Bool := fun _ => false) :
    List Err × List Err × MsgState :=
  if m.tunnel then
    if type == FrameType.data then ([], [], m)
    else if isDefinedFrameType type then ([.conn .frameUnexpected], [], m)
    else ([], [], m)
  else if type == FrameType.data then
    match m.phase with
    | .header false => ([.conn .frameUnexpected], [], m)
    | .header true => ([.conn .frameUnexpected, msgErr], [], m)
    | .body =>
      let m' := { m with dataLen := m.dataLen + len }
      ([], (match m.contentLength with
            | some n => errIf (decide (n < m'.dataLen)) msgErr
            | none => []), m')
    | .trailers => ([.conn .frameUnexpected], [], m)
  else if type == FrameType.headers then
    match m.phase with
    | .header _ => headerSection k m fields otherMandatory
    | .body =>
      let c := trailersCheck fields
      let (em, ey) := endOfMessage m
      (errIf c.must msgErr ++ em, errIf c.may msgErr ++ ey, { m with phase := .trailers })
    | .trailers => ([.conn .frameUnexpected], [], m)
  else ([], [], m)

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

/-- Completing CONNECT from the server's side (§4.4): the server sent a 2xx final
response to a CONNECT request on this stream. -/
def openTunnel (m : MsgState) (sentFields : FieldList) : MsgState :=
  if m.method == some (lit "CONNECT") &&
     (match statusOf sentFields with | some s => 200 ≤ s && s < 300 | none => false)
  then { m with tunnel := true } else m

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

/-- The method of a promised request, from the PUSH_PROMISE field list (§4.6). -/
def promisedMethod (promised : List (Nat × FieldList)) (pushId : Nat) : Option Bytes :=
  (promised.find? (fun p => p.1 == pushId)).bind (fun p => (valuesOf p.2 ":method").head?)

/- RFC 9110 §9.2.1, verbatim:

   Request methods are considered "safe" if their defined semantics are
   essentially read-only; i.e., the client does not request, and does
   not expect, any state change on the origin server as a result of
   applying a safe method to a target resource.  Likewise, reasonable
   use of a safe method is not expected to cause any harm, loss of
   property, or unusual burden on the origin server.
-/

/- RFC 9110 §9.2.3, verbatim:

   For a cache to store and use a response, the associated method needs
   to explicitly allow caching and to detail under what conditions a
   response can be used to satisfy subsequent requests; a method
   definition that does not do so cannot be cached.  For additional
   requirements see [CACHING].
-/

/- RFC 9114 §4.6, verbatim:

   Clients SHOULD send a CANCEL_PUSH frame upon receipt of a
   PUSH_PROMISE frame carrying a request that is not cacheable, is not
   known to be safe, that indicates the presence of request content, or
   for which it does not consider the server authoritative.  Any
   corresponding responses MUST NOT be used or cached.
-/

/-- Whether a client may use the response to a promised request with field list `fs`
(§4.6): "Clients SHOULD send a CANCEL_PUSH frame upon receipt of a PUSH_PROMISE frame
carrying a request that is not cacheable, is not known to be safe, that indicates the
presence of request content, or for which it does not consider the server
authoritative. Any corresponding responses MUST NOT be used or cached."

* Cacheable and known to be safe: of the methods RFC 9110 defines, the safe ones are
  GET, HEAD, OPTIONS and TRACE (§9.2.1) and the cacheable ones GET, HEAD and POST
  (§9.2.3), so the method is exactly one :method of GET or HEAD. Any other method,
  an unknown one included, is not known to be both.
* No request content indicated: Content-Length absent or 0 (RFC 9110 §8.6). A non-zero,
  invalid or conflicting Content-Length indicates content (Transfer-Encoding already
  makes the promise malformed, §4.1).
* The authority check is the TLS one left out in the header. -/
def pushedRequestUsable (fs : FieldList) : Bool :=
  (valuesOf fs ":method" == [lit "GET"] || valuesOf fs ":method" == [lit "HEAD"]) &&
  (match contentLengthOf fs with
   | .absent | .value 0 | .repeated 0 => true
   | _ => false)

/- RFC 9114 §4.6, verbatim:

   Clients SHOULD send a CANCEL_PUSH frame upon receipt of a
   PUSH_PROMISE frame carrying a request that is not cacheable, is not
   known to be safe, that indicates the presence of request content, or
   for which it does not consider the server authoritative.  Any
   corresponding responses MUST NOT be used or cached.
-/

/- RFC 9114 §4.6, verbatim:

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
-/

/-- Whether a client knows that a push must not be used: its promise has arrived and
the promised request is not one whose response may be used (`pushedRequestUsable`).
Before the promise arrives, "both the associated client request and the pushed request
header fields are unknown" and the client "can buffer the stream data in expectation
of the matching PUSH_PROMISE" (§4.6). -/
def pushUnusable (promised : List (Nat × FieldList)) (pushId : Nat)
    (choices : List (Nat × Bool) := []) : Bool :=
  match choices.find? (fun choice => choice.1 == pushId) with
  | some (_, usable) => !usable
  | none =>
    match promised.find? (fun p => p.1 == pushId) with
    | some (_, fs) => !pushedRequestUsable fs
    | none => false

end Http3Spec

end
