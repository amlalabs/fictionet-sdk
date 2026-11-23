import Http3ProtoSpec
import Http3FieldPreparationRules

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

/- RFC 9114 §7.2.4.2, verbatim:

   An HTTP implementation MUST NOT send frames or requests that would be
   invalid based on its current understanding of the peer's settings.

   All settings begin at an initial value.  Each endpoint SHOULD use
   these initial values to send messages before the peer's SETTINGS
   frame has arrived, as packets carrying the settings can be lost or
   delayed.  When the SETTINGS frame arrives, any settings are changed
   to their new values.

   This removes the need to wait for the SETTINGS frame before sending
   messages.  Endpoints MUST NOT require any data to be received from
   the peer prior to sending the SETTINGS frame; settings MUST be sent
   as soon as the transport is ready to send data.

   For servers, the initial value of each client setting is the default
   value.

   For clients using a 1-RTT QUIC connection, the initial value of each
   server setting is the default value.  1-RTT keys will always become
   available prior to the packet containing SETTINGS being processed by
   QUIC, even if the server sends SETTINGS immediately.  Clients SHOULD
   NOT wait indefinitely for SETTINGS to arrive before sending requests,
   but they SHOULD process received datagrams in order to increase the
   likelihood of processing SETTINGS before sending the first request.

   When a 0-RTT QUIC connection is being used, the initial value of each
   server setting is the value used in the previous session.  Clients
   SHOULD store the settings the server provided in the HTTP/3
   connection where resumption information was provided, but they MAY
   opt not to store settings in certain cases (e.g., if the session
   ticket is received before the SETTINGS frame).  A client MUST comply
   with stored settings -- or default values if no values are stored --
   when attempting 0-RTT.  Once a server has provided new settings,
   clients MUST comply with those values.

   A server can remember the settings that it advertised or store an
   integrity-protected copy of the values in the ticket and recover the
   information when accepting 0-RTT data.  A server uses the HTTP/3
   settings values in determining whether to accept 0-RTT data.  If the
   server cannot determine that the settings remembered by a client are
   compatible with its current settings, it MUST NOT accept 0-RTT data.
   Remembered settings are compatible if a client complying with those
   settings would not violate the server's current settings.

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

/-- State after one transport send opportunity at startup (§6.2.1, §7.2.4.2).
An opportunity is the transport being able to send application data, not a later
application-selected wakeup. Incoming peer events do not postpone this opportunity.
`state` is the actual sending state after servicing it. -/
structure StartupObservation where
  transportReady : Bool
  connectionOpen : Bool
  state : SendState

/- RFC 9114 §3.2, verbatim:

   While connection-level options pertaining to the core QUIC protocol
   are set in the initial crypto handshake, settings specific to HTTP/3
   are conveyed in the SETTINGS frame.  After the QUIC connection is
   established, a SETTINGS frame MUST be sent by each endpoint as the
   initial frame of their respective HTTP control stream.
-/

/- RFC 9114 §7.2.4.2, verbatim:

   This removes the need to wait for the SETTINGS frame before sending
   messages.  Endpoints MUST NOT require any data to be received from
   the peer prior to sending the SETTINGS frame; settings MUST be sent
   as soon as the transport is ready to send data.
-/

/-- SETTINGS is sent at the beginning of the connection, as soon as transport can
send, with no received-peer-data prerequisite (§6.2.1, §7.2.4.2). `runs` is the
endpoint's complete execution relation, indexed by incoming peer data. Every
execution, including every nondeterministic branch, must have opened the control
stream and sent SETTINGS at each ready observation. A no-peer-data execution must
exist and must reach a send opportunity; an empty relation or a single successful
branch cannot satisfy this contract for an endpoint that also waits for peer data.
No wall-clock duration is invented: readiness is the RFC's scheduling boundary. -/
def SettingsWithoutPeerData
    (runs : List (Nat × Bytes) → (Nat → StartupObservation) → Prop) : Prop :=
  (∃ trace, runs [] trace ∧ ∃ n,
    (trace n).transportReady = true ∧ (trace n).connectionOpen = true) ∧
  ∀ received trace, runs received trace → ∀ n,
    (trace n).transportReady = true → (trace n).connectionOpen = true →
    ConnectionSendOk (trace n).state

/- RFC 9114 §4.1, verbatim:

   An HTTP request/response exchange fully consumes a client-initiated
   bidirectional QUIC stream.  After sending a request, a client MUST
   close the stream for sending.  Unless using the CONNECT method (see
   Section 4.4), clients MUST NOT make stream closure dependent on
   receiving a response to their request.  After sending a final
   response, the server MUST close the stream for sending.  At this
   point, the QUIC stream is fully closed.
-/

/-- A completed non-CONNECT request must close for sending without waiting for a
response (§4.1). The execution relation covers every response-arrival schedule,
including none. `closedAt` is the state after the request's completion opportunity,
so this is a dependency constraint rather than an arbitrary elapsed-time bound. -/
def RequestClosureIndependent (method : Bytes)
    (runs : List FieldList → Bool → Prop) : Prop :=
  method ≠ lit "CONNECT" →
    (∃ closedAt, runs [] closedAt) ∧
    ∀ responses closedAt, runs responses closedAt → closedAt = true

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

/-- "The sender MUST NOT close the control stream" (§6.2.1). -/
def CanCloseControlStream (_ : SendState) : Prop := False

/- RFC 9114 §4.1, verbatim:

   A client sends an HTTP request on a request stream, which is a
   client-initiated bidirectional QUIC stream; see Section 6.1.  A
   client MUST send only a single request on a given stream.  A server
   sends zero or more interim HTTP responses on the same stream as the
   request, followed by a single final HTTP response, as detailed below.
   See Section 15 of [HTTP] for a description of interim and final HTTP
   responses.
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

/-- "the receiver MUST NOT request that the sender close the control stream" (§6.2.1):
an endpoint never aborts reading the peer's control stream. -/
def CanAbortReadingPeerControlStream (_ : SendState) : Prop := False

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

/-- The SETTINGS parameters `ps` of a server that accepted 0-RTT data, where `rem` is
what it knows of the settings the client remembered and `cur` its current settings
(§7.2.4.2): "its SETTINGS frame MUST NOT reduce any limits or alter any values that
might be violated by the client with its 0-RTT data", and the client treats as
H3_SETTINGS_ERROR a frame that "omits a setting value that the client understands
... that was previously specified to have a non-default value"
(`zeroRttSettingsViolation`, judged against the remembered settings when the server
knows them; when it does not, the client may have complied with any value, so no
field-section limit may be set). "The server MUST include all settings that differ
from their default values." -/
def ZeroRttSettingsOk (cur : SettingsValues) (rem : Option (List Setting))
    (ps : List Setting) : Prop :=
  (match rem with
   | some r => zeroRttSettingsViolation r ps = false
   | none => lookupSetting ps SettingId.maxFieldSectionSize = none) ∧
  (∀ v, cur.maxFieldSectionSize = some v →
    lookupSetting ps SettingId.maxFieldSectionSize = some v)

/- RFC 9114 §3.2, verbatim:

   While connection-level options pertaining to the core QUIC protocol
   are set in the initial crypto handshake, settings specific to HTTP/3
   are conveyed in the SETTINGS frame.  After the QUIC connection is
   established, a SETTINGS frame MUST be sent by each endpoint as the
   initial frame of their respective HTTP control stream.
-/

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

/- RFC 9114 §5.2, verbatim:

      Requests on stream IDs less than the stream ID in a GOAWAY frame
      from the server might have been processed; their status cannot be
      known until a response is received, the stream is reset
      individually, another GOAWAY is received with a lower stream ID
      than that of the request in question, or the connection
      terminates.
-/

/- RFC 9114 §5.2, verbatim:

   An endpoint MAY send multiple GOAWAY frames indicating different
   identifiers, but the identifier in each frame MUST NOT be greater
   than the identifier in any previous frame, since clients might
   already have retried unprocessed requests on another HTTP connection.
   Receiving a GOAWAY containing a larger identifier than previously
   received MUST be treated as a connection error of type H3_ID_ERROR.
-/

/- RFC 9114 §7.2.3, verbatim:

   Sending a CANCEL_PUSH frame has no direct effect on the state of
   existing push streams.  A client SHOULD NOT send a CANCEL_PUSH frame
   when it has already received a corresponding push stream.  A push
   stream could arrive after a client has sent a CANCEL_PUSH frame,
   because a server might not have processed the CANCEL_PUSH.  The
   client SHOULD abort reading the stream with an error code of
   H3_REQUEST_CANCELLED.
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

/-- Rules for a frame sent on the endpoint's own control stream.

* The first frame is SETTINGS, and SETTINGS is never sent again (§6.2.1, §7.2.4).
* DATA, HEADERS and PUSH_PROMISE are never sent on it (§7.2.1, §7.2.2, §7.2.5, Table 1).
* MAX_PUSH_ID: "A server MUST NOT send a MAX_PUSH_ID frame" (§7.2.7); "A MAX_PUSH_ID
  frame cannot reduce the maximum push ID" (§7.2.7).
* GOAWAY: from a server, a client-initiated bidirectional stream ID (§7.2.6); "the
  identifier in each frame MUST NOT be greater than the identifier in any previous
  frame" (§5.2). The identifier says which requests or pushes "were or might be
  processed", and those at or above it "are rejected (Section 4.1.1) by the sender"
  (§5.2), which by §4.1.1 means not processed: so a server's GOAWAY is above every
  request it processed, and a client's above every push it accepted.
* CANCEL_PUSH: a push ID within the current maximum, since the receiver must treat a
  larger one as H3_ID_ERROR (§7.2.3); from a client, a push ID the server has used,
  since a server must treat an unpromised one as H3_ID_ERROR (§7.2.3).
* SETTINGS from a server that accepted 0-RTT data (§7.2.4.2): "its SETTINGS frame MUST
  NOT reduce any limits or alter any values that might be violated by the client with
  its 0-RTT data" (judged against the remembered settings when the server knows
  them; when it does not, the client may have complied with any value, so no limit
  may be set), and "The server MUST include all settings that differ from their
  default values". -/
def CanSendControlFrame (s : SendState) (f : Frame) : Prop :=
  s.controlOpened = true ∧ SendableFrame f ∧
  (s.controlSent = [] → f.type = FrameType.settings) ∧
  (s.controlSent ≠ [] → f.type ≠ FrameType.settings) ∧
  f.type ≠ FrameType.data ∧ f.type ≠ FrameType.headers ∧ f.type ≠ FrameType.pushPromise ∧
  (match f with
   | .maxPushId v => s.role = .client ∧ ∀ p, Frame.maxPushId p ∈ s.controlSent → p ≤ v
   | .goaway v =>
     (s.role = .server → isClientBidi v = true) ∧ (∀ p, Frame.goaway p ∈ s.controlSent → v ≤ p) ∧
     (s.role = .server → ∀ sid ∈ s.processedRequests, sid < v) ∧
     (s.role = .client → ∀ p ∈ s.acceptedPushes, p < v)
   | .cancelPush v =>
     beyondMaxPushId s.maxPushId v = false ∧
     (s.role = .client → ∃ fs, (v, fs) ∈ s.receivedPromises) ∧
     (s.role = .server → ∃ fs, (v, fs) ∈ s.promised)
   | .settings ps =>
     SettingsValues.ofParams ps = s.settings ∧ (s.role = .server →
       ∀ rem, s.zeroRttAccepted = some rem → ZeroRttSettingsOk s.settings rem ps)
   | _ => True)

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

/-- Processing a request (§4.1.1 "processed", §5.2): a server that sent a GOAWAY rejects
requests with a stream ID at or above its identifier, so it processes only requests
below every GOAWAY it sent. -/
def CanProcessRequest (s : SendState) (sid : Nat) : Prop :=
  s.role = .server ∧ ∀ n, Frame.goaway n ∈ s.controlSent → sid < n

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

/- RFC 9114 §5.2, verbatim:

   A client has more flexibility in the value it chooses for the Push ID
   field in a GOAWAY that it sends.  A value of 2^62-1 indicates that
   the server can continue fulfilling pushes that have already been
   promised.  A smaller value indicates the client will reject pushes
   with push IDs greater than or equal to this value.  Like the server,
   the client MAY send subsequent GOAWAY frames so long as the specified
   push ID is no greater than any previously sent value.
-/

/-- Accepting a push, that is using its pushed response (§5.2, §4.6): a client that sent
a GOAWAY "will reject pushes with push IDs greater than or equal to this value", so it
accepts only pushes below every GOAWAY it sent. It uses a pushed response only once
the promise has arrived, since until then "the associated client request and the
pushed request header fields are unknown" (§4.6), and only when the promised request
lets it (`pushedRequestUsable`): for a request "that is not cacheable, is not known to
be safe, that indicates the presence of request content ... Any corresponding
responses MUST NOT be used or cached" (§4.6). -/
def CanAcceptPush (s : SendState) (pushId : Nat) : Prop :=
  s.role = .client ∧ (∀ n, Frame.goaway n ∈ s.controlSent → pushId < n) ∧
  ∃ fs, (pushId, fs) ∈ s.receivedPromises ∧ pushedRequestUsable fs = true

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

/-- Accepting 0-RTT data (§7.2.4.2): "If the server cannot determine that the settings
remembered by a client are compatible with its current settings, it MUST NOT accept
0-RTT data." `remembered` is what the server knows of the client's remembered
settings. Accepting is never required ("A server MAY accept 0-RTT").

A server that accepts must still send its SETTINGS frame (§6.2.1, §7.2.4), and that
frame carries its current settings and obeys the 0-RTT rules of the same section
(`ZeroRttSettingsOk`). So it accepts only when such a frame exists. This excludes,
for example, a server that now advertises no SETTINGS_MAX_FIELD_SECTION_SIZE to a
client that remembers one: the remembered value is compatible with "unlimited", but
the frame would omit a setting "previously specified to have a non-default value",
which the client must treat as H3_SETTINGS_ERROR. The server advertises a value at
least as large instead. -/
def CanAcceptZeroRtt (s : SendState) (remembered : Option (List Setting)) : Prop :=
  s.role = .server ∧ rememberedCompatible remembered s.settings = true ∧
  ∃ ps, SettingsValues.ofParams ps = s.settings ∧ ZeroRttSettingsOk s.settings remembered ps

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

/-- The largest GOAWAY identifier a server may send to start a graceful shutdown,
2^62 - 4, the largest client-initiated bidirectional stream ID; a client may send
2^62 - 1 (§5.2). -/
def maxGoawayId : Role → Nat
  | .server => 2 ^ 62 - 4
  | .client => 2 ^ 62 - 1

/- RFC 9114 §5.2, verbatim:

   Endpoints MUST NOT initiate new requests or promise new pushes on the
   connection after receipt of a GOAWAY frame from the peer.  Clients
   MAY establish a new connection to send additional requests.
-/

/- RFC 9114 §6.1, verbatim:

   HTTP/3 does not use server-initiated bidirectional streams, though an
   extension could define a use for these streams.  Clients MUST treat
   receipt of a server-initiated bidirectional stream as a connection
   error of type H3_STREAM_CREATION_ERROR unless such an extension has
   been negotiated.
-/

/-- HTTP/3 does not use server-initiated bidirectional streams, and a client "MUST treat
receipt of a server-initiated bidirectional stream as a connection error" (§6.1);
request streams are opened by clients (§6.1), and "Endpoints MUST NOT initiate new
requests ... on the connection after receipt of a GOAWAY frame from the peer"
(§5.2). -/
def CanOpenRequest (s : SendState) : Prop := s.role = .client ∧ s.peerGoaway = none

/- RFC 9114 §6.2.2, verbatim:

   Only servers can push; if a server receives a client-initiated push
   stream, this MUST be treated as a connection error of type
   H3_STREAM_CREATION_ERROR.
-/

/- RFC 9114 §6.2.2, verbatim:

   Each push ID MUST only be used once in a push stream header.  If a
   client detects that a push stream header includes a push ID that was
   used in another push stream header, the client MUST treat this as a
   connection error of type H3_ID_ERROR.
-/

/- RFC 9114 §7.2.3, verbatim:

   When a client sends a CANCEL_PUSH frame, it is indicating that it
   does not wish to receive the promised resource.  The server SHOULD
   abort sending the resource, but the mechanism to do so depends on the
   state of the corresponding push stream.  If the server has not yet
   created a push stream, it does not create one.  If the push stream is
   open, the server SHOULD abruptly terminate that stream.  If the push
   stream has already ended, the server MAY still abruptly terminate the
   stream or MAY take no action.
-/

/- RFC 9114 §7.2.3, verbatim:

   A server sends a CANCEL_PUSH frame to indicate that it will not be
   fulfilling a promise that was previously sent.  The client cannot
   expect the corresponding promise to be fulfilled, unless it has
   already received and processed the promised response.  Regardless of
   whether a push stream has been opened, a server SHOULD send a
   CANCEL_PUSH frame when it determines that promise will not be
   fulfilled.  If a stream has already been opened, the server can abort
   sending on the stream with an error code of H3_REQUEST_CANCELLED.
-/

/-- Opening a push stream: "Only servers can push" (§6.2.2); the push ID must be within
the maximum the client sent, and a server cannot push before any MAX_PUSH_ID (§4.6,
§7.2.7); "Each push ID MUST only be used once in a push stream header" (§6.2.2). After
CANCEL_PUSH from the client, "If the server has not yet created a push stream, it does
not create one"; a server that sent CANCEL_PUSH "will not be fulfilling a promise that
was previously sent" (§7.2.3). -/
def CanOpenPushStream (s : SendState) (v : Nat) : Prop :=
  s.role = .server ∧ beyondMaxPushId s.maxPushId v = false ∧ v ∉ s.pushStreamIds ∧
  v ∉ s.peerCancelledPushes ∧ Frame.cancelPush v ∉ s.controlSent ∧
  ∃ fields, (v, fields) ∈ s.promised

/- RFC 9114 §4.6, verbatim:

   The server MUST include a value in the :authority pseudo-header field
   for which the server is authoritative.  If the client has not yet
   validated the connection for the origin indicated by the pushed
   request, it MUST perform the same verification process it would do
   before sending a request for that origin on the connection; see
   Section 3.3.  If this verification fails, the client MUST NOT
   consider the server authoritative for that origin.
-/

/- RFC 9114 §10.4, verbatim:

   Where multiple tenants share space on the same server, that server
   MUST ensure that tenants are not able to push representations of
   resources that they do not have authority over.  Failure to enforce
   this would allow a tenant to provide a representation that would be
   served out of cache, overriding the actual representation that the
   authoritative tenant provides.
-/

/-- A request a server may push (§4.6): "Not all requests can be pushed. A server MAY
push requests that have the following properties: * cacheable; see Section 9.2.3 of
[HTTP] * safe; see Section 9.2.1 of [HTTP] * does not include request content or a
trailer section", and "The server MUST include a value in the :authority pseudo-header field
for which the server is authoritative". The promised request is a well-formed request
header section (`requestHeaderCheck`); its method is safe and cacheable, which of the
methods RFC 9110 defines are GET and HEAD (§9.2.1, §9.2.3); it declares no content
(no Content-Length, or 0; Transfer-Encoding is already malformed). A PUSH_PROMISE
carries only a header section, so there is no trailer section. -/
def PushableRequest (s : SendState) (fields : FieldList) : Prop :=
  (requestHeaderCheck fields).must = false ∧ (requestHeaderCheck fields).may = false ∧
  (valuesOf fields ":method" = [lit "GET"] ∨ valuesOf fields ":method" = [lit "HEAD"]) ∧
  (contentLengthOf fields = .absent ∨ contentLengthOf fields = .value 0) ∧
  ∃ a, valuesOf fields ":authority" = [a] ∧ a ∈ s.authoritative

/- RFC 9114 §4.6, verbatim:

   The push ID is used in one or more PUSH_PROMISE frames that carry the
   control data and header fields of the request message.  These frames
   are sent on the request stream that generated the push.  This allows
   the server push to be associated with a client request.  When the
   same push ID is promised on multiple request streams, the
   decompressed request field sections MUST contain the same fields in
   the same order, and both the name and the value in each field MUST be
   identical.
-/

/- RFC 9114 §5.2, verbatim:

   Endpoints MUST NOT initiate new requests or promise new pushes on the
   connection after receipt of a GOAWAY frame from the peer.  Clients
   MAY establish a new connection to send additional requests.
-/

/- RFC 9114 §7.2.5, verbatim:

   A server MUST NOT use a push ID that is larger than the client has
   provided in a MAX_PUSH_ID frame (Section 7.2.7).  A client MUST treat
   receipt of a PUSH_PROMISE frame that contains a larger push ID than
   the client has advertised as a connection error of H3_ID_ERROR.
-/

/- RFC 9114 §7.2.5, verbatim:

   A client MUST NOT send a PUSH_PROMISE frame.  A server MUST treat the
   receipt of a PUSH_PROMISE frame as a connection error of type
   H3_FRAME_UNEXPECTED.
-/

/-- Sending PUSH_PROMISE on a request stream: "A client MUST NOT send a PUSH_PROMISE
frame" (§7.2.5); "A server MUST NOT use a push ID that is larger than the client has
provided in a MAX_PUSH_ID frame" (§7.2.5); a push ID promised again carries the
same fields in the same order with identical names and values (§7.2.5, §4.6); no new
pushes after a GOAWAY from the peer (§5.2); the request is one a server may push
(`PushableRequest`). -/
def CanSendPushPromise (s : SendState) (v : Nat) (fields : FieldList) : Prop :=
  s.role = .server ∧ beyondMaxPushId s.maxPushId v = false ∧
  (∀ fs, (v, fs) ∈ s.promised → fs = fields) ∧
  (s.peerGoaway ≠ none → ∃ fs, (v, fs) ∈ s.promised) ∧
  PushableRequest s fields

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

/-- A sender with configured extension semantics supplies the actual QPACK
fields. Request grammar and safe, cacheable, authoritative ownership are
computed from that same list; compression metadata is not reconstructed. -/
def CanSendDecodedPushPromise (s : SendState) (v : Nat) (fields : List Qpack.FieldLine) : Prop :=
  s.role = .server ∧ beyondMaxPushId s.maxPushId v = false ∧
  (∀ fs, (v, fs) ∈ s.promised → fs = Fields.pairs fields) ∧
  (s.peerGoaway ≠ none → ∃ fs, (v, fs) ∈ s.promised) ∧
  (requestHeaderCheckWith (fun _ => false) s.schemes.mandatoryAuthority
    (Fields.pairs fields)).must = false ∧
  (requestHeaderCheckWith (fun _ => false) s.schemes.mandatoryAuthority
    (Fields.pairs fields)).may = false ∧
  pushFieldsUsable s.pushRules fields = true

/- RFC 9114 §4.1, verbatim:

   A client sends an HTTP request on a request stream, which is a
   client-initiated bidirectional QUIC stream; see Section 6.1.  A
   client MUST send only a single request on a given stream.  A server
   sends zero or more interim HTTP responses on the same stream as the
   request, followed by a single final HTTP response, as detailed below.
   See Section 15 of [HTTP] for a description of interim and final HTTP
   responses.
-/

/- RFC 9114 §4.2, verbatim:

   Field names are strings containing a subset of ASCII characters.
   Properties of HTTP field names and values are discussed in more
   detail in Section 5.1 of [HTTP].  Characters in field names MUST be
   converted to lowercase prior to their encoding.  A request or
   response containing uppercase characters in field names MUST be
   treated as malformed.
-/

/- RFC 9114 §4.2, verbatim:

   HTTP/3 does not use the Connection header field to indicate
   connection-specific fields; in this protocol, connection-specific
   metadata is conveyed by other means.  An endpoint MUST NOT generate
   an HTTP/3 field section containing connection-specific fields; any
   message containing connection-specific fields MUST be treated as
   malformed.
-/

/- RFC 9114 §4.3, verbatim:

   Pseudo-header fields are not HTTP fields.  Endpoints MUST NOT
   generate pseudo-header fields other than those defined in this
   document.  However, an extension could negotiate a modification of
   this restriction; see Section 9.
-/

/- RFC 9114 §4.3, verbatim:

   All pseudo-header fields MUST appear in the header section before
   regular header fields.  Any request or response that contains a
   pseudo-header field that appears in a header section after a regular
   header field MUST be treated as malformed.
-/

/- RFC 9114 §4.4, verbatim:

   A CONNECT request MUST be constructed as follows:

   *  The :method pseudo-header field is set to "CONNECT"

   *  The :scheme and :path pseudo-header fields are omitted

   *  The :authority pseudo-header field contains the host and port to
      connect to (equivalent to the authority-form of the request-target
      of CONNECT requests; see Section 7.1 of [HTTP]).
-/

/- RFC 9114 §4.4, verbatim:

   Once the CONNECT method has completed, only DATA frames are permitted
   to be sent on the stream.  Extension frames MAY be used if
   specifically permitted by the definition of the extension.  Receipt
   of any other known frame type MUST be treated as a connection error
   of type H3_FRAME_UNEXPECTED.
-/

/- RFC 9114 §7.2.4, verbatim:

   SETTINGS frames MUST NOT be sent on any stream other than the control
   stream.  If an endpoint receives a SETTINGS frame on a different
   stream, the endpoint MUST respond with a connection error of type
   H3_FRAME_UNEXPECTED.
-/

/- RFC 9114 §7.2.8, verbatim:

   Frame types of the format 0x1f * N + 0x21 for non-negative integer
   values of N are reserved to exercise the requirement that unknown
   types be ignored (Section 9).  These frames have no semantics, and
   they MAY be sent on any stream where frames are allowed to be sent.
   This enables their use for application-layer padding.  Endpoints MUST
   NOT consider these frames to have any meaning upon receipt.
-/

/-- Rules for a frame sent on a request stream or push stream, given the message state
on that stream from the sender's side and the decompressed fields of a HEADERS or
PUSH_PROMISE frame. `k` names the message sent: `.request` for a client's request,
`.response` for a server's response on a request stream, `.push` for a pushed
response.

* The frame follows the message rules with no error, required or permitted
  (`msgFrame`): the frame sequence of §4.1 (a client sends a single request, a server
  interim responses then a single final response), well-formed field sections
  (§4.1.2, §4.2, §4.3, §4.4; "Characters in field names MUST be converted to lowercase
  prior to their encoding", "An endpoint MUST NOT generate an HTTP/3 field section
  containing connection-specific fields", "Endpoints MUST NOT generate pseudo-header
  fields other than those defined in this document", "All pseudo-header fields MUST
  appear in the header section before regular header fields", "A CONNECT request MUST
  be constructed as follows"), and DATA lengths within the Content-Length. The
  schemes with a mandatory authority component are the sender's own scheme
  knowledge (`s.schemes`), as for a receiver (`ConnState.schemes`): "If the :scheme
  pseudo-header field identifies a scheme that has a mandatory authority component
  (including "http" and "https"), the request MUST contain either an :authority
  pseudo-header field or a Host header field" (§4.3.1).
* Control-stream frames are never sent there (Table 1).
* Once CONNECT has completed, "only DATA frames are permitted to be sent on the
  stream" (§4.4); reserved frame types "MAY be sent on any stream where frames are
  allowed to be sent" (§7.2.8), so they stay allowed.
* PUSH_PROMISE goes only on a request stream from a server (§4.1, §7.2.5) and is
  checked by `CanSendPushPromise`.
* The sender role agrees with the message direction (§6.1, §6.2.2).
  `withinPeerFieldLimit` separately records the SHOULD advice of §4.2.2; it is not
  a mandatory validity condition on these frames. -/
def CanSendMessageFrame (s : SendState) (k : MsgKind) (m : MsgState) (f : Frame)
    (fields : FieldList) : Prop :=
  (match k with | .request => s.role = .client | .response | .push => s.role = .server) ∧
  SendableFrame f ∧
  f.type ≠ FrameType.cancelPush ∧ f.type ≠ FrameType.settings ∧
  f.type ≠ FrameType.goaway ∧ f.type ≠ FrameType.maxPushId ∧
  (msgFrame k m f.type f.dataLen fields s.schemes.mandatoryAuthority).1 = [] ∧
  (msgFrame k m f.type f.dataLen fields s.schemes.mandatoryAuthority).2.1 = [] ∧
  (m.tunnel = true → f.type = FrameType.data ∨ isGrease f.type = true) ∧
  (match f with
   | .pushPromise v _ =>
     k = .response ∧ CanSendPushPromise s v fields
   | _ => True)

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

/-- Connection actions that can occur between two message frames (§6, §7).
They provide the provenance of sender snapshots. Received control frames and
promises are peer inputs; all local actions must satisfy the sending rules. -/
inductive SendAction where
  | openControl
  | control (frame : Frame)
  | promise (id : Nat) (fields : FieldList)
  | decodedPromise (id : Nat) (fields : List Qpack.FieldLine)
  | openPush (id : Nat)
  | receiveControl (raw : RawFrame)
  /-- A successfully retained promise (§7.2.5). Malformed promises whose streams
  were reset are not retained in this connection-state history (§4.1.2). -/
  | receivePromise (id : Nat) (fields : FieldList)
  | processRequest (id : Nat)
  | acceptPush (id : Nat)

/- RFC 9114 §7.2.3, verbatim:

   The CANCEL_PUSH frame (type=0x03) is used to request cancellation of
   a server push prior to the push stream being received.  The
   CANCEL_PUSH frame identifies a server push by push ID (see
   Section 4.6), encoded as a variable-length integer.

   When a client sends a CANCEL_PUSH frame, it is indicating that it
   does not wish to receive the promised resource.  The server SHOULD
   abort sending the resource, but the mechanism to do so depends on the
   state of the corresponding push stream.  If the server has not yet
   created a push stream, it does not create one.  If the push stream is
   open, the server SHOULD abruptly terminate that stream.  If the push
   stream has already ended, the server MAY still abruptly terminate the
   stream or MAY take no action.

   A server sends a CANCEL_PUSH frame to indicate that it will not be
   fulfilling a promise that was previously sent.  The client cannot
   expect the corresponding promise to be fulfilled, unless it has
   already received and processed the promised response.  Regardless of
   whether a push stream has been opened, a server SHOULD send a
   CANCEL_PUSH frame when it determines that promise will not be
   fulfilled.  If a stream has already been opened, the server can abort
   sending on the stream with an error code of H3_REQUEST_CANCELLED.

   Sending a CANCEL_PUSH frame has no direct effect on the state of
   existing push streams.  A client SHOULD NOT send a CANCEL_PUSH frame
   when it has already received a corresponding push stream.  A push
   stream could arrive after a client has sent a CANCEL_PUSH frame,
   because a server might not have processed the CANCEL_PUSH.  The
   client SHOULD abort reading the stream with an error code of
   H3_REQUEST_CANCELLED.

   A CANCEL_PUSH frame is sent on the control stream.  Receiving a
   CANCEL_PUSH frame on a stream other than the control stream MUST be
   treated as a connection error of type H3_FRAME_UNEXPECTED.

   CANCEL_PUSH Frame {
     Type (i) = 0x03,
     Length (i),
     Push ID (i),
   }

                        Figure 6: CANCEL_PUSH Frame

   The CANCEL_PUSH frame carries a push ID encoded as a variable-length
   integer.  The Push ID field identifies the server push that is being
   cancelled; see Section 4.6.  If a CANCEL_PUSH frame is received that
   references a push ID greater than currently allowed on the
   connection, this MUST be treated as a connection error of type
   H3_ID_ERROR.

   If the client receives a CANCEL_PUSH frame, that frame might identify
   a push ID that has not yet been mentioned by a PUSH_PROMISE frame due
   to reordering.  If a server receives a CANCEL_PUSH frame for a push
   ID that has not yet been mentioned by a PUSH_PROMISE frame, this MUST
   be treated as a connection error of type H3_ID_ERROR.
-/

/- RFC 9114 §7.2.7, verbatim:

   The MAX_PUSH_ID frame (type=0x0d) is used by clients to control the
   number of server pushes that the server can initiate.  This sets the
   maximum value for a push ID that the server can use in PUSH_PROMISE
   and CANCEL_PUSH frames.  Consequently, this also limits the number of
   push streams that the server can initiate in addition to the limit
   maintained by the QUIC transport.

   The MAX_PUSH_ID frame is always sent on the control stream.  Receipt
   of a MAX_PUSH_ID frame on any other stream MUST be treated as a
   connection error of type H3_FRAME_UNEXPECTED.

   A server MUST NOT send a MAX_PUSH_ID frame.  A client MUST treat the
   receipt of a MAX_PUSH_ID frame as a connection error of type
   H3_FRAME_UNEXPECTED.

   The maximum push ID is unset when an HTTP/3 connection is created,
   meaning that a server cannot push until it receives a MAX_PUSH_ID
   frame.  A client that wishes to manage the number of promised server
   pushes can increase the maximum push ID by sending MAX_PUSH_ID frames
   as the server fulfills or cancels server pushes.

   MAX_PUSH_ID Frame {
     Type (i) = 0x0d,
     Length (i),
     Push ID (i),
   }

                        Figure 10: MAX_PUSH_ID Frame

   The MAX_PUSH_ID frame carries a single variable-length integer that
   identifies the maximum value for a push ID that the server can use;
   see Section 4.6.  A MAX_PUSH_ID frame cannot reduce the maximum push
   ID; receipt of a MAX_PUSH_ID frame that contains a smaller value than
   previously received MUST be treated as a connection error of type
   H3_ID_ERROR.
-/

/-- The receive view of a sender's connection history (§7.2.3 to §7.2.7).
Local control frames and promises are already recorded; peer state is never reset
between message frames. -/
def SendState.receiveView (s : SendState) : ConnState :=
  { role := s.role, maxPushId := s.maxPushId, promised :=
      if s.role == .server then s.promised else s.receivedPromises,
    schemes := s.schemes, pushRules := s.pushRules,
    lastGoaway := s.peerGoaway, peerSettings := s.peerSettingsReceived,
    zeroRttAccepted := if s.role == .client && s.peerAcceptedZeroRtt
      then s.zeroRttStored.map (fun ps => ps.getD []) else none }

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

/- RFC 9114 §7.2.3, verbatim:

   The CANCEL_PUSH frame (type=0x03) is used to request cancellation of
   a server push prior to the push stream being received.  The
   CANCEL_PUSH frame identifies a server push by push ID (see
   Section 4.6), encoded as a variable-length integer.

   When a client sends a CANCEL_PUSH frame, it is indicating that it
   does not wish to receive the promised resource.  The server SHOULD
   abort sending the resource, but the mechanism to do so depends on the
   state of the corresponding push stream.  If the server has not yet
   created a push stream, it does not create one.  If the push stream is
   open, the server SHOULD abruptly terminate that stream.  If the push
   stream has already ended, the server MAY still abruptly terminate the
   stream or MAY take no action.

   A server sends a CANCEL_PUSH frame to indicate that it will not be
   fulfilling a promise that was previously sent.  The client cannot
   expect the corresponding promise to be fulfilled, unless it has
   already received and processed the promised response.  Regardless of
   whether a push stream has been opened, a server SHOULD send a
   CANCEL_PUSH frame when it determines that promise will not be
   fulfilled.  If a stream has already been opened, the server can abort
   sending on the stream with an error code of H3_REQUEST_CANCELLED.

   Sending a CANCEL_PUSH frame has no direct effect on the state of
   existing push streams.  A client SHOULD NOT send a CANCEL_PUSH frame
   when it has already received a corresponding push stream.  A push
   stream could arrive after a client has sent a CANCEL_PUSH frame,
   because a server might not have processed the CANCEL_PUSH.  The
   client SHOULD abort reading the stream with an error code of
   H3_REQUEST_CANCELLED.

   A CANCEL_PUSH frame is sent on the control stream.  Receiving a
   CANCEL_PUSH frame on a stream other than the control stream MUST be
   treated as a connection error of type H3_FRAME_UNEXPECTED.

   CANCEL_PUSH Frame {
     Type (i) = 0x03,
     Length (i),
     Push ID (i),
   }

                        Figure 6: CANCEL_PUSH Frame

   The CANCEL_PUSH frame carries a push ID encoded as a variable-length
   integer.  The Push ID field identifies the server push that is being
   cancelled; see Section 4.6.  If a CANCEL_PUSH frame is received that
   references a push ID greater than currently allowed on the
   connection, this MUST be treated as a connection error of type
   H3_ID_ERROR.

   If the client receives a CANCEL_PUSH frame, that frame might identify
   a push ID that has not yet been mentioned by a PUSH_PROMISE frame due
   to reordering.  If a server receives a CANCEL_PUSH frame for a push
   ID that has not yet been mentioned by a PUSH_PROMISE frame, this MUST
   be treated as a connection error of type H3_ID_ERROR.
-/

/- RFC 9114 §7.2.7, verbatim:

   The MAX_PUSH_ID frame (type=0x0d) is used by clients to control the
   number of server pushes that the server can initiate.  This sets the
   maximum value for a push ID that the server can use in PUSH_PROMISE
   and CANCEL_PUSH frames.  Consequently, this also limits the number of
   push streams that the server can initiate in addition to the limit
   maintained by the QUIC transport.

   The MAX_PUSH_ID frame is always sent on the control stream.  Receipt
   of a MAX_PUSH_ID frame on any other stream MUST be treated as a
   connection error of type H3_FRAME_UNEXPECTED.

   A server MUST NOT send a MAX_PUSH_ID frame.  A client MUST treat the
   receipt of a MAX_PUSH_ID frame as a connection error of type
   H3_FRAME_UNEXPECTED.

   The maximum push ID is unset when an HTTP/3 connection is created,
   meaning that a server cannot push until it receives a MAX_PUSH_ID
   frame.  A client that wishes to manage the number of promised server
   pushes can increase the maximum push ID by sending MAX_PUSH_ID frames
   as the server fulfills or cancels server pushes.

   MAX_PUSH_ID Frame {
     Type (i) = 0x0d,
     Length (i),
     Push ID (i),
   }

                        Figure 10: MAX_PUSH_ID Frame

   The MAX_PUSH_ID frame carries a single variable-length integer that
   identifies the maximum value for a push ID that the server can use;
   see Section 4.6.  A MAX_PUSH_ID frame cannot reduce the maximum push
   ID; receipt of a MAX_PUSH_ID frame that contains a smaller value than
   previously received MUST be treated as a connection error of type
   H3_ID_ERROR.
-/

/-- The connection state after a sent frame (§5.2, §7.2.3 to §7.2.7).
This transition records every promise and control frame so later permissions cannot
be checked against a fabricated empty history. -/
def SendState.afterFrame (s : SendState) (f : Frame) (fields : FieldList) : SendState :=
  match f with
  | .pushPromise pid _ =>
    if s.promised.any (fun p => p.1 == pid) then s
    else { s with promised := s.promised ++ [(pid, fields)] }
  | .settings _ | .cancelPush _ | .goaway _ | .maxPushId _ =>
    { s with controlSent := s.controlSent ++ [f], maxPushId :=
        match f with | .maxPushId pid => some pid | _ => s.maxPushId }
  | _ => s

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

/-- One checked connection transition (§6, §7). Incoming frames must permit success
under the same receive rules as `step`. Outgoing actions use their mandatory
permissions, and each resulting state is fixed by the actual action. -/
def SendTransition (s : SendState) (a : SendAction) (next : SendState) : Prop :=
  match a with
  | .openControl => CanOpenControlStream s ∧ next = { s with controlOpened := true }
  | .control f =>
    s.controlOpened = true ∧ CanSendControlFrame s f ∧
    next = (match f with
      | .unknown _ _ => { s with controlSent := s.controlSent ++ [f] }
      | _ => s.afterFrame f [])
  | .promise pid fields =>
    CanSendPushPromise s pid fields ∧ next = s.afterFrame (.pushPromise pid []) fields
  | .decodedPromise pid fields =>
    CanSendDecodedPushPromise s pid fields ∧
      next = s.afterFrame (.pushPromise pid []) (Fields.pairs fields)
  | .openPush pid =>
    CanOpenPushStream s pid ∧ next = { s with pushStreamIds := s.pushStreamIds ++ [pid] }
  | .receiveControl raw =>
    let v := controlFrame s.receiveView s.peerSettingsReceived.isSome raw
    Allowed v .ok ∧ next = { s with
      maxPushId := v.next.1.maxPushId
      peerGoaway := v.next.1.lastGoaway
      peerSettingsReceived := v.next.1.peerSettings
      peerCancelledPushes := match v.frame with
        | some (.cancelPush pid) => s.peerCancelledPushes ++ [pid]
        | _ => s.peerCancelledPushes }
  | .receivePromise pid fields =>
    s.role = .client ∧ beyondMaxPushId s.maxPushId pid = false ∧
    (requestHeaderCheck fields).must = false ∧
    next = { s with receivedPromises :=
      if s.receivedPromises.any (fun p => p.1 == pid) then s.receivedPromises
      else s.receivedPromises ++ [(pid, fields)] }
  | .processRequest sid =>
    CanProcessRequest s sid ∧ next = { s with processedRequests := s.processedRequests ++ [sid] }
  | .acceptPush pid =>
    CanAcceptPush s pid ∧ next = { s with acceptedPushes := s.acceptedPushes ++ [pid] }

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

/-- A sequence of actual connection actions (§6, §7). All intermediate states are
determined by `SendTransition`, rather than independently asserted snapshots. -/
inductive SendTransitions : SendState → List SendAction → SendState → Prop where
  | nil (s) : SendTransitions s [] s
  | cons {s mid last a rest} :
      SendTransition s a mid → SendTransitions mid rest last →
      SendTransitions s (a :: rest) last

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

/-- A fresh connection has no prior streams, frames, promises or application
processing (§6.2.1, §7.2.4.2, §7.2.7). Local settings, authority and TLS resumption
facts are configuration, not invented protocol history. -/
def InitialSendState (s : SendState) : Prop :=
  s.controlOpened = false ∧ s.controlSent = [] ∧ s.maxPushId = none ∧
  s.promised = [] ∧ s.pushStreamIds = [] ∧ s.peerCancelledPushes = [] ∧
  s.receivedPromises = [] ∧ s.peerGoaway = none ∧ s.processedRequests = [] ∧
  s.acceptedPushes = [] ∧ s.peerSettingsReceived = none ∧
  (s.peerAcceptedZeroRtt = true → s.role = .client ∧ s.zeroRttStored.isSome = true) ∧
  (∀ remembered, s.zeroRttAccepted = some remembered → CanAcceptZeroRtt s remembered)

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

/-- One frame a sender sent on a request or push stream: the sender state when it was
sent, whether the CONNECT method had completed by then from the sender's view (for a
client, it had received the 2xx response; a server's own 2xx is seen by `msgFrame`),
the frame, and the decompressed fields of a HEADERS or PUSH_PROMISE (§4.1, §4.4, §7.2). -/
structure SentFrame where
  state : SendState
  connectDone : Bool
  frame : Frame
  fields : FieldList
  /-- Actual connection actions since the preceding message frame (§6, §7). -/
  before : List SendAction := []
  /-- A response header received on this request stream since the preceding send.
  Only a successful response to CONNECT can witness `connectDone` (§4.4). -/
  peerHeaders : List FieldList := []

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

/- RFC 9114 §3.3, verbatim:

   Servers are encouraged to maintain open HTTP/3 connections for as
   long as possible but are permitted to terminate idle connections if
   necessary.  When either endpoint chooses to close the HTTP/3
   connection, the terminating endpoint SHOULD first send a GOAWAY frame
   (Section 5.2) so that both endpoints can reliably determine whether
   previously sent frames have been processed and gracefully complete or
   terminate any necessary remaining tasks.
-/

/- RFC 9114 §5.2, verbatim:

   Servers SHOULD send a GOAWAY frame when the closing of a connection
   is known in advance, even if the advance notice is small, so that the
   remote peer can know whether or not a request has been partially
   processed.  For example, if an HTTP client sends a POST at the same
   time that a server closes a QUIC connection, the client cannot know
   if the server started to process that POST request if the server does
   not send a GOAWAY frame to indicate what streams it might have acted
   on.
-/

/-- §3.3: "When either endpoint chooses to close the HTTP/3 connection, the terminating
endpoint SHOULD first send a GOAWAY frame"; §5.2: "Servers SHOULD send a GOAWAY frame
when the closing of a connection is known in advance, even if the advance notice is
small". The condition on a sender that chooses to close. A connection error (§8)
and a QUIC idle timeout (§5.1) are not a choice to close. -/
def CloseAnnounced (s : SendState) : Prop := ∃ v, Frame.goaway v ∈ s.controlSent

/- RFC 9114 §5.2, verbatim:

   Once all accepted requests and pushes have been processed, the
   endpoint can permit the connection to become idle, or it MAY initiate
   an immediate closure of the connection.  An endpoint that completes a
   graceful shutdown SHOULD use the H3_NO_ERROR error code when closing
   the connection.
-/

/-- §5.2: "An endpoint that completes a graceful shutdown SHOULD use the H3_NO_ERROR
error code when closing the connection." -/
def GracefulCloseCodeRecommended (code : Nat) : Prop := code = H3Error.noError.code

/- RFC 9114 §6.2.3, verbatim:

   The payload and length of the stream are selected in any manner the
   sending implementation chooses.  When sending a reserved stream type,
   the implementation MAY either terminate the stream cleanly or reset
   it.  When resetting the stream, either the H3_NO_ERROR error code or
   a reserved error code (Section 8.1) SHOULD be used.
-/

/-- §6.2.3, for a stream of a reserved type: "When resetting the stream, either the
H3_NO_ERROR error code or a reserved error code (Section 8.1) SHOULD be used." -/
def ReservedStreamResetCode (code : Nat) : Prop :=
  code = H3Error.noError.code ∨ isGrease code = true

/- RFC 9114 §7.2.3, verbatim:

   Sending a CANCEL_PUSH frame has no direct effect on the state of
   existing push streams.  A client SHOULD NOT send a CANCEL_PUSH frame
   when it has already received a corresponding push stream.  A push
   stream could arrive after a client has sent a CANCEL_PUSH frame,
   because a server might not have processed the CANCEL_PUSH.  The
   client SHOULD abort reading the stream with an error code of
   H3_REQUEST_CANCELLED.
-/

/-- §7.2.3: "A client SHOULD NOT send a CANCEL_PUSH frame when it has already received
a corresponding push stream." `c.pushStreamIds` are the push IDs of the push streams
the client has received. -/
def ClientCancelPushRecommended (c : ConnState) (pushId : Nat) : Prop :=
  c.pushStreamIds.contains pushId = false

/- RFC 9114 §7.2.3, verbatim:

   Sending a CANCEL_PUSH frame has no direct effect on the state of
   existing push streams.  A client SHOULD NOT send a CANCEL_PUSH frame
   when it has already received a corresponding push stream.  A push
   stream could arrive after a client has sent a CANCEL_PUSH frame,
   because a server might not have processed the CANCEL_PUSH.  The
   client SHOULD abort reading the stream with an error code of
   H3_REQUEST_CANCELLED.
-/

/-- §7.2.3, for a push stream that arrives after the client sent CANCEL_PUSH, or whose
push the client cancels once the stream exists: "The client SHOULD abort reading the
stream with an error code of H3_REQUEST_CANCELLED." -/
def PushAbortCodeRecommended (code : Nat) : Prop := code = H3Error.requestCancelled.code

/- RFC 9114 §3.1, verbatim:

   HTTP relies on the notion of an authoritative response: a response
   that has been determined to be the most appropriate response for that
   request given the state of the target resource at the time of
   response message origination by (or at the direction of) the origin
   server identified within the target URI.  Locating an authoritative
   server for an HTTP URI is discussed in Section 4.3 of [HTTP].

   The "https" scheme associates authority with possession of a
   certificate that the client considers to be trustworthy for the host
   identified by the authority component of the URI.  Upon receiving a
   server certificate in the TLS handshake, the client MUST verify that
   the certificate is an acceptable match for the URI's origin server
   using the process described in Section 4.3.4 of [HTTP].  If the
   certificate cannot be verified with respect to the URI's origin
   server, the client MUST NOT consider the server authoritative for
   that origin.

   A client MAY attempt access to a resource with an "https" URI by
   resolving the host identifier to an IP address, establishing a QUIC
   connection to that address on the indicated port (including
   validation of the server certificate as described above), and sending
   an HTTP/3 request message targeting the URI to the server over that
   secured connection.  Unless some other mechanism is used to select
   HTTP/3, the token "h3" is used in the Application-Layer Protocol
   Negotiation (ALPN; see [RFC7301]) extension during the TLS handshake.

   Connectivity problems (e.g., blocking UDP) can result in a failure to
   establish a QUIC connection; clients SHOULD attempt to use TCP-based
   versions of HTTP in this case.

   Servers MAY serve HTTP/3 on any UDP port; an alternative service
   advertisement always includes an explicit port, and URIs contain
   either an explicit port or a default port associated with the scheme.
-/

/- RFC 9114 §3.2, verbatim:

   HTTP/3 relies on QUIC version 1 as the underlying transport.  The use
   of other QUIC transport versions with HTTP/3 MAY be defined by future
   specifications.

   QUIC version 1 uses TLS version 1.3 or greater as its handshake
   protocol.  HTTP/3 clients MUST support a mechanism to indicate the
   target host to the server during the TLS handshake.  If the server is
   identified by a domain name ([DNS-TERMS]), clients MUST send the
   Server Name Indication (SNI; [RFC6066]) TLS extension unless an
   alternative mechanism to indicate the target host is used.

   QUIC connections are established as described in [QUIC-TRANSPORT].
   During connection establishment, HTTP/3 support is indicated by
   selecting the ALPN token "h3" in the TLS handshake.  Support for
   other application-layer protocols MAY be offered in the same
   handshake.

   While connection-level options pertaining to the core QUIC protocol
   are set in the initial crypto handshake, settings specific to HTTP/3
   are conveyed in the SETTINGS frame.  After the QUIC connection is
   established, a SETTINGS frame MUST be sent by each endpoint as the
   initial frame of their respective HTTP control stream.
-/

/-- Facts that TLS and the URI layer establish for a client's connection (§3.1, §3.2). -/
structure ClientConnectionFacts where
  /-- The server certificate "is an acceptable match for the URI's origin server using
  the process described in Section 4.3.4 of [HTTP]" (§3.1). -/
  certificateAcceptable : Bool
  /-- "the server is identified by a domain name" (§3.2). -/
  domainName : Bool
  /-- The client sent "the Server Name Indication (SNI; [RFC6066]) TLS extension"
  (§3.2). -/
  sniSent : Bool
  /-- "an alternative mechanism to indicate the target host is used" (§3.2). -/
  otherHostIndication : Bool
  deriving DecidableEq, Repr

/- RFC 9114 §3.1, verbatim:

   The "https" scheme associates authority with possession of a
   certificate that the client considers to be trustworthy for the host
   identified by the authority component of the URI.  Upon receiving a
   server certificate in the TLS handshake, the client MUST verify that
   the certificate is an acceptable match for the URI's origin server
   using the process described in Section 4.3.4 of [HTTP].  If the
   certificate cannot be verified with respect to the URI's origin
   server, the client MUST NOT consider the server authoritative for
   that origin.
-/

/- RFC 9114 §3.2, verbatim:

   QUIC version 1 uses TLS version 1.3 or greater as its handshake
   protocol.  HTTP/3 clients MUST support a mechanism to indicate the
   target host to the server during the TLS handshake.  If the server is
   identified by a domain name ([DNS-TERMS]), clients MUST send the
   Server Name Indication (SNI; [RFC6066]) TLS extension unless an
   alternative mechanism to indicate the target host is used.
-/

/-- §3.1: "Upon receiving a server certificate in the TLS handshake, the client MUST
verify that the certificate is an acceptable match for the URI's origin server ...
If the certificate cannot be verified with respect to the URI's origin server, the
client MUST NOT consider the server authoritative for that origin."
§3.2: "If the server is identified by a domain name ([DNS-TERMS]), clients MUST send
the Server Name Indication (SNI; [RFC6066]) TLS extension unless an alternative
mechanism to indicate the target host is used." -/
def ClientConnectionOk (f : ClientConnectionFacts) (considersAuthoritative : Bool) : Prop :=
  (considersAuthoritative = true → f.certificateAcceptable = true) ∧
  (f.domainName = true → f.sniSent = true ∨ f.otherHostIndication = true)

/- RFC 9114 §3.1.2, verbatim:

   Prior to making requests for an origin whose scheme is not "https",
   the client MUST ensure the server is willing to serve that scheme.
   For origins whose scheme is "http", an experimental method to
   accomplish this is described in [RFC8164].  Other mechanisms might be
   defined for various schemes in the future.
-/

/- RFC 9114 §3.3, verbatim:

   Once a connection to a server endpoint exists, this connection MAY be
   reused for requests with multiple different URI authority components.
   To use an existing connection for a new origin, clients MUST validate
   the certificate presented by the server for the new origin server
   using the process described in Section 4.3.4 of [HTTP].  This implies
   that clients will need to retain the server certificate and any
   additional information needed to verify that certificate; clients
   that do not do so will be unable to reuse the connection for
   additional origins.
-/

/- RFC 9114 §3.3, verbatim:

   If the certificate is not acceptable with regard to the new origin
   for any reason, the connection MUST NOT be reused and a new
   connection SHOULD be established for the new origin.  If the reason
   the certificate cannot be verified might apply to other origins
   already associated with the connection, the client SHOULD revalidate
   the server certificate for those origins.  For instance, if
   validation of a certificate fails because the certificate has expired
   or been revoked, this might be used to invalidate all other origins
   for which that certificate was used to establish authority.
-/

/-- Sending a request for an origin on a connection (§3.1.2, §3.3). "To use an
existing connection for a new origin, clients MUST validate the certificate presented
by the server for the new origin server ... If the certificate is not acceptable with
regard to the new origin for any reason, the connection MUST NOT be reused" (§3.3;
for the connection's first origin this is the §3.1 check of `ClientConnectionOk`).
"Prior to making requests for an origin whose scheme is not "https", the client MUST
ensure the server is willing to serve that scheme" (§3.1.2). -/
def CanRequestOrigin (https certificateAcceptableForOrigin serverServesScheme : Bool) : Prop :=
  certificateAcceptableForOrigin = true ∧ (https = false → serverServesScheme = true)

/- RFC 9114 §4.6, verbatim:

   The server MUST include a value in the :authority pseudo-header field
   for which the server is authoritative.  If the client has not yet
   validated the connection for the origin indicated by the pushed
   request, it MUST perform the same verification process it would do
   before sending a request for that origin on the connection; see
   Section 3.3.  If this verification fails, the client MUST NOT
   consider the server authoritative for that origin.
-/

/- RFC 9114 §4.6, verbatim:

   Clients SHOULD send a CANCEL_PUSH frame upon receipt of a
   PUSH_PROMISE frame carrying a request that is not cacheable, is not
   known to be safe, that indicates the presence of request content, or
   for which it does not consider the server authoritative.  Any
   corresponding responses MUST NOT be used or cached.
-/

/-- Using a pushed response (§4.6): the wire conditions of `CanAcceptPush`, and the
origin check that TLS supplies: "If the client has not yet validated the connection
for the origin indicated by the pushed request, it MUST perform the same verification process it would do before sending a request for that
origin on the connection; see Section 3.3. If this verification fails, the client MUST NOT consider the server
authoritative for that origin", and a response to a promised request "for which it
does not consider the server authoritative ... MUST NOT be used or cached". -/
def CanUsePushedResponse (s : SendState) (pushId : Nat) (authoritativeForOrigin : Bool) :
    Prop :=
  CanAcceptPush s pushId ∧ authoritativeForOrigin = true

/- RFC 9114 §4.6, verbatim:

   Pushed responses that are not cacheable MUST NOT be stored by any
   HTTP cache.  They MAY be made available to the application
   separately.
-/

/-- §4.6: "Pushed responses that are not cacheable MUST NOT be stored by any HTTP
cache." -/
def CanStorePushedResponse (cacheable : Bool) : Prop := cacheable = true

/- RFC 9114 §10.9, verbatim:

   The use of 0-RTT with HTTP/3 creates an exposure to replay attack.
   The anti-replay mitigations in [HTTP-REPLAY] MUST be applied when
   using HTTP/3 with 0-RTT.  When applying [HTTP-REPLAY] to HTTP/3,
   references to the TLS layer refer to the handshake performed within
   QUIC, while all references to application data refer to the contents
   of streams.
-/

/-- §10.9: "The anti-replay mitigations in [HTTP-REPLAY] MUST be applied when using
HTTP/3 with 0-RTT." -/
def ZeroRttReplayOk (usesZeroRtt mitigationsApplied : Bool) : Prop :=
  usesZeroRtt = true → mitigationsApplied = true

/- RFC 9114 §10.6, verbatim:

   Implementations communicating on a secure channel MUST NOT compress
   content that includes both confidential and attacker-controlled data
   unless separate compression contexts are used for each source of
   data.  Compression MUST NOT be used if the source of data cannot be
   reliably determined.
-/

/-- §10.6: "Implementations communicating on a secure channel MUST NOT compress content
that includes both confidential and attacker-controlled data unless separate
compression contexts are used for each source of data. Compression MUST NOT be used
if the source of data cannot be reliably determined." -/
def CanCompressContent (sourceDetermined mixesConfidentialAndAttackerData
    separateContexts : Bool) : Prop :=
  sourceDetermined = true ∧
  (mixesConfidentialAndAttackerData = true → separateContexts = true)

/- RFC 9114 §4.2.1, verbatim:

   To allow for better compression efficiency, the Cookie header field
   ([COOKIES]) MAY be split into separate field lines, each with one or
   more cookie-pairs, before compression.  If a decompressed field
   section contains multiple cookie field lines, these MUST be
   concatenated into a single byte string using the two-byte delimiter
   of "; " (ASCII 0x3b, 0x20) before being passed into a context other
   than HTTP/2 or HTTP/3, such as an HTTP/1.1 connection, or a generic
   HTTP server application.
-/

/-- §4.2.1: "If a decompressed field section contains multiple cookie field lines,
these MUST be concatenated into a single byte string using the two-byte delimiter of
"; " (ASCII 0x3b, 0x20) before being passed into a context other than HTTP/2 or
HTTP/3, such as an HTTP/1.1 connection, or a generic HTTP server application."
`passed` is the list of cookie values handed to that context. -/
def CookiesPassedOutside (fields : FieldList) (passed : List Bytes) : Prop :=
  match valuesOf fields "cookie" with
  | [] => passed = []
  | [single] => passed = [single]
  | several => passed = [List.intercalate (lit "; ") several]

/- RFC 9114 §3.1, verbatim:

   Connectivity problems (e.g., blocking UDP) can result in a failure to
   establish a QUIC connection; clients SHOULD attempt to use TCP-based
   versions of HTTP in this case.
-/

/-- §3.1: "Connectivity problems (e.g., blocking UDP) can result in a failure to
establish a QUIC connection; clients SHOULD attempt to use TCP-based versions of HTTP
in this case." -/
def TcpFallbackRecommended (quicEstablishmentFailed attemptsTcpHttp : Bool) : Prop :=
  quicEstablishmentFailed = true → attemptsTcpHttp = true

/- RFC 9114 §3.3, verbatim:

   Clients SHOULD NOT open more than one HTTP/3 connection to a given IP
   address and UDP port, where the IP address and port might be derived
   from a URI, a selected alternative service ([ALTSVC]), a configured
   proxy, or name resolution of any of these.  A client MAY open
   multiple HTTP/3 connections to the same IP address and UDP port using
   different transport or TLS configurations but SHOULD avoid creating
   multiple connections with the same configuration.
-/

/-- §3.3: "Clients SHOULD NOT open more than one HTTP/3 connection to a given IP
address and UDP port ... A client MAY open multiple HTTP/3 connections to the same IP
address and UDP port using different transport or TLS configurations but SHOULD avoid
creating multiple connections with the same configuration." `existing` holds the transport
and TLS configuration of each HTTP/3 connection the client already has to that IP
address and UDP port; `config` is the configuration of the new one. -/
def CanOpenConnectionTo {Configuration : Type} (existing : List Configuration)
    (config : Configuration) : Prop :=
  config ∉ existing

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

/-- §4.1: "If the server sends a partial or complete response but does not abort
reading the request, clients SHOULD continue sending the content of the request and
close the stream normally." `abandons` is a client choice to stop sending its request
other than by closing the stream normally once its content is sent. -/
def RequestContinuedRecommended (responseReceived readingAborted abandons : Bool) : Prop :=
  responseReceived = true → readingAborted = false → abandons = false

/- RFC 9114 §4.6, verbatim:

   Ordering of a PUSH_PROMISE frame in relation to certain parts of the
   response is important.  The server SHOULD send PUSH_PROMISE frames
   prior to sending HEADERS or DATA frames that reference the promised
   responses.  This reduces the chance that a client requests a resource
   that will be pushed by the server.
-/

/-- §4.6: "The server SHOULD send PUSH_PROMISE frames prior to sending HEADERS or DATA
frames that reference the promised responses." `referenced` holds the push IDs of the
promised responses that a HEADERS or DATA frame the server is about to send references;
`s.promised` holds the push IDs whose PUSH_PROMISE it has sent. -/
def PromiseBeforeReference (s : SendState) (referenced : List Nat) : Prop :=
  ∀ v ∈ referenced, ∃ fields, (v, fields) ∈ s.promised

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

/-- §4.6: "Clients SHOULD abort reading and discard data already read from push
streams if no corresponding PUSH_PROMISE frame is processed in a reasonable amount of
time." `waited` is how long the push stream has waited for its PUSH_PROMISE and
`reasonable` the client's bound; `abortsAndDiscards` is the client aborting reading
and discarding the data read. -/
def PushWaitBounded (waited reasonable : Nat) (promiseProcessed abortsAndDiscards : Bool) :
    Prop :=
  reasonable < waited → promiseProcessed = false → abortsAndDiscards = true

/- RFC 9114 §5.1, verbatim:

   Each QUIC endpoint declares an idle timeout during the handshake.  If
   the QUIC connection remains idle (no packets received) for longer
   than this duration, the peer will assume that the connection has been
   closed.  HTTP/3 implementations will need to open a new HTTP/3
   connection for new requests if the existing connection has been idle
   for longer than the idle timeout negotiated during the QUIC
   handshake, and they SHOULD do so if approaching the idle timeout; see
   Section 10.1 of [QUIC-TRANSPORT].
-/

/-- §5.1: "HTTP/3 implementations will need to open a new HTTP/3 connection for new
requests if the existing connection has been idle for longer than the idle timeout
negotiated during the QUIC handshake, and they SHOULD do so if approaching the idle
timeout". `approachingIdleTimeout` covers a connection idle for longer than the
timeout. -/
def NewConnectionNearIdleRecommended (approachingIdleTimeout usesExisting : Bool) : Prop :=
  approachingIdleTimeout = true → usesExisting = false

/- RFC 9114 §5.1, verbatim:

   HTTP clients are expected to request that the transport keep
   connections open while there are responses outstanding for requests
   or server pushes, as described in Section 10.1.2 of [QUIC-TRANSPORT].
   If the client is not expecting a response from the server, allowing
   an idle connection to time out is preferred over expending effort
   maintaining a connection that might not be needed.  A gateway MAY
   maintain connections in anticipation of need rather than incur the
   latency cost of connection establishment to servers.  Servers SHOULD
   NOT actively keep connections open.
-/

/-- §5.1: "HTTP clients are expected to request that the transport keep connections
open while there are responses outstanding for requests or server pushes ... If the
client is not expecting a response from the server, allowing an idle connection to time
out is preferred over expending effort maintaining a connection that might not be
needed. ... Servers SHOULD NOT actively keep connections open." `keepsOpen` is the
endpoint asking its transport to keep the connection open. -/
def KeepAliveRecommended (role : Role) (responsesOutstanding keepsOpen : Bool) : Prop :=
  match role with
  | .client => keepsOpen = responsesOutstanding
  | .server => keepsOpen = false

/- RFC 9114 §6.2.1, verbatim:

   Because the contents of the control stream are used to manage the
   behavior of other streams, endpoints SHOULD provide enough flow-
   control credit to keep the peer's control stream from becoming
   blocked.
-/

/-- §6.2.1: "Because the contents of the control stream are used to manage the
behavior of other streams, endpoints SHOULD provide enough flow-control credit to keep
the peer's control stream from becoming blocked." `peerControlPending` is the number of
bytes the peer has to send on its control stream and `controlCredit` the flow-control
credit this endpoint has granted it. -/
def ControlStreamCreditRecommended (peerControlPending controlCredit : Nat) : Prop :=
  peerControlPending ≤ controlCredit

/- RFC 9114 §7.2.3, verbatim:

   When a client sends a CANCEL_PUSH frame, it is indicating that it
   does not wish to receive the promised resource.  The server SHOULD
   abort sending the resource, but the mechanism to do so depends on the
   state of the corresponding push stream.  If the server has not yet
   created a push stream, it does not create one.  If the push stream is
   open, the server SHOULD abruptly terminate that stream.  If the push
   stream has already ended, the server MAY still abruptly terminate the
   stream or MAY take no action.
-/

/-- §7.2.3, for a server that received CANCEL_PUSH: "The server SHOULD abort sending the
resource ... If the server has not yet created a push stream, it does not create one.
If the push stream is open, the server SHOULD abruptly terminate that stream. If the
push stream has already ended, the server MAY still abruptly terminate the stream or MAY
take no action." Not creating the stream is part of `CanOpenPushStream`. `pushStreamOpen` is a push stream for
`pushId` whose sending part is open, and `resets` the server resetting it. -/
def CancelledPushAborted (s : SendState) (pushId : Nat) (pushStreamOpen resets : Bool) : Prop :=
  pushId ∈ s.peerCancelledPushes → pushStreamOpen = true → resets = true

/- RFC 9114 §7.2.3, verbatim:

   A server sends a CANCEL_PUSH frame to indicate that it will not be
   fulfilling a promise that was previously sent.  The client cannot
   expect the corresponding promise to be fulfilled, unless it has
   already received and processed the promised response.  Regardless of
   whether a push stream has been opened, a server SHOULD send a
   CANCEL_PUSH frame when it determines that promise will not be
   fulfilled.  If a stream has already been opened, the server can abort
   sending on the stream with an error code of H3_REQUEST_CANCELLED.
-/

/-- §7.2.3: "Regardless of whether a push stream has been opened, a server SHOULD send a
CANCEL_PUSH frame when it determines that promise will not be fulfilled." -/
def CancelPushRecommended (s : SendState) (pushId : Nat) (willNotFulfil : Bool) : Prop :=
  willNotFulfil = true → Frame.cancelPush pushId ∈ s.controlSent

/- RFC 9114 §7.2.4.2, verbatim:

   For clients using a 1-RTT QUIC connection, the initial value of each
   server setting is the default value.  1-RTT keys will always become
   available prior to the packet containing SETTINGS being processed by
   QUIC, even if the server sends SETTINGS immediately.  Clients SHOULD
   NOT wait indefinitely for SETTINGS to arrive before sending requests,
   but they SHOULD process received datagrams in order to increase the
   likelihood of processing SETTINGS before sending the first request.
-/

/-- §7.2.4.2: "Clients SHOULD NOT wait indefinitely for SETTINGS to arrive before sending
requests, but they SHOULD process received datagrams in order to increase the likelihood
of processing SETTINGS before sending the first request." `waitBound` is how long the
client holds a request for SETTINGS (`none`: indefinitely). -/
def SettingsWaitRecommended (waitBound : Option Nat) (processesReceivedDatagrams : Bool) :
    Prop :=
  waitBound.isSome = true ∧ processesReceivedDatagrams = true

/- RFC 9114 §4.1, verbatim:

   When a stream is closed, this indicates the end of the final HTTP
   message.  Because some messages are large or unbounded, endpoints
   SHOULD begin processing partial HTTP messages once enough of the
   message has been received to make progress.  If a client-initiated
   stream terminates without enough of the HTTP message to provide a
   complete response, the server SHOULD abort its response stream with
   the error code H3_REQUEST_INCOMPLETE.
-/

/-- §4.1: "Because some messages are large or unbounded, endpoints SHOULD begin
processing partial HTTP messages once enough of the message has been received to make
progress." `enoughReceived` is that much of the message having arrived, and
`processing` the endpoint processing it. -/
def PartialProcessingRecommended (enoughReceived processing : Bool) : Prop :=
  enoughReceived = true → processing = true

/- RFC 9114 §4.4, verbatim:

   A TCP connection error is signaled by abruptly terminating the
   stream.  A proxy treats any error in the TCP connection, which
   includes receiving a TCP segment with the RST bit set, as a stream
   error of type H3_CONNECT_ERROR.
-/

/- RFC 9114 §4.4, verbatim:

   Correspondingly, if a proxy detects an error with the stream or the
   QUIC connection, it MUST close the TCP connection.  If the proxy
   detects that the client has reset the stream or aborted reading from
   the stream, it MUST close the TCP connection.  If the stream is reset
   or reading is aborted by the client, a proxy SHOULD perform the same
   operation on the other direction in order to ensure that both
   directions of the stream are cancelled.  In all these cases, if the
   underlying TCP implementation permits it, the proxy SHOULD send a TCP
   segment with the RST bit set.
-/

/-- §4.4, for a proxy serving a CONNECT request: "A proxy treats any error in the TCP
connection, which includes receiving a TCP segment with the RST bit set, as a stream
error of type H3_CONNECT_ERROR." "Correspondingly, if a proxy detects an error with the
stream or the QUIC connection, it MUST close the TCP connection. If the proxy detects
that the client has reset the stream or aborted reading from the stream, it MUST close
the TCP connection." `tcpError` is an error in the TCP connection, `streamCode` the code
of the stream error the proxy then raises, `streamOrConnectionError` an error with the
stream or the QUIC connection, `clientResetOrAborted` the client resetting the stream or
aborting reading, and `closesTcp` the proxy closing the TCP connection. -/
def ProxyConnectOk (tcpError streamOrConnectionError clientResetOrAborted closesTcp : Bool)
    (streamCode : Option Nat) : Prop :=
  (tcpError = true → streamCode = some H3Error.connectError.code) ∧
  (streamOrConnectionError = true ∨ clientResetOrAborted = true → closesTcp = true)

/- RFC 9114 §4.4, verbatim:

   Correspondingly, if a proxy detects an error with the stream or the
   QUIC connection, it MUST close the TCP connection.  If the proxy
   detects that the client has reset the stream or aborted reading from
   the stream, it MUST close the TCP connection.  If the stream is reset
   or reading is aborted by the client, a proxy SHOULD perform the same
   operation on the other direction in order to ensure that both
   directions of the stream are cancelled.  In all these cases, if the
   underlying TCP implementation permits it, the proxy SHOULD send a TCP
   segment with the RST bit set.
-/

/-- §4.4: "If the stream is reset or reading is aborted by the client, a proxy SHOULD
perform the same operation on the other direction in order to ensure that both
directions of the stream are cancelled. In all these cases, if the underlying TCP
implementation permits it, the proxy SHOULD send a TCP segment with the RST bit set."
`sameOnOtherDirection` is the proxy resetting or aborting the other direction, and
`sendsRst` the proxy sending a TCP segment with RST set when it closes the TCP
connection. -/
def ProxyConnectCloseRecommended (clientResetOrAborted sameOnOtherDirection closesTcp
    tcpPermitsRst sendsRst : Bool) : Prop :=
  (clientResetOrAborted = true → sameOnOtherDirection = true) ∧
  (closesTcp = true → tcpPermitsRst = true → sendsRst = true)

/- RFC 9114 §7.2.4.1, verbatim:

   Setting identifiers of the format 0x1f * N + 0x21 for non-negative
   integer values of N are reserved to exercise the requirement that
   unknown identifiers be ignored.  Such settings have no defined
   meaning.  Endpoints SHOULD include at least one such setting in their
   SETTINGS frame.  Endpoints MUST NOT consider such settings to have
   any meaning upon receipt.
-/

/- RFC 9114 §4.4, verbatim:

   Since CONNECT creates a tunnel to an arbitrary server, proxies that
   support CONNECT SHOULD restrict its use to a set of known ports or a
   list of safe request targets; see Section 9.3.6 of [HTTP] for more
   details.
-/

/-- §4.4: a proxy accepting a CONNECT request to `target` (its :authority) at `port`.
`knownPorts` and `safeTargets` are the proxy's set of known ports and list of safe
request targets. -/
def ConnectTargetRecommended (knownPorts : List Nat) (safeTargets : List Bytes)
    (target : Bytes) (port : Nat) : Prop :=
  port ∈ knownPorts ∨ target ∈ safeTargets

/- RFC 9114 §7.2.4.1, verbatim:

   The following settings are defined in HTTP/3:

   SETTINGS_MAX_FIELD_SECTION_SIZE (0x06):  The default value is
      unlimited.  See Section 4.2.2 for usage.

   Setting identifiers of the format 0x1f * N + 0x21 for non-negative
   integer values of N are reserved to exercise the requirement that
   unknown identifiers be ignored.  Such settings have no defined
   meaning.  Endpoints SHOULD include at least one such setting in their
   SETTINGS frame.  Endpoints MUST NOT consider such settings to have
   any meaning upon receipt.

   Because the setting has no defined meaning, the value of the setting
   can be any value the implementation selects.

   Setting identifiers that were defined in [HTTP/2] where there is no
   corresponding HTTP/3 setting have also been reserved
   (Section 11.2.2).  These reserved settings MUST NOT be sent, and
   their receipt MUST be treated as a connection error of type
   H3_SETTINGS_ERROR.

   Additional settings can be defined by extensions to HTTP/3; see
   Section 9 for more details.
-/

/-- §7.2.4.1: "Setting identifiers of the format 0x1f * N + 0x21 for non-negative integer
values of N are reserved to exercise the requirement that unknown identifiers be
ignored. ... Endpoints SHOULD include at least one such setting in their SETTINGS
frame." The parameters `ps` of the SETTINGS frame an endpoint sends. -/
def ReservedSettingRecommended (ps : List Setting) : Prop :=
  ∃ p ∈ ps, isGrease p.id = true

/- RFC 9114 §7.2.5, verbatim:

   Allowing duplicate references to the same push ID is primarily to
   reduce duplication caused by concurrent requests.  A server SHOULD
   avoid reusing a push ID over a long period.  Clients are likely to
   consume server push responses and not retain them for reuse over
   time.  Clients that see a PUSH_PROMISE frame that uses a push ID that
   they have already consumed and discarded are forced to ignore the
   promise.
-/

/-- §7.2.5: "A server SHOULD avoid reusing a push ID over a long period." `firstPromised`
is when the push ID was first promised, `now` the time of a further PUSH_PROMISE for it,
and `longPeriod` the server's bound. -/
def PushIdReuseRecommended (firstPromised now longPeriod : Nat) : Prop :=
  now < firstPromised + longPeriod

/-! ## 10. Checks of the definitions against RFC text -/

/-- RFC 9114 Section 5.2 gives these maximum GOAWAY identifiers for the
two-stage shutdown example. The server value denotes a client bidirectional
stream, while the client value is the largest push ID. -/
example : maxGoawayId .server = 4611686018427387900 ∧
    maxGoawayId .client = 4611686018427387903 ∧
    isClientBidi (maxGoawayId .server) = true := by decide

/-- Instances of RFC 9114 Figures 3 and 7: an empty SETTINGS frame and a
SETTINGS frame advertising a field-section limit of 64. Unlike QUIC frame
types, the HTTP/3 type may use a nonminimal varint (RFC 9000 Section 16). -/
example : splitFrame [0x04, 0x00] = some (⟨0x04, []⟩, []) ∧
    splitFrame [0x40, 0x04, 0x03, 0x06, 0x40, 0x40] =
      some (⟨0x04, [0x06, 0x40, 0x40]⟩, []) ∧
    (checkPayload ⟨0x04, [0x06, 0x40, 0x40]⟩).frame =
      some (.settings [⟨0x06, 64⟩]) := by decide

/-- RFC 9114 Sections 7.1 and 6.2.1: a truncated frame waits while the stream
is open. Clean control-stream closure requires both the truncation error and
the independently required critical-stream error. -/
example : splitFrame [0x04, 0x02, 0x06] = none ∧
    (step { role := .client } (.control false) (.finish [0x04, 0x02, 0x06])).must =
      [.conn .closedCriticalStream, .conn .frameError] := by decide

/-- A SETTINGS frame with a reserved HTTP/2 identifier (0x02 = ENABLE_PUSH, value 1)
requires H3_SETTINGS_ERROR (§7.2.4.1, Appendix A.3). -/
example : (checkPayload ⟨0x04, [0x02, 0x01]⟩).must = [.conn .settingsError] := by decide +kernel

/-- A SETTINGS payload that ends inside a parameter requires H3_FRAME_ERROR (§7.1). -/
example : (checkPayload ⟨0x04, [0x06]⟩).must = [.conn .frameError] := by decide +kernel

/-- A GOAWAY payload with a byte after the integer requires H3_FRAME_ERROR (§7.1). -/
example : (checkPayload ⟨0x07, [0x00, 0x00]⟩).must = [.conn .frameError] := by decide +kernel

/-- A reserved frame type (0x21) decodes as an unknown frame with no error (§7.2.8). -/
example : checkPayload ⟨0x21, [0xff]⟩ = { frame := some (.unknown 0x21 [0xff]) } := by decide +kernel

/-- Unknown and reserved error codes mean H3_NO_ERROR (§8). -/
example : interpretErrorCode 0x21 = .noError ∧ interpretErrorCode 0x0108 = .idError := by decide +kernel

/-- H3_REQUEST_REJECTED from a client on a request stream reset means H3_NO_ERROR unless
the server asked for it (§4.1.1, §8); from a server it is the code itself, on a reset
or a STOP_SENDING. -/
example : codeMeanings .server (.resetStream .request) false 0x010b = [.noError] ∧
    codeMeanings .server (.resetStream .request) true 0x010b = [.requestRejected] ∧
    codeMeanings .client (.resetStream .request) false 0x010b = [.requestRejected] ∧
    codeMeanings .client (.stopSending .request) false 0x010b = [.requestRejected] := by
  decide +kernel

/-- H3_MESSAGE_ERROR in a connection close keeps its meaning (§8, §4.1.2). -/
example : codeMeanings .client .connClose false 0x010e = [.messageError] := by decide +kernel

/-- H3_MISSING_SETTINGS on a stream reset means H3_NO_ERROR (§6.2.1, §8). -/
example : codeMeanings .client (.resetStream .request) false 0x010a = [.noError] := by decide +kernel

/-- A HEADERS frame after the trailers requires H3_FRAME_UNEXPECTED alone (§4.1). -/
example : (msgFrame .request { phase := .trailers } 0x01 0 []).1 = [.conn .frameUnexpected] := by
  decide +kernel

/-- A response stream that ends cleanly before a final response requires
H3_MESSAGE_ERROR (§4.1, §4.1.2). -/
example : (messageFinish { role := .client } .response { phase := .header true } false
    .response []).must = [msgErr] := by decide +kernel

/-- The peer's STOP_SENDING on this endpoint's control stream requires
H3_CLOSED_CRITICAL_STREAM (§6.2.1). -/
example : (step { role := .server } (.own .control) (.stopSending 0x0100)).must =
    [.conn .closedCriticalStream] := by decide +kernel

/-- A reused push ID in a push stream header requires H3_ID_ERROR (§6.2.2). -/
example : (step { role := .client, maxPushId := some 5, pushStreamIds := [3] } .awaitingPushId
    (.pushId 3)).must = [.conn .idError] := by decide +kernel

/-- A request stream at or above the server's own GOAWAY must be rejected (§5.2). -/
example : (step { role := .server, sentGoaway := some 8 } .fresh (.newBidi 8)).mustReject = true ∧
    (step { role := .server, sentGoaway := some 8 } .fresh (.newBidi 4)).mustReject = false := by
  decide +kernel

/-- A well-formed GET request header section is not malformed (§4.3.1). -/
example : requestHeaderCheck
    [(lit ":method", lit "GET"), (lit ":scheme", lit "https"),
     (lit ":authority", lit "example.com"), (lit ":path", lit "/a?b")] = {} := by decide +kernel

/-- An uppercase field name makes a request malformed (§4.2). -/
example : (requestHeaderCheck
    [(lit ":method", lit "GET"), (lit ":scheme", lit "https"),
     (lit ":authority", lit "example.com"), (lit ":path", lit "/"),
     (lit "Accept", lit "*/*")]).must = true := by decide +kernel

/-- A CONNECT request with :path, or without a port, is malformed (§4.4). -/
example : (requestHeaderCheck
    [(lit ":method", lit "CONNECT"), (lit ":authority", lit "example.com:443"),
     (lit ":path", lit "/")]).must = true ∧
    (requestHeaderCheck [(lit ":method", lit "CONNECT"), (lit ":authority", lit "example.com")]).must
      = true ∧
    (requestHeaderCheck
      [(lit ":method", lit "CONNECT"), (lit ":authority", lit "example.com:443")]) = {} := by
  decide +kernel

/-- A response without :status, or with 101, is malformed (§4.3.2, §4.5). -/
example : (responseHeaderCheck [(lit "server", lit "x")]).must = true ∧
    (responseHeaderCheck [(lit ":status", lit "101")]).must = true ∧
    (responseHeaderCheck [(lit ":status", lit "200")]).must = false := by decide +kernel

/-- TE other than "trailers" makes a request malformed (§4.2). -/
example : (requestHeaderCheck
    [(lit ":method", lit "GET"), (lit ":scheme", lit "https"),
     (lit ":authority", lit "a"), (lit ":path", lit "/"), (lit "te", lit "gzip")]).must = true := by
  decide +kernel

/-- IPv6 literals (RFC 3986 §3.2.2). -/
example : isHost (lit "[::1]") = true ∧ isHost (lit "[2001:db8::7]") = true ∧
    isHost (lit "[1:2:3:4:5:6:7:8:9]") = false ∧ isHost (lit "[::ffff:192.0.2.1]") = true := by
  decide +kernel

/-- Once CONNECT has completed, a HEADERS frame requires H3_FRAME_UNEXPECTED (§4.4). -/
example : (msgFrame .response { phase := .body, tunnel := true } 0x01 0 []).1 =
    [.conn .frameUnexpected] := by decide +kernel

/-- A request whose DATA falls short of its Content-Length at the clean end requires
H3_MESSAGE_ERROR (§4.1.2). -/
example : (messageFinish { role := .server } .request
    { phase := .body, contentLength := some 10, clStrict := true, dataLen := 4 } false
    (fun m => .request 0 m false) []).must = [msgErr] := by decide +kernel

/-- A client receives, on a request stream, a PUSH_PROMISE whose push ID (5) is above its
MAX_PUSH_ID (0) and whose field list lacks :scheme and :path. H3_ID_ERROR is a required
connection error (§7.2.5), so resetting only the stream is not allowed (§8), while
closing the connection with either code is. -/
example :
    let v := step { role := .client, maxPushId := some 0 } (.response { phase := .body })
      (.frame ⟨0x05, [0x05]⟩ [(lit ":method", lit "GET")])
    v.must = [.conn .idError, msgErr] ∧ ¬ Allowed v (.streamError .messageError) ∧
      Allowed v (.connError .idError) ∧ Allowed v (.connError .messageError) := by
  refine ⟨by decide +kernel, ?_, ?_, ?_⟩ <;> simp (config := { decide := true }) [Allowed]
  exact Or.inr (Or.inl (Or.inl (by decide +kernel)))

/-- SP and HTAB around a field value are not invalid characters (§10.3, RFC 9110 §5.5),
and the evaluated value excludes them: " trailers " is TE "trailers". -/
example : requestHeaderCheck
    [(lit ":method", lit "GET"), (lit ":scheme", lit "https"),
     (lit ":authority", lit "a"), (lit ":path", lit "/"),
     (lit "accept", lit " */*\t"), (lit "te", lit " trailers ")] = {} := by decide +kernel

/-- A NUL in a field value is an invalid character (§10.3). -/
example : (requestHeaderCheck
    [(lit ":method", lit "GET"), (lit ":scheme", lit "https"),
     (lit ":authority", lit "a"), (lit ":path", lit "/"),
     (lit "accept", [0x61, 0x00])]).must = true := by decide +kernel

/-- A push stream whose promise carried a POST, or a GET with a non-zero Content-Length,
must not be used (§4.6); one for a GET with no content may be. -/
example :
    (step { role := .client, promised := [(1, [(lit ":method", lit "POST")])] }
      (.push 1 {}) (.frame ⟨0x01, []⟩ [(lit ":status", lit "200")])).mustReject = true ∧
    (step { role := .client,
            promised := [(1, [(lit ":method", lit "GET"), (lit "content-length", lit "4")])] }
      (.push 1 {}) (.frame ⟨0x01, []⟩ [(lit ":status", lit "200")])).mustReject = true ∧
    (step { role := .client, promised := [(1, [(lit ":method", lit "GET")])] }
      (.push 1 {}) (.frame ⟨0x01, []⟩ [(lit ":status", lit "200")])).mustReject = false := by
  decide +kernel

/-- A header of size 76 exceeds the remembered advisory limit of 40; the new server
limit of 100 replaces that advice (§7.2.4.2, §4.2.2). -/
example :
    withinPeerFieldLimit
      ({ role := .client, zeroRttStored := some (some [⟨0x06, 40⟩]) } : SendState).peerSettings
      [(lit ":method", lit "GET"), (lit "a", lit "b")] = false ∧
    withinPeerFieldLimit
      ({ role := .client, zeroRttStored := some (some [⟨0x06, 40⟩]),
         peerSettingsReceived := some [⟨0x06, 100⟩] } : SendState).peerSettings
      [(lit ":method", lit "GET"), (lit "a", lit "b")] = true := by decide +kernel

/-- A single unknown setting zero is ignored; duplicate zero identifiers retain
the separately permitted duplicate error (§7.2.4, §7.2.4.1). -/
example : (checkPayload ⟨0x04, [0x00, 0x01]⟩).must = [] ∧
    (checkPayload ⟨0x04, [0x00, 0x01]⟩).may = [] ∧
    (checkPayload ⟨0x04, [0x00, 0x01, 0x00, 0x02]⟩).may = [.conn .settingsError] := by
  decide +kernel

/-- A general error can replace a critical-stream error, but cannot reduce its
connection scope (§8, §8.1). -/
example :
    let v := step { role := .client } (.control true) (.finish [])
    Allowed v (.connError .generalProtocolError) ∧
      ¬ Allowed v (.streamError .generalProtocolError) := by
  simp (config := { decide := true }) [Allowed, step, streamStep]

/-- Request error codes on unrelated streams have no request meaning (§8), while
generic internal errors can refer to a stream (§8.1). -/
example : codeMeanings .client (.resetStream .other) false 0x010d = [.noError] ∧
    codeMeanings .client (.resetStream .push) false 0x010b = [.noError] ∧
    codeMeanings .client (.resetStream .other) false 0x0102 = [.internalError] := by
  decide +kernel

/-- Connection promotion does not permit claiming a processed request was rejected
without processing (§4.1.1, §8). -/
example : ¬ CanSendCode .server .connClose true false .requestRejected := by
  unfold CanSendCode
  decide

/-- An unknown-frame constructor cannot encode the SETTINGS type (§7.1, §7.2.4). -/
example : ¬ PayloadEncoding (.unknown 0x04 []) [] := by
  unfold PayloadEncoding
  decide

/-- Safe unknown stream types need not be grease types (§6.2). -/
example : EncodesUniHeader (.unknown 0x10) [0x10] ∧
    CanOpenUnknownStream 0x10 false false := by
  constructor
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    exact ⟨0, by decide, by decide, by decide⟩
  · unfold CanOpenUnknownStream
    decide

/-- The first final response settles CONNECT success; a later status cannot replace
it, and interim responses may precede success (§4.1, §4.4). -/
example : receivedConnectComplete
    [[(lit ":status", lit "404")], [(lit ":status", lit "200")]] = false ∧
    receivedConnectComplete
    [[(lit ":status", lit "103")], [(lit ":status", lit "200")]] = true := by
  decide +kernel

/-- A whole sending history cannot begin in the body phase and send an empty FIN
without ever sending request headers (§4.1, §6.1). -/
example : ¬ MessageSendHistoryOk .request { phase := .body } [] (some .fin) false := by
  simp [MessageSendHistoryOk]

/-- A client cannot send a pushed response, even if the message framing itself is
valid (§6.2.2). -/
example : ¬ CanSendMessageFrame { role := .client } .push {} (.headers [])
    [(lit ":status", lit "200")] := by
  simp [CanSendMessageFrame]

/-- A GET promise arriving after a pushed response has cleanly ended completes the
mandatory Content-Length check on that push (§4.6, §4.1.2). -/
example :
    let h := step { role := .client, maxPushId := some 0 } (.push 0 {})
      (.frame ⟨0x01, []⟩ [(lit ":status", lit "200"), (lit "content-length", lit "1")])
    let e := step h.next.1 h.next.2 (.finish [])
    let p := step e.next.1 (.response {}) (.frame ⟨0x05, [0]⟩
      [(lit ":method", lit "GET"), (lit ":scheme", lit "https"),
       (lit ":authority", lit "example.com"), (lit ":path", lit "/")])
    p.pushMust = [(0, .messageError)] := by
  decide +kernel

/-- A late HEAD promise does not impose a content-length equality on its response
(§4.6, §4.1.2; RFC 9110 §6.4.1). -/
example :
    let h := step { role := .client, maxPushId := some 0 } (.push 0 {})
      (.frame ⟨0x01, []⟩ [(lit ":status", lit "200"), (lit "content-length", lit "1")])
    let e := step h.next.1 h.next.2 (.finish [])
    let p := step e.next.1 (.response {}) (.frame ⟨0x05, [0]⟩
      [(lit ":method", lit "HEAD"), (lit ":scheme", lit "https"),
       (lit ":authority", lit "example.com"), (lit ":path", lit "/")])
    p.pushMust = [] ∧ p.pushMay = [] := by
  decide +kernel

/-- Invalid Content-Length syntax is retained for a late promise; resetting the
push discards pending acceptance rather than demanding a later clean-end check
(§4.6, §4.1.2, §7.1). -/
example :
    let h := step { role := .client, maxPushId := some 0 } (.push 0 {})
      (.frame ⟨0x01, []⟩ [(lit ":status", lit "200"), (lit "content-length", lit "bad")])
    let fields := [(lit ":method", lit "GET"), (lit ":scheme", lit "https"),
                   (lit ":authority", lit "example.com"), (lit ":path", lit "/")]
    let p := step h.next.1 (.response {}) (.frame ⟨0x05, [0]⟩ fields)
    let r := step h.next.1 h.next.2 (.reset 0x010c)
    let afterReset := step r.next.1 (.response {}) (.frame ⟨0x05, [0]⟩ fields)
    p.pushMust = [(0, .messageError)] ∧ afterReset.pushMust = [] := by
  decide +kernel

/-- Simultaneous malformed-message errors can reset the request and affected push
without closing the connection (§8). -/
example : Allowed
    { must := [msgErr], pushMust := [(0, .messageError)],
      next := ({ role := .client }, .response {}) }
    (.streamErrors (some .messageError) [(0, .messageError)]) := by
  simp [Allowed, msgErr, Err.isConn]

/-! Named sender histories check the startup relation itself, in addition to
the wire and receiver checks above (RFC 9114 Sections 6.2.1 and 7.2.4). -/

namespace Examples

def fresh : SendState := { role := .client }
def opened : SendState := { fresh with controlOpened := true }
def started : SendState := opened.afterFrame (.settings []) []
def startupRun : List SendAction := [.openControl, .control (.settings [])]
def missingSettingsRun : List SendAction := [.openControl, .control (.goaway 0)]

example : InitialSendState fresh := by
  simp [InitialSendState, fresh]

example : SendTransitions fresh startupRun started := by
  apply SendTransitions.cons (mid := opened)
  · exact ⟨rfl, rfl⟩
  · apply SendTransitions.cons
    · refine ⟨rfl, ?_, rfl⟩
      have encoding : ∃ bytes, EncodesFrame (.settings []) bytes := by
        refine ⟨[4, 0], [4], [0], [], ?_, SettingsEncoding.nil, ?_, rfl⟩
        · exact ⟨0, rfl, by decide, by decide⟩
        · exact ⟨0, rfl, by decide, by decide⟩
      simpa [CanSendControlFrame, SendableFrame, opened, fresh, Frame.type,
        FrameType.settings, FrameType.data, FrameType.headers, FrameType.pushPromise,
        hasDup, SettingsValues.ofParams, lookupSetting] using encoding
    · exact SendTransitions.nil _

example (final : SendState) : ¬ SendTransitions fresh missingSettingsRun final := by
  intro history
  cases history with
  | cons openedStep rest =>
    rcases openedStep with ⟨_, rfl⟩
    cases rest with
    | cons sent _ =>
      have firstSettings := sent.2.1.2.2.1 rfl
      cases firstSettings

/-- §7.2.4.2: a server that now advertises no SETTINGS_MAX_FIELD_SECTION_SIZE cannot
accept 0-RTT from a client that remembers one. Every SETTINGS frame carrying its
current settings omits the remembered setting. -/
example : ¬ CanAcceptZeroRtt { role := .server } (some [⟨0x06, 100⟩]) := by
  rintro ⟨_, _, ps, same, violation, _⟩
  have omitted : lookupSetting ps SettingId.maxFieldSectionSize = none :=
    congrArg SettingsValues.maxFieldSectionSize same
  unfold zeroRttSettingsViolation at violation
  rw [omitted] at violation
  simp [lookupSetting, SettingId.maxFieldSectionSize] at violation

/-- §7.2.4.2: the same client is accepted by a server that advertises a limit at least
as large, and by one that kept the remembered QPACK limits or raised the blocked
streams. -/
example : CanAcceptZeroRtt
    { role := .server, settings := { maxFieldSectionSize := some 200 } }
    (some [⟨0x06, 100⟩]) := by
  refine ⟨rfl, by decide, [⟨0x06, 200⟩], by decide, by decide, ?_⟩
  rintro v ⟨⟩
  decide

example : CanAcceptZeroRtt
    { role := .server, settings := { qpackMaxTableCapacity := 64, qpackBlockedStreams := 8 } }
    (some [⟨0x01, 64⟩, ⟨0x07, 4⟩]) := by
  refine ⟨rfl, by decide, [⟨0x01, 64⟩, ⟨0x07, 8⟩], by decide, by decide, ?_⟩
  rintro v ⟨⟩

/-- §7.2.4.2: a server whose current QPACK limits are below the remembered ones cannot
determine compatibility, and a SETTINGS frame that reduces one is a violation. -/
example : rememberedCompatible (some [⟨0x07, 4⟩]) {} = false ∧
    rememberedCompatible (some [⟨0x01, 64⟩]) { qpackMaxTableCapacity := 32 } = false ∧
    rememberedCompatible none {} = false ∧
    zeroRttSettingsViolation [⟨0x01, 64⟩] [⟨0x01, 32⟩] = true ∧
    zeroRttSettingsViolation [⟨0x07, 4⟩] [] = true := by decide

end Examples


end Http3Spec

