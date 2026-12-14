import Http3.Spec.colState.Part5

section

namespace Http3Spec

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

end Http3Spec

end
