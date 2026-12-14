import Http3.Spec.colState.Part8

section

namespace Http3Spec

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

/-! Named sender histories check the startup relation itself, in addition to
the wire and receiver checks above (RFC 9114 Sections 6.2.1 and 7.2.4). -/

namespace Examples

def fresh : SendState := { role := .client }
def opened : SendState := { fresh with controlOpened := true }
def started : SendState := opened.afterFrame (.settings []) []
def startupRun : List SendAction := [.openControl, .control (.settings [])]
def missingSettingsRun : List SendAction := [.openControl, .control (.goaway 0)]

end Examples

end Http3Spec

end
