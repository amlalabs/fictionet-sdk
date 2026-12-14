import HttpSemantics.Spec.Authority.Part2

section

namespace HttpSemantics

/- RFC 9110 §6.2, verbatim:

   Messages start with control data that describe its primary purpose.
   Request message control data includes a request method (Section 9),
   request target (Section 7.1), and protocol version (Section 2.5).
   Response message control data includes a status code (Section 15),
   optional reason phrase, and protocol version.

   In HTTP/1.1 ([HTTP/1.1]) and earlier, control data is sent as the
   first line of a message.  In HTTP/2 ([HTTP/2]) and HTTP/3 ([HTTP/3]),
   control data is sent as pseudo-header fields with a reserved name
   prefix (e.g., ":authority").
-/

/- RFC 9110 §7.1, verbatim:

   A URI reference is resolved to its absolute form in order to obtain
   the "target URI".  The target URI excludes the reference's fragment
   component, if any, since fragment identifiers are reserved for
   client-side processing ([URI], Section 3.5).

   To perform an action on a "target resource", the client sends a
   request message containing enough components of its parsed target URI
   to enable recipients to identify that same resource.  For historical
   reasons, the parsed target URI components, collectively referred to
   as the "request target", are sent within the message control data and
   the Host header field (Section 7.2).

   There are two unusual cases for which the request target components
   are in a method-specific form:

   *  For CONNECT (Section 9.3.6), the request target is the host name
      and port number of the tunnel destination, separated by a colon.

   *  For OPTIONS (Section 9.3.7), the request target can be a single
      asterisk ("*").

      |  *Note:* Previous specifications defined the recomposed target
      |  URI as a distinct concept, the "effective request URI".
-/

/-- RFC 9110 sections 6.2 and 7.1: target control data, supplied by the URI
owner. `authority` is the effective target URI authority. `source` records whether
the original HTTP/1 request-target had a method-specific form without an authority
component; in that case Host, not :authority, conveys the effective authority.
Empty paths and their required spelling are distinguished. -/
structure TargetControl where
  method : Bytes
  scheme : Bytes
  authority : Option Bytes
  pathQuery : Bytes
  source : RequestSource
  deriving DecidableEq, Repr
/- RFC 9113 §8.3.1, verbatim:

   The following pseudo-header fields are defined for HTTP/2 requests:

   *  The ":method" pseudo-header field includes the HTTP method
      (Section 9 of [HTTP]).

   *  The ":scheme" pseudo-header field includes the scheme portion of
      the request target.  The scheme is taken from the target URI
      (Section 3.1 of [RFC3986]) when generating a request directly, or
      from the scheme of a translated request (for example, see
      Section 3.3 of [HTTP/1.1]).  Scheme is omitted for CONNECT
      requests (Section 8.5).

      ":scheme" is not restricted to "http" and "https" schemed URIs.  A
      proxy or gateway can translate requests for non-HTTP schemes,
      enabling the use of HTTP to interact with non-HTTP services.

   *  The ":authority" pseudo-header field conveys the authority portion
      (Section 3.2 of [RFC3986]) of the target URI (Section 7.1 of
      [HTTP]).  The recipient of an HTTP/2 request MUST NOT use the Host
      header field to determine the target URI if ":authority" is
      present.

      Clients that generate HTTP/2 requests directly MUST use the
      ":authority" pseudo-header field to convey authority information,
      unless there is no authority information to convey (in which case
      it MUST NOT generate ":authority").

      Clients MUST NOT generate a request with a Host header field that
      differs from the ":authority" pseudo-header field.  A server
      SHOULD treat a request as malformed if it contains a Host header
      field that identifies an entity that differs from the entity in
      the ":authority" pseudo-header field.  The values of fields need
      to be normalized to compare them (see Section 6.2 of [RFC3986]).
      An origin server can apply any normalization method, whereas other
      servers MUST perform scheme-based normalization (see Section 6.2.3
      of [RFC3986]) of the two fields.

      An intermediary that forwards a request over HTTP/2 MUST construct
      an ":authority" pseudo-header field using the authority
      information from the control data of the original request, unless
      the original request's target URI does not contain authority
      information (in which case it MUST NOT generate ":authority").
      Note that the Host header field is not the sole source of this
      information; see Section 7.2 of [HTTP].

      An intermediary that needs to generate a Host header field (which
      might be necessary to construct an HTTP/1.1 request) MUST use the
      value from the ":authority" pseudo-header field as the value of
      the Host field, unless the intermediary also changes the request
      target.  This replaces any existing Host field to avoid potential
      vulnerabilities in HTTP routing.

      An intermediary that forwards a request over HTTP/2 MAY retain any
      Host header field.

      Note that request targets for CONNECT or asterisk-form OPTIONS
      requests never include authority information; see Sections 7.1 and
      7.2 of [HTTP].

      ":authority" MUST NOT include the deprecated userinfo subcomponent
      for "http" or "https" schemed URIs.

   *  The ":path" pseudo-header field includes the path and query parts
      of the target URI (the absolute-path production and, optionally, a
      '?' character followed by the query production; see Section 4.1 of
      [HTTP]).  A request in asterisk form (for OPTIONS) includes the
      value '*' for the ":path" pseudo-header field.

      This pseudo-header field MUST NOT be empty for "http" or "https"
      URIs; "http" or "https" URIs that do not contain a path component
      MUST include a value of '/'.  The exceptions to this rule are:

      -  an OPTIONS request for an "http" or "https" URI that does not
         include a path component; these MUST include a ":path" pseudo-
         header field with a value of '*' (see Section 7.1 of [HTTP]).

      -  CONNECT requests (Section 8.5), where the ":path" pseudo-header
         field is omitted.

   All HTTP/2 requests MUST include exactly one valid value for the
   ":method", ":scheme", and ":path" pseudo-header fields, unless they
   are CONNECT requests (Section 8.5).  An HTTP request that omits
   mandatory pseudo-header fields is malformed (Section 8.1.1).

   Individual HTTP/2 requests do not carry an explicit indicator of
   protocol version.  All HTTP/2 requests implicitly have a protocol
   version of "2.0" (see Section 6.2 of [HTTP]).
-/

/- RFC 9114 §4.3.1, verbatim:

   The following pseudo-header fields are defined for requests:

   ":method":  Contains the HTTP method (Section 9 of [HTTP])

   ":scheme":  Contains the scheme portion of the target URI
      (Section 3.1 of [URI]).

      The :scheme pseudo-header is not restricted to URIs with scheme
      "http" and "https".  A proxy or gateway can translate requests for
      non-HTTP schemes, enabling the use of HTTP to interact with non-
      HTTP services.

      See Section 3.1.2 for guidance on using a scheme other than
      "https".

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

   ":path":  Contains the path and query parts of the target URI (the
      "path-absolute" production and optionally a ? character (ASCII
      0x3f) followed by the "query" production; see Sections 3.3 and 3.4
      of [URI].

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

   An HTTP request that omits mandatory pseudo-header fields or contains
   invalid values for those pseudo-header fields is malformed.

   HTTP/3 does not define a way to carry the version identifier that is
   included in the HTTP/1.1 request line.  HTTP/3 requests implicitly
   have a protocol version of "3.0".
-/

/-- RFC 9113 section 8.3.1; RFC 9114 section 4.3.1: required target path spelling. -/
def targetPath (target : TargetControl) : Bytes :=
  if (splitFirst (Wire.byte 63) target.pathQuery).1.isEmpty && httpScheme target.scheme then
    if target.method == ascii "OPTIONS" then ascii "*" else ascii "/" ++ target.pathQuery
  else target.pathQuery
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

   If the :scheme pseudo-header field identifies a scheme that has a
   mandatory authority component (including "http" and "https"), the
   request MUST contain either an :authority pseudo-header field or a
   Host header field.  If these fields are present, they MUST NOT be
   empty.  If both fields are present, they MUST contain the same value.
   If the scheme does not have a mandatory authority component and none
   is provided in the request target, the request MUST NOT contain the
   :authority pseudo-header or Host header fields.
-/

/-- RFC 9114 section 4.3.1: absence of authority in the actual target URI,
including schemes with optional authority, forbids both authority fields. The
presence of Host alone does not imply that the target URI lacked authority. -/
def TargetAuthorityOmitted (v : Version) (original : Option Bytes) (fs : List Field) : Prop :=
  v = .http3 → original = none →
    evaluatedValues fs (ascii ":authority") = [] ∧ evaluatedValues fs (ascii "host") = []
/- RFC 9113 §8.3.1, verbatim:

      Clients MUST NOT generate a request with a Host header field that
      differs from the ":authority" pseudo-header field.  A server
      SHOULD treat a request as malformed if it contains a Host header
      field that identifies an entity that differs from the entity in
      the ":authority" pseudo-header field.  The values of fields need
      to be normalized to compare them (see Section 6.2 of [RFC3986]).
      An origin server can apply any normalization method, whereas other
      servers MUST perform scheme-based normalization (see Section 6.2.3
      of [RFC3986]) of the two fields.

      An intermediary that forwards a request over HTTP/2 MUST construct
      an ":authority" pseudo-header field using the authority
      information from the control data of the original request, unless
      the original request's target URI does not contain authority
      information (in which case it MUST NOT generate ":authority").
      Note that the Host header field is not the sole source of this
      information; see Section 7.2 of [HTTP].

      Note that request targets for CONNECT or asterisk-form OPTIONS
      requests never include authority information; see Sections 7.1 and
      7.2 of [HTTP].
-/

/- RFC 9114 §4.3.1, verbatim:

   If the :scheme pseudo-header field identifies a scheme that has a
   mandatory authority component (including "http" and "https"), the
   request MUST contain either an :authority pseudo-header field or a
   Host header field.  If these fields are present, they MUST NOT be
   empty.  If both fields are present, they MUST contain the same value.
   If the scheme does not have a mandatory authority component and none
   is provided in the request target, the request MUST NOT contain the
   :authority pseudo-header or Host header fields.
-/

/- RFC 9114 §4.4, verbatim:

   The CONNECT method requests that the recipient establish a tunnel to
   the destination origin server identified by the request-target; see
   Section 9.3.6 of [HTTP].  It is primarily used with HTTP proxies to
   establish a TLS session with an origin server for the purposes of
   interacting with "https" resources.

   In HTTP/1.x, CONNECT is used to convert an entire HTTP connection
   into a tunnel to a remote host.  In HTTP/2 and HTTP/3, the CONNECT
   method is used to establish a tunnel over a single stream.

   A CONNECT request MUST be constructed as follows:

   *  The :method pseudo-header field is set to "CONNECT"

   *  The :scheme and :path pseudo-header fields are omitted

   *  The :authority pseudo-header field contains the host and port to
      connect to (equivalent to the authority-form of the request-target
      of CONNECT requests; see Section 7.1 of [HTTP]).

   The request stream remains open at the end of the request to carry
   the data to be transferred.  A CONNECT request that does not conform
   to these restrictions is malformed.

   A proxy that supports CONNECT establishes a TCP connection
   ([RFC0793]) to the server identified in the :authority pseudo-header
   field.  Once this connection is successfully established, the proxy
   sends a HEADERS frame containing a 2xx series status code to the
   client, as defined in Section 15.3 of [HTTP].

   All DATA frames on the stream correspond to data sent or received on
   the TCP connection.  The payload of any DATA frame sent by the client
   is transmitted by the proxy to the TCP server; data received from the
   TCP server is packaged into DATA frames by the proxy.  Note that the
   size and number of TCP segments is not guaranteed to map predictably
   to the size and number of HTTP DATA or QUIC STREAM frames.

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

   A TCP connection error is signaled by abruptly terminating the
   stream.  A proxy treats any error in the TCP connection, which
   includes receiving a TCP segment with the RST bit set, as a stream
   error of type H3_CONNECT_ERROR.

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

/-- RFC 9113 section 8.3.1; RFC 9114 sections 4.3.1 and 4.4: control fields
are generated from source control data, never invented from a competing Host.
HTTP/3 direct authority use is SHOULD, and remains a choice. For HTTP/2, a Host
that identifies the same normalized authority is not rejected merely for casing,
percent encoding, IPv6 compression or default-port spelling. The matching duty
applies to direct client generation; intermediaries may retain a different Host. -/
def RequestControlSent (v : Version) (otherMandatory : Bytes → Bool)
    (target : TargetControl) (fs : List Field) : Prop :=
  requestPseudo v otherMandatory fs = true ∧
  (httpScheme target.scheme = true →
    ∃ a, target.authority = some a ∧ authority a = true ∧ a.contains (Wire.byte 64) = false ∧
      (hostPort a).any (fun hp => !hp.1.isEmpty) = true) ∧
  evaluatedValues fs (ascii ":method") = [target.method] ∧
  (if target.method = ascii "CONNECT" then
    ∃ a, target.authority = some a ∧ evaluatedValues fs (ascii ":authority") = [a]
   else
    evaluatedValues fs (ascii ":scheme") = [target.scheme] ∧
    evaluatedValues fs (ascii ":path") = [targetPath target] ∧
    (v = .http2 → AuthorityConveyed
      (if target.source = .http1MethodSpecific then none else target.authority) fs) ∧
    (v = .http3 → target.source = .http1MethodSpecific →
      evaluatedValues fs (ascii ":authority") = []) ∧
    (v = .http3 → target.source ≠ .http1MethodSpecific →
      ∀ a ∈ evaluatedValues fs (ascii ":authority"), target.authority = some a) ∧
    TargetAuthorityOmitted v target.authority fs ∧
    (evaluatedValues fs (ascii ":authority") = [] →
      evaluatedValues fs (ascii "host") = target.authority.toList)) ∧
  (v = .http2 → target.source = .direct → ∀ a ∈ evaluatedValues fs (ascii ":authority"),
    ∀ h ∈ evaluatedValues fs (ascii "host"), SameAuthority target.scheme a h)

end HttpSemantics

end
