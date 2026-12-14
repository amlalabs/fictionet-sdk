import Http2.Spec.Messages.Part1

section

namespace Http2.Messages

open Http2.Layers (Bytes Field ascii values one lower connectionSpecific)

/-! ## Generated messages (§8.2, §8.2.2, §8.3, §8.3.1) -/

/- RFC 9113 §8.2, verbatim:

   Field names MUST be converted to lowercase when constructing an
   HTTP/2 message.
-/
/- RFC 9113 §8.2.2, verbatim:

   HTTP/2 does not use the Connection header field (Section 7.6.1 of
   [HTTP]) to indicate connection-specific header fields; in this
   protocol, connection-specific metadata is conveyed by other means.
   An endpoint MUST NOT generate an HTTP/2 message containing
   connection-specific header fields.  This includes the Connection
   header field and those listed as having connection-specific semantics
   in Section 7.6.1 of [HTTP] (that is, Proxy-Connection, Keep-Alive,
   Transfer-Encoding, and Upgrade).  Any message containing connection-
   specific header fields MUST be treated as malformed (Section 8.1.1).
-/
/- RFC 9113 §8.3, verbatim:

   Pseudo-header fields are not HTTP header fields.  Endpoints MUST NOT
   generate pseudo-header fields other than those defined in this
   document.  Note that an extension could negotiate the use of
   additional pseudo-header fields; see Section 5.5.
-/

/-- §8.2: "Field names MUST be converted to lowercase when constructing an
HTTP/2 message." §8.2.2: "An endpoint MUST NOT generate an HTTP/2 message
containing connection-specific header fields". §8.3: "Endpoints MUST NOT
generate pseudo-header fields other than those defined in this document."
The field section `fs` an endpoint generates for section kind `s`: no
uppercase name, no connection-specific field, and its pseudo-header fields
defined for `s`, first and once. -/
def Generated (negotiated : Section → Bytes → Bool) (s : Section) (fs : List Field) : Prop :=
  (∀ f ∈ fs, lower f.name = f.name) ∧ (∀ f ∈ fs, connectionSpecific fs f = false) ∧
    teOutsideRequest s fs = false ∧ pseudoValid negotiated s fs = true

/- RFC 9113 §8.3.1, verbatim:

      This pseudo-header field MUST NOT be empty for "http" or "https"
      URIs; "http" or "https" URIs that do not contain a path component
      MUST include a value of '/'.  The exceptions to this rule are:

      -  an OPTIONS request for an "http" or "https" URI that does not
         include a path component; these MUST include a ":path" pseudo-
         header field with a value of '*' (see Section 7.1 of [HTTP]).

      -  CONNECT requests (Section 8.5), where the ":path" pseudo-header
         field is omitted.
-/

/-- §8.3.1: ":path" for a request a client generates directly for a target
URI with scheme `scheme`, path component `path` (possibly empty), query
`query` and method `method`. "This pseudo-header field MUST NOT be empty for
"http" or "https" URIs; "http" or "https" URIs that do not contain a path
component MUST include a value of '/'", except "an OPTIONS request for an
"http" or "https" URI that does not include a path component; these MUST
include a ":path" pseudo-header field with a value of '*'", and CONNECT,
where ":path" is omitted. `asteriskForm` says the request is in asterisk
form. -/
def PathGenerated (method scheme path : Bytes) (query : Option Bytes) (asteriskForm : Bool)
    (fs : List Field) : Prop :=
  if method == ascii "CONNECT" then values fs ":path" = []
  else if asteriskForm || (httpScheme scheme && path.isEmpty && method == ascii "OPTIONS") then
    values fs ":path" = [ascii "*"]
  else
    values fs ":path" =
      [(if httpScheme scheme && path.isEmpty then ascii "/" else path) ++
        (match query with | some q => 0x3f :: q | none => [])]

/-- RFC 3986 §6.2.2.1: ASCII uppercase hexadecimal digit for `n` < 16. -/
def hexUpper (n : Nat) : UInt8 := if n < 10 then UInt8.ofNat (0x30 + n) else UInt8.ofNat (0x37 + n)

/-- RFC 3986 §2.1: the value of a hexadecimal digit. -/
def hexValue (b : UInt8) : Nat :=
  if b.toNat ≤ 0x39 then b.toNat - 0x30 else if b.toNat ≤ 0x46 then b.toNat - 0x37 else b.toNat - 0x57

/- RFC 3986 §6.2.2.1, verbatim:

   For all URIs, the hexadecimal digits within a percent-encoding
   triplet (e.g., "%3a" versus "%3A") are case-insensitive and therefore
   should be normalized to use uppercase letters for the digits A-F.
-/
/- RFC 3986 §6.2.2.2, verbatim:

   The percent-encoding mechanism (Section 2.1) is a frequent source of
   variance among otherwise identical URIs.  In addition to the case
   normalization issue noted above, some URI producers percent-encode
   octets that do not require percent-encoding, resulting in URIs that
   are equivalent to their non-encoded counterparts.  These URIs should
   be normalized by decoding any percent-encoded octet that corresponds
   to an unreserved character, as described in Section 2.3.
-/

/-- RFC 3986 §6.2.2.1 and §6.2.2.2: percent-encoding triplets with
uppercase digits, and a triplet for an unreserved character decoded. -/
def percentNormal : Bytes → Bytes
  | 0x25 :: a :: b :: rest =>
    if hexdig a && hexdig b then
      let c := UInt8.ofNat (16 * hexValue a + hexValue b)
      if unreserved c then c :: percentNormal rest
      else 0x25 :: hexUpper (hexValue a) :: hexUpper (hexValue b) :: percentNormal rest
    else 0x25 :: percentNormal (a :: b :: rest)
  | c :: rest => c :: percentNormal rest
  | [] => []

/- RFC 9110 §4.2.2, verbatim:

   The origin server for an "https" URI is identified by the authority
   component, which includes a host identifier ([URI], Section 3.2.2)
   and optional port number ([URI], Section 3.2.3).  If the port
   subcomponent is empty or not given, TCP port 443 (the reserved port
   for HTTP over TLS) is the default.  The origin determines who has the
   right to respond authoritatively to requests that target the
   identified resource, as defined in Section 4.3.3.
-/

/- RFC 9110 §4.2.1, verbatim:

   The origin server for an "http" URI is identified by the authority
   component, which includes a host identifier ([URI], Section 3.2.2)
   and optional port number ([URI], Section 3.2.3).  If the port
   subcomponent is empty or not given, TCP port 80 (the reserved port
   for WWW services) is the default.  The origin determines who has the
   right to respond authoritatively to requests that target the
   identified resource, as defined in Section 4.3.2.
-/

/-- RFC 9110 §4.2.1, §4.2.2: the default port of "http" is 80, of "https"
443. -/
def defaultPort (scheme : Bytes) : Option Bytes :=
  if lower scheme == ascii "http" then some (ascii "80")
  else if lower scheme == ascii "https" then some (ascii "443") else none

/- RFC 3986 §6.2.3, verbatim:

   In general, a URI that uses the generic syntax for authority with an
   empty path should be normalized to a path of "/".  Likewise, an
   explicit ":port", for which the port is empty or the default for the
   scheme, is equivalent to one where the port and its ":" delimiter are
   elided and thus should be removed by scheme-based normalization.  For
   example, the second URI above is the normal form for the "http"
   scheme.
-/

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
-/

/-- RFC 3986 §6.2.2 and §6.2.3, applied to an authority as RFC 9113 §8.3.1
requires ("other servers MUST perform scheme-based normalization (see Section 6.2.3 of
[RFC3986]) of the two fields"): percent-encodings normalized, the host in
lowercase, and an empty port, or the scheme's default port, removed with its
":". -/
def authorityNormal (scheme a : Bytes) : Bytes :=
  let a := percentNormal a
  let (host, port) := splitPort a
  let host := lower host
  match port with
  | none => host
  | some p => if p.isEmpty || some p == defaultPort scheme then host else host ++ 0x3a :: p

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
-/

/-- §8.3.1: "Clients MUST NOT generate a request with a Host header field
that differs from the ":authority" pseudo-header field." The comparison is of
normalized values ("The values of fields need to be normalized to compare
them"); the rule has no exception for CONNECT. -/
def HostAgrees (scheme : Bytes) (fs : List Field) : Prop :=
  ∀ host ∈ values fs "host", ∀ authority ∈ values fs ":authority",
    authorityNormal scheme host = authorityNormal scheme authority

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
-/

/-- §8.3.1: "A server SHOULD treat a request as malformed if it contains a
Host header field that identifies an entity that differs from the entity in
the ":authority" pseudo-header field. ... An origin server can apply any
normalization method, whereas other servers MUST perform scheme-based
normalization". `normalize` is the server's method; a server that is not the
origin server uses `authorityNormal`. -/
def hostDiffers (normalize : Bytes → Bytes) (fs : List Field) : Bool :=
  (values fs "host").any (fun h => (values fs ":authority").any (fun a => normalize h != normalize a))

/-- §8.3.1: a server that is not the origin server compares Host and
":authority" under scheme-based normalization. -/
def ServerNormalization (origin : Bool) (scheme : Bytes) (normalize : Bytes → Bytes) : Prop :=
  origin = false → ∀ a, normalize a = authorityNormal scheme a

/-! ## The Cookie field (§8.2.3) -/

/- RFC 9113 §8.2.3, verbatim:

   To allow for better compression efficiency, the Cookie header field
   MAY be split into separate header fields, each with one or more
   cookie-pairs.  If there are multiple Cookie header fields after
   decompression, these MUST be concatenated into a single octet string
   using the two-octet delimiter of 0x3b, 0x20 (the ASCII string "; ")
   before being passed into a non-HTTP/2 context, such as an HTTP/1.1
   connection, or a generic HTTP server application.
-/

/-- §8.2.3: "If there are multiple Cookie header fields after decompression,
these MUST be concatenated into a single octet string using the two-octet
delimiter of 0x3b, 0x20 (the ASCII string "; ") before being passed into a
non-HTTP/2 context". -/
def cookieJoined (fs : List Field) : Option Bytes :=
  match values fs "cookie" with
  | [] => none
  | c :: cs => some (cs.foldl (fun acc v => acc ++ [0x3b, 0x20] ++ v) c)

/- RFC 9113 §8.2.3, verbatim:

   Therefore, the following two lists of Cookie header fields are
   semantically equivalent.

   cookie: a=b; c=d; e=f

   cookie: a=b
   cookie: c=d
   cookie: e=f
-/

/-- §8.2.3: the field list `passed` given to a non-HTTP/2 context for the
decompressed field list `fs` carries one Cookie field with the joined value
when `fs` has more than one. -/
def CookiesPassed (fs passed : List Field) : Prop :=
  1 < (values fs "cookie").length →
    (passed.filter (fun f => lower f.name == ascii "cookie")).map (·.value) =
      (cookieJoined fs).toList

/-! ## Server push (§8.4, §8.4.1, §8.4.2, §10.4) -/

/- RFC 9110 §9.2.1, verbatim:

   Of the request methods defined by this specification, the GET, HEAD,
   OPTIONS, and TRACE methods are defined to be safe.
-/
/- RFC 9110 §9.2.3, verbatim:

   This specification defines caching semantics for GET, HEAD, and POST,
   although the overwhelming majority of cache implementations only
   support GET and HEAD.
-/

/-- RFC 9110 §9.2.1: "Of the request methods defined by this specification,
the GET, HEAD, OPTIONS, and TRACE methods are defined to be safe". RFC 9110
§9.2.3: "This specification defines caching semantics for GET, HEAD, and POST". The
methods both safe and cacheable: GET and HEAD, and the methods an extension
defines as both (`extension`). -/
def safeCacheable (extension : Bytes → Bool) (m : Bytes) : Bool :=
  m == ascii "GET" || m == ascii "HEAD" || extension m

/- RFC 9113 §8.4, verbatim:

   Promised requests MUST be safe (see Section 9.2.1 of [HTTP]) and
   cacheable (see Section 9.2.3 of [HTTP]).  Promised requests cannot
   include any content or a trailer section.  Clients that receive a
   promised request that is not cacheable, that is not known to be safe,
   or that indicates the presence of request content MUST reset the
   promised stream with a stream error (Section 5.4.2) of type
   PROTOCOL_ERROR.  Note that this could result in the promised stream
   being reset if the client does not recognize a newly defined method
   as being safe.

   The server MUST include a value in the ":authority" pseudo-header
   field for which the server is authoritative (see Section 10.1).  A
   client MUST treat a PUSH_PROMISE for which the server is not
   authoritative as a stream error (Section 5.4.2) of type
   PROTOCOL_ERROR.
-/

/-- §8.4, §8.4.1: a promised request a client must reset: not a valid and
complete set of request header fields (§8.3.1), a method not known to the
client as safe and cacheable (`known`), request content indicated (a
content-length other than 0, or a transfer coding), or an ":authority" for
which the server is not authoritative (`authoritative`, §10.1). -/
def promiseRejected (negotiated : Section → Bytes → Bool) (known : Bytes → Bool)
    (authoritative : Bytes → Bool) (fs : List Field) : Bool :=
  sectionMalformed negotiated .request fs ||
    (match one fs ":method" with
     | some m => !safeCacheable known m || m == ascii "CONNECT"
     | none => true) ||
    (values fs "content-length").any (fun v => decimal v != some 0) ||
    !(values fs "transfer-encoding").isEmpty ||
    (match one fs ":authority" with
     | some a => !authoritative a
     | none => true)

/- RFC 9113 §8.4.1, verbatim:

   The header fields in PUSH_PROMISE and any subsequent CONTINUATION
   frames MUST be a valid and complete set of request header fields
   (Section 8.3.1).  The server MUST include a method in the ":method"
   pseudo-header field that is safe and cacheable.  If a client receives
   a PUSH_PROMISE that does not include a complete and valid set of
   header fields or the ":method" pseudo-header field identifies a
   method that is not safe, it MUST respond on the promised stream with
   a stream error (Section 5.4.2) of type PROTOCOL_ERROR.
-/

/-- §8.4: "Clients that receive a promised request that is not cacheable,
that is not known to be safe, or that indicates the presence of request
content MUST reset the promised stream with a stream error (Section 5.4.2) of
type PROTOCOL_ERROR." §8.4.1: "If a client receives a PUSH_PROMISE that does
not include a complete and valid set of header fields or the ":method"
pseudo-header field identifies a method that is not safe, it MUST respond on
the promised stream with a stream error (Section 5.4.2) of type
PROTOCOL_ERROR." §8.4: "A client MUST treat a PUSH_PROMISE for which the
server is not authoritative as a stream error (Section 5.4.2) of type
PROTOCOL_ERROR." `sent` is what the client sends in response to the
PUSH_PROMISE promising stream `promised`. -/
def PromiseReset (negotiated : Section → Bytes → Bool) (known authoritative : Bytes → Bool)
    (promised : Nat) (fs : List Field) (sent : List Frame) : Prop :=
  promiseRejected negotiated known authoritative fs = true →
    ErrorReported promised .protocolError sent

/- RFC 9113 §8.4.1, verbatim:

   The PUSH_PROMISE frame includes a field block that contains control
   data and a complete set of request header fields that the server
   attributes to the request.  It is not possible to push a response to
   a request that includes message content.

   The header fields in PUSH_PROMISE and any subsequent CONTINUATION
   frames MUST be a valid and complete set of request header fields
   (Section 8.3.1).  The server MUST include a method in the ":method"
   pseudo-header field that is safe and cacheable.  If a client receives
   a PUSH_PROMISE that does not include a complete and valid set of
   header fields or the ":method" pseudo-header field identifies a
   method that is not safe, it MUST respond on the promised stream with
   a stream error (Section 5.4.2) of type PROTOCOL_ERROR.
-/

/-- §8.4.1: "The header fields in PUSH_PROMISE and any subsequent
CONTINUATION frames MUST be a valid and complete set of request header fields
(Section 8.3.1). The server MUST include a method in the ":method"
pseudo-header field that is safe and cacheable." §8.4: "The server MUST
include a value in the ":authority" pseudo-header field for which the server
is authoritative (see Section 10.1)." "Promised requests cannot include any
content or a trailer section." `extension` are the extension methods defined
as safe and cacheable. -/
def PromiseSent (negotiated : Section → Bytes → Bool) (extension authoritative : Bytes → Bool)
    (fs : List Field) : Prop :=
  sectionMalformed negotiated .request fs = false ∧
    (∃ m, one fs ":method" = some m ∧ safeCacheable extension m = true ∧ m ≠ ascii "CONNECT") ∧
    (∃ a, one fs ":authority" = some a ∧ authoritative a = true) ∧
    (values fs "content-length").all (fun v => decimal v == some 0) = true ∧
    values fs "transfer-encoding" = []

/- RFC 9113 §10.4, verbatim:

   Pushed responses for which an origin server is not authoritative (see
   Section 10.1) MUST NOT be used or cached.
-/

/- RFC 9113 §8.4, verbatim:

   Pushed responses that are cacheable (see Section 3 of [CACHING]) can
   be stored by the client, if it implements an HTTP cache.  Pushed
   responses are considered successfully validated on the origin server
   (e.g., if the "no-cache" cache response directive is present; see
   Section 5.2.2.4 of [CACHING]) while the stream identified by the
   promised stream identifier is still open.

   Pushed responses that are not cacheable MUST NOT be stored by any
   HTTP cache.  They MAY be made available to the application
   separately.
-/

/-- RFC 9113 §8.4: "Pushed responses that are not cacheable MUST NOT be stored by
any HTTP cache". RFC 9113 §10.4: "Pushed responses for which an origin server is not
authoritative (see Section 10.1) MUST NOT be used or cached." A pushed
response is stored only when it is cacheable (RFC 9111 §3) and the server is
authoritative for its promise's ":authority". -/
def PushStored (cacheable authoritativeForPromise stored : Bool) : Prop :=
  stored = true → cacheable = true ∧ authoritativeForPromise = true

/- RFC 9113 §10.4, verbatim:

   Pushed responses for which an origin server is not authoritative (see
   Section 10.1) MUST NOT be used or cached.
-/

/-- §10.4: "Pushed responses for which an origin server is not authoritative
(see Section 10.1) MUST NOT be used or cached." -/
def PushUsed (authoritativeForPromise used : Bool) : Prop :=
  used = true → authoritativeForPromise = true

/- RFC 9113 §10.4, verbatim:

   Where multiple tenants share space on the same server, that server
   MUST ensure that tenants are not able to push representations of
   resources that they do not have authority over.  Failure to enforce
   this would allow a tenant to provide a representation that would be
   served out of cache, overriding the actual representation that the
   authoritative tenant provides.
-/

/-- §10.4: "Where multiple tenants share space on the same server, that server
MUST ensure that tenants are not able to push representations of resources
that they do not have authority over." `owns t origin path` is the server's
knowledge that tenant `t` has authority over the resource. -/
def TenantPush (owns : Nat → Bytes → Bytes → Bytes → Bool) (t : Nat) (promise : List Field) : Prop :=
  ∃ scheme authority path, one promise ":scheme" = some scheme ∧
    one promise ":authority" = some authority ∧ one promise ":path" = some path ∧
    owns t scheme (authorityNormal scheme authority) path = true

/- RFC 9113 §8.4.2, verbatim:

   Once a client receives a PUSH_PROMISE frame and chooses to accept the
   pushed response, the client SHOULD NOT issue any requests for the
   promised response until after the promised stream has closed.
-/

/-- §8.4.2: "Once a client receives a PUSH_PROMISE frame and chooses to
accept the pushed response, the client SHOULD NOT issue any requests for the
promised response until after the promised stream has closed." `promise` is
the promised request of an accepted push on a stream whose state is
`promisedClosed`; `request` is a request the client is about to send. A
request for the same method, scheme, normalized authority and path waits for
the promised stream to close. -/
def RequestAwaitsPush (promise request : List Field) (promisedClosed : Bool) : Prop :=
  (one request ":method" = one promise ":method" ∧
    one request ":path" = one promise ":path" ∧
    ∃ scheme a a', one promise ":scheme" = some scheme ∧ one request ":scheme" = some scheme ∧
      one promise ":authority" = some a ∧ one request ":authority" = some a' ∧
      authorityNormal scheme a = authorityNormal scheme a') →
  promisedClosed = true

/-! ## CONNECT (§8.5) -/

/- RFC 9113 §8.5, verbatim:

   After the initial HEADERS frame sent by each peer, all subsequent
   DATA frames correspond to data sent on the TCP connection.  The frame
   payload of any DATA frames sent by the client is transmitted by the
   proxy to the TCP server; data received from the TCP server is
   assembled into DATA frames by the proxy.  Frame types other than DATA
   or stream management frames (RST_STREAM, WINDOW_UPDATE, and PRIORITY)
   MUST NOT be sent on a connected stream and MUST be treated as a
   stream error (Section 5.4.2) if received.
-/

/-- §8.5: "Frame types other than DATA or stream management frames
(RST_STREAM, WINDOW_UPDATE, and PRIORITY) MUST NOT be sent on a connected
stream and MUST be treated as a stream error (Section 5.4.2) if received."
A connected stream is the stream of a CONNECT request after the 2xx response
that established the tunnel. -/
def connectedStreamFrame : Frame → Bool
  | .data .. | .rstStream .. | .windowUpdate .. | .priority .. => true
  | _ => false

/-- §8.5: on receiving another frame type on connected stream `id`, the
endpoint sends RST_STREAM on it, or treats the stream error as a connection
error (§5.4.1). -/
def ConnectedFrameReported (id : Nat) (f : Frame) (sent : List Frame) : Prop :=
  connectedStreamFrame f = false →
    (∃ e, Frame.rstStream id e ∈ sent) ∨ ∃ last e dbg, Frame.goaway last e dbg ∈ sent

/- RFC 9113 §8.5, verbatim:

   A TCP connection error is signaled with RST_STREAM.  A proxy treats
   any error in the TCP connection, which includes receiving a TCP
   segment with the RST bit set, as a stream error (Section 5.4.2) of
   type CONNECT_ERROR.  Correspondingly, a proxy MUST send a TCP segment
   with the RST bit set if it detects an error with the stream or the
   HTTP/2 connection.
-/

/-- §8.5: "A TCP connection error is signaled with RST_STREAM. A proxy treats
any error in the TCP connection, which includes receiving a TCP segment with
the RST bit set, as a stream error (Section 5.4.2) of type CONNECT_ERROR."
-/
def TcpErrorReported (id : Nat) (sent : List Frame) : Prop :=
  ErrorReported id .connectError sent

/- RFC 9113 §8.5, verbatim:

   The TCP connection can be closed by either peer.  The END_STREAM flag
   on a DATA frame is treated as being equivalent to the TCP FIN bit.  A
   client is expected to send a DATA frame with the END_STREAM flag set
   after receiving a frame with the END_STREAM flag set.  A proxy that
   receives a DATA frame with the END_STREAM flag set sends the attached
   data with the FIN bit set on the last TCP segment.  A proxy that
   receives a TCP segment with the FIN bit set sends a DATA frame with
   the END_STREAM flag set.  Note that the final TCP segment or DATA
   frame could be empty.
-/

/-- §8.5: "After the initial HEADERS frame sent by each peer, all subsequent
DATA frames correspond to data sent on the TCP connection. The frame payload
of any DATA frames sent by the client is transmitted by the proxy to the TCP
server; data received from the TCP server is assembled into DATA frames by
the proxy." "The END_STREAM flag on a DATA frame is treated as being
equivalent to the TCP FIN bit. ... A proxy that receives a DATA frame with
the END_STREAM flag set sends the attached data with the FIN bit set on the
last TCP segment. A proxy that receives a TCP segment with the FIN bit set
sends a DATA frame with the END_STREAM flag set."

One direction of a tunnel, either way: `received` are the pieces of data the
proxy received with their END_STREAM or FIN flag, `relayed` the pieces it
sends on with theirs. The octets are the same, in order; the end flag is set
on the last piece relayed, and on no other, exactly when one was received. -/
def TunnelRelayed (received relayed : List (Bytes × Bool)) : Prop :=
  received.flatMap (·.1) = relayed.flatMap (·.1) ∧
    (received.any (·.2) = true ↔ relayed.getLast?.any (·.2) = true) ∧
    ∀ p ∈ relayed.dropLast, p.2 = false

/-! ## Connection reuse (§9.1.1) -/

/- RFC 3986 §3.2, verbatim:

      authority   = [ userinfo "@" ] host [ ":" port ]
-/

/-- RFC 3986 §3.2.2: the host of an authority: the part after any userinfo,
before any port. -/
def authorityHost (a : Bytes) : Bytes :=
  let afterUser := match a.reverse.splitOn 0x40 with
    | last :: _ => last.reverse
    | [] => a
  (splitPort afterUser).1

/- RFC 9113 §9.1.1, verbatim:

   For "https" resources, connection reuse additionally depends on
   having a certificate that is valid for the host in the URI.  The
   certificate presented by the server MUST satisfy any checks that the
   client would perform when forming a new TLS connection for the host
   in the URI.  A single certificate can be used to establish authority
   for multiple origins.  Section 4.3 of [HTTP] describes how a client
   determines whether a server is authoritative for a URI.
-/

/-- §9.1.1: "For "https" resources, connection reuse additionally depends on
having a certificate that is valid for the host in the URI. The certificate
presented by the server MUST satisfy any checks that the client would perform
when forming a new TLS connection for the host in the URI." `valid host` is
that check on this connection's certificate. A client sends a request for an
"https" authority on an existing connection only when the check passes for
the host of that authority. -/
def ReuseAllowed (valid : Bytes → Bool) (fs : List Field) : Prop :=
  ∀ scheme authority, one fs ":scheme" = some scheme → lower scheme = ascii "https" →
    one fs ":authority" = some authority → valid (lower (authorityHost authority)) = true

/-! ## Graceful shutdown (§6.8) -/

/- RFC 9113 §6.8, verbatim:

   A client that is unable to retry requests loses all requests that are
   in flight when the server closes the connection.  This is especially
   true for intermediaries that might not be serving clients using
   HTTP/2.  A server that is attempting to gracefully shut down a
   connection SHOULD send an initial GOAWAY frame with the last stream
   identifier set to 2^31-1 and a NO_ERROR code.  This signals to the
   client that a shutdown is imminent and that initiating further
   requests is prohibited.  After allowing time for any in-flight stream
   creation (at least one round-trip time), the server MAY send another
   GOAWAY frame with an updated last stream identifier.  This ensures
   that a connection can be cleanly shut down without losing requests.
-/

/-- §6.8: "A server that is attempting to gracefully shut down a connection
SHOULD send an initial GOAWAY frame with the last stream identifier set to
2^31-1 and a NO_ERROR code. ... After allowing time for any in-flight stream
creation (at least one round-trip time), the server MAY send another GOAWAY
frame with an updated last stream identifier." `sent` is the frames a server
shutting down gracefully sends, each with the time it is sent; `rtt` is the
round-trip time. Its first GOAWAY is the one with 2^31-1 and NO_ERROR, and any
later GOAWAY with NO_ERROR comes at least one round-trip time after it. -/
def GracefulShutdown (rtt : Nat) (sent : List (Nat × Frame)) : Prop :=
  ∀ (i t : Nat) (f : Frame), sent[i]? = some (t, f) → ∀ last dbg, f = Frame.goaway last .noError dbg →
    (∃ (j t0 : Nat) (dbg0 : Bytes), j ≤ i ∧ sent[j]? = some (t0, Frame.goaway maxStreamId .noError dbg0) ∧
      (∀ k : Nat, k < j → ∀ (tk l : Nat) (e : ErrorCode) (d : Bytes), sent[k]? ≠ some (tk, Frame.goaway l e d)) ∧
      (last ≠ maxStreamId → t0 + rtt ≤ t))

end Http2.Messages

end
