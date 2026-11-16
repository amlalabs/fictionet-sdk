import Std

/- RFC 9114 and RFC 9204, server with no pushes and zero dynamic capacity.
   Events are at decoded frame and instruction boundaries. QUIC supplies
   ordered bytes and unique stream identities; codec wire correctness is a
   separate obligation. This specification does not import the Rust translation.
   RFC requirements govern acceptance even where the implementation differs.

   Left out, with the reason:
   - Server push (RFC 9114 4.6, 6.2.2, 7.2.5): this server never pushes, so it
     sends no PUSH_PROMISE and a CANCEL_PUSH can name no push (7.2.3).
   - The QPACK dynamic table (RFC 9204 3.2, 4.3, 4.4): the server advertises
     no SETTINGS_QPACK_MAX_TABLE_CAPACITY, so the capacity is zero (RFC 9204 5).
   - Interim (1xx) responses other than 100 (Continue), response trailers
     and extended CONNECT: interim responses are optional (4.1: "zero or
     more interim HTTP responses"), trailers are optional, and extended
     CONNECT is an extension the server does not advertise. The one
     mandatory interim response is kept: RFC 9110 10.1.1 requires "an
     immediate 100 (Continue) response" or an immediate final response to
     a request with a 100-continue expectation and content to follow, so
     the HTTP layer sends 100 (Continue) itself when it passes such a
     request on (ExpectsContinue). Its other choice, a final response
     decided from the header section alone, would come from the application
     in the same step, which this event model does not have.
   - A QPACK decoder able to decode integers wider than 62 bits: RFC 9204
     4.1.1 requires 62 bits, and this decoder decodes exactly that. A wider
     field-section prefix value or index is "a value larger than it is able
     to decode" (RFC 9204 7.4), a stream error on a request stream.
   - Responding 417 (Expectation Failed) to an Expect member other than
     100-continue (RFC 9110 10.1.1, MAY): the server passes such requests on.
   - 0-RTT settings (7.2.4.2): the engine does not accept early data.
   - The TCP side of CONNECT and H3_CONNECT_ERROR (4.4): the application owns
     the tunnel; this spec carries its bytes as DATA.
   - The 4.3.1 rule that a request for a scheme with no mandatory authority
     MUST NOT carry :authority or Host when the target has none: the server
     cannot see the client's target, so it has nothing to check.
   - Wire codec correctness (7.1, RFC 9204 4.1): a separate obligation. A frame
     whose bytes do not match its type arrives as malformedFrame.
   - Request DATA is buffered in arrival order until the application grants
     read credit; QUIC stream flow control (RFC 9000 4) bounds that buffer.

   Stated here but enforced through QUIC: the transport parameters of 6.1 and
   6.2 and RFC 9204 4.2 are sent before any HTTP/3 event, so they are a
   condition on the engine's configuration (TransportValid below), not a step.

   Allowed choices: `step` is one deterministic engine. `Step` is the set of
   permitted behaviors: every `step` result plus the RFC's other options
   (an error response to a malformed request, 4.1.2; another 4xx status for
   an oversized header section, RFC 9110 5.4; finishing the response after
   the peer resets its request half, 4.1.1; any permitted SETTINGS content,
   7.2.4.1; any permitted GOAWAY identifier, 5.2; a stream error taken as a
   connection error, 8; aborting reading of an unknown stream type, 6.2;
   accepting duplicate setting identifiers, 7.2.4; replacing a repeated
   Content-Length value, RFC 9110 8.6; H3_EXCESSIVE_LOAD for suspicious
   peer activity, 10.5). Aborting the read side
   once the response does not need the rest of the request (4.1) is the
   application's `stopReading` event; starting a graceful shutdown (5.2) is
   its `shutdown` event. -/
namespace Http3Spec

noncomputable section
attribute [local instance] Classical.propDecidable

/- RFC 9114 section 7.1; RFC 9204 section 4.1. -/
abbrev Bytes := List UInt8

/- RFC 9114 section 4.2: names and values are octets, not Unicode strings. -/
def ascii (s : String) : Bytes := s.toUTF8.toList

/- RFC 9114 sections 6.1 and 7.1: QUIC variable integers have 62 bits. -/
def VarInt (n : Nat) : Prop := n < 2 ^ 62

/- RFC 9114 section 6.1: client bidirectional stream identities. -/
def RequestId (id : Nat) : Prop := VarInt id ∧ id % 4 = 0

/- RFC 9114 section 8.1; RFC 9204 section 6. -/
inductive Error where
  | noError | generalProtocol | internal | streamCreation | closedCriticalStream
  | frameUnexpected | frameError | excessiveLoad | idError | settingsError
  | missingSettings | requestRejected | requestCancelled | requestIncomplete
  | messageError | connectError | qpackDecompression | qpackEncoder | qpackDecoder
  | versionFallback | unknown (code : Nat)
  deriving DecidableEq, Repr

/- RFC 9114 section 8: "use of an error code in an unexpected context or
   receipt of an unknown error code MUST be treated as equivalent to
   H3_NO_ERROR". The codes a client can use to reset or stop a request
   stream are the stream-level ones of 8.1 and QPACK_DECOMPRESSION_FAILED:
   RFC 9204 7.4, "If an implementation encounters a value larger than it is
   able to decode, this MUST be treated as a stream error of type
   QPACK_DECOMPRESSION_FAILED if on a request stream", so a client that
   cannot decode the response resets the request stream with it.
   Connection-level codes (7.1, 6.2, 7.2.4, 7.2.5, 6.2.1; RFC 9204 6
   QPACK_ENCODER_STREAM_ERROR and QPACK_DECODER_STREAM_ERROR),
   H3_REQUEST_REJECTED (4.1.1: "Clients MUST NOT use the H3_REQUEST_REJECTED
   error code"), and the server-only H3_REQUEST_INCOMPLETE and
   H3_VERSION_FALLBACK are unexpected. -/
def peerStreamError : Error → Error
  | .noError => .noError
  | .generalProtocol => .generalProtocol
  | .internal => .internal
  | .excessiveLoad => .excessiveLoad
  | .requestCancelled => .requestCancelled
  | .messageError => .messageError
  | .connectError => .connectError
  | .qpackDecompression => .qpackDecompression
  | _ => .noError

/- RFC 9114 sections 4.1, 4.1.1: receive state names match the engine.
   Response framing uses the same phases independently. -/
inductive State where
  | headers | body | trailers | finished | resetting
  deriving DecidableEq, Repr

/- RFC 9114 sections 4.1 and 9: unknown frames do not affect message order. -/
inductive Message where
  | headers | data | extension | finish | reset
  deriving DecidableEq, Repr

/- RFC 9114 sections 4.1, 4.1.1, 7.1: invalid frame order is a connection
   error; a missing initial field section at FIN is an incomplete request. -/
def transition : State → Message → Except Error State
  | _, .reset => .ok .resetting
  | .headers, .headers => .ok .body
  | .body, .headers => .ok .trailers
  | .body, .data => .ok .body
  | .body, .finish | .trailers, .finish => .ok .finished
  | .headers, .extension => .ok .headers
  | .body, .extension => .ok .body
  | .trailers, .extension => .ok .trailers
  | _, .finish => .error .requestIncomplete
  | _, _ => .error .frameUnexpected

/- RFC 9114 section 4.2. -/
structure Field where
  name : Bytes
  value : Bytes
  deriving DecidableEq, Repr

/- RFC 9114 sections 4.2.2 and 10.5.1: decompressed size includes overhead. -/
def fieldSize (fs : List Field) : Nat :=
  (fs.map fun f => f.name.length + f.value.length + 32).sum

/- RFC 9114 section 4.1.2, referencing HTTP token syntax. -/
def TokenChar (b : UInt8) (lowercase : Bool) : Prop :=
  (97 ≤ b.toNat ∧ b.toNat ≤ 122) ∨
  (lowercase = false ∧ 65 ≤ b.toNat ∧ b.toNat ≤ 90) ∨
  (48 ≤ b.toNat ∧ b.toNat ≤ 57) ∨ b ∈ ascii "!#$%&'*+-.^_`|~"

/- RFC 9114 sections 4.1.2 and 4.2: nonempty field-name token. -/
def Token (bs : Bytes) (lowercase : Bool) : Prop :=
  bs ≠ [] ∧ ∀ b ∈ bs, TokenChar b lowercase

/- RFC 9114 sections 4.1.2 and 10.3: "Any request or response that contains
   a character not permitted in a field value MUST be treated as malformed.
   Valid characters are defined by the "field-content" ABNF rule in Section
   5.5 of [HTTP]": field-vchar (VCHAR, obs-text), SP and HTAB. The rule is on
   characters only; HTTP/3, unlike RFC 9113 8.2.1, has no rule on where
   whitespace sits. -/
def Value (bs : Bytes) : Prop :=
  ∀ b ∈ bs, b.toNat = 9 ∨ (32 ≤ b.toNat ∧ b.toNat ≠ 127)

/- RFC 9110 section 5.5: "A field value does not include leading or trailing
   whitespace. When a specific version of HTTP allows such whitespace to
   appear in a message, a field parsing implementation MUST exclude such
   whitespace prior to evaluating the field value." HTTP/3 allows it, so the
   server strips SP and HTAB at both ends before evaluating a field value or
   passing it on. Pseudo-header fields "are not HTTP fields" (RFC 9114 4.3),
   so their values are evaluated as sent. -/
def whitespace (b : UInt8) : Bool := b == 32 || b == 9

def trim (bs : Bytes) : Bytes :=
  ((bs.dropWhile whitespace).reverse.dropWhile whitespace).reverse

/- RFC 9114 section 4.3: pseudo-headers are distinguished by a leading colon. -/
def pseudo (f : Field) : Bool := f.name.head? == some 58

/- RFC 9110 section 5.5 applied to every field line of a decoded section. -/
def normalize (fs : List Field) : List Field :=
  fs.map fun f => if pseudo f then f else { f with value := trim f.value }

/- RFC 9114 section 4.1.2: Content-Length is a nonnegative decimal number. -/
def decimal (bs : Bytes) : Option Nat :=
  if bs.isEmpty then none else
    bs.foldlM (fun n b =>
      if 48 ≤ b.toNat ∧ b.toNat ≤ 57 then some (10 * n + (b.toNat - 48))
      else none) 0

/- RFC 9114 sections 4.3.1, 4.3.2: at most one value for each pseudo-header. -/
def values (fs : List Field) (name : String) : List Bytes :=
  (fs.filter fun f => f.name == ascii name).map Field.value

/- RFC 9114 sections 4.2 and 4.3: field syntax, forbidden connection fields,
   pseudo-header ordering and uniqueness. Emptiness of a pseudo-header value
   is ruled per field in RequestFields and ResponseFields (4.3.1, 4.3.2).
   TE "MAY be present in an HTTP/3 request header" (4.2) and nowhere else:
   in a trailer section or a response it is a connection-specific field.
   Content-Length in a header section must be a decimal number and appear
   once. RFC 9110 8.6: "a recipient of a Content-Length header field value
   consisting of the same decimal value repeated as a comma-separated list
   (e.g, "Content-Length: 42, 42") MAY either reject the message as invalid
   or replace that invalid field value with a single instance of the
   decimal value"; `step` rejects, and Step also permits the replacement
   (RepeatedLength, replaceLength, Step.repairLength). In a trailer
   section RFC 9110 6.5.1 binds only the sender; the recipient never merges a
   trailer into the header section, so a trailer Content-Length has no effect
   on framing and is passed on as a trailer field. Values are checked after
   RFC 9110 5.5 whitespace removal (normalize). -/
def Fields (fs : List Field) (response trailers : Bool) : Prop :=
  (∀ f ∈ fs, Value f.value ∧
    (if pseudo f then
      trailers = false ∧ Token (f.name.drop 1) true ∧
      f.name ∈ (if response then [ascii ":status"] else
        [ascii ":method", ascii ":scheme", ascii ":path", ascii ":authority"]) ∧
      (fs.filter fun g => g.name == f.name).length = 1
    else Token f.name true ∧
      f.name ∉ [ascii "connection", ascii "proxy-connection", ascii "keep-alive",
        ascii "transfer-encoding", ascii "upgrade"] ∧
      (f.name = ascii "te" → response = false ∧ trailers = false ∧
        (f.value.map UInt8.toNat).map (fun n => if 65 ≤ n ∧ n ≤ 90 then n + 32 else n)
          = (ascii "trailers").map UInt8.toNat))) ∧
  (∀ pre f post, fs = pre ++ f :: post → pseudo f = true →
    ∀ earlier ∈ pre, pseudo earlier = true) ∧
  (trailers = false → (∀ f ∈ fs, f.name = ascii "content-length" →
    ∃ n, decimal f.value = some n) ∧ (values fs "content-length").length ≤ 1)

/- RFC 3986 section 3 and Appendix A: the URI syntax the request
   pseudo-header fields carry. RFC 9114 4.3.1: :scheme "Contains the scheme
   portion of the target URI (Section 3.1 of [URI])", :authority "Contains
   the authority portion of the target URI (Section 3.2 of [URI])" and :path
   "the "path-absolute" production and optionally a ? character (ASCII 0x3f)
   followed by the "query" production; see Sections 3.3 and 3.4 of [URI]".
   "An HTTP request that omits mandatory pseudo-header fields or contains
   invalid values for those pseudo-header fields is malformed." -/

/- RFC 3986 section 2 and RFC 5234 Appendix B.1: ALPHA, DIGIT and HEXDIG.
   ABNF strings are case-insensitive, so HEXDIG takes "a" to "f" as well. -/
def isAlpha (b : UInt8) : Bool :=
  (65 ≤ b.toNat && b.toNat ≤ 90) || (97 ≤ b.toNat && b.toNat ≤ 122)

def isDigit (b : UInt8) : Bool := 48 ≤ b.toNat && b.toNat ≤ 57

def isHex (b : UInt8) : Bool :=
  isDigit b || (65 ≤ b.toNat && b.toNat ≤ 70) || (97 ≤ b.toNat && b.toNat ≤ 102)

/- RFC 3986 section 2.3: unreserved = ALPHA / DIGIT / "-" / "." / "_" / "~". -/
def isUnreserved (b : UInt8) : Bool :=
  isAlpha b || isDigit b || (ascii "-._~").contains b

/- RFC 3986 section 2.2: sub-delims = "!" / "$" / "&" / "'" / "(" / ")" /
   "*" / "+" / "," / ";" / "=". -/
def isSubDelim (b : UInt8) : Bool := (ascii "!$&'()*+,;=").contains b

/- RFC 3986 sections 2.1 to 2.3: a run of unreserved characters,
   pct-encoded triplets ("%" HEXDIG HEXDIG), sub-delims and the characters
   `extra` admits. Every rule below is a run of this form. -/
def uriChars (extra : UInt8 → Bool) : Bytes → Bool
  | [] => true
  | b :: rest =>
    if b = 37 then
      match rest with
      | h1 :: h2 :: rest' => isHex h1 && isHex h2 && uriChars extra rest'
      | _ => false
    else (isUnreserved b || isSubDelim b || extra b) && uriChars extra rest

/- RFC 3986 section 3.3: pchar = unreserved / pct-encoded / sub-delims /
   ":" / "@"; a path is pchar and "/". -/
def pathExtra (b : UInt8) : Bool := b == 58 || b == 64 || b == 47

/- RFC 3986 section 3.4: query = *( pchar / "/" / "?" ). -/
def queryExtra (b : UInt8) : Bool := pathExtra b || b == 63

/- RFC 3986 section 3.2.1: userinfo = *( unreserved / pct-encoded /
   sub-delims / ":" ). -/
def userinfoExtra (b : UInt8) : Bool := b == 58

/- RFC 3986 section 3.3: path-absolute = "/" [ segment-nz *( "/" segment ) ],
   so it begins with "/" but not with "//", and every other character is a
   pchar or "/". -/
def PathAbsolute (path : Bytes) : Prop :=
  path.head? = some 47 ∧ path.take 2 ≠ [47, 47] ∧ uriChars pathExtra path = true

/- RFC 9114 section 4.3.1: path-absolute, then optionally "?" and a query. -/
def PathAbsoluteQuery (p : Bytes) : Prop :=
  ∃ path query, p = path ++ query ∧ PathAbsolute path ∧
    (query = [] ∨ ∃ q, query = 63 :: q ∧ uriChars queryExtra q = true)

/- RFC 3986 section 3.1: scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." ). -/
def Scheme (s : Bytes) : Prop :=
  ∃ b rest, s = b :: rest ∧ isAlpha b = true ∧
    ∀ c ∈ rest, isAlpha c = true ∨ isDigit c = true ∨ c ∈ ascii "+-."

/- RFC 3986 section 3.1: "schemes are case-insensitive ... An
   implementation should accept uppercase letters as equivalent to lowercase
   in scheme names (e.g., allow "HTTP" as well as "http")". -/
def lower (bs : Bytes) : Bytes :=
  bs.map fun b => if 65 ≤ b.toNat ∧ b.toNat ≤ 90 then b + 32 else b

/- RFC 9114 section 4.3.1: the "http" and "https" schemes. -/
def HttpScheme (scheme : Bytes) : Prop :=
  lower scheme = ascii "http" ∨ lower scheme = ascii "https"

/- RFC 3986 section 3.2.2: dec-octet, the decimal numbers 0 to 255 written
   without leading zeros. -/
def DecOctet (bs : Bytes) : Prop :=
  bs ≠ [] ∧ bs.length ≤ 3 ∧ (∀ b ∈ bs, isDigit b = true) ∧
    (2 ≤ bs.length → bs.head? ≠ some 48) ∧ ∃ n, decimal bs = some n ∧ n ≤ 255

/- RFC 3986 section 3.2.2: IPv4address = dec-octet "." dec-octet "."
   dec-octet "." dec-octet. -/
def IPv4 (bs : Bytes) : Prop :=
  ∃ a b c d, bs = a ++ 46 :: b ++ 46 :: c ++ 46 :: d ∧
    DecOctet a ∧ DecOctet b ∧ DecOctet c ∧ DecOctet d

/- RFC 3986 section 3.2.2: h16 = 1*4HEXDIG. -/
def H16 (bs : Bytes) : Prop :=
  1 ≤ bs.length ∧ bs.length ≤ 4 ∧ ∀ b ∈ bs, isHex b = true

/- RFC 3986 section 3.2.2: a colon-separated run of 16-bit pieces whose last
   piece may be an IPv4address (ls32 = ( h16 ":" h16 ) / IPv4address), which
   stands for two pieces. `units` is the number of 16-bit pieces. -/
def Groups (ps : List Bytes) (units : Nat) : Prop :=
  (ps = [] ∧ units = 0) ∨ ∃ hs last, ps = hs ++ [last] ∧ (∀ h ∈ hs, H16 h) ∧
    ((H16 last ∧ units = hs.length + 1) ∨ (IPv4 last ∧ units = hs.length + 2))

/- RFC 3986 section 3.2.2, IPv6address: either eight pieces, or "::"
   standing for at least one zero piece, with h16 pieces before it and
   pieces (the last possibly an IPv4address) after it, at most seven in all.
   The nine ABNF alternatives are exactly these. -/
def IPv6 (a : Bytes) : Prop :=
  (∃ ps, Groups ps 8 ∧ a = [58].intercalate ps) ∨
  ∃ l r n, (∀ h ∈ l, H16 h) ∧ Groups r n ∧ l.length + n ≤ 7 ∧
    a = [58].intercalate l ++ [58, 58] ++ [58].intercalate r

/- RFC 3986 section 3.2.2: IPvFuture = "v" 1*HEXDIG "." 1*( unreserved /
   sub-delims / ":" ); the "v" is case-insensitive. -/
def IPvFuture (bs : Bytes) : Prop :=
  ∃ v h rest, bs = v :: h ++ 46 :: rest ∧ (v = 118 ∨ v = 86) ∧ h ≠ [] ∧
    (∀ b ∈ h, isHex b = true) ∧ rest ≠ [] ∧ uriChars userinfoExtra rest = true ∧ 37 ∉ rest

/- RFC 3986 section 3.2.2: IP-literal = "[" ( IPv6address / IPvFuture ) "]". -/
def IPLiteral (bs : Bytes) : Prop :=
  ∃ inner, bs = 91 :: inner ++ [93] ∧ (IPv6 inner ∨ IPvFuture inner)

/- RFC 3986 section 3.2.2: host = IP-literal / IPv4address / reg-name, with
   reg-name = *( unreserved / pct-encoded / sub-delims ). Every IPv4address is
   also a reg-name in syntax ("first-match-wins" only decides its meaning),
   so the reg-name case covers it. -/
def Host (bs : Bytes) : Prop :=
  IPLiteral bs ∨ uriChars (fun _ => false) bs = true

/- RFC 3986 section 3.2.3: port = *DIGIT. -/
def Port (bs : Bytes) : Prop := ∀ b ∈ bs, isDigit b = true

/- RFC 3986 section 3.2: authority = [ userinfo "@" ] host [ ":" port ].
   For http and https, RFC 9114 4.3.1: "The authority MUST NOT include the
   deprecated userinfo subcomponent for URIs of scheme "http" or "https"",
   and RFC 9110 4.2.1 and 4.2.2: "A sender MUST NOT generate an "http" URI
   with an empty host identifier. A recipient that processes such a URI
   reference MUST reject it as invalid" (likewise "https"). -/
def Authority (a : Bytes) (http : Prop) : Prop :=
  ∃ u h p, a = u ++ h ++ p ∧
    (u = [] ∨ ∃ ui, u = ui ++ [64] ∧ ¬ http ∧ uriChars userinfoExtra ui = true) ∧
    Host h ∧ (http → h ≠ []) ∧ (p = [] ∨ ∃ pt, p = 58 :: pt ∧ Port pt)

/- RFC 9114 section 4.4 with RFC 9110 sections 7.1 and 9.3.6: the CONNECT
   :authority is the authority-form (authority-form = uri-host ":" port),
   "the host name and port number of the tunnel destination, separated by a
   colon". "There is no default port; a client MUST send the port number".
   The host is a uri-host (RFC 3986 host), so it carries no userinfo. -/
def AuthorityForm (authority : Bytes) : Prop :=
  ∃ host port, authority = host ++ 58 :: port ∧ Host host ∧ host ≠ [] ∧
    port ≠ [] ∧ Port port

/- RFC 9114 section 4.3.1, :path: path-absolute with an optional query;
   "This pseudo-header field MUST NOT be empty for "http" or "https" URIs";
   "An OPTIONS request that does not include a path component includes the
   value * (ASCII 0x2a) for the :path pseudo-header field". Another scheme
   whose target has no path may leave it empty. -/
def RequestPath (method scheme path : Bytes) : Prop :=
  (method = ascii "OPTIONS" ∧ path = ascii "*") ∨
  (path = [] ∧ ¬ HttpScheme scheme) ∨ PathAbsoluteQuery path

/- RFC 9114 sections 4.3.1 and 4.4: ordinary and CONNECT request control
   data. Each pseudo-header value has its URI syntax. The rules that
   :authority and Host be present, nonempty and equal hold only "If the
   :scheme pseudo-header field identifies a scheme that has a mandatory
   authority component"; requiresAuthority names those schemes. -/
def RequestFields (fs : List Field) (requiresAuthority : Bytes → Prop) : Prop :=
  Fields fs false false ∧
  (∃ method, values fs ":method" = [method] ∧ Token method false ∧
    if method = ascii "CONNECT" then
      values fs ":scheme" = [] ∧ values fs ":path" = [] ∧
      ∃ authority, values fs ":authority" = [authority] ∧ AuthorityForm authority
    else ∃ scheme path, values fs ":scheme" = [scheme] ∧
      values fs ":path" = [path] ∧ Scheme scheme ∧ RequestPath method scheme path ∧
      (∀ authority ∈ values fs ":authority", Authority authority (HttpScheme scheme)) ∧
      (requiresAuthority scheme →
        (values fs ":authority" ≠ [] ∨ values fs "host" ≠ []) ∧
        (∀ authority ∈ values fs ":authority", authority ≠ []) ∧
        (∀ host ∈ values fs "host", host ≠ []) ∧
        (∀ authority ∈ values fs ":authority", ∀ host ∈ values fs "host",
          authority = host)))

/- RFC 9114 section 4.3.2: the final responses the application sends; the
   one interim response, 100 (Continue), is the HTTP layer's own (see
   requestFrame). RFC 9110
   section 8.6: "A server MUST NOT send a Content-Length header field in any
   response with a status code of 1xx (Informational) or 204 (No Content). A
   server MUST NOT send a Content-Length header field in any 2xx (Successful)
   response to a CONNECT request". -/
def ResponseFields (fs : List Field) (status : Nat) (connect : Bool) : Prop :=
  Fields fs true false ∧ 200 ≤ status ∧ status ≤ 599 ∧
  ∃ value, values fs ":status" = [value] ∧ value.length = 3 ∧
    decimal value = some status ∧
    (status = 204 → values fs "content-length" = []) ∧
    (connect = true → status < 300 → values fs "content-length" = [])

/- RFC 9114 section 4.1.2: absent length permits streaming content. -/
def contentLength (fs : List Field) : Option Nat :=
  (values fs "content-length").head?.bind decimal

/- RFC 9110 section 5.6.1: a comma-separated list. "#element => [ element ]
   *( OWS "," OWS [ element ] )", and "a recipient MUST parse and ignore a
   reasonable number of empty list elements". -/
def splitComma : Bytes → List Bytes
  | [] => [[]]
  | b :: rest =>
    if b = 44 then [] :: splitComma rest
    else match splitComma rest with
      | [] => [[b]]
      | x :: xs => (b :: x) :: xs

def listItems (v : Bytes) : List Bytes :=
  ((splitComma v).map trim).filter fun x => !x.isEmpty

/- RFC 9110 sections 5.3 and 8.6: field lines with the same name combine into
   one comma-separated list, so several Content-Length lines and a list in
   one line are the same thing. The exception of 8.6 is a value that is
   "the same decimal value repeated as a comma-separated list": every
   element is the decimal number n. -/
def RepeatedLength (fs : List Field) (n : Nat) : Prop :=
  (values fs "content-length").flatMap listItems ≠ [] ∧
  ∀ item ∈ (values fs "content-length").flatMap listItems, decimal item = some n

/- RFC 9110 section 8.6: "replace that invalid field value with a single
   instance of the decimal value". -/
def replaceLength (fs : List Field) (n : Nat) : List Field :=
  fs.filter (fun f => f.name != ascii "content-length") ++
    [⟨ascii "content-length", ascii (toString n)⟩]

/- RFC 9110 section 10.1.1: a request "that contains a 100-continue
   expectation and an indication that request content will follow". The
   Expect value is a list whose members compare case-insensitively ("The
   Expect field value is case-insensitive"). In HTTP/3 content may follow
   any request whose Content-Length is not zero: absent length permits
   streaming content (RFC 9114 4.1.2), and "A server MAY omit sending a 100
   (Continue) response ... if the framing indicates that there is no
   content". -/
def ExpectsContinue (fs : List Field) : Prop :=
  (∃ v ∈ values fs "expect", ascii "100-continue" ∈ listItems (lower v)) ∧
  contentLength fs ≠ some 0

/- RFC 9114 section 4.2.1: "If a decompressed field section contains multiple
   cookie field lines, these MUST be concatenated into a single byte string
   using the two-byte delimiter of "; " (ASCII 0x3b, 0x20) before being passed
   into a context other than HTTP/2 or HTTP/3, such as ... a generic HTTP
   server application." The application here is generic. -/
def joinCookies (fs : List Field) : List Field :=
  let cookies := values fs "cookie"
  if cookies.length ≤ 1 then fs else
    fs.filter (fun f => f.name != ascii "cookie") ++
      [⟨ascii "cookie", (ascii "; ").intercalate cookies⟩]

/- RFC 9204 section 3.1 and Appendix A: the static dictionary is fixed. -/
def staticTable : List (String × String) :=
  [(":authority", ""), (":path", "/"), ("age", "0"), ("content-disposition", ""),
   ("content-length", "0"), ("cookie", ""), ("date", ""), ("etag", ""),
   ("if-modified-since", ""), ("if-none-match", ""), ("last-modified", ""),
   ("link", ""), ("location", ""), ("referer", ""), ("set-cookie", ""),
   (":method", "CONNECT"), (":method", "DELETE"), (":method", "GET"),
   (":method", "HEAD"), (":method", "OPTIONS"), (":method", "POST"), (":method", "PUT"),
   (":scheme", "http"), (":scheme", "https"), (":status", "103"), (":status", "200"),
   (":status", "304"), (":status", "404"), (":status", "503"), ("accept", "*/*"),
   ("accept", "application/dns-message"), ("accept-encoding", "gzip, deflate, br"),
   ("accept-ranges", "bytes"), ("access-control-allow-headers", "cache-control"),
   ("access-control-allow-headers", "content-type"), ("access-control-allow-origin", "*"),
   ("cache-control", "max-age=0"), ("cache-control", "max-age=2592000"),
   ("cache-control", "max-age=604800"), ("cache-control", "no-cache"),
   ("cache-control", "no-store"), ("cache-control", "public, max-age=31536000"),
   ("content-encoding", "br"), ("content-encoding", "gzip"),
   ("content-type", "application/dns-message"), ("content-type", "application/javascript"),
   ("content-type", "application/json"), ("content-type", "application/x-www-form-urlencoded"),
   ("content-type", "image/gif"), ("content-type", "image/jpeg"), ("content-type", "image/png"),
   ("content-type", "text/css"), ("content-type", "text/html; charset=utf-8"),
   ("content-type", "text/plain"), ("content-type", "text/plain;charset=utf-8"),
   ("range", "bytes=0-"), ("strict-transport-security", "max-age=31536000"),
   ("strict-transport-security", "max-age=31536000; includesubdomains"),
   ("strict-transport-security", "max-age=31536000; includesubdomains; preload"),
   ("vary", "accept-encoding"), ("vary", "origin"), ("x-content-type-options", "nosniff"),
   ("x-xss-protection", "1; mode=block"), (":status", "100"), (":status", "204"),
   (":status", "206"), (":status", "302"), (":status", "400"), (":status", "403"),
   (":status", "421"), (":status", "425"), (":status", "500"), ("accept-language", ""),
   ("access-control-allow-credentials", "FALSE"), ("access-control-allow-credentials", "TRUE"),
   ("access-control-allow-headers", "*"), ("access-control-allow-methods", "get"),
   ("access-control-allow-methods", "get, post, options"),
   ("access-control-allow-methods", "options"), ("access-control-expose-headers", "content-length"),
   ("access-control-request-headers", "content-type"), ("access-control-request-method", "get"),
   ("access-control-request-method", "post"), ("alt-svc", "clear"), ("authorization", ""),
   ("content-security-policy", "script-src 'none'; object-src 'none'; base-uri 'none'"),
   ("early-data", "1"), ("expect-ct", ""), ("forwarded", ""), ("if-range", ""),
   ("origin", ""), ("purpose", "prefetch"), ("server", ""),
   ("timing-allow-origin", "*"), ("upgrade-insecure-requests", "1"), ("user-agent", ""),
   ("x-forwarded-for", ""), ("x-frame-options", "deny"), ("x-frame-options", "sameorigin")]

/- RFC 9204 sections 4.5.2 through 4.5.6: literals have already been
   decoded by the string/Huffman codec. Dynamic representations remain explicit. -/
inductive FieldLine where
  | indexed (isStatic : Bool) (index : Nat)
  | nameRef (isStatic : Bool) (index : Nat) (value : Bytes) (neverIndexed : Bool)
  | literal (name value : Bytes) (neverIndexed : Bool)
  | postBase (index : Nat)
  | postBaseName (index : Nat) (value : Bytes) (neverIndexed : Bool)
  deriving DecidableEq, Repr

/- RFC 9204 sections 2.2.3, 3.1 and 4.5: zero capacity leaves only static
   references and literal names; an invalid reference is a connection error. -/
def decodeLine : FieldLine → Except Error Field
  | .indexed true i => match staticTable[i]? with
    | some (name, value) => .ok ⟨ascii name, ascii value⟩
    | none => .error .qpackDecompression
  | .nameRef true i value _ => match staticTable[i]? with
    | some (name, _) => .ok ⟨ascii name, value⟩
    | none => .error .qpackDecompression
  | .literal name value _ => .ok ⟨name, value⟩
  | _ => .error .qpackDecompression

/- RFC 9204 section 4.5.1: wire Required Insert Count, sign and Delta Base. -/
structure Section where
  insertCount : Nat
  sign : Bool
  deltaBase : Nat
  lines : List FieldLine
  deriving DecidableEq, Repr

/- RFC 9204 section 4.5: the integer index a field line carries (zero for a
   literal name). -/
def lineIndex : FieldLine → Nat
  | .indexed _ i | .nameRef _ i _ _ | .postBase i | .postBaseName i _ _ => i
  | .literal _ _ _ => 0

/- RFC 9204 sections 4.1.1 and 7.4: "QPACK implementations MUST be able to
   decode integers up to and including 62 bits long", and this decoder
   decodes exactly that much. "If an implementation encounters a value larger
   than it is able to decode, this MUST be treated as a stream error of type
   QPACK_DECOMPRESSION_FAILED if on a request stream". A field-section
   prefix value or index of 2^62 or more is such a value. -/
def TooLarge (s : Section) : Prop :=
  ¬ VarInt s.insertCount ∨ ¬ VarInt s.deltaBase ∨ ∃ l ∈ s.lines, ¬ VarInt (lineIndex l)

/- RFC 9204 sections 3.2.3 and 4.5.1: with zero capacity the only Required
   Insert Count the decoder could have produced is zero ("If the decoder
   encounters a value of Required Insert Count that it could not have
   produced, it MUST treat this as a connection error of type
   QPACK_DECOMPRESSION_FAILED", 4.5.1.1); "An endpoint MUST treat a field
   block with a Sign bit of 1 as invalid if the value of Required Insert
   Count is less than or equal to the value of Delta Base" (4.5.1.2), which
   at zero is every Sign 1 block; an unused nonnegative Base need not be
   zero. Values too large to decode never reach here (TooLarge). -/
def decode (s : Section) : Except Error (List Field) :=
  if s.insertCount = 0 ∧ s.sign = false then
    s.lines.mapM decodeLine
  else .error .qpackDecompression

/- RFC 9204 sections 4.5.1 and 4.5.6: the engine emits literal field lines. -/
def encode (fs : List Field) : Section :=
  ⟨0, false, 0, fs.map fun f => .literal f.name f.value true⟩

/- RFC 9204 sections 4.3 and 4.4: every instruction form is represented. -/
inductive Instruction where
  | setCapacity (capacity : Nat)
  | insertNameRef (isStatic : Bool) (index : Nat) (value : Bytes)
  | insertLiteral (name value : Bytes)
  | duplicate (index : Nat)
  | sectionAck (stream : Nat)
  | streamCancel (stream : Nat)
  | insertCountIncrement (amount : Nat)
  deriving DecidableEq, Repr

/- RFC 9204 section 3.2.3: "When the maximum table capacity is zero, the
   encoder ... MUST NOT send any encoder instructions on the encoder stream."
   Set Capacity zero is such an instruction, so the peer has broken a MUST.
   4.3.1 makes the error mandatory only above the limit; for Set Capacity zero
   the error is this engine's permitted choice, and it rejects no conforming peer. -/
def encoderInstruction (_ : Instruction) : Except Error Unit := .error .qpackEncoder

/- RFC 9204 sections 4.4.1 through 4.4.3: no dynamic references or inserts
   were sent, so only cancellation can be accepted. -/
def decoderInstruction : Instruction → Except Error Unit
  | .streamCancel id => if VarInt id then .ok () else .error .qpackDecoder
  | _ => .error .qpackDecoder

/- RFC 9114 section 7.2.4: settings are unique identifier/value pairs. -/
structure Setting where
  id : Nat
  value : Nat
  deriving DecidableEq, Repr

/- RFC 9114 section 7.2.4.1; RFC 9204 section 5: unspecified settings are
   ignored, prohibited HTTP/2 settings are errors, QPACK defaults are zero.
   7.2.4: "The same setting identifier MUST NOT occur more than once ... A
   receiver MAY treat the presence of duplicate setting identifiers as a
   connection error of type H3_SETTINGS_ERROR"; `step` takes that option and
   Step also permits accepting them (Step.duplicateSettings). -/
def SettingsValid (ss : List Setting) : Prop :=
  (ss.map Setting.id).Nodup ∧
  ∀ s ∈ ss, VarInt s.id ∧ VarInt s.value ∧ s.id ∉ [2, 3, 4, 5]

/- RFC 9114 section 7.2.4.1: absent field-size limit means unbounded. -/
def fieldLimit (ss : List Setting) : Option Nat :=
  (ss.find? fun s => s.id == 6).map Setting.value

/- RFC 9114 section 7.2.4.1: "Setting identifiers of the format 0x1f * N +
   0x21 for non-negative integer values of N are reserved to exercise the
   requirement that unknown identifiers be ignored." -/
def Grease (id : Nat) : Prop := ∃ n, id = 0x1f * n + 0x21

/- RFC 9114 sections 7.2.4 and 7.2.4.1; RFC 9204 section 5: the SETTINGS
   this server may send. Identifiers are unique (7.2.4: "MUST NOT occur more
   than once"); the HTTP/2-only identifiers 0x02 to 0x05 "MUST NOT be sent";
   SETTINGS_QPACK_MAX_TABLE_CAPACITY (0x01) may only state the zero capacity
   this server uses; SETTINGS_MAX_FIELD_SECTION_SIZE (0x06), advisory (4.2.2,
   10.5.1), may not promise more than the server accepts; SETTINGS_QPACK_
   BLOCKED_STREAMS (0x07) is harmless at zero capacity; grease values are
   arbitrary. Identifiers of extensions this server does not implement (for
   example extended CONNECT) would advertise support it lacks, so they are
   not permitted. -/
def LocalSettings (fieldLimit : Nat) (ss : List Setting) : Prop :=
  (ss.map Setting.id).Nodup ∧
  ∀ s ∈ ss, VarInt s.id ∧ VarInt s.value ∧
    ((s.id = 0x01 ∧ s.value = 0) ∨ (s.id = 0x06 ∧ s.value ≤ fieldLimit) ∨
      s.id = 0x07 ∨ Grease s.id)

/- RFC 9114 sections 4.2.2 and 7.2.4.1: the default SETTINGS. The server
   advertises the field section size it accepts ("can inform its peer of
   this limit", 10.5.1) and, as endpoints "SHOULD include at least one such
   setting", one grease setting. -/
def defaultSettings (fieldLimit : Nat) : List Setting :=
  (if VarInt fieldLimit then [⟨0x06, fieldLimit⟩] else []) ++ [⟨0x21, 0⟩]

/- RFC 9114 sections 7.2.8 and 9: reserved HTTP/2 frame types are errors,
   while unknown and grease frame types must be ignored. -/
def Extension (kind : Nat) : Prop :=
  VarInt kind ∧ kind ∉ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13]

/- RFC 9114 section 7.2: decoded frame forms; malformed wire is a separate
   input, including truncation and inconsistent payload lengths. -/
inductive Frame where
  | data (bytes : Bytes)
  | headers (block : Section)
  | settings (entries : List Setting)
  | goaway (id : Nat)
  | maxPushId (id : Nat)
  | cancelPush (id : Nat)
  | pushPromise (id : Nat) (block : Section)
  | extension (kind : Nat) (bytes : Bytes)
  deriving DecidableEq, Repr

/- RFC 9114 section 10.5: "An endpoint MAY treat activity that is suspicious
   as a connection error of type H3_EXCESSIVE_LOAD, but false positives will
   result in disrupting valid connections". `step`'s policy: only a SETTINGS
   frame, which must be held whole and processed before the connection can
   proceed, counts against the buffer limit as a connection error. Step
   also permits H3_EXCESSIVE_LOAD on other peer activity (Suspicious). An
   oversized request field section is a stream-level outcome (a 4xx response,
   4.2.2 and RFC 9110 5.4; see requestFrame). DATA content streams through
   (7.2.1) and unknown frames are skipped (9), so no size of either is
   suspicious. -/
def Buffered : Frame → Prop
  | .settings _ => True
  | _ => False

/- RFC 9114 sections 6.1, 6.2 and 6.2.1; RFC 9204 section 4.2. -/
inductive StreamKind where
  | prefix | request | control | encoder | decoder | ignore | localControl
  deriving DecidableEq, Repr

/- RFC 9114 sections 6.2.1 and 8; RFC 9204 section 4.2. -/
def Critical (k : StreamKind) : Prop :=
  k ∈ [.control, .encoder, .decoder, .localControl]

/- RFC 9114 sections 4.1 and 6: what has been received on a request stream
   and not yet passed to the application, in stream order. QUIC gives
   "reliable in-order delivery of bytes" (6), so nothing received is dropped. -/
inductive Inbound where
  | data (bytes : Bytes)
  | trailers (fields : List Field)
  | finish
  deriving DecidableEq, Repr

/- RFC 9114 sections 4.1 and 4.1.1: input and output halves are independent.
   Pending/deadline and credits are local policy, not HTTP/3 wire settings.
   Sent/acknowledged are transport observations, not HTTP acknowledgments.
   `stopped` marks a receive half that has ended early while the response
   goes on: the server aborted reading (4.1) or the peer reset its sending
   half (4.1.1); whatever later arrives on that half is discarded. -/
structure Request where
  state : State := .headers
  response : State := .headers
  stopped : Bool := false
  pending : Bool := true
  delivered : Bool := false
  answered : Bool := false
  deadline : Nat := 0
  contentLength : Option Nat := none
  received : Nat := 0
  responseLength : Option Nat := none
  written : Nat := 0
  headRequest : Bool := false
  connectRequest : Bool := false
  tunnel : Bool := false
  bodyAllowed : Bool := true
  readCredit : Nat := 0
  inbox : List Inbound := []
  writeCredit : Nat := 0
  sent : Nat := 0
  acknowledged : Nat := 0
  error : Option Error := none

/- RFC 9114 section 4.1.2: a body-bearing message ends at its declared size. -/
def BodyComplete (length : Option Nat) (bytes : Nat) : Prop :=
  length = none ∨ length = some bytes

/- RFC 9114 sections 4.1.1 and 5.2: rejected requests must be unprocessed. -/
def Cancellation (r : Request) : Error :=
  if r.delivered then .requestCancelled else .requestRejected

/- RFC 9114 sections 6 and 8: wire commands and application deliveries.
   resetEvent tells the application the exchange is cancelled; requestAborted
   tells it the request content was cut off while its response may go on. -/
inductive Output where
  | openControl
  | streamType (stream kind : Nat)
  | send (stream : Nat) (frame : Frame)
  | finish (stream : Nat)
  | reset (stream : Nat) (error : Error)
  | stop (stream : Nat) (error : Error)
  | resetEvent (stream : Nat) (error : Error)
  | requestAborted (stream : Nat) (error : Error)
  | request (stream : Nat) (fields : List Field)
  | trailers (stream : Nat) (fields : List Field)
  | data (stream : Nat) (bytes : Bytes)
  | «end» (stream : Nat)
  | writable (stream amount : Nat)
  | closed (stream : Nat)
  | error (error : Error)
  deriving DecidableEq, Repr

/- RFC 9114 sections 4.1 and 6: pass the received prefix to the application
   in stream order. DATA spends read credit (local backpressure) and may be
   split; a trailer section or the end waits behind any DATA before it.
   Returns the credit left, what is still held, and the deliveries. -/
def drain (id : Nat) : Nat → List Inbound → Nat × List Inbound × List Output
  | credit, [] => (credit, [], [])
  | credit, .data bs :: rest =>
    if bs.length ≤ credit then
      let next := drain id (credit - bs.length) rest
      (next.1, next.2.1, (if bs = [] then [] else [.data id bs]) ++ next.2.2)
    else (0, .data (bs.drop credit) :: rest,
      if credit = 0 then [] else [.data id (bs.take credit)])
  | credit, .trailers fs :: rest =>
    let next := drain id credit rest
    (next.1, next.2.1, .trailers id fs :: next.2.2)
  | credit, .finish :: rest =>
    let next := drain id credit rest
    (next.1, next.2.1, .end id :: next.2.2)

/- RFC 9114 section 4.1: the content bytes held in a receive queue. -/
def inboxData : List Inbound → Bytes
  | [] => []
  | .data bs :: rest => bs ++ inboxData rest
  | _ :: rest => inboxData rest

/- RFC 9114 section 4.1: the content bytes in a list of deliveries. -/
def deliveredData : List Output → Bytes
  | [] => []
  | .data _ bs :: rest => bs ++ deliveredData rest
  | _ :: rest => deliveredData rest

/- RFC 9114 sections 4.1.1 and 8: reset stops both halves, clears permission
   to send, drops what the application has not read, and retains the row
   until QUIC confirms transport closure. -/
def resetRequest (r : Request) (e : Error) : Request :=
  { r with
    state := .resetting
    response := .resetting
    pending := false
    writeCredit := 0
    inbox := []
    error := some e }

/- RFC 9114 sections 4.1.1 and 8: request stream cancellation effects on a
   stream with both directions open. -/
def resetOutputs (id : Nat) (e : Error) : List Output :=
  [.reset id e, .stop id e, .resetEvent id e]

/- RFC 9114 section 4.1.1: "Implementations SHOULD cancel requests by
   abruptly terminating any directions of a stream that are still open." The
   send half is done once the response FIN is sent; the receive half is done
   once the request FIN arrived or the peer reset it. The application learns
   the cancellation and its reason. -/
def abortOutputs (id : Nat) (r : Request) (receiveOpen : Bool) (wire app : Error) :
    List Output :=
  (if r.response = .finished then [] else [.reset id wire]) ++
  (if receiveOpen = true ∧ r.state ≠ .finished then [.stop id wire] else []) ++
  [.resetEvent id app]

/- RFC 9114 sections 6.2 and 7.2.4: each critical stream remembers SETTINGS. -/
structure Stream where
  kind : StreamKind
  request : Request := {}
  settings : Bool := false

/- RFC 9114 sections 5.3 and 5.4. -/
inductive ConnectionState where
  | open | closed
  deriving DecidableEq, Repr

/- RFC 9000 section 18.2: the QUIC transport parameters the server sends
   (initial_max_streams_bidi, initial_max_streams_uni,
   initial_max_stream_data_uni). -/
structure TransportParameters where
  maxStreamsBidi : Nat
  maxStreamsUni : Nat
  maxStreamDataUni : Nat

/- RFC 9114 sections 4.2.2, 6.1 and 10.5: bounded local admission policy. -/
structure Limits where
  requests : Nat
  pending : Nat
  fields : Nat
  buffer : Nat
  timeout : Nat
  transport : TransportParameters

/- RFC 9114 section 6.2: "the transport parameters sent by both clients and
   servers MUST allow the peer to create at least three unidirectional
   streams". RFC 9204 section 4.2: "An endpoint MUST allow its peer to create
   an encoder stream and a decoder stream even if the connection's settings
   prevent their use"; with the control stream these are the three. A
   conforming engine is configured with TransportValid limits. -/
def TransportValid (limits : Limits) : Prop :=
  3 ≤ limits.transport.maxStreamsUni

/- RFC 9114 section 6.1: "an HTTP/3 server SHOULD configure non-zero minimum
   values for the number of permitted streams ... at least 100 request
   streams SHOULD be permitted at a time"; section 6.2: "These transport
   parameters SHOULD also provide at least 1,024 bytes of flow-control credit
   to each unidirectional stream." Recommended, not required: local
   admission (Admission) may still refuse requests beyond limits.requests. -/
def TransportRecommended (limits : Limits) : Prop :=
  100 ≤ limits.transport.maxStreamsBidi ∧ 1024 ≤ limits.transport.maxStreamDataUni

/- RFC 9114 sections 5, 6 and 7.2.4: flags persist after stream closure to
   prohibit replacement critical streams. Transport identities are never reused. -/
structure Connection where
  state : ConnectionState := .open
  streams : Nat → Option Stream := fun _ => none
  used : Nat → Bool := fun _ => false
  active : Nat := 0
  pending : Nat := 0
  control : Bool := false
  encoder : Bool := false
  decoder : Bool := false
  localControl : Bool := false
  openControl : Bool := true
  openingControl : Bool := false
  goaway : Option Nat := none
  maxPush : Option Nat := none
  peerFields : Option Nat := none
  now : Nat := 0
  /- RFC 9114 sections 5.2 and 6.2.1: the server's own control stream, the
     identifier in the last GOAWAY it sent, and a bound such that every
     request passed to the application has a lower stream identifier. -/
  controlStream : Option Nat := none
  goawaySent : Option Nat := none
  processedBelow : Nat := 0

/- RFC 9114 sections 6.1 and 10.5: exhausting local admission permits refusal. -/
def Admission (c : Connection) (limits : Limits) : Prop :=
  c.active < limits.requests ∧ c.pending < limits.pending

/- RFC 9114 section 6: replacing one row preserves every other stream. -/
def put (c : Connection) (id : Nat) (slot : Option Stream) : Connection :=
  { c with streams := fun other => if other = id then slot else c.streams other }

/- RFC 9114 sections 4.1.1 and 8: connection failure implicitly closes all
   streams; the outer QUIC owner consumes Error and closes the connection. -/
def fail (c : Connection) (e : Error) : Connection × List Output :=
  ({ c with state := .closed, pending := 0 }, [.error e])

/- RFC 9114 sections 4.1.1 and 8: releasing pending work does not release
   admission; a reset row survives until transport closure. `wire` goes in
   RESET_STREAM and STOP_SENDING, `app` to the application. -/
def cancelWith (c : Connection) (id : Nat) (s : Stream) (receiveOpen : Bool)
    (wire app : Error) : Connection × List Output :=
  let c' := put c id (some { s with request := resetRequest s.request wire })
  ({ c' with pending := c.pending - (if s.request.pending then 1 else 0) },
    abortOutputs id s.request receiveOpen wire app)

/- RFC 9114 sections 4.1.1 and 8: the server cancels a request on its own. -/
def cancel (c : Connection) (id : Nat) (s : Stream) (e : Error) :
    Connection × List Output :=
  cancelWith c id s true e e

/- RFC 9114 sections 4.1, 6 and 8; RFC 9204 sections 4.2 through 4.5.
   Expire is one due timer removal in the engine's timer sweep. Acknowledge
   observes the ordered transport prefix; it is not an HTTP/3 input command.
   Reset is the peer's RESET_STREAM and stopSending its STOP_SENDING
   (RFC 9000 sections 19.4 and 19.5). stopReading is the application saying
   it does not need the rest of the request (4.1). shutdown is the
   application starting a graceful shutdown (5.2). -/
inductive Event where
  | start
  | opened (stream : Nat) (isLocal : Bool)
  | prefix (stream kind : Nat)
  | frame (stream payloadLength : Nat) (frame : Frame)
  | instruction (stream : Nat) (instruction : Instruction)
  | malformedFrame (stream : Nat)
  | malformedQpack (stream : Nat)
  | finish (stream : Nat)
  | reset (stream : Nat) (error : Error)
  | stopSending (stream : Nat) (error : Error)
  | transportClosed (stream : Nat)
  | connectionClosed
  | answer (stream : Nat) (status : Nat) (fields : List Field)
  | read (stream amount : Nat)
  | writable (stream amount : Nat)
  | write (stream : Nat) (bytes : Bytes)
  | finishResponse (stream : Nat)
  | reject (stream : Nat)
  | stopReading (stream : Nat)
  | shutdown
  | tick (now : Nat)
  | expire (stream : Nat)
  | sent (stream amount : Nat)
  | acknowledged (stream through : Nat)
  deriving DecidableEq, Repr

/- RFC 9114 sections 4.3.1 and 6: http/https require authority; additional
   scheme requirements are explicit URI semantics, never arbitrary validity flags. -/
def RequiresAuthority (scheme : Bytes) : Prop := HttpScheme scheme

/- RFC 9114 sections 6.2.1 and 7.2: SETTINGS first and exactly once;
   GOAWAY decreases, MAX_PUSH_ID increases, and no push was ever promised. -/
def controlFrame (c : Connection) (id : Nat) (s : Stream) (f : Frame) :
    Connection × List Output := by
  classical
  exact if s.settings = false ∧ (match f with | .settings _ => false | _ => true) then
    fail c .missingSettings
  else match f with
    | .settings ss =>
      if s.settings then fail c .frameUnexpected
      else if SettingsValid ss then
        ({ put c id (some { s with settings := true }) with peerFields := fieldLimit ss }, [])
      else fail c .settingsError
    | .goaway n =>
      if VarInt n ∧ (∀ old, c.goaway = some old → n ≤ old) then
        ({ c with goaway := some n }, [])
      else fail c .idError
    | .maxPushId n =>
      if VarInt n ∧ (∀ old, c.maxPush = some old → old ≤ n) then
        ({ c with maxPush := some n }, [])
      else fail c .idError
    | .cancelPush _ => fail c .idError
    | .extension kind _ => if Extension kind then (c, []) else fail c .frameUnexpected
    | _ => fail c .frameUnexpected

/- RFC 9114 sections 4.1 and 7.2.1: a response is a HEADERS frame and, when
   it has content, DATA. -/
def responseOutputs (id : Nat) (fs : List Field) (body : Bytes) : List Output :=
  .send id (.headers (encode fs)) :: (if body = [] then [] else [.send id (.data body)])

/- RFC 9114 section 4.3.2: a response control section holding only :status. -/
def statusLine (status : Nat) : List Field :=
  [⟨ascii ":status", ascii (toString status)⟩]

/- RFC 9114 section 4.1.2 ("For malformed requests, a server MAY send an
   HTTP response indicating the error") and RFC 9110 section 5.4 ("MUST
   respond with an appropriate 4xx (Client Error) status code"): a response
   the HTTP layer may generate for a request it cannot accept. It is a valid
   final response (4.3.2), a 4xx status, no content for HEAD (RFC 9110 9.3.2),
   and content matching any declared length (4.1.2). -/
def ErrorResponse (r : Request) (status : Nat) (fs : List Field) (body : Bytes) : Prop :=
  400 ≤ status ∧ status ≤ 499 ∧ ResponseFields fs status r.connectRequest ∧
  (r.headRequest = true → body = []) ∧ BodyComplete (contentLength fs) body.length

/- RFC 9114 section 4.2.2 with RFC 9110 section 5.4: "A server that receives
   a request header field line, field value, or set of fields larger than it
   wishes to process MUST respond with an appropriate 4xx (Client Error)
   status code"; RFC 9114 suggests 431. Section 4.1: the server "MAY abort
   reading the request stream, send a complete response, and cleanly close
   the sending part of the stream. The error code H3_NO_ERROR SHOULD be used
   when requesting that the client stop sending". The request never reached
   the application, so the application is told nothing. -/
def respondEarly (c : Connection) (id : Nat) (s : Stream) (fs : List Field) (body : Bytes) :
    Connection × List Output :=
  let r := s.request
  let c' := put c id (some { s with request := { r with
    state := .finished
    stopped := true
    inbox := []
    pending := false
    answered := true
    response := .finished
    writeCredit := 0 } })
  ({ c' with pending := c.pending - (if r.pending then 1 else 0) },
    responseOutputs id fs body ++ [.finish id] ++
      (if r.state = .finished then [] else [.stop id .noError]))

/- RFC 9114 section 4.1.1: "Implementations SHOULD cancel requests by
   abruptly terminating any directions of a stream that are still open." A
   peer that resets only its sending half has cancelled the request content;
   the server may still finish its response ("If a stream is cancelled after
   receiving a complete response, the client MAY ignore the cancellation and
   use the response"). The receive half ends; nothing held is delivered. -/
def keepResponding (c : Connection) (id : Nat) (s : Stream) (e : Error) :
    Connection × List Output :=
  (put c id (some { s with request := { s.request with
    state := .finished
    stopped := true
    inbox := [] } }), [.requestAborted id (peerStreamError e)])

/- RFC 9114 sections 4.1.2 and 10.5.1: what to do with a field section larger
   than the server accepts. An initial request header section gets a 431
   response (RFC 9110 5.4 requires a 4xx); a trailer section arrives after the
   request was passed on, possibly after the response began, so it is
   "treated as malformed" (10.5.1), a stream error of type H3_MESSAGE_ERROR. -/
def oversized (c : Connection) (id : Nat) (s : Stream) (next : State) :
    Connection × List Output :=
  if next = .trailers then cancel c id s .messageError
  else respondEarly c id s (statusLine 431) []

/- RFC 9110 sections 10.1.1 and 15.2.1 and RFC 9114 section 4.1: the
   interim 100 (Continue) response, a HEADERS frame whose field section is
   only ":status: 100", sent for a request with a 100-continue expectation
   and content to follow. -/
def continueOutputs (id : Nat) (fs : List Field) : List Output :=
  if ExpectsContinue fs then [.send id (.headers (encode (statusLine 100)))] else []

/- RFC 9114 sections 4.1, 4.1.2, 4.2, 4.3 and 7.2: every accepted field
   section and DATA frame reaches the application in stream order. Read credit
   is local backpressure: DATA beyond it is held in the inbox, never dropped.
   4.1.2: a message "is malformed if the value of the Content-Length header
   field does not equal the sum of the DATA frame lengths received", and
   "Malformed requests or responses that are detected MUST be treated as a
   stream error of type H3_MESSAGE_ERROR"; a sum past the declared length is
   detected when the frame arrives, before any of it is delivered.
   A successfully established CONNECT permits only DATA and extensions.
   4.2.2: a field section is measured decompressed; a HEADERS frame too large
   to hold is too large to process. A receive half that has ended early
   (`stopped`) discards what arrives. 5.2: once a GOAWAY went out, a request
   at or above its identifier is rejected (H3_REQUEST_REJECTED, 4.1.1)
   instead of being passed on; the bound `processedBelow` records every
   request that was passed on. RFC 9204 7.4: a field-section value too
   large to decode (TooLarge) is a stream error of type
   QPACK_DECOMPRESSION_FAILED; the other decoding failures of RFC 9204
   2.2.3, 3.1 and 4.5.1 are connection errors (decode). RFC 9110 10.1.1:
   a request with a 100-continue expectation and content to follow gets "an
   immediate 100 (Continue) response" in the step that passes it on; "The
   origin server MUST NOT wait for the content before sending the 100
   (Continue) response". An interim response has no content (4.1) and
   leaves the response phase where it was. -/
def requestFrame (limits : Limits) (c : Connection) (id : Nat) (s : Stream)
    (payloadLength : Nat) (f : Frame) : Connection × List Output := by
  classical
  let r := s.request
  exact if r.state = .resetting ∨ r.stopped = true then (c, []) else
    match f with
    | .headers block =>
      if r.tunnel then fail c .frameUnexpected else
      match transition r.state .headers with
      | .error e => fail c e
      | .ok next =>
        if limits.buffer < payloadLength then oversized c id s next else
        if TooLarge block then cancel c id s .qpackDecompression else
        match decode block with
        | .error e => fail c e
        | .ok raw =>
          if fieldSize raw > limits.fields then oversized c id s next
          else
            let fs := normalize raw
            if next = .trailers then
              if Fields fs false true then
                let held := drain id r.readCredit (r.inbox ++ [.trailers (joinCookies fs)])
                (put c id (some { s with request :=
                  { r with state := next, readCredit := held.1, inbox := held.2.1 } }),
                  held.2.2)
              else cancel c id s .messageError
            else if RequestFields fs RequiresAuthority then
              if ∃ g, c.goawaySent = some g ∧ g ≤ id then cancel c id s .requestRejected
              else
              let r' := { r with
                state := next
                delivered := true
                contentLength := contentLength fs
                headRequest := decide (values fs ":method" = [ascii "HEAD"])
                connectRequest := decide (values fs ":method" = [ascii "CONNECT"]) }
              ({ put c id (some { s with request := r' }) with
                processedBelow := max c.processedBelow (id + 1) },
                continueOutputs id fs ++ [.request id (joinCookies fs)])
            else cancel c id s .messageError
    | .data bytes => match transition r.state .data with
      | .error e => fail c e
      | .ok next =>
        if r.tunnel = false ∧ ∃ n, r.contentLength = some n ∧ n < r.received + bytes.length then
          cancel c id s .messageError
        else
          let held := drain id r.readCredit (r.inbox ++ [.data bytes])
          (put c id (some { s with request :=
            { r with
              state := next
              received := r.received + bytes.length
              readCredit := held.1
              inbox := held.2.1 } }), held.2.2)
    | .extension kind _ =>
      if Extension kind then match transition r.state .extension with
        | .ok _ => (c, [])
        | .error e => fail c e
      else fail c .frameUnexpected
    | _ => fail c .frameUnexpected

/- RFC 9114 sections 4.1.2, 4.2.2, 4.3.2 and 4.4: one final response.
   HEAD (RFC 9110 9.3.2: "the server MUST NOT send content"), 204, 205
   (RFC 9110 15.3.6: "a server MUST NOT generate content in a 205 response")
   and 304 cannot carry content. A successful CONNECT becomes a tunnel.
   An invalid response from the local application is a fault inside this
   server, so the stream is reset with H3_INTERNAL_ERROR, "An internal error
   has occurred in the HTTP stack" (8.1). H3_MESSAGE_ERROR is kept for
   malformed messages received from the peer (4.1.2). 4.2.2: a header over
   the peer's SETTINGS_MAX_FIELD_SECTION_SIZE "SHOULD NOT" be sent. -/
def answer (limits : Limits) (c : Connection) (id : Nat) (s : Stream)
    (status : Nat) (fs : List Field) : Connection × List Output := by
  classical
  let r := s.request
  exact if r.pending = true ∧ r.delivered = true ∧ r.state ≠ .resetting then
    if ResponseFields fs status r.connectRequest ∧ (∀ maximum, c.peerFields = some maximum →
        fieldSize fs ≤ maximum) ∧ fieldSize fs ≤ limits.fields then
      let tunnel := r.connectRequest && decide (status < 300)
      let r' := { r with
        pending := false
        answered := true
        response := .body
        responseLength := if tunnel then none else contentLength fs
        tunnel := tunnel
        bodyAllowed := tunnel ||
          (!r.headRequest && status != 204 && status != 205 && status != 304) }
      ({ put c id (some { s with request := r' }) with pending := c.pending - 1 },
        [.send id (.headers (encode fs))])
    else cancel c id s .internal
  else (c, [])

/- RFC 9114 sections 4.1, 4.1.2 and 4.4: outgoing DATA requires headers,
   local credit, an open send half, a response that may carry content and
   the declared content length. A write that breaks these is the local
   application's fault, not the peer's, so the stream is reset with
   H3_INTERNAL_ERROR, "An internal error has occurred in the HTTP stack"
   (8.1), never with a code that blames the peer. -/
def write (c : Connection) (id : Nat) (s : Stream) (bytes : Bytes) :
    Connection × List Output := by
  classical
  let r := s.request
  exact if r.state = .resetting then (c, [])
  else if r.answered = true ∧ r.response = .body ∧ bytes.length ≤ r.writeCredit ∧
      (bytes = [] ∨ r.bodyAllowed = true) ∧
      (∀ length, r.responseLength = some length → r.written + bytes.length ≤ length) then
    (put c id (some { s with request := { r with
      written := r.written + bytes.length
      writeCredit := r.writeCredit - bytes.length } }),
      if bytes = [] then [] else [.send id (.data bytes)])
  else cancel c id s .internal

/- RFC 9114 sections 4.1 and 7.1: clean EOF differs from reset; truncated
   frames arrive as malformedFrame, never as a successful finish. 4.1: "If a
   client-initiated stream terminates without enough of the HTTP message to
   provide a complete response, the server SHOULD abort its response stream
   with the error code H3_REQUEST_INCOMPLETE". The FIN closed the receive
   half, so no STOP_SENDING is sent. -/
def finishRequest (c : Connection) (id : Nat) (s : Stream) :
    Connection × List Output := by
  classical
  let r := s.request
  exact if Critical s.kind then fail c .closedCriticalStream
  else if s.kind ≠ .request ∨ r.state = .resetting ∨ r.state = .finished then (c, [])
  else match transition r.state .finish with
    | .error e => cancelWith c id s false e e
    | .ok next =>
      if r.tunnel = true ∨ BodyComplete r.contentLength r.received then
        let held := drain id r.readCredit (r.inbox ++ [.finish])
        (put c id (some { s with request :=
          { r with state := next, readCredit := held.1, inbox := held.2.1 } }), held.2.2)
      else cancelWith c id s false .messageError .messageError

/- RFC 9114 section 4.1: "After sending a final response, the server MUST
   close the stream for sending." FIN follows the complete response; a
   declared length on a response that cannot carry content is descriptive
   only (4.1.2). Finishing short of the declared length would send a
   malformed response, so the local fault resets with H3_INTERNAL_ERROR. -/
def finishResponse (c : Connection) (id : Nat) (s : Stream) :
    Connection × List Output := by
  classical
  let r := s.request
  exact if r.state = .resetting ∨ r.answered = false ∨ r.response ≠ .body then (c, [])
  else if r.bodyAllowed = false ∨ BodyComplete r.responseLength r.written then
    (put c id (some { s with request := { r with
      response := .finished
      writeCredit := 0 } }), [.finish id])
  else cancel c id s .internal

/- RFC 9114 section 6.2; RFC 9204 section 4.2: classify a peer stream once,
   allow both unused QPACK streams, and discard unknown stream contents.
   "Recipients of unknown stream types MUST either abort reading of the
   stream or discard incoming data without further processing"; `step`
   discards, and Step also permits aborting reading (Step.abortUnknown). -/
def classifyPrefix (c : Connection) (id : Nat) (s : Stream) (kind : Nat) :
    Connection × List Output :=
  if s.kind != .prefix then fail c .streamCreation
  else if ¬ VarInt kind then fail c .streamCreation
  else match kind with
    | 0 => if c.control then fail c .streamCreation else
      ({ put c id (some { s with kind := .control }) with control := true }, [])
    | 1 => fail c .streamCreation
    | 2 => if c.encoder then fail c .streamCreation else
      ({ put c id (some { s with kind := .encoder }) with encoder := true }, [])
    | 3 => if c.decoder then fail c .streamCreation else
      ({ put c id (some { s with kind := .decoder }) with decoder := true }, [])
    | _ => (put c id (some { s with kind := .ignore }), [])

/- RFC 9114 sections 6.1, 6.2 and 10.5: fresh transport identities only;
   the sole local stream is control. 6.2.1: "Each side MUST initiate a single
   control stream at the beginning of the connection and send its SETTINGS
   frame as the first frame on this stream"; the stream type and SETTINGS go
   out in the same step that QUIC reports the stream open. 5.2: "Upon sending
   a GOAWAY frame, the endpoint SHOULD explicitly cancel ... any requests
   ... that have identifiers greater than or equal to the one indicated
   ... The endpoint SHOULD continue to do so as more requests ... arrive";
   a request stream opened at or above a GOAWAY sent is reset with
   H3_REQUEST_REJECTED. One opened earlier and not yet passed on is
   rejected when its headers arrive or its timer expires. -/
def opened (limits : Limits) (c : Connection) (id : Nat) (isLocal : Bool) :
    Connection × List Output := by
  classical
  exact if c.used id ∨ c.streams id ≠ none then fail c .streamCreation
  else if ¬ VarInt id then fail c .streamCreation
  else
    let c := { c with used := fun other => if other = id then true else c.used other }
    if isLocal then
      if id % 4 = 3 ∧ c.openingControl = true then
        ({ put c id (some ⟨.localControl, {}, true⟩) with
          localControl := true
          openingControl := false
          controlStream := some id },
          [.streamType id 0, .send id (.settings (defaultSettings limits.fields))])
      else fail c .streamCreation
    else if id % 4 = 2 then (put c id (some ⟨.prefix, {}, false⟩), [])
    else if RequestId id then
      let r : Request := { deadline := c.now + limits.timeout }
      let s : Stream := ⟨.request, r, false⟩
      if Admission c limits ∧ ¬ ∃ g, c.goawaySent = some g ∧ g ≤ id then
        ({ put c id (some s) with
          active := c.active + 1
          pending := c.pending + 1 }, [])
      else
        ({ put c id (some { s with request := resetRequest r .requestRejected }) with
          active := c.active + 1 }, resetOutputs id .requestRejected)
    else fail c .streamCreation

/- RFC 9114 sections 4.1.1, 6 and 8; RFC 9204 sections 4.2 through 4.4:
   per-stream dispatch. No unknown-stream bytes are interpreted as frames.
   A peer reset or STOP_SENDING on a request cancels it (4.1.1); the server's
   own code is Cancellation (REJECTED only if nothing was processed), and RFC
   9000 section 3.5 lets the RESET_STREAM answering STOP_SENDING use "any
   application error code". The peer's code reaches the application through
   peerStreamError (8). Step also permits finishing the response after a
   peer reset (keepResponding). After STOP_SENDING the send half must reset:
   RFC 9000 3.5, "An endpoint that receives a STOP_SENDING frame MUST send a
   RESET_STREAM frame if the stream is in the "Ready" or "Send" state".
   6.2.1: "the receiver MUST NOT request that the sender close the control
   stream ... If either control stream is closed at any point, this MUST be
   treated as a connection error of type H3_CLOSED_CRITICAL_STREAM"; QUIC
   must answer STOP_SENDING with a reset, so the server's control stream
   would close. A timer expiry cancels with Cancellation too (4.1.1: a
   request cancelled "without performing any application processing" SHOULD
   get H3_REQUEST_REJECTED). stopReading (4.1) aborts reading with
   H3_NO_ERROR once the request was passed on. Transport acknowledgment is
   bounded by the cumulative bytes actually sent; an inconsistent observation
   is a local fault, H3_INTERNAL_ERROR (8.1). malformedQpack is a QPACK
   representation the codec could not decode, such as an integer or string
   length over the decoder's limit (RFC 9204 4.1.1, 4.1.2): RFC 9204 7.4
   makes it "a stream error of type QPACK_DECOMPRESSION_FAILED if on a
   request stream or a connection error of the appropriate type if on the
   encoder or decoder stream". -/
def streamEvent (limits : Limits) (c : Connection) (id : Nat) (s : Stream)
    (event : Event) : Connection × List Output := by
  classical
  let r := s.request
  exact match event with
    | .prefix _ kind => classifyPrefix c id s kind
    | .frame _ payloadLength f =>
      if s.kind = .ignore ∨ (s.kind = .request ∧ (r.state = .resetting ∨ r.stopped = true))
      then (c, [])
      else if ¬ VarInt payloadLength then fail c .frameError
      else if s.kind = .control ∧ Buffered f ∧ limits.buffer < payloadLength then
        fail c .excessiveLoad
      else if (match f with | .data bytes => bytes.length ≠ payloadLength | _ => False) then
        fail c .frameError
      else match s.kind with
        | .control => controlFrame c id s f
        | .request => requestFrame limits c id s payloadLength f
        | _ => fail c .frameUnexpected
    | .instruction _ i =>
      let result := match s.kind with
        | .encoder => encoderInstruction i
        | .decoder => decoderInstruction i
        | .ignore => .ok ()
        | _ => .error .frameUnexpected
      match result with | .ok _ => (c, []) | .error e => fail c e
    | .malformedFrame _ =>
      if s.kind = .ignore ∨ r.state = .resetting ∨ r.stopped = true then (c, [])
      else fail c .frameError
    | .malformedQpack _ => match s.kind with
      | .encoder => fail c .qpackEncoder
      | .decoder => fail c .qpackDecoder
      | .request =>
        if r.state = .resetting ∨ r.stopped = true then (c, [])
        else cancel c id s .qpackDecompression
      | .ignore => (c, [])
      | _ => fail c .frameUnexpected
    | .finish _ => finishRequest c id s
    | .reset _ e =>
      if Critical s.kind then fail c .closedCriticalStream
      else if s.kind = .request then
        if r.state = .resetting ∨ r.stopped = true then (c, [])
        else cancelWith c id s false (Cancellation r) (peerStreamError e)
      else (put c id none, [])
    | .stopSending _ e =>
      if s.kind = .localControl then fail c .closedCriticalStream
      else if s.kind = .request ∧ r.state ≠ .resetting ∧ r.response ≠ .finished then
        cancelWith c id s true (Cancellation r) (peerStreamError e)
      else (c, [])
    | .transportClosed _ =>
      if Critical s.kind then fail c .closedCriticalStream
      else if s.kind = .request then
        ({ put c id none with
          active := c.active - 1
          pending := c.pending - (if r.pending then 1 else 0) },
          if r.state = .resetting ∨ r.delivered = false then [] else [.closed id])
      else (put c id none, [])
    | .answer _ status fs => if s.kind = .request then answer limits c id s status fs else (c, [])
    | .write _ bs => if s.kind = .request then write c id s bs else (c, [])
    | .finishResponse _ => if s.kind = .request then finishResponse c id s else (c, [])
    | .reject _ => if s.kind = .request then cancel c id s (Cancellation r) else (c, [])
    | .stopReading _ =>
      if s.kind = .request ∧ r.state ≠ .resetting ∧ r.state ≠ .finished ∧
          r.stopped = false ∧ r.delivered = true then
        (put c id (some { s with request := { r with
          state := .finished
          stopped := true
          inbox := [] } }), [.stop id .noError])
      else (c, [])
    | .read _ more =>
      if s.kind = .request ∧ r.state ≠ .resetting then
        let held := drain id (r.readCredit + more) r.inbox
        (put c id (some { s with request :=
          { r with readCredit := held.1, inbox := held.2.1 } }), held.2.2)
      else (c, [])
    | .writable _ more =>
      if s.kind = .request ∧ r.state ≠ .resetting ∧ r.response = .body ∧
          r.bodyAllowed = true then
        (put c id (some { s with request := { r with writeCredit := r.writeCredit + more } }),
          [.writable id more])
      else (c, [])
    | .expire _ =>
      if s.kind = .request ∧ r.pending = true ∧ r.deadline ≤ c.now then
        cancel c id s (Cancellation r)
      else (c, [])
    | .sent _ amount =>
      (put c id (some { s with request := { r with sent := r.sent + amount } }), [])
    | .acknowledged _ through =>
      if r.acknowledged ≤ through ∧ through ≤ r.sent then
        (put c id (some { s with request := { r with acknowledged := through } }), [])
      else fail c .internal
    | _ => (c, [])

/- RFC 9114 section 5.2: "The server sends a client-initiated bidirectional
   stream ID"; "Requests or pushes with the indicated identifier or greater
   are rejected (Section 4.1.1) by the sender of the GOAWAY"; "the identifier
   in each frame MUST NOT be greater than the identifier in any previous
   frame". So a GOAWAY identifier is a request stream identifier, no request
   already passed to the application is at or above it (those may have been
   processed), and it does not exceed an earlier one. 2^62-4, which section
   5.2 suggests for the first frame of a graceful shutdown, is one such
   identifier while no request at or above it was processed. -/
def GoawayAllowed (c : Connection) (n : Nat) : Prop :=
  RequestId n ∧ c.processedBelow ≤ n ∧ ∀ old, c.goawaySent = some old → n ≤ old

/- RFC 9114 sections 5.2, 6.2.1 and 7.2.6: GOAWAY goes on the server's
   control stream, after the SETTINGS frame that the control stream opened
   with. Before that stream exists there is nowhere to send it. -/
def sendGoaway (c : Connection) (n : Nat) : Connection × List Output :=
  match c.controlStream with
  | some control => ({ c with goawaySent := some n }, [.send control (.goaway n)])
  | none => (c, [])

/- RFC 9114 section 5.2: the default identifier is the lowest one above every
   request passed to the application, so in-flight requests not yet passed on
   are rejected. "If a client has consumed all available bidirectional stream
   IDs with requests, the server need not send a GOAWAY frame", and a later
   shutdown keeps the identifier already sent. -/
def shutdown (c : Connection) : Connection × List Output :=
  let n := (c.processedBelow + 3) / 4 * 4
  if c.goawaySent = none ∧ GoawayAllowed c n then sendGoaway c n else (c, [])

/- The stream an event names, if any. -/
def eventStream : Event → Option Nat
  | .prefix id _ | .frame id _ _ | .instruction id _ | .malformedFrame id
  | .malformedQpack id | .finish id | .reset id _ | .stopSending id _
  | .transportClosed id
  | .answer id _ _ | .read id _ | .writable id _ | .write id _
  | .finishResponse id | .reject id | .stopReading id | .expire id | .sent id _
  | .acknowledged id _ => some id
  | _ => none

/- RFC 9114 sections 4 through 8: exhaustive connection transition function.
   Closed connections have no transitions. Start represents the initial
   request to QUIC to create control; the environment supplies Opened.
   7.2.4.2: "Endpoints MUST NOT require any data to be received from the peer
   prior to sending the SETTINGS frame"; start and the local opened depend on
   nothing the peer sends. -/
def step (limits : Limits) (c : Connection) (event : Event) :
    Option (Connection × List Output) :=
  if c.state = .closed then none else some (
    match event with
    | .start => if c.openControl then
        ({ c with openControl := false, openingControl := true }, [.openControl])
      else (c, [])
    | .opened id isLocal => opened limits c id isLocal
    | .connectionClosed => fail c .noError
    | .tick now => ({ c with now := max c.now now }, [])
    | .shutdown => shutdown c
    | event => match eventStream event with
      | none => (c, [])
      | some id => match c.streams id with
        | none => (c, [])
        | some s => streamEvent limits c id s event)

/- RFC 9114 section 4.1.2: the outputs of a stream error of type
   H3_MESSAGE_ERROR preceded by a response "indicating the error prior to
   closing or resetting the stream". `clean` closes the send half with FIN
   after the response; otherwise it is reset. The receive half, if open, is
   stopped with H3_MESSAGE_ERROR either way. -/
def errorResponseOutputs (id : Nat) (r : Request) (receiveOpen : Bool) (fs : List Field)
    (body : Bytes) (clean : Bool) : List Output :=
  responseOutputs id fs body ++ (if clean then [.finish id] else [.reset id .messageError]) ++
    (if receiveOpen = true ∧ r.state ≠ .finished then [.stop id .messageError] else []) ++
    [.resetEvent id .messageError]

/- RFC 9114 sections 4 through 8: the permitted behaviors. Every `step`
   result is permitted; so are the RFC's other choices:
   - errorResponse (4.1.2): before a response has begun, a malformed request
     may get an error response before the stream error.
   - otherStatus (RFC 9110 5.4): an oversized header section may get any
     fitting 4xx response, not only 431.
   - finishAfterPeerReset (4.1.1): after a peer RESET_STREAM on a request
     already passed on, the server may keep its response going.
   - settings (7.2.4, 7.2.4.1): the first SETTINGS may hold any permitted
     content, for example several grease settings or no field limit.
   - goaway (5.2): a shutdown may send any permitted GOAWAY identifier, for
     example 2^62-4 first and a lower one later.
   - streamAsConnection (8): "An endpoint MAY choose to treat a stream error
     as a connection error under certain circumstances, closing the entire
     connection in response to a condition on a single stream".
   - abortUnknown (6.2): an unknown stream type may have its reading aborted
     instead of its data discarded.
   - duplicateSettings (7.2.4): duplicate setting identifiers may be
     accepted instead of treated as H3_SETTINGS_ERROR.
   - repairLength (RFC 9110 8.6): a Content-Length that repeats one decimal
     value may be replaced by that value instead of rejected.
   - excessiveLoad (10.5): suspicious peer activity may close the
     connection with H3_EXCESSIVE_LOAD.
   After-states are those of `step` except where the choice changes them. -/

/- RFC 9114 sections 4.1.1, 4.1.2 and 8.1; RFC 9204 section 7.4: the codes
   of the stream errors the server itself detects. H3_REQUEST_REJECTED and
   H3_REQUEST_CANCELLED cancel a request; they report no error condition. -/
def StreamErrorCode (e : Error) : Prop :=
  e ∈ [.messageError, .requestIncomplete, .qpackDecompression, .internal]

/- RFC 9114 sections 6.2 and 8.1: "If reading is aborted, the recipient
   SHOULD use the H3_STREAM_CREATION_ERROR error code or a reserved error
   code"; reserved codes are "of the format 0x1f * N + 0x21". -/
def AbortCode (e : Error) : Prop :=
  e = .streamCreation ∨ ∃ n, e = .unknown n ∧ Grease n

/- RFC 9114 sections 6.2 and 10.5: the peer activity an endpoint may judge
   suspicious. Anything the peer does on a stream it opened or a frame,
   instruction or termination it sends, except on a stream of unknown type:
   6.2, "The recipient MUST NOT consider unknown stream types to be a
   connection error of any kind". -/
def Suspicious (c : Connection) : Event → Prop
  | .opened _ isLocal => isLocal = false
  | .frame j _ _ | .instruction j _ | .malformedFrame j | .malformedQpack j | .finish j
  | .reset j _ | .stopSending j _ => ∃ s, c.streams j = some s ∧ s.kind ≠ .ignore
  | _ => False

inductive Step (limits : Limits) (before : Connection) (event : Event) :
    Connection → List Output → Prop
  | rule {after : Connection} {outputs : List Output} :
      step limits before event = some (after, outputs) → Step limits before event after outputs
  | errorResponse {id : Nat} {s : Stream} {receiveOpen : Bool} {status : Nat}
      {fs : List Field} {body : Bytes} (clean : Bool) :
      before.streams id = some s → s.kind = .request → s.request.answered = false →
      step limits before event =
        some (cancelWith before id s receiveOpen .messageError .messageError) →
      ErrorResponse s.request status fs body →
      Step limits before event (cancelWith before id s receiveOpen .messageError .messageError).1
        (errorResponseOutputs id s.request receiveOpen fs body clean)
  | otherStatus {id : Nat} {s : Stream} {status : Nat} {fs : List Field} {body : Bytes} :
      before.streams id = some s →
      step limits before event = some (respondEarly before id s (statusLine 431) []) →
      ErrorResponse s.request status fs body →
      Step limits before event (respondEarly before id s fs body).1
        (respondEarly before id s fs body).2
  | finishAfterPeerReset {id : Nat} {s : Stream} {e : Error} :
      event = .reset id e → before.state = .open → before.streams id = some s →
      s.kind = .request → s.request.state ≠ .resetting → s.request.stopped = false →
      s.request.delivered = true → s.request.response ≠ .finished →
      Step limits before event (keepResponding before id s e).1 (keepResponding before id s e).2
  | settings {id : Nat} {after : Connection} {ss : List Setting} :
      step limits before event = some (after,
        [.streamType id 0, .send id (.settings (defaultSettings limits.fields))]) →
      LocalSettings limits.fields ss →
      Step limits before event after [.streamType id 0, .send id (.settings ss)]
  | goaway {n : Nat} :
      event = .shutdown → before.state = .open → GoawayAllowed before n →
      Step limits before event (sendGoaway before n).1 (sendGoaway before n).2
  | streamAsConnection {id : Nat} {s : Stream} {receiveOpen : Bool} {e : Error} :
      before.state = .open → eventStream event = some id →
      step limits before event = some (cancelWith before id s receiveOpen e e) →
      StreamErrorCode e →
      Step limits before event (fail before e).1 (fail before e).2
  | abortUnknown {id kind : Nat} {s : Stream} {after : Connection} {code : Error} :
      event = .prefix id kind → before.streams id = some s → s.kind = .prefix →
      step limits before event = some (after, []) →
      after.streams id = some { s with kind := .ignore } → AbortCode code →
      Step limits before event after [.stop id code]
  | duplicateSettings {id payloadLength : Nat} {ss : List Setting} {s : Stream}
      {limit : Option Nat} :
      event = .frame id payloadLength (.settings ss) → before.state = .open →
      before.streams id = some s → s.kind = .control → s.settings = false →
      step limits before event = some (fail before .settingsError) →
      (∀ x ∈ ss, VarInt x.id ∧ VarInt x.value ∧ x.id ∉ [2, 3, 4, 5]) →
      ((limit = none ∧ ∀ x ∈ ss, x.id ≠ 6) ∨ ∃ x ∈ ss, x.id = 6 ∧ limit = some x.value) →
      Step limits before event
        { put before id (some { s with settings := true }) with peerFields := limit } []
  | repairLength {id payloadLength n : Nat} {block : Section} {raw : List Field} {s : Stream}
      {after : Connection} {outputs : List Output} :
      event = .frame id payloadLength (.headers block) →
      before.streams id = some s → s.kind = .request → s.request.state = .headers →
      ¬ TooLarge block → decode block = .ok raw → RepeatedLength (normalize raw) n →
      step limits before (.frame id payloadLength (.headers (encode (replaceLength raw n)))) =
        some (after, outputs) →
      Step limits before event after outputs
  | excessiveLoad :
      before.state = .open → Suspicious before event →
      Step limits before event (fail before .excessiveLoad).1 (fail before .excessiveLoad).2

/- RFC 9114 sections 5.3 and 5.4: runs are infinite observations, padded
   by constant states after termination, without adding closed-state steps. -/
structure Run (limits : Limits) where
  state : Nat → Connection
  event : Nat → Event
  outputs : Nat → List Output
  initial : state 0 = {}
  live : ∀ n, (state n).state = .open →
    Step limits (state n) (event n) (state (n + 1)) (outputs n)
  closed : ∀ n, (state n).state = .closed →
    state (n + 1) = state n ∧ outputs n = []

/- RFC 9114 sections 4.1 and 5: eventuality includes the current observation. -/
def Eventually (start : Nat) (p : Nat → Prop) : Prop := ∃ n, start ≤ n ∧ p n

/- RFC 9114 sections 4.1.1 and 6: scheduler fairness means that an action
   continuously enabled from any point is eventually taken. It does not
   assert that network delivery, application response or time passage occurs. -/
def WeakFair (enabled taken : Nat → Prop) : Prop :=
  ∀ start, (∀ n, start ≤ n → enabled n) → Eventually start taken

/- RFC 9114 sections 4.1.1 and 5.3: a request obligation ends with a final
   response, stream error/closure, or connection termination. -/
def Settled (c : Connection) (id : Nat) : Prop :=
  c.state = .closed ∨ c.streams id = none ∨
  ∃ s, c.streams id = some s ∧
    (s.request.answered = true ∨ s.request.state = .resetting)

/- RFC 9114 section 4.1.1: timer cancellation is local policy. Fair time
   diverges while the connection stays open (a closed run is frozen); fair
   service eventually processes every continuously due timer.
   Application response fairness is unnecessary when a finite timeout is used. -/
def TimerFair {limits : Limits} (run : Run limits) : Prop :=
  (∀ bound, Eventually 0 fun n =>
    (run.state n).state = .closed ∨ bound ≤ (run.state n).now) ∧
  ∀ id, WeakFair
    (fun n => (run.state n).state = .open ∧ ∃ s,
      (run.state n).streams id = some s ∧ s.kind = .request ∧
      s.request.pending = true ∧ s.request.deadline ≤ (run.state n).now)
    (fun n => run.event n = .expire id)

/- RFC 9114 sections 4.1 and 4.1.1: admitted, delivered requests eventually
   receive final response headers or an error, assuming the finite-timeout policy
   and TimerFair. This is a progress obligation, not an assumption of safety. -/
def RequestProgress (limits : Limits) : Prop :=
  ∀ run : Run limits, TimerFair run → ∀ start id s,
    (run.state start).streams id = some s → s.kind = .request →
    s.request.delivered = true →
    Eventually start (fun n => Settled (run.state n) id)

/- RFC 9114 section 4.1: a response whose final headers went out and whose
   content is still being sent, with the request row satisfying P. -/
def BodyOpen (c : Connection) (id : Nat) (P : Request → Prop) : Prop :=
  c.state = .open ∧ ∃ s, c.streams id = some s ∧ s.kind = .request ∧
    s.request.answered = true ∧ s.request.response = .body ∧
    s.request.state ≠ .resetting ∧ P s.request

/- RFC 9114 section 4.1.2 and RFC 9110 sections 8.6 and 9.3.2: the response
   may carry no more content, because it may carry none at all or because its
   declared Content-Length has been sent. -/
def Complete (r : Request) : Prop :=
  r.bodyAllowed = false ∨ r.responseLength = some r.written

/- RFC 9114 section 4.1: "After sending a final response, the server MUST
   close the stream for sending." The HTTP layer closes the stream when the
   application ends the response (finishResponse); when the application ends
   it is the application's choice, and HTTP allows content of any length
   (4.1.2: "absent length permits streaming content"), so response
   completion holds only for an application that meets this contract:
   - its content on each stream is finite: some bound covers every byte it
     writes there;
   - while the response may carry more content and it holds send credit, it
     eventually writes some of that content or ends the response (finishing
     or rejecting);
   - once the response may carry no more content, it eventually ends it.
   Sending a body also needs credit, which RFC 9000 section 4 puts in the
   peer's hands; that is CreditFair below. -/
def AppFair {limits : Limits} (run : Run limits) : Prop :=
  ∀ id,
    (∃ bound, ∀ n s, (run.state n).streams id = some s → s.request.written ≤ bound) ∧
    WeakFair (fun n => BodyOpen (run.state n) id fun r => ¬ Complete r ∧ 0 < r.writeCredit)
      (fun n => (∃ bs, run.event n = .write id bs ∧ bs ≠ []) ∨
        run.event n = .finishResponse id ∨ run.event n = .reject id) ∧
    WeakFair (fun n => BodyOpen (run.state n) id Complete)
      (fun n => run.event n = .finishResponse id ∨ run.event n = .reject id)

/- RFC 9000 sections 4.1 and 4.2 (through RFC 9114 section 6): stream data
   is limited by the peer's flow-control credit. "Implementations decide
   when and how much credit to advertise" (4.2), typically from "the rate
   at which the receiving application consumes data"; no RFC obliges a peer
   whose application stops reading to raise the limit, and a sender blocked
   "for a period longer than the idle timeout" may simply see the
   connection closed (4.1). So this is an assumption about the peer
   application, not a guarantee of RFC 9000 or RFC 9114: while a response
   that may carry more content has no send credit, the peer application
   eventually reads enough for its transport to grant some (`writable`), or
   abandons the response with STOP_SENDING, or the stream or connection
   goes away (the idle timeout of RFC 9000 10.1 included). A peer
   RESET_STREAM ends only the peer's sending half, so it does not count.
   ResponseProgress holds only for peers that meet this assumption. -/
def CreditFair {limits : Limits} (run : Run limits) : Prop :=
  ∀ id, WeakFair
    (fun n => BodyOpen (run.state n) id fun r => ¬ Complete r ∧ r.writeCredit = 0)
    (fun n => (∃ more, run.event n = .writable id more ∧ 0 < more) ∨
      (∃ e, run.event n = .stopSending id e) ∨ run.event n = .transportClosed id ∨
      run.event n = .connectionClosed)

/- RFC 9114 sections 4.1, 4.1.1 and 5.3: a request eventually gets an
   entire response or an error, conditional on timer fairness, the local
   application contract and the peer-application credit assumption. -/
def ResponseProgress (limits : Limits) : Prop :=
  ∀ run : Run limits, TimerFair run → AppFair run → CreditFair run → ∀ start id s,
    (run.state start).streams id = some s → s.kind = .request →
    s.request.delivered = true → Eventually start (fun n =>
      (run.state n).state = .closed ∨ (run.state n).streams id = none ∨
      ∃ next, (run.state n).streams id = some next ∧
        (next.request.response = .finished ∨ next.request.state = .resetting))

/- RFC 9114 sections 6.2.1 and 7.2.4.2: "settings MUST be sent as soon as the
   transport is ready to send data". The environment contract: the scheduler
   takes `start` whenever it stays enabled (it needs nothing from the peer),
   and QUIC, once asked, reports a fresh server-initiated unidirectional
   stream open (RFC 9000 2.1 and 4.6; TransportValid gives the peer's
   credit the same way the peer's parameters give ours: RFC 9114 6.2 obliges
   the client to allow at least three). -/
def SettingsFair {limits : Limits} (run : Run limits) : Prop :=
  WeakFair (fun n => (run.state n).state = .open ∧ (run.state n).openControl = true)
    (fun n => run.event n = .start) ∧
  WeakFair (fun n => (run.state n).state = .open ∧ (run.state n).openingControl = true)
    (fun n => ∃ id, run.event n = .opened id true ∧ id % 4 = 3 ∧ VarInt id ∧
      (run.state n).used id = false ∧ (run.state n).streams id = none)

/- RFC 9114 sections 6.2.1 and 7.2.4.2: the control stream opens and its
   first frame, SETTINGS, is sent, unless the connection closes first. -/
def SettingsProgress (limits : Limits) : Prop :=
  ∀ run : Run limits, SettingsFair run → Eventually 0 (fun n =>
    (run.state n).state = .closed ∨
    ∃ id ss, run.outputs n = [.streamType id 0, .send id (.settings ss)])

/- RFC 9114 sections 6 and 5.3: a byte is outstanding until the transport
   acknowledges its prefix or the stream/connection is aborted or gone. -/
def Outstanding (c : Connection) (id through : Nat) : Prop :=
  c.state = .open ∧ ∃ s, c.streams id = some s ∧
    s.request.state ≠ .resetting ∧ s.request.acknowledged < through ∧ through ≤ s.request.sent

/- RFC 9114 section 6 delegates reliable ordered delivery to QUIC. The
   transport fairness assumption is weak fairness of cumulative acknowledgment
   for every continuously outstanding prefix, or termination of its transport.
   No fairness of the peer application is inferred from QUIC delivery. A peer
   RESET_STREAM ends the peer's sending half, not ours, so it does not count;
   if the server then cancels the stream, nothing is outstanding any more. -/
def TransportFair {limits : Limits} (run : Run limits) : Prop :=
  ∀ id through, WeakFair
    (fun n => Outstanding (run.state n) id through)
    (fun n => (∃ acknowledged, run.event n = .acknowledged id acknowledged ∧
        through ≤ acknowledged) ∨
      run.event n = .transportClosed id ∨ run.event n = .connectionClosed)

/- RFC 9114 sections 5.3 and 6: a sent byte eventually ceases to be
   outstanding, conditional on the transport's explicit fairness contract. -/
def DeliveryProgress (limits : Limits) : Prop :=
  ∀ run : Run limits, TransportFair run → ∀ start id through,
    Outstanding (run.state start) id through →
    Eventually start (fun n => ¬ Outstanding (run.state n) id through)

/- RFC 9114 sections 4.1 and 8: every phase/event pair succeeds or returns
   an explicit error, including events in completed and resetting phases. -/
theorem transition_total (s : State) (m : Message) :
    (∃ next, transition s m = .ok next) ∨ (∃ e, transition s m = .error e) := by
  cases s <;> cases m <;> simp [transition]

/- RFC 9114 section 4.1: content cannot precede initial headers or follow trailers. -/
theorem data_only_in_body (s next : State) (h : transition s .data = .ok next) :
    s = .body ∧ next = .body := by
  cases s <;> simp [transition] at h ⊢
  exact h.symm

/- RFC 9114 section 4.1: a second trailing section cannot be accepted. -/
theorem no_headers_after_trailers (next : State) :
    transition .trailers .headers ≠ .ok next := by simp [transition]

/- RFC 9114 sections 4.1 and 4.1.1: once the receive half is terminal,
   it accepts no further message event except cancellation. -/
theorem terminal_accepts_only_reset (s next : State) (m : Message)
    (terminal : s = .finished ∨ s = .resetting)
    (h : transition s m = .ok next) : m = .reset ∧ next = .resetting := by
  rcases terminal with rfl | rfl <;> cases m <;> simp [transition] at h ⊢ <;> exact h.symm

/- RFC 9114 section 6: updating a stream cannot change another stream. -/
theorem put_other (c : Connection) (id other : Nat) (s : Option Stream)
    (different : other ≠ id) : (put c id s).streams other = c.streams other := by
  simp [put, different]

/- RFC 9114 sections 4.1.1 and 6: the changed row is precisely the supplied row. -/
theorem put_same (c : Connection) (id : Nat) (s : Option Stream) :
    (put c id s).streams id = s := by simp [put]

/- RFC 9114 sections 4.1.1 and 5.2: resetting does not release admission. -/
theorem cancellation_retains_admission (c : Connection) (id : Nat) (s : Stream) (e : Error) :
    (cancel c id s e).1.active = c.active ∧
    ∃ kept, (cancel c id s e).1.streams id = some kept ∧
      kept.request.state = .resetting ∧ kept.request.writeCredit = 0 := by
  simp [cancel, cancelWith, put, resetRequest]

/- RFC 9114 section 4.1.1: a processed request is never rejected as unprocessed. -/
theorem processed_cancellation (r : Request) (processed : r.delivered = true) :
    Cancellation r ≠ .requestRejected := by simp [Cancellation, processed]

/- RFC 9114 sections 6.1 and 10.5: an admitted request fits both local limits. -/
theorem admission_bounds (c : Connection) (limits : Limits) (h : Admission c limits) :
    c.active + 1 ≤ limits.requests ∧ c.pending + 1 ≤ limits.pending := by
  unfold Admission at h
  omega

/- RFC 9114 section 4.1.2: declared lengths must equal all delivered DATA bytes. -/
theorem declared_body_complete (length bytes : Nat)
    (h : BodyComplete (some length) bytes) : length = bytes := by
  simpa [BodyComplete] using h

/- RFC 9114 section 7.2.4: this engine takes the MAY to refuse duplicates. -/
theorem settings_unique (ss : List Setting) (h : SettingsValid ss) :
    (ss.map Setting.id).Nodup := h.1

/- RFC 9114 sections 7.2.4 and 7.2.4.1: the engine's own SETTINGS are among
   the permitted ones. -/
theorem defaultSettings_permitted (fieldLimit : Nat) :
    LocalSettings fieldLimit (defaultSettings fieldLimit) := by
  have grease : VarInt 0x21 ∧ VarInt 0 ∧ ((0x21 = 0x01 ∧ 0 = 0) ∨ (0x21 = 0x06 ∧ 0 ≤ fieldLimit) ∨
      0x21 = 0x07 ∨ Grease 0x21) := ⟨by unfold VarInt; decide, by unfold VarInt; decide,
    Or.inr (Or.inr (Or.inr ⟨0, rfl⟩))⟩
  by_cases h : VarInt fieldLimit
  · refine ⟨by simp [defaultSettings, h], fun s hs => ?_⟩
    simp [defaultSettings, h] at hs
    rcases hs with rfl | rfl
    · exact ⟨by show 6 < 2 ^ 62; decide, h, Or.inr (Or.inl ⟨rfl, Nat.le_refl _⟩)⟩
    · exact grease
  · refine ⟨by simp [defaultSettings, h], fun s hs => ?_⟩
    simp [defaultSettings, h] at hs
    subst hs
    exact grease

/- RFC 9114 section 7.2.4: SETTINGS cannot be repeated on control. -/
theorem settings_not_repeated (c : Connection) (id : Nat) (s : Stream)
    (ss : List Setting) (h : s.settings = true) :
    (controlFrame c id s (.settings ss)).1.state = .closed := by
  simp [controlFrame, h, fail]

/- RFC 9114 section 6.2.1: even ordinary DATA cannot replace initial SETTINGS. -/
theorem missing_settings_error (c : Connection) (id : Nat) (s : Stream) (bs : Bytes)
    (h : s.settings = false) :
    Output.error .missingSettings ∈ (controlFrame c id s (.data bs)).2 := by
  simp [controlFrame, h, fail]

/- RFC 9114 sections 7.1 and 10.5: a SETTINGS frame accepted on the control
   stream without connection failure fits the buffer limit. -/
theorem accepted_settings_bounded (limits : Limits) (c : Connection) (id size : Nat)
    (s : Stream) (ss : List Setting) (kind : s.kind = .control)
    (accepted : (streamEvent limits c id s (.frame id size (.settings ss))).1.state = .open) :
    size ≤ limits.buffer := by
  by_cases within : size ≤ limits.buffer
  · exact within
  · have oversized : limits.buffer < size := by omega
    by_cases integer : VarInt size
    · simp [streamEvent, kind, integer, oversized, Buffered, fail] at accepted
    · simp [streamEvent, kind, integer, fail] at accepted

/- RFC 9114 section 4.2.2 and RFC 9110 section 5.4: an initial request header
   section too large to hold gets a 431 response, never a connection error. -/
theorem oversized_header_answered (limits : Limits) (c : Connection) (id size : Nat)
    (s : Stream) (block : Section) (kind : s.kind = .request)
    (phase : s.request.state = .headers) (running : s.request.stopped = false)
    (plain : s.request.tunnel = false) (integer : VarInt size)
    (oversize : limits.buffer < size) :
    streamEvent limits c id s (.frame id size (.headers block)) =
        respondEarly c id s (statusLine 431) [] ∧
      (respondEarly c id s (statusLine 431) []).1.state = c.state := by
  constructor
  · simp [streamEvent, requestFrame, kind, phase, running, plain, integer, oversize,
      transition, oversized]
  · simp [respondEarly, put]

/- RFC 9114 sections 7.2.1 and 10.5: no DATA frame size is itself an error. -/
theorem data_size_not_excessive (limits : Limits) (c : Connection) (id : Nat)
    (s : Stream) (bs : Bytes) (kind : s.kind = .request)
    (live : s.request.state ≠ .resetting) (running : s.request.stopped = false)
    (integer : VarInt bs.length) :
    streamEvent limits c id s (.frame id bs.length (.data bs)) =
      requestFrame limits c id s bs.length (.data bs) := by
  simp [streamEvent, kind, live, running, integer, Buffered]

/- RFC 9114 section 6.2.1; RFC 9204 section 4.2: clean FIN on any critical
   stream is a connection error, independently of the request receive phase. -/
theorem critical_stream_fin_error (c : Connection) (id : Nat) (s : Stream)
    (critical : Critical s.kind) :
    (finishRequest c id s).1.state = .closed := by
  simp [finishRequest, critical, fail]

/- RFC 9114 sections 8 and 9: unknown reset reasons behave as H3_NO_ERROR. -/
theorem unknown_reset_equivalent (limits : Limits) (c : Connection) (id code : Nat)
    (s : Stream) :
    streamEvent limits c id s (.reset id (.unknown code)) =
      streamEvent limits c id s (.reset id .noError) := by
  simp [streamEvent, peerStreamError]

/- RFC 9114 section 8: a known code in an unexpected context, such as a
   connection-level code or the H3_REQUEST_REJECTED clients must not use,
   behaves as H3_NO_ERROR on a request stream. -/
theorem unexpected_reset_equivalent (limits : Limits) (c : Connection) (id : Nat)
    (s : Stream) (e : Error)
    (unexpected : e ∈ [.settingsError, .missingSettings, .frameUnexpected, .frameError,
      .idError, .streamCreation, .closedCriticalStream, .requestRejected,
      .requestIncomplete, .versionFallback, .qpackEncoder, .qpackDecoder]) :
    streamEvent limits c id s (.reset id e) = streamEvent limits c id s (.reset id .noError) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at unexpected
  rcases unexpected with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [streamEvent, peerStreamError]

/- RFC 9114 section 6.2.1: a peer request to close the server's control
   stream closes the connection with H3_CLOSED_CRITICAL_STREAM. -/
theorem control_stop_sending_error (limits : Limits) (c : Connection) (id : Nat)
    (s : Stream) (e : Error) (kind : s.kind = .localControl) :
    streamEvent limits c id s (.stopSending id e) = fail c .closedCriticalStream := by
  simp [streamEvent, kind]

/- RFC 9114 section 5.2: accepting GOAWAY can only reduce the push cutoff. -/
theorem goaway_nonincreasing (c : Connection) (id old next : Nat) (s : Stream)
    (settings : s.settings = true) (previous : c.goaway = some old)
    (accepted : (controlFrame c id s (.goaway next)).1.state = .open) : next ≤ old := by
  simp only [controlFrame, settings, Bool.true_eq_false, false_and, ↓reduceIte] at accepted
  split at accepted
  next h => exact h.2 old previous
  next => simp [fail] at accepted

/- RFC 9114 section 7.2.7: the client's push limit cannot decrease. -/
theorem max_push_nondecreasing (c : Connection) (id old next : Nat) (s : Stream)
    (settings : s.settings = true) (previous : c.maxPush = some old)
    (accepted : (controlFrame c id s (.maxPushId next)).1.state = .open) : old ≤ next := by
  simp only [controlFrame, settings, Bool.true_eq_false, false_and, ↓reduceIte] at accepted
  split at accepted
  next h => exact h.2 old previous
  next => simp [fail] at accepted

/- RFC 9114 section 6.2.1: a duplicate control stream closes the connection. -/
theorem control_unique (c : Connection) (id : Nat) (s : Stream)
    (kind : s.kind = .prefix) (already : c.control = true) :
    (classifyPrefix c id s 0).1.state = .closed := by
  simp [classifyPrefix, kind, already, VarInt, fail]

/- RFC 9204 section 4.2: a duplicate encoder stream closes the connection. -/
theorem encoder_unique (c : Connection) (id : Nat) (s : Stream)
    (kind : s.kind = .prefix) (already : c.encoder = true) :
    (classifyPrefix c id s 2).1.state = .closed := by
  simp [classifyPrefix, kind, already, VarInt, fail]

/- RFC 9204 section 4.2: a duplicate decoder stream closes the connection. -/
theorem decoder_unique (c : Connection) (id : Nat) (s : Stream)
    (kind : s.kind = .prefix) (already : c.decoder = true) :
    (classifyPrefix c id s 3).1.state = .closed := by
  simp [classifyPrefix, kind, already, VarInt, fail]

/- RFC 9204 section 3.2.3: no encoder instruction is legal at zero maximum. -/
theorem no_encoder_instruction (i : Instruction) :
    encoderInstruction i = .error .qpackEncoder := rfl

theorem zero_capacity_is_an_encoder_instruction :
    encoderInstruction (.setCapacity 0) = .error .qpackEncoder :=
  no_encoder_instruction _

/- RFC 9204 sections 4.4.1 through 4.4.3: accepted decoder feedback has
   to be cancellation, never acknowledgment of nonexistent dynamic entries. -/
theorem decoder_only_cancellation (i : Instruction) (h : decoderInstruction i = .ok ()) :
    ∃ id, i = .streamCancel id ∧ VarInt id := by
  cases i <;> simp [decoderInstruction] at h ⊢
  exact h

/- RFC 9204 section 4.5.1: every accepted field section has zero inserts
   and a nonnegative Base, so none can block waiting for a dynamic entry. -/
theorem decoded_prefix_zero (block : Section) (fs : List Field)
    (h : decode block = .ok fs) : block.insertCount = 0 ∧ block.sign = false := by
  unfold decode at h
  split at h
  next allowed => exact allowed
  next => contradiction

/- RFC 9204 section 7.4: a field-section value too large to decode resets
   only the request stream, with QPACK_DECOMPRESSION_FAILED. -/
theorem too_large_is_stream_error (limits : Limits) (c : Connection) (id size : Nat)
    (s : Stream) (block : Section) (phase : s.request.state = .headers)
    (reading : s.request.stopped = false) (tunnel : s.request.tunnel = false)
    (fits : size ≤ limits.buffer) (large : TooLarge block) :
    requestFrame limits c id s size (.headers block) = cancel c id s .qpackDecompression := by
  simp [requestFrame, phase, reading, tunnel, transition, large, Nat.not_lt.mpr fits]

/- RFC 9204 section 7.4: an undecodable QPACK representation on a live
   request stream resets only that stream. -/
theorem malformed_qpack_stream_error (limits : Limits) (c : Connection) (id : Nat)
    (s : Stream) (kind : s.kind = .request) (live : s.request.state ≠ .resetting)
    (reading : s.request.stopped = false) :
    streamEvent limits c id s (.malformedQpack id) = cancel c id s .qpackDecompression := by
  simp [streamEvent, kind, live, reading]

/- RFC 9204 sections 2.2.3 and 4.5: dynamic references cannot be decoded. -/
theorem dynamic_index_rejected (index : Nat) :
    decodeLine (.indexed false index) = .error .qpackDecompression := rfl

/- RFC 9204 section 4.5.6: literal emission preserves both field octet strings. -/
theorem literal_roundtrip (fs : List Field) : decode (encode fs) = .ok fs := by
  unfold decode encode
  rw [ite_eq_left (by simp)]
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.map_cons, List.mapM_cons]
    change Except.map (List.cons f) (List.mapM decodeLine
      (List.map (fun f => FieldLine.literal f.name f.value true) fs)) = .ok (f :: fs)
    rw [ih]
    rfl

/- RFC 9114 section 6: no emitted DATA can spend more than available credit. -/
theorem write_respects_credit (c : Connection) (id : Nat) (s : Stream) (bs : Bytes)
    (sent : Output.send id (.data bs) ∈ (write c id s bs).2) :
    bs.length ≤ s.request.writeCredit := by
  by_cases h : bs.length ≤ s.request.writeCredit
  · exact h
  apply False.elim
  have invalid : ¬ (s.request.answered = true ∧ s.request.response = .body ∧
      bs.length ≤ s.request.writeCredit ∧ (bs = [] ∨ s.request.bodyAllowed = true) ∧
      (∀ length, s.request.responseLength = some length →
        s.request.written + bs.length ≤ length)) := fun allowed => h allowed.2.2.1
  by_cases resetting : s.request.state = .resetting
  · simp [write, resetting] at sent
  · simp only [write, resetting, invalid, ↓reduceIte, cancel, cancelWith, abortOutputs] at sent
    split at sent <;> split at sent <;> simp at sent

/- RFC 9114 sections 4.1 and 6: a successful write conserves body credit. -/
theorem write_credit_conserved (c : Connection) (id : Nat) (s : Stream) (bs : Bytes)
    (live : s.request.state ≠ .resetting) (answered : s.request.answered = true)
    (phase : s.request.response = .body) (credit : bs.length ≤ s.request.writeCredit)
    (body : bs = [] ∨ s.request.bodyAllowed = true)
    (length : ∀ n, s.request.responseLength = some n → s.request.written + bs.length ≤ n) :
    ∃ next, (write c id s bs).1.streams id = some next ∧
      next.request.writeCredit + bs.length = s.request.writeCredit ∧
      next.request.written = s.request.written + bs.length := by
  have permitted : s.request.answered = true ∧ s.request.response = .body ∧
      bs.length ≤ s.request.writeCredit ∧ (bs = [] ∨ s.request.bodyAllowed = true) ∧
      (∀ n, s.request.responseLength = some n → s.request.written + bs.length ≤ n) :=
    ⟨answered, phase, credit, body, length⟩
  dsimp only [write]
  rw [ite_eq_right live, ite_eq_left permitted]
  simp [put, Nat.sub_add_cancel credit]

theorem deliveredData_append (xs ys : List Output) :
    deliveredData (xs ++ ys) = deliveredData xs ++ deliveredData ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [deliveredData, ih]

/- RFC 9114 sections 4.1 and 6: draining loses and reorders no content.
   What it delivers, followed by what it still holds, is what it was given. -/
theorem drain_preserves (id credit : Nat) (q : List Inbound) :
    deliveredData (drain id credit q).2.2 ++ inboxData (drain id credit q).2.1 =
      inboxData q := by
  induction q generalizing credit with
  | nil => rfl
  | cons x rest ih =>
    cases x with
    | data bs =>
      by_cases fits : bs.length ≤ credit
      · by_cases empty : bs = []
        · subst empty
          simpa [drain, inboxData, deliveredData] using ih (credit - 0)
        · have := ih (credit - bs.length)
          simp [drain, fits, empty, inboxData, deliveredData, this]
      · by_cases zero : credit = 0
        · subst zero
          simp [drain, fits, inboxData, deliveredData]
        · simp [drain, fits, zero, inboxData, deliveredData, ← List.append_assoc]
    | trailers fs => simpa [drain, inboxData, deliveredData] using ih credit
    | finish => simpa [drain, inboxData, deliveredData] using ih credit

/- RFC 9114 section 4.1: delivered content spends exactly its read credit. -/
theorem drain_credit (id credit : Nat) (q : List Inbound) :
    (deliveredData (drain id credit q).2.2).length + (drain id credit q).1 = credit := by
  induction q generalizing credit with
  | nil => simp [drain, deliveredData]
  | cons x rest ih =>
    cases x with
    | data bs =>
      by_cases fits : bs.length ≤ credit
      · have := ih (credit - bs.length)
        by_cases empty : bs = []
        · subst empty
          simpa [drain, deliveredData] using this
        · simp [drain, fits, empty, deliveredData]
          omega
      · by_cases zero : credit = 0
        · subst zero
          simp [drain, fits, deliveredData]
        · simp [drain, fits, zero, deliveredData]
          omega
    | trailers fs => simpa [drain, deliveredData] using ih credit
    | finish => simpa [drain, deliveredData] using ih credit

/- RFC 9114 sections 4.1 and 6: a DATA frame on a live request either is
   rejected as malformed or is wholly accounted for: delivered now or held. -/
theorem data_never_lost (limits : Limits) (c : Connection) (id : Nat)
    (s : Stream) (bs : Bytes) (size : Nat) (phase : s.request.state = .body)
    (running : s.request.stopped = false)
    (within : s.request.tunnel = true ∨
      ∀ n, s.request.contentLength = some n → s.request.received + bs.length ≤ n) :
    ∃ next, (requestFrame limits c id s size (.data bs)).1.streams id = some next ∧
      deliveredData (requestFrame limits c id s size (.data bs)).2 ++ inboxData next.request.inbox =
        inboxData s.request.inbox ++ bs ∧
      next.request.received = s.request.received + bs.length := by
  have fine : ¬ (s.request.tunnel = false ∧ ∃ n, s.request.contentLength = some n ∧
      n < s.request.received + bs.length) := by
    rintro ⟨tunnel, n, declared, over⟩
    rcases within with t | w
    · simp [t] at tunnel
    · have := w n declared
      omega
  have keep := drain_preserves id s.request.readCredit (s.request.inbox ++ [.data bs])
  have flat : inboxData (s.request.inbox ++ [.data bs]) = inboxData s.request.inbox ++ bs := by
    clear keep fine within
    induction s.request.inbox with
    | nil => simp [inboxData]
    | cons x rest ih => cases x <;> simp [inboxData, ih]
  let held := drain id s.request.readCredit (s.request.inbox ++ [.data bs])
  have result : requestFrame limits c id s size (.data bs) =
      (put c id (some { s with request := { s.request with
        state := .body
        received := s.request.received + bs.length
        readCredit := held.1
        inbox := held.2.1 } }), held.2.2) := by
    simp only [requestFrame, phase, running, transition]
    simp [fine, held]
  rw [result]
  refine ⟨{ s with request := { s.request with
      state := .body
      received := s.request.received + bs.length
      readCredit := held.1
      inbox := held.2.1 } }, by simp [put], ?_, rfl⟩
  rw [← flat, ← keep]

/- RFC 9114 section 4.1.2: DATA past the declared Content-Length is a stream
   error of type H3_MESSAGE_ERROR before any of it reaches the application. -/
theorem data_overrun_rejected (limits : Limits) (c : Connection) (id n : Nat)
    (s : Stream) (bs : Bytes) (size : Nat) (phase : s.request.state = .body)
    (running : s.request.stopped = false)
    (tunnel : s.request.tunnel = false) (declared : s.request.contentLength = some n)
    (over : n < s.request.received + bs.length) :
    requestFrame limits c id s size (.data bs) = cancel c id s .messageError := by
  have bad : s.request.tunnel = false ∧ ∃ m, s.request.contentLength = some m ∧
      m < s.request.received + bs.length := ⟨tunnel, n, declared, over⟩
  simp only [requestFrame, phase, running, transition]
  simp [bad]

/- RFC 9114 section 4.2.1: the application sees at most one cookie line. -/
theorem cookies_joined (fs : List Field) : (values (joinCookies fs) "cookie").length ≤ 1 := by
  dsimp only [joinCookies]
  split
  · assumption
  · simp [values, List.filter_append, List.filter_filter]

/- RFC 9114 section 4.4: a CONNECT :authority with no port is malformed. -/
theorem connect_needs_port (host : Bytes) (noColon : 58 ∉ host) : ¬ AuthorityForm host := by
  rintro ⟨h, port, split, _, _, _, _⟩
  apply noColon
  rw [split]
  simp

/- RFC 3986 sections 2.1 to 2.3: every character of a run is unreserved, a
   sub-delim, admitted by `extra`, or part of a percent-encoding. -/
theorem uriChars_mem (extra : UInt8 → Bool) : (bs : Bytes) → uriChars extra bs = true →
    ∀ b ∈ bs, isUnreserved b = true ∨ isSubDelim b = true ∨ extra b = true ∨ b = 37 ∨
      isHex b = true
  | [], _ => by simp
  | b :: rest, h => by
    by_cases pct : b = 37
    · match rest, h with
      | h1 :: h2 :: rest', h =>
        simp only [uriChars, pct, ↓reduceIte, Bool.and_eq_true] at h
        have ih := uriChars_mem extra rest' h.2
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | hx
        · exact Or.inr (Or.inr (Or.inr (Or.inl pct)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h.1.1)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h.1.2)))
        · exact ih x hx
      | [], h => simp [uriChars, pct] at h
      | [_], h => simp [uriChars, pct] at h
    · unfold uriChars at h
      simp only [pct, ↓reduceIte] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      have ih := uriChars_mem extra rest h.2
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · rcases h.1 with (u | d) | e
        · exact Or.inl u
        · exact Or.inr (Or.inl d)
        · exact Or.inr (Or.inr (Or.inl e))
      · exact ih x hx

/- RFC 3986 sections 2.1 to 3.4: the characters a path or query may hold are
   all visible ASCII, so SP (0x20), DEL and obs-text (0x80 to 0xff) are not. -/
theorem query_char_visible (b : UInt8) :
    (isUnreserved b = true ∨ isSubDelim b = true ∨ queryExtra b = true ∨ b = 37 ∨
      isHex b = true) → 32 < b.toNat ∧ b.toNat < 127 := by
  revert b; decide +kernel

/- RFC 9114 section 4.3.1: a :path value with SP or a byte outside visible
   ASCII is not path-absolute with an optional query, so a request carrying
   it (for example ":path: /a b") is malformed. -/
theorem path_visible (p : Bytes) (h : PathAbsoluteQuery p) :
    ∀ b ∈ p, 32 < b.toNat ∧ b.toNat < 127 := by
  obtain ⟨path, query, rfl, ⟨_, _, chars⟩, tail⟩ := h
  intro b mem
  rcases List.mem_append.mp mem with inPath | inQuery
  · apply query_char_visible
    rcases uriChars_mem _ _ chars b inPath with u | s | e | p | x
    · exact Or.inl u
    · exact Or.inr (Or.inl s)
    · exact Or.inr (Or.inr (Or.inl (by simp [queryExtra, e])))
    · exact Or.inr (Or.inr (Or.inr (Or.inl p)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr x)))
  · rcases tail with rfl | ⟨q, rfl, chars⟩
    · cases inQuery
    · simp only [List.mem_cons] at inQuery
      rcases inQuery with rfl | inQ
      · decide
      · exact query_char_visible b (uriChars_mem _ _ chars b inQ)

/- RFC 3986 section 3.1: a scheme starts with a letter, so ":scheme: 1x" is
   malformed. -/
theorem scheme_starts_alpha (b : UInt8) (rest : Bytes) (h : Scheme (b :: rest)) :
    isAlpha b = true := by
  obtain ⟨b', rest', eq, alpha, _⟩ := h
  cases eq
  exact alpha

/- RFC 9114 section 5.2: requests at or above a GOAWAY identifier the server
   sent are never passed to the application. -/
theorem goaway_unprocessed (limits : Limits) (c : Connection) (id size g : Nat) (s : Stream)
    (block : Section) (fs : List Field) (sent : c.goawaySent = some g) (above : g ≤ id)
    (phase : s.request.state = .headers) :
    Output.request id fs ∉ (requestFrame limits c id s size (.headers block)).2 := by
  have rejected : ∃ g, c.goawaySent = some g ∧ g ≤ id := ⟨g, sent, above⟩
  simp only [requestFrame, oversized, phase, transition]
  (repeat' split) <;> simp_all [cancel, cancelWith, abortOutputs, fail, respondEarly,
    responseOutputs]

/- RFC 9114 section 5.2: the GOAWAY the engine sends on shutdown carries a
   permitted identifier. -/
theorem shutdown_permitted (c : Connection) (control n : Nat)
    (h : Output.send control (.goaway n) ∈ (shutdown c).2) : GoawayAllowed c n := by
  unfold shutdown sendGoaway at h
  dsimp only at h
  split at h
  · rename_i allowed
    split at h
    · simp only [List.mem_singleton, Output.send.injEq, Frame.goaway.injEq] at h
      rw [h.2]; exact allowed.2
    · simp at h
  · simp at h

/- RFC 9114 sections 5.3 and 5.4: the only stuck states are closed connections. -/
theorem stopped_exactly_closed (limits : Limits) (c : Connection) (e : Event) :
    step limits c e = none ↔ c.state = .closed := by
  unfold step
  split <;> simp_all

/- RFC 9114 sections 4 through 8: the deterministic engine is permitted. -/
theorem step_permitted (limits : Limits) (c a : Connection) (e : Event) (o : List Output)
    (h : step limits c e = some (a, o)) : Step limits c e a o := Step.rule h

/- RFC 9114 sections 4 through 8: every open connection handles every event
   with a fully specified next state and list of sends/deliveries or errors. -/
theorem open_total (limits : Limits) (c : Connection) (e : Event)
    (opened : c.state = .open) : ∃ after outputs, Step limits c e after outputs := by
  have notClosed : c.state ≠ .closed := by simp [opened]
  cases hs : step limits c e with
  | none => simp [step, notClosed] at hs
  | some r => exact ⟨r.1, r.2, Step.rule (by simp [hs])⟩

/- RFC 9114 sections 5.3 and 5.4: a closed connection permits no step. -/
theorem closed_no_step (limits : Limits) (c a : Connection) (e : Event) (o : List Output)
    (closed : c.state = .closed) : ¬ Step limits c e a o := by
  intro h
  cases h with
  | rule h => simp [step, closed] at h
  | errorResponse _ _ _ _ h _ => simp [step, closed] at h
  | otherStatus _ h _ => simp [step, closed] at h
  | finishAfterPeerReset _ opened => simp [closed] at opened
  | settings h _ => simp [step, closed] at h
  | goaway _ opened _ => simp [closed] at opened
  | streamAsConnection opened _ _ _ => simp [closed] at opened
  | abortUnknown _ _ _ h _ _ => simp [step, closed] at h
  | duplicateSettings _ opened => simp [closed] at opened
  | repairLength _ _ _ _ _ _ _ h => simp [step, closed] at h
  | excessiveLoad opened _ => simp [closed] at opened

/- RFC 9114 section 5.2: a GOAWAY changes only what was sent. -/
theorem sendGoaway_fields (c : Connection) (n : Nat) :
    (sendGoaway c n).1.streams = c.streams ∧ (sendGoaway c n).1.state = c.state ∧
    (sendGoaway c n).1.openControl = c.openControl ∧
    (sendGoaway c n).1.openingControl = c.openingControl ∧ (sendGoaway c n).1.now = c.now := by
  unfold sendGoaway; split <;> simp

theorem shutdown_fields (c : Connection) :
    (shutdown c).1.streams = c.streams ∧ (shutdown c).1.state = c.state ∧
    (shutdown c).1.openControl = c.openControl ∧
    (shutdown c).1.openingControl = c.openingControl ∧ (shutdown c).1.now = c.now := by
  unfold shutdown; dsimp only; split
  · exact sendGoaway_fields _ _
  · simp

/- The choice in respondEarly is only in what it sends. -/
theorem respondEarly_state (c : Connection) (id : Nat) (s : Stream) (fs fs' : List Field)
    (body body' : Bytes) : (respondEarly c id s fs body).1 = (respondEarly c id s fs' body').1 :=
  rfl

/- Every permitted after-state is the engine's, except after a peer reset
   that the server answers by finishing its response, after a shutdown
   that sends another permitted GOAWAY identifier, after a connection error
   the engine would not have raised, after accepting duplicate settings,
   and after a repaired Content-Length (the engine's state for the repaired
   header section). -/
theorem step_after (limits : Limits) (c a : Connection) (e : Event) (o : List Output)
    (h : Step limits c e a o) :
    (∃ o', step limits c e = some (a, o')) ∨
    (∃ id s e', e = .reset id e' ∧ c.state = .open ∧ c.streams id = some s ∧
      s.kind = .request ∧ s.request.state ≠ .resetting ∧ s.request.stopped = false ∧
      a = (keepResponding c id s e').1) ∨
    (∃ n, e = .shutdown ∧ c.state = .open ∧ a = (sendGoaway c n).1) ∨
    (∃ x, e ≠ .start ∧ (∀ j, e ≠ .opened j true) ∧ c.state = .open ∧ a = (fail c x).1) ∨
    (∃ id len ss s limit, e = .frame id len (.settings ss) ∧ c.state = .open ∧
      c.streams id = some s ∧ s.kind = .control ∧
      a = { put c id (some { s with settings := true }) with peerFields := limit }) ∨
    ∃ id len block block' o', e = .frame id len (.headers block) ∧
      step limits c (.frame id len (.headers block')) = some (a, o') := by
  cases h with
  | rule h => exact Or.inl ⟨_, h⟩
  | errorResponse _ _ _ _ h _ => exact Or.inl ⟨_, h⟩
  | @otherStatus id s _ fs body _ h _ =>
    exact Or.inl ⟨(respondEarly c id s (statusLine 431) []).2, by rw [h]; rfl⟩
  | finishAfterPeerReset ev opened found kind live running _ _ =>
    exact Or.inr (Or.inl ⟨_, _, _, ev, opened, found, kind, live, running, rfl⟩)
  | settings h _ => exact Or.inl ⟨_, h⟩
  | goaway ev opened _ => exact Or.inr (Or.inr (Or.inl ⟨_, ev, opened, rfl⟩))
  | streamAsConnection opened named _ _ =>
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨_, ?_, ?_, opened, rfl⟩)))
    · rintro rfl; simp [eventStream] at named
    · rintro j rfl; simp [eventStream] at named
  | abortUnknown _ _ _ h _ _ => exact Or.inl ⟨_, h⟩
  | duplicateSettings ev opened found kind _ _ _ _ =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, ev, opened, found, kind, rfl⟩))))
  | repairLength ev _ _ _ _ _ _ h =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, ev, h⟩))))
  | excessiveLoad opened susp =>
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨_, ?_, ?_, opened, rfl⟩)))
    · rintro rfl; simp [Suspicious] at susp
    · rintro j rfl; simp [Suspicious] at susp

/- Fields that only start, opened and tick change. -/
def Same (c a : Connection) : Prop :=
  a.openControl = c.openControl ∧ a.openingControl = c.openingControl ∧ a.now = c.now

/- Every other stream row is untouched. -/
def Local (c a : Connection) (id : Nat) : Prop :=
  ∀ other, other ≠ id → a.streams other = c.streams other

/- RFC 9114 sections 4.1 and 4.1.1: how a request row may change in one step.
   Kind and deadline stay; cancellation is final; otherwise the exchange
   keeps its phase, the response finishes, or a final response begins. -/
def RowNext (s s' : Stream) : Prop :=
  s'.kind = s.kind ∧ s'.request.deadline = s.request.deadline ∧
  (s'.request.state = .resetting ∨
   (s.request.state ≠ .resetting ∧ s'.request.answered = s.request.answered ∧
     s'.request.pending = s.request.pending ∧ s'.request.response = s.request.response) ∨
   (s.request.state ≠ .resetting ∧ s'.request.answered = s.request.answered ∧
     s'.request.pending = s.request.pending ∧ s'.request.response = .finished) ∨
   (s.request.state ≠ .resetting ∧ s'.request.answered = true ∧ s'.request.pending = false ∧
     (s'.request.response = .body ∨ s'.request.response = .finished)))

/- The row a step leaves at a stream that had row s. -/
def RowStep (s : Stream) (slot : Option Stream) : Prop :=
  slot = none ∨ ∃ s', slot = some s' ∧
    (s.kind = .request → RowNext s s') ∧ (s.kind ≠ .request → s'.kind ≠ .request)

theorem rowNext_same (s s' : Stream) (kind : s'.kind = s.kind)
    (deadline : s'.request.deadline = s.request.deadline)
    (state : s'.request.state = s.request.state) (answered : s'.request.answered = s.request.answered)
    (pending : s'.request.pending = s.request.pending)
    (response : s'.request.response = s.request.response) : RowNext s s' := by
  refine ⟨kind, deadline, ?_⟩
  by_cases h : s.request.state = .resetting
  · exact Or.inl (state.trans h)
  · exact Or.inr (Or.inl ⟨h, answered, pending, response⟩)

theorem rowStep_self (s : Stream) : RowStep s (some s) :=
  Or.inr ⟨s, rfl, fun _ => rowNext_same s s rfl rfl rfl rfl rfl rfl, fun h => h⟩

theorem same_put (c : Connection) (id : Nat) (x : Option Stream) : Same c (put c id x) := by
  simp [Same, put]

theorem local_put (c : Connection) (id : Nat) (x : Option Stream) : Local c (put c id x) id := by
  intro other h
  simp [put, h]

/- What one stream event may do: only start, opened and tick fields change
   elsewhere, other rows stay, and this row moves as RowStep allows. -/
def Facts (c : Connection) (id : Nat) (s : Stream) (a : Connection) : Prop :=
  Same c a ∧ Local c a id ∧ (a.state = .closed ∨ RowStep s (a.streams id))

theorem facts_fail (c : Connection) (id : Nat) (s : Stream) (e : Error) :
    Facts c id s (fail c e).1 :=
  ⟨by simp [Same, fail], fun _ _ => by simp [fail], Or.inl (by simp [fail])⟩

theorem facts_rows (c a : Connection) (id : Nat) (s : Stream) (rows : a.streams = c.streams)
    (same : Same c a) (found : c.streams id = some s) : Facts c id s a :=
  ⟨same, fun other _ => by rw [rows], Or.inr (by rw [rows, found]; exact rowStep_self s)⟩

theorem facts_self (c : Connection) (id : Nat) (s : Stream) (found : c.streams id = some s) :
    Facts c id s c :=
  facts_rows c c id s rfl ⟨rfl, rfl, rfl⟩ found

theorem facts_of (c a : Connection) (id : Nat) (s s' : Stream)
    (rows : a.streams = (put c id (some s')).streams) (same : Same c a)
    (next : s.kind = .request → RowNext s s') (kind : s'.kind = s.kind) : Facts c id s a := by
  refine ⟨same, fun other h => by rw [rows]; simp [put, h], Or.inr (Or.inr ⟨s', ?_, next, ?_⟩)⟩
  · rw [rows]; simp [put]
  · intro h; rw [kind]; exact h

theorem facts_of_kind (c a : Connection) (id : Nat) (s s' : Stream)
    (rows : a.streams = (put c id (some s')).streams) (same : Same c a)
    (before : s.kind ≠ .request) (after : s'.kind ≠ .request) : Facts c id s a :=
  ⟨same, fun other h => by rw [rows]; simp [put, h],
    Or.inr (Or.inr ⟨s', by rw [rows]; simp [put], fun h => absurd h before, fun _ => after⟩)⟩

theorem facts_none (c a : Connection) (id : Nat) (s : Stream)
    (rows : a.streams = (put c id none).streams) (same : Same c a) : Facts c id s a := by
  refine ⟨same, fun other h => by rw [rows]; simp [put, h], Or.inr (Or.inl ?_)⟩
  rw [rows]; simp [put]

theorem facts_cancelWith (c : Connection) (id : Nat) (s : Stream) (receiveOpen : Bool)
    (wire app : Error) : Facts c id s (cancelWith c id s receiveOpen wire app).1 :=
  facts_of _ _ _ _ { s with request := resetRequest s.request wire } rfl
    (by simp [Same, cancelWith, put]) (fun _ => ⟨rfl, rfl, Or.inl rfl⟩) rfl

theorem facts_respondEarly (c : Connection) (id : Nat) (s : Stream) (fs : List Field)
    (body : Bytes) (live : s.request.state ≠ .resetting) :
    Facts c id s (respondEarly c id s fs body).1 :=
  facts_of _ _ _ _ _ rfl (by simp [Same, respondEarly, put])
    (fun _ => ⟨rfl, rfl, Or.inr (Or.inr (Or.inr ⟨live, rfl, rfl, Or.inr rfl⟩))⟩) rfl

theorem facts_keepResponding (c : Connection) (id : Nat) (s : Stream) (e : Error)
    (live : s.request.state ≠ .resetting) : Facts c id s (keepResponding c id s e).1 :=
  facts_of _ _ _ _ _ rfl (by simp [Same, keepResponding, put])
    (fun _ => ⟨rfl, rfl, Or.inr (Or.inl ⟨live, rfl, rfl, rfl⟩)⟩) rfl

/- Closing tactic for one branch of a stream-event function. -/
macro "facts_tac" : tactic => `(tactic| first
  | exact facts_fail _ _ _ _
  | exact facts_self _ _ _ (by assumption)
  | exact facts_cancelWith _ _ _ _ _ _
  | (apply facts_respondEarly; simp_all; done)
  | (apply facts_rows _ _ _ _ rfl (by simp [Same]) (by assumption))
  | (refine facts_none _ _ _ _ rfl (by simp [Same, put]))
  | (refine facts_of _ _ _ _ _ rfl (by simp [Same, put]) ?_ rfl
     intro _
     first
       | (apply rowNext_same <;> simp_all <;> done)
       | (refine ⟨rfl, rfl, Or.inr (Or.inl ⟨?_, rfl, rfl, rfl⟩)⟩; simp_all; done)
       | (refine ⟨rfl, rfl, Or.inr (Or.inr (Or.inl ⟨?_, rfl, rfl, rfl⟩))⟩; simp_all; done)
       | (refine ⟨rfl, rfl, Or.inr (Or.inr (Or.inr ⟨?_, rfl, rfl, Or.inl rfl⟩))⟩; simp_all; done)))

theorem facts_controlFrame (c : Connection) (id : Nat) (s : Stream) (f : Frame)
    (found : c.streams id = some s) (kind : s.kind = .control) :
    Facts c id s (controlFrame c id s f).1 := by
  cases f <;> simp only [controlFrame] <;> (repeat' split) <;> first
    | facts_tac
    | exact facts_of _ _ _ _ _ rfl (by simp [Same, put]) (fun h => by simp [kind] at h) rfl

theorem facts_requestFrame (limits : Limits) (c : Connection) (id : Nat) (s : Stream)
    (size : Nat) (f : Frame) (found : c.streams id = some s) :
    Facts c id s (requestFrame limits c id s size f).1 := by
  cases f <;> simp only [requestFrame, oversized] <;> (repeat' split) <;> facts_tac

theorem facts_answer (limits : Limits) (c : Connection) (id : Nat) (s : Stream)
    (status : Nat) (fs : List Field) (found : c.streams id = some s) :
    Facts c id s (answer limits c id s status fs).1 := by
  simp only [answer]; (repeat' split) <;> facts_tac

theorem facts_write (c : Connection) (id : Nat) (s : Stream) (bs : Bytes)
    (found : c.streams id = some s) : Facts c id s (write c id s bs).1 := by
  simp only [write]; (repeat' split) <;> facts_tac

theorem facts_finishRequest (c : Connection) (id : Nat) (s : Stream)
    (found : c.streams id = some s) : Facts c id s (finishRequest c id s).1 := by
  simp only [finishRequest]; (repeat' split) <;> facts_tac

theorem facts_finishResponse (c : Connection) (id : Nat) (s : Stream)
    (found : c.streams id = some s) : Facts c id s (finishResponse c id s).1 := by
  simp only [finishResponse]; (repeat' split) <;> facts_tac

theorem facts_classifyPrefix (c : Connection) (id : Nat) (s : Stream) (kind : Nat) :
    Facts c id s (classifyPrefix c id s kind).1 := by
  simp only [classifyPrefix]
  (repeat' split) <;> first
    | facts_tac
    | exact facts_of_kind _ _ _ _ _ rfl (by simp [Same, put]) (by simp_all) (by simp)

theorem facts_streamEvent (limits : Limits) (c : Connection) (id : Nat) (s : Stream)
    (e : Event) (found : c.streams id = some s) :
    Facts c id s (streamEvent limits c id s e).1 := by
  cases e <;> simp only [streamEvent] <;> (repeat' split) <;> first
    | facts_tac
    | exact facts_classifyPrefix _ _ _ _
    | exact facts_controlFrame _ _ _ _ found (by assumption)
    | exact facts_requestFrame _ _ _ _ _ _ found
    | exact facts_finishRequest _ _ _ found
    | exact facts_answer _ _ _ _ _ _ found
    | exact facts_write _ _ _ _ found
    | exact facts_finishResponse _ _ _ found

/- RFC 9114 sections 4.1 and 4.1.1: the shape every request row keeps. A
   live exchange without a final response is waiting for one; once a final
   response has begun, the request is no longer pending and the response is
   in progress or complete. -/
def RowGood (s : Stream) : Prop :=
  s.kind = .request → s.request.state ≠ .resetting →
    (s.request.answered = false → s.request.pending = true) ∧
    (s.request.answered = true → s.request.pending = false ∧
      (s.request.response = .body ∨ s.request.response = .finished))

def Good (c : Connection) : Prop := ∀ id s, c.streams id = some s → RowGood s

theorem rowNext_good (s s' : Stream) (good : RowGood s) (next : RowNext s s') :
    RowGood s' := by
  intro kind' live'
  have kind : s.kind = .request := next.1 ▸ kind'
  rcases next.2.2 with reset | ⟨live, ha, hp, hr⟩ | ⟨live, ha, hp, hr⟩ | ⟨_, ha, hp, hr⟩
  · exact absurd reset live'
  · have g := good kind live
    rw [ha, hp, hr]; exact g
  · have g := good kind live
    rw [ha, hp, hr]
    exact ⟨g.1, fun h => ⟨(g.2 h).1, Or.inr rfl⟩⟩
  · exact ⟨fun h => by simp [ha] at h, fun _ => ⟨hp, hr⟩⟩

/- What a step may leave at one stream identity. -/
def RowsStep (c a : Connection) (id : Nat) : Prop :=
  a.state = .closed ∨ a.streams id = c.streams id ∨
    (∃ s, c.streams id = some s ∧ RowStep s (a.streams id)) ∨
    (c.streams id = none ∧ ∀ s', a.streams id = some s' → RowGood s')

/- RFC 9114 sections 6.1 and 6.2: what a stream opening does to the rows. -/
theorem opened_facts (limits : Limits) (c : Connection) (j : Nat) (isLocal : Bool) :
    (opened limits c j isLocal).1.openControl = c.openControl ∧
    (opened limits c j isLocal).1.now = c.now ∧
    (isLocal = false → (opened limits c j isLocal).1.openingControl = c.openingControl) ∧
    ∀ id, RowsStep c (opened limits c j isLocal).1 id := by
  simp only [opened]
  (repeat' split) <;> refine ⟨by simp [put, fail], by simp [put, fail], by simp_all [put, fail],
    fun id => ?_⟩
  all_goals first
    | (left; simp [fail]; done)
    | (by_cases same : id = j
       · subst same
         refine Or.inr (Or.inr (Or.inr ⟨by simp_all, fun s' h => ?_⟩))
         simp [put] at h
         subst h
         simp [RowGood, resetRequest]
       · exact Or.inr (Or.inl (by simp [put, same])))

/- RFC 9114 sections 4 through 8: what one stream event does to the rows. -/
theorem stream_rows (limits : Limits) (c : Connection) (j : Nat) (s : Stream) (e : Event)
    (found : c.streams j = some s) (id : Nat) :
    RowsStep c (streamEvent limits c j s e).1 id := by
  have facts := facts_streamEvent limits c j s e found
  by_cases same : id = j
  · subst same
    rcases facts.2.2 with closed | row
    · exact Or.inl closed
    · exact Or.inr (Or.inr (Or.inl ⟨s, found, row⟩))
  · exact Or.inr (Or.inl (facts.2.1 id same))

/- RFC 9114 sections 4 through 8: what one engine step does to the rows. -/
theorem step_rows (limits : Limits) (c a : Connection) (e : Event) (o : List Output)
    (live : c.state = .open) (h : step limits c e = some (a, o)) (id : Nat) :
    RowsStep c a id := by
  have notClosed : c.state ≠ .closed := by simp [live]
  cases e <;> simp only [step, notClosed, ↓reduceIte, Option.some.injEq, eventStream] at h <;>
    have ha := congrArg Prod.fst h <;> simp only at ha <;> subst ha
  case start => unfold RowsStep; right; left; split <;> rfl
  case opened j isLocal => exact (opened_facts limits c j isLocal).2.2.2 id
  case connectionClosed => exact Or.inl (by simp [fail])
  case tick now => exact Or.inr (Or.inl rfl)
  case shutdown => exact Or.inr (Or.inl (by rw [(shutdown_fields c).1]))
  all_goals
    split
    · exact Or.inr (Or.inl rfl)
    · rename_i s found
      exact stream_rows limits c _ s _ found id

/- RFC 9114 sections 4 through 8: what any permitted step does to the rows. -/
theorem permitted_rows (limits : Limits) (c a : Connection) (e : Event) (o : List Output)
    (live : c.state = .open) (h : Step limits c e a o) (id : Nat) : RowsStep c a id := by
  rcases step_after limits c a e o h with ⟨o', engine⟩ |
      ⟨j, s, e', _, _, found, _, alive, _, rfl⟩ | ⟨n, _, _, rfl⟩ | ⟨x, _, _, _, rfl⟩ |
      ⟨j, _, _, s, limit, _, _, found, kind, rfl⟩ | ⟨j, _, _, _, o', _, engine⟩
  · exact step_rows limits c a e o' live engine id
  · have facts := facts_keepResponding c j s e' alive
    by_cases same : id = j
    · subst same
      rcases facts.2.2 with closed | row
      · exact Or.inl closed
      · exact Or.inr (Or.inr (Or.inl ⟨s, found, row⟩))
    · exact Or.inr (Or.inl (facts.2.1 id same))
  · exact Or.inr (Or.inl (by rw [(sendGoaway_fields c n).1]))
  · exact Or.inl (by simp [fail])
  · by_cases same : id = j
    · subst same
      exact Or.inr (Or.inr (Or.inl ⟨s, found, Or.inr ⟨{ s with settings := true },
        by simp [put], fun h => by simp [kind] at h, fun _ => by simp [kind]⟩⟩))
    · exact Or.inr (Or.inl (by simp [put, same]))
  · exact step_rows limits c a _ o' live engine id

/- RFC 9114 sections 4.1 and 4.1.1: every permitted step keeps rows good. -/
theorem good_step (limits : Limits) (c a : Connection) (e : Event) (o : List Output)
    (live : c.state = .open) (good : Good c) (h : Step limits c e a o) (closedNot : a.state = .open) :
    Good a := by
  intro id s' found'
  rcases permitted_rows limits c a e o live h id with closed | same | ⟨s, found, row⟩ | ⟨_, fresh⟩
  · simp [closed] at closedNot
  · rw [same] at found'; exact good id s' found'
  · rcases row with none | ⟨s'', slot, next, other⟩
    · rw [none] at found'; cases found'
    · rw [slot] at found'
      have eq : s'' = s' := Option.some.inj found'
      subst eq
      by_cases kind : s.kind = .request
      · exact rowNext_good s s'' (good id s found) (next kind)
      · intro k; exact absurd k (other kind)
  · exact fresh s' found'

/- RFC 9114 sections 4.1.1 and 8: a cancelled row is settled. -/
theorem settled_cancelWith (c : Connection) (id : Nat) (s : Stream) (receiveOpen : Bool)
    (wire app : Error) : Settled (cancelWith c id s receiveOpen wire app).1 id :=
  Or.inr (Or.inr ⟨{ s with request := resetRequest s.request wire },
    by simp [cancelWith, put], Or.inr rfl⟩)

/- RFC 9114 section 4.1.1: servicing a due timer settles the request
   without depending on application response or peer read/write credit,
   whichever permitted step the engine takes. -/
theorem due_timer_settles (limits : Limits) (c a : Connection) (o : List Output) (id : Nat)
    (s : Stream) (opened : c.state = .open) (found : c.streams id = some s)
    (kind : s.kind = .request) (pending : s.request.pending = true)
    (due : s.request.deadline ≤ c.now) (h : Step limits c (.expire id) a o) : Settled a id := by
  rcases step_after limits c a _ o h with ⟨o', engine⟩ | ⟨_, _, _, ev, _⟩ | ⟨_, ev, _⟩ |
      ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, ev, _⟩ | ⟨_, _, _, _, _, ev, _⟩
  · simp [step, opened, eventStream, found, streamEvent, kind, pending, due] at engine
    have ha : a = (cancel c id s (Cancellation s.request)).1 := by rw [engine]
    rw [ha]
    exact settled_cancelWith _ _ _ _ _ _
  all_goals first | exact Or.inl (by simp [fail]) | cases ev

/- RFC 9114 section 4.1.1: a timer that fires before the request headers
   were passed on rejects the request with H3_REQUEST_REJECTED. -/
theorem unprocessed_expiry_rejected (limits : Limits) (c : Connection) (id : Nat)
    (s : Stream) (kind : s.kind = .request) (pending : s.request.pending = true)
    (due : s.request.deadline ≤ c.now) (unprocessed : s.request.delivered = false) :
    streamEvent limits c id s (.expire id) = cancel c id s .requestRejected := by
  simp [streamEvent, kind, pending, due, Cancellation, unprocessed]

/- RFC 9114 sections 4.1 and 4.1.1: the response obligation is met once the
   response is complete or the exchange is cancelled or gone. -/
def Responded (c : Connection) (id : Nat) : Prop :=
  c.state = .closed ∨ c.streams id = none ∨
    ∃ next, c.streams id = some next ∧
      (next.request.response = .finished ∨ next.request.state = .resetting)

/- RFC 9114 section 4.1: "After sending a final response, the server MUST
   close the stream for sending." Finishing or rejecting a response in
   progress completes or cancels it, whichever permitted step is taken. -/
theorem response_service (limits : Limits) (c a : Connection) (o : List Output) (id : Nat)
    (s : Stream) (e : Event) (opened : c.state = .open) (found : c.streams id = some s)
    (kind : s.kind = .request) (answered : s.request.answered = true)
    (body : s.request.response = .body) (alive : s.request.state ≠ .resetting)
    (taken : e = .finishResponse id ∨ e = .reject id) (h : Step limits c e a o) :
    Responded a id := by
  rcases step_after limits c a _ o h with ⟨o', engine⟩ | ⟨_, _, _, ev, _⟩ | ⟨_, ev, _⟩ |
      ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, ev, _⟩ | ⟨_, _, _, _, _, ev, _⟩
  · rcases taken with rfl | rfl
    · simp only [step, opened, eventStream, found, streamEvent, kind, finishResponse, alive,
        answered, body, reduceCtorEq, ↓reduceIte, Option.some.injEq,
        Bool.true_eq_false, ne_eq, not_true_eq_false, or_self] at engine
      split at engine
      · have ha := congrArg Prod.fst engine
        simp only at ha
        subst ha
        exact Or.inr (Or.inr ⟨{ s with request := { s.request with
          response := .finished, writeCredit := 0 } }, by simp [put, kind, answered], Or.inl rfl⟩)
      · have ha : a = (cancel c id s .internal).1 := by rw [engine]
        rw [ha]
        exact Or.inr (Or.inr ⟨{ s with request := resetRequest s.request .internal },
          by simp [cancel, cancelWith, put], Or.inr rfl⟩)
    · simp [step, opened, eventStream, found, streamEvent, kind] at engine
      have ha : a = (cancel c id s (Cancellation s.request)).1 := by rw [engine]
      rw [ha]
      exact Or.inr (Or.inr ⟨{ s with request := resetRequest s.request (Cancellation s.request) },
        by simp [cancel, cancelWith, put], Or.inr rfl⟩)
  all_goals first | exact Or.inl (by simp [fail]) | (rcases taken with rfl | rfl <;> cases ev)

/- RFC 9114 sections 5.3 and 5.4: a closed connection stays closed. -/
theorem run_closed {limits : Limits} (run : Run limits) (n : Nat)
    (h : (run.state n).state = .closed) (k : Nat) : run.state (n + k) = run.state n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, (run.closed (n + k) (by rw [ih]; exact h)).1, ih]

theorem run_open_before {limits : Limits} (run : Run limits) (n m : Nat) (le : n ≤ m)
    (h : (run.state m).state = .open) : (run.state n).state = .open := by
  cases hn : (run.state n).state with
  | «open» => rfl
  | closed =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [run_closed run n hn k, hn] at h
    cases h

theorem same_parts (c a : Connection) (P Q R : Prop) (h : Same c a) :
    c.now ≤ a.now ∧ (P → a.openControl = c.openControl) ∧
      (Q → R → a.openingControl = c.openingControl) :=
  ⟨Nat.le_of_eq h.2.2.symm, fun _ => h.1, fun _ _ => h.2.1⟩

/- Fields that only start, opened and tick change, and time never goes back,
   for an engine step. -/
theorem engine_same (limits : Limits) (c a : Connection) (e : Event) (o : List Output)
    (live : c.state = .open) (engine : step limits c e = some (a, o)) :
    c.now ≤ a.now ∧
    ((e ≠ .start ∨ c.openControl = false) → a.openControl = c.openControl) ∧
    ((∀ j, e ≠ .opened j true) → (e ≠ .start ∨ c.openControl = false) →
      a.openingControl = c.openingControl) := by
  · have notClosed : c.state ≠ .closed := by simp [live]
    cases e <;> simp only [step, notClosed, ↓reduceIte, Option.some.injEq, eventStream] at engine <;>
      have ha := congrArg Prod.fst engine <;> simp only at ha <;> subst ha
    case start =>
      by_cases hc : c.openControl = true
      · simp [hc]
      · simp [hc]
    case opened j isLocal =>
      have f := opened_facts limits c j isLocal
      refine ⟨by rw [f.2.1]; exact Nat.le_refl _, fun _ => f.1, fun hj _ => f.2.2.1 ?_⟩
      cases isLocal
      · rfl
      · exact absurd rfl (hj j)
    case connectionClosed => simp [fail]
    case tick now => exact ⟨Nat.le_max_left _ _, fun _ => rfl, fun _ _ => rfl⟩
    case shutdown =>
      obtain ⟨_, _, oc, og, nw⟩ := shutdown_fields c
      exact ⟨by rw [nw]; exact Nat.le_refl _, fun _ => oc, fun _ _ => og⟩
    all_goals
      split
      · exact ⟨Nat.le_refl _, fun _ => rfl, fun _ _ => rfl⟩
      · rename_i s found
        exact same_parts _ _ _ _ _ (facts_streamEvent limits c _ s _ found).1

/- Fields that only start, opened and tick change, and time never goes back. -/
theorem step_same (limits : Limits) (c a : Connection) (e : Event) (o : List Output)
    (live : c.state = .open) (h : Step limits c e a o) :
    c.now ≤ a.now ∧
    ((e ≠ .start ∨ c.openControl = false) → a.openControl = c.openControl) ∧
    ((∀ j, e ≠ .opened j true) → (e ≠ .start ∨ c.openControl = false) →
      a.openingControl = c.openingControl) := by
  rcases step_after limits c a e o h with ⟨o', engine⟩ |
      ⟨j, s, e', _, _, _, _, alive, _, rfl⟩ | ⟨n, _, _, rfl⟩ | ⟨x, _, _, _, rfl⟩ |
      ⟨j, _, _, s, limit, _, _, _, _, rfl⟩ | ⟨j, len, _, block', o', rfl, engine⟩
  · exact engine_same limits c a e o' live engine
  · exact same_parts _ _ _ _ _ (facts_keepResponding c j s e' alive).1
  · obtain ⟨_, _, oc, og, nw⟩ := sendGoaway_fields c n
    exact ⟨by rw [nw]; exact Nat.le_refl _, fun _ => oc, fun _ _ => og⟩
  · exact ⟨Nat.le_refl _, fun _ => rfl, fun _ _ => rfl⟩
  · exact ⟨Nat.le_refl _, fun _ => rfl, fun _ _ => rfl⟩
  · have f := engine_same limits c a _ o' live engine
    exact ⟨f.1, fun _ => f.2.1 (Or.inl (by intro h; cases h)),
      fun _ _ => f.2.2 (fun j h => by cases h) (Or.inl (by intro h; cases h))⟩

theorem run_now_mono {limits : Limits} (run : Run limits) (n m : Nat) (le : n ≤ m) :
    (run.state n).now ≤ (run.state m).now := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    refine Nat.le_trans (ih (Nat.le_add_right _ _)) ?_
    rw [← Nat.add_assoc]
    cases hs : (run.state (n + k)).state with
    | «open» => exact (step_same limits _ _ _ _ hs (run.live _ hs)).1
    | closed => rw [(run.closed _ hs).1]; exact Nat.le_refl _

/- RFC 9114 sections 4.1 and 4.1.1: every open state of a run is Good. -/
theorem run_good {limits : Limits} (run : Run limits) (n : Nat)
    (live : (run.state n).state = .open) : Good (run.state n) := by
  induction n with
  | zero =>
    intro id s h
    rw [run.initial] at h
    cases h
  | succ n ih =>
    have before := run_open_before run n (n + 1) (Nat.le_succ n) live
    exact good_step limits _ _ _ _ before (ih before) (run.live n before) live

/- Unfolding a negated Settled. -/
theorem not_settled (c : Connection) (id : Nat) (h : ¬ Settled c id) :
    c.state = .open ∧ ∃ s, c.streams id = some s ∧ s.request.answered = false ∧
      s.request.state ≠ .resetting := by
  cases hs : c.state with
  | closed => exact absurd (Or.inl hs) h
  | «open» =>
    refine ⟨rfl, ?_⟩
    cases hr : c.streams id with
    | none => exact absurd (Or.inr (Or.inl hr)) h
    | some s =>
      refine ⟨s, rfl, ?_, fun reset => h (Or.inr (Or.inr ⟨s, hr, Or.inr reset⟩))⟩
      cases ha : s.request.answered
      · rfl
      · exact absurd (Or.inr (Or.inr ⟨s, hr, Or.inl ha⟩)) h

/- RFC 9114 section 4.1.1: until a request is settled its row keeps its kind
   and its deadline. -/
theorem row_persists (limits : Limits) (c a : Connection) (e : Event) (o : List Output)
    (id : Nat) (s : Stream) (live : c.state = .open) (h : Step limits c e a o)
    (found : c.streams id = some s) (kind : s.kind = .request) (unsettled : ¬ Settled a id) :
    ∃ s', a.streams id = some s' ∧ s'.kind = .request ∧
      s'.request.deadline = s.request.deadline := by
  obtain ⟨_, s', row', _, _⟩ := not_settled a id unsettled
  rcases permitted_rows limits c a e o live h id with closed | same | ⟨s0, found0, step⟩ |
      ⟨none, _⟩
  · exact absurd (Or.inl closed) unsettled
  · rw [same, found] at row'
    cases row'
    exact ⟨s, by rw [same, found], kind, rfl⟩
  · rw [found] at found0
    cases found0
    rcases step with gone | ⟨s'', slot, next, _⟩
    · exact absurd (Or.inr (Or.inl gone)) unsettled
    · exact ⟨s'', slot, (next kind).1.trans kind, (next kind).2.1⟩
  · rw [found] at none; cases none

/- RFC 9114 sections 4.1 and 4.1.1: admitted, delivered requests eventually
   receive final response headers or an error, under TimerFair. -/
theorem request_progress (limits : Limits) : RequestProgress limits := by
  intro run fair start id s found kind _delivered
  by_cases done : Eventually start (fun n => Settled (run.state n) id)
  · exact done
  have stays : ∀ n, start ≤ n → ¬ Settled (run.state n) id := fun n le hs => done ⟨n, le, hs⟩
  have track : ∀ k, ∃ s', (run.state (start + k)).streams id = some s' ∧
      s'.kind = .request ∧ s'.request.deadline = s.request.deadline := by
    intro k
    induction k with
    | zero => exact ⟨s, found, kind, rfl⟩
    | succ k ih =>
      obtain ⟨s', row, kind', deadline⟩ := ih
      have live := (not_settled _ _ (stays (start + k) (Nat.le_add_right _ _))).1
      obtain ⟨s'', row', kind'', deadline'⟩ := row_persists limits _ _ _ _ id s' live
        (run.live _ live) row kind' (stays (start + (k + 1)) (Nat.le_add_right _ _))
      exact ⟨s'', row', kind'', deadline'.trans deadline⟩
  have tracked : ∀ n, start ≤ n → ∃ s', (run.state n).streams id = some s' ∧
      s'.kind = .request ∧ s'.request.deadline = s.request.deadline ∧
      s'.request.pending = true := by
    intro n le
    obtain ⟨s', row, kind', deadline⟩ := track (n - start)
    rw [Nat.add_sub_of_le le] at row
    obtain ⟨live, s0, row0, answered, alive⟩ := not_settled _ _ (stays n le)
    rw [row] at row0
    cases row0
    exact ⟨s', row, kind', deadline, (run_good run n live id s' row kind' alive).1 answered⟩
  obtain ⟨m, _, hm⟩ := fair.1 s.request.deadline
  have late : ∀ n, start + m ≤ n → s.request.deadline ≤ (run.state n).now := by
    intro n le
    rcases hm with closed | bound
    · have live := (not_settled _ _ (stays (start + m) (Nat.le_add_right _ _))).1
      have := run_open_before run m (start + m) (Nat.le_add_left m start) live
      rw [closed] at this
      cases this
    · exact Nat.le_trans bound (run_now_mono run m n (by omega))
  obtain ⟨k, le, taken⟩ := fair.2 id (start + m) (fun n le => by
    obtain ⟨s', row, kind', deadline, pending⟩ := tracked n (by omega)
    exact ⟨(not_settled _ _ (stays n (by omega))).1, s', row, kind', pending,
      deadline ▸ late n le⟩)
  obtain ⟨s', row, kind', deadline, pending⟩ := tracked k (by omega)
  have live := (not_settled _ _ (stays k (by omega))).1
  have hstep := run.live k live
  rw [taken] at hstep
  exact absurd (due_timer_settles limits _ _ _ id s' live row kind' pending
    (deadline ▸ late k le) hstep) (stays (k + 1) (by omega))

/- RFC 9114 section 4.1: a response in progress stays in progress until it
   completes or the exchange is cancelled or gone. -/
theorem response_persists (limits : Limits) (c a : Connection) (e : Event) (o : List Output)
    (id : Nat) (s : Stream) (live : c.state = .open) (h : Step limits c e a o)
    (found : c.streams id = some s) (kind : s.kind = .request)
    (answered : s.request.answered = true) (body : s.request.response = .body)
    (alive : s.request.state ≠ .resetting) (pending : ¬ Responded a id) :
    ∃ s', a.streams id = some s' ∧ s'.kind = .request ∧ s'.request.answered = true ∧
      s'.request.response = .body ∧ s'.request.state ≠ .resetting := by
  rcases permitted_rows limits c a e o live h id with closed | same | ⟨s0, found0, step⟩ |
      ⟨none, _⟩
  · exact absurd (Or.inl closed) pending
  · exact ⟨s, by rw [same, found], kind, answered, body, alive⟩
  · rw [found] at found0
    cases found0
    rcases step with gone | ⟨s', slot, next, _⟩
    · exact absurd (Or.inr (Or.inl gone)) pending
    · obtain ⟨kind', _, shape⟩ := next kind
      rcases shape with reset | ⟨_, ha, _, hr⟩ | ⟨_, _, _, hr⟩ | ⟨_, ha, _, hr⟩
      · exact absurd (Or.inr (Or.inr ⟨s', slot, Or.inr reset⟩)) pending
      · refine ⟨s', slot, kind'.trans kind, ha.trans answered, hr.trans body, fun reset => ?_⟩
        exact pending (Or.inr (Or.inr ⟨s', slot, Or.inr reset⟩))
      · exact absurd (Or.inr (Or.inr ⟨s', slot, Or.inl hr⟩)) pending
      · rcases hr with hr | hr
        · refine ⟨s', slot, kind'.trans kind, ha, hr, fun reset => ?_⟩
          exact pending (Or.inr (Or.inr ⟨s', slot, Or.inr reset⟩))
        · exact absurd (Or.inr (Or.inr ⟨s', slot, Or.inl hr⟩)) pending
  · rw [found] at none; cases none

/- RFC 9114 section 6.1: a request row stays a request row. -/
theorem row_kind (limits : Limits) (c a : Connection) (e : Event) (o : List Output)
    (id : Nat) (s s' : Stream) (live : c.state = .open) (h : Step limits c e a o)
    (found : c.streams id = some s) (kind : s.kind = .request) (still : a.state = .open)
    (row : a.streams id = some s') : s'.kind = .request := by
  rcases permitted_rows limits c a e o live h id with closed | same | ⟨s0, found0, step⟩ |
      ⟨none, _⟩
  · rw [still] at closed; cases closed
  · rw [same, found] at row; cases row; exact kind
  · rw [found] at found0
    cases found0
    rcases step with gone | ⟨s'', slot, next, _⟩
    · rw [gone] at row; cases row
    · rw [slot] at row
      cases row
      exact (next kind).1.trans kind
  · rw [found] at none; cases none

/- RFC 9114 sections 4.1 and 4.1.2: how a response in progress may change in
   one step while it stays in progress. Whether it may carry content and its
   declared length stay; content only grows, and only a nonempty write makes
   it grow (by exactly what was written); credit shrinks only when content
   grows, and `writable` adds exactly what it reports. -/
def BodyNext (e : Event) (id : Nat) (r r' : Request) : Prop :=
  r'.bodyAllowed = r.bodyAllowed ∧ r'.responseLength = r.responseLength ∧
  r.written ≤ r'.written ∧ (r'.written = r.written → r.writeCredit ≤ r'.writeCredit) ∧
  (∀ bs, e = .write id bs → bs ≠ [] → r'.written = r.written + bs.length) ∧
  (r'.written ≠ r.written → ∃ bs, e = .write id bs ∧ bs ≠ []) ∧
  (∀ more, e = .writable id more → r.bodyAllowed = true → r'.writeCredit = r.writeCredit + more)

/- Closing tactic for one branch of a stream event on a response in progress:
   a closed connection, a removed, reset or finished row contradicts the
   hypotheses; any other row is compared field by field. -/
/- A row the server has cancelled is resetting. -/
theorem cancel_row (c : Connection) (id : Nat) (s : Stream) (e : Error) (s' : Stream)
    (row : (cancel c id s e).1.streams id = some s') : s'.request.state = .resetting := by
  simp only [cancel, cancelWith, put, ↓reduceIte, Option.some.injEq] at row
  subst row
  rfl

set_option hygiene false in
macro "body_tac" : tactic => `(tactic| (
  simp only [put, fail, ↓reduceIte, Option.some.injEq, found, reduceCtorEq] at row' open'
  all_goals (try subst row')
  all_goals first
    | (simp only [pending, Bool.false_eq_true, false_and, and_false, not_true_eq_false] at *; done)
    | (simp [resetRequest] at alive'; done)
    | (exact absurd (cancel_row _ _ _ _ _ row') alive')
    | (simp at body'; done)
    | (refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
       · (try dsimp only) <;> omega
       · intro hw; (try dsimp only at hw ⊢) <;> omega
       · intro bs hw ne
         first
           | (cases hw; done)
           | (simp only [Event.write.injEq] at hw; obtain ⟨_, rfl⟩ := hw; rfl)
       · intro hw
         first
           | (exact absurd rfl hw)
           | (exact ⟨_, rfl, fun empty => hw (by simp [empty])⟩)
       · intro more hw allowed
         first
           | (cases hw; done)
           | (simp only [Event.writable.injEq] at hw; obtain ⟨_, rfl⟩ := hw; rfl)
           | (simp only [Event.writable.injEq] at hw; obtain ⟨_, rfl⟩ := hw
              exfalso; simp_all))))

theorem bodyNext_self (e : Event) (id : Nat) (r : Request)
    (notWrite : ∀ bs, e = .write id bs → bs = [])
    (notWritable : ∀ more, e = .writable id more → r.bodyAllowed = true → more = 0) :
    BodyNext e id r r :=
  ⟨rfl, rfl, Nat.le_refl _, fun _ => Nat.le_refl _,
    fun bs h ne => absurd (notWrite bs h) ne, fun h => absurd rfl h,
    fun more h allowed => by rw [notWritable more h allowed]; rfl⟩

/- RFC 9114 sections 4.1 and 4.1.2: one stream event on a response in
   progress that leaves it in progress moves it as BodyNext allows. -/
set_option maxHeartbeats 4000000 in
theorem body_streamEvent (limits : Limits) (c : Connection) (id : Nat) (s : Stream) (e : Event)
    (j : Nat) (named : eventStream e = some j) (same : j = id)
    (kind : s.kind = .request)
    (alive : s.request.state ≠ .resetting)
    (pending : s.request.pending = false) (found : c.streams id = some s) (s' : Stream)
    (row' : (streamEvent limits c id s e).1.streams id = some s')
    (open' : (streamEvent limits c id s e).1.state = .open)
    (body' : s'.request.response = .body) (alive' : s'.request.state ≠ .resetting) :
    BodyNext e id s.request s'.request := by
  subst same
  cases e <;> simp only [eventStream, Option.some.injEq, reduceCtorEq] at named <;> subst named
  case frame size f =>
    cases f <;> rcases phase : s.request.state with _ | _ | _ | _ | _ <;>
      simp only [streamEvent, requestFrame, oversized, respondEarly, fail,
        kind, phase, transition, reduceCtorEq, false_or, true_and, false_and,
        ↓reduceIte] at row' open' <;>
      (repeat' split at row') <;> body_tac
  all_goals simp only [streamEvent, finishRequest, answer, write, finishResponse, classifyPrefix,
    cancel, cancelWith, fail, kind] at row' open'
  all_goals (repeat' split at row') <;> body_tac

/- RFC 9114 sections 4 through 8: an event naming a stream goes to that
   stream's row, if it has one. -/
theorem step_stream (limits : Limits) (c : Connection) (e : Event) (j : Nat)
    (named : eventStream e = some j) (notClosed : c.state ≠ .closed) :
    step limits c e = some (match c.streams j with
      | none => (c, [])
      | some s => streamEvent limits c j s e) := by
  cases e <;> simp only [eventStream, reduceCtorEq, Option.some.injEq] at named <;>
    subst named <;> simp only [step, notClosed, ↓reduceIte, eventStream]

/- An event on another stream leaves a row's response as it was. -/
theorem bodyNext_other (e : Event) (id : Nat) (r : Request) (other : eventStream e ≠ some id) :
    BodyNext e id r r :=
  bodyNext_self e id r (fun bs h => absurd (by rw [h]; rfl) other)
    (fun more h _ => absurd (by rw [h]; rfl) other)

/- RFC 9114 sections 6.1 and 6.2: opening a stream either fails the
   connection or leaves every existing row as it was. -/
theorem opened_keeps (limits : Limits) (c : Connection) (j : Nat) (isLocal : Bool) :
    (opened limits c j isLocal).1.state = .closed ∨
    ∀ id, c.streams id ≠ none → (opened limits c j isLocal).1.streams id = c.streams id := by
  simp only [opened]
  (repeat' split) <;> first
    | (left; simp [fail]; done)
    | (right
       intro id present
       simp only [put]
       split
       · simp_all
       · rfl)

/- RFC 9114 section 4.1: a response in progress moves as BodyNext allows
   in an engine step. -/
theorem body_engine (limits : Limits) (c a : Connection) (e : Event) (o' : List Output)
    (id : Nat) (s s' : Stream) (live : c.state = .open) (engine : step limits c e = some (a, o'))
    (found : c.streams id = some s) (kind : s.kind = .request)
    (alive : s.request.state ≠ .resetting) (pending : s.request.pending = false)
    (open' : a.state = .open) (row' : a.streams id = some s')
    (body' : s'.request.response = .body) (alive' : s'.request.state ≠ .resetting) :
    BodyNext e id s.request s'.request := by
  have keep : a.streams id = c.streams id → eventStream e ≠ some id →
      BodyNext e id s.request s'.request := by
    intro rows other
    rw [rows, found] at row'
    cases row'
    exact bodyNext_other e id _ other
  · have notClosed : c.state ≠ .closed := by simp [live]
    cases named : eventStream e with
    | some j =>
      rw [step_stream limits c e j named notClosed] at engine
      cases hj : c.streams j with
      | none =>
        simp only [hj, Option.some.injEq] at engine
        have ha := congrArg Prod.fst engine
        simp only at ha
        subst ha
        refine keep rfl ?_
        rw [named]
        intro eq
        cases eq
        rw [found] at hj
        cases hj
      | some s0 =>
        simp only [hj, Option.some.injEq] at engine
        have ha := congrArg Prod.fst engine
        simp only at ha
        subst ha
        by_cases same : j = id
        · subst same
          rw [found] at hj
          cases hj
          exact body_streamEvent limits c j s e j named rfl kind alive pending found s' row'
            open' body' alive'
        · refine keep ((facts_streamEvent limits c j s0 e hj).2.1 id (Ne.symm same)) ?_
          rw [named]
          intro eq
          cases eq
          exact same rfl
    | none =>
      cases e <;> simp only [eventStream, reduceCtorEq] at named <;>
        simp only [step, notClosed, ↓reduceIte, Option.some.injEq] at engine <;>
        have ha := congrArg Prod.fst engine <;> simp only at ha <;> subst ha
      case start =>
        apply keep _ (by simp [eventStream])
        split <;> rfl
      case opened j isLocal =>
        rcases opened_keeps limits c j isLocal with closed | rows
        · rw [closed] at open'; cases open'
        · exact keep (rows id (by simp [found])) (by simp [eventStream])
      case connectionClosed => simp [fail] at open'
      case tick now => exact keep rfl (by simp [eventStream])
      case shutdown => exact keep (congrFun (shutdown_fields c).1 id) (by simp [eventStream])

/- A frame event constrains a response in progress the same whatever frame
   it carries. -/
theorem bodyNext_frame (j l : Nat) (f f' : Frame) (id : Nat) (r r' : Request)
    (h : BodyNext (.frame j l f) id r r') : BodyNext (.frame j l f') id r r' := by
  obtain ⟨allowed, length, grows, credit, _, wrote, _⟩ := h
  refine ⟨allowed, length, grows, credit, ?_, ?_, ?_⟩
  · intro _ ev; cases ev
  · intro ne
    obtain ⟨_, ev, _⟩ := wrote ne
    cases ev
  · intro _ ev; cases ev

/- RFC 9114 section 4.1: what a request row may stay as during a response. -/
theorem body_step (limits : Limits) (c a : Connection) (e : Event) (o : List Output) (id : Nat)
    (s s' : Stream) (live : c.state = .open) (h : Step limits c e a o)
    (found : c.streams id = some s) (kind : s.kind = .request)
    (alive : s.request.state ≠ .resetting) (pending : s.request.pending = false)
    (open' : a.state = .open) (row' : a.streams id = some s')
    (body' : s'.request.response = .body) (alive' : s'.request.state ≠ .resetting) :
    BodyNext e id s.request s'.request := by
  have keep : a.streams id = c.streams id → eventStream e ≠ some id →
      BodyNext e id s.request s'.request := by
    intro rows other
    rw [rows, found] at row'
    cases row'
    exact bodyNext_other e id _ other
  rcases step_after limits c a e o h with ⟨o', engine⟩ |
      ⟨j, s0, e', rfl, _, found0, _, _, _, rfl⟩ | ⟨n, rfl, _, rfl⟩ | ⟨x, _, _, _, rfl⟩ |
      ⟨j, len, ss, s0, limit, rfl, _, found0, kind0, rfl⟩ | ⟨j, len, block, block', o', rfl, engine⟩
  · exact body_engine limits c a e o' id s s' live engine found kind alive pending open' row'
      body' alive'
  · by_cases same : j = id
    · subst same
      rw [found] at found0
      cases found0
      simp only [keepResponding, put, ↓reduceIte, Option.some.injEq] at row'
      subst row'
      refine ⟨rfl, rfl, Nat.le_refl _, fun _ => Nat.le_refl _, ?_, fun h => absurd rfl h, ?_⟩
      · intro bs h; cases h
      · intro more h; cases h
    · exact keep ((facts_keepResponding c j s0 e' (by assumption)).2.1 id (Ne.symm same))
        (by simp [eventStream]; omega)
  · exact keep (congrFun (sendGoaway_fields c n).1 id) (by simp [eventStream])
  · simp [fail] at open'
  · by_cases same : j = id
    · subst same
      rw [found] at found0
      cases found0
      simp [kind] at kind0
    · exact keep (by simp [put, Ne.symm same]) (by simp [eventStream, same])
  · exact bodyNext_frame j len _ _ id _ _ (body_engine limits c a _ o' id s s' live engine found
      kind alive pending open' row' body' alive')

/- RFC 9114 section 4.1 and RFC 9000 section 3.5: a peer STOP_SENDING on a
   response in progress resets it; a stream or connection that goes away
   takes the response with it. -/
theorem credit_service (limits : Limits) (c a : Connection) (o : List Output) (id : Nat)
    (s : Stream) (e : Event) (opened : c.state = .open) (found : c.streams id = some s)
    (kind : s.kind = .request) (body : s.request.response = .body)
    (alive : s.request.state ≠ .resetting)
    (taken : (∃ x, e = .stopSending id x) ∨ e = .transportClosed id ∨ e = .connectionClosed)
    (h : Step limits c e a o) : Responded a id := by
  have notClosed : c.state ≠ .closed := by simp [opened]
  rcases step_after limits c a _ o h with ⟨o', engine⟩ | ⟨_, _, _, ev, _⟩ | ⟨_, ev, _⟩ |
      ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, ev, _⟩ | ⟨_, _, _, _, _, ev, _⟩
  · rcases taken with ⟨x, rfl⟩ | rfl | rfl
    · rw [step_stream limits c _ id rfl notClosed] at engine
      simp only [found, streamEvent, kind, alive, body, reduceCtorEq, ne_eq, not_false_eq_true,
        and_self, ↓reduceIte, Option.some.injEq] at engine
      have ha := congrArg Prod.fst engine
      simp only at ha
      subst ha
      exact Or.inr (Or.inr ⟨{ s with request := resetRequest s.request (Cancellation s.request) },
        by simp [cancelWith, put], Or.inr rfl⟩)
    · rw [step_stream limits c _ id rfl notClosed] at engine
      simp only [found, streamEvent, kind, Critical, reduceCtorEq, ↓reduceIte,
        Option.some.injEq, List.mem_cons, List.not_mem_nil, or_self] at engine
      have ha := congrArg Prod.fst engine
      simp only at ha
      subst ha
      exact Or.inr (Or.inl (by simp [put]))
    · simp only [step, notClosed, ↓reduceIte, Option.some.injEq] at engine
      have ha := congrArg Prod.fst engine
      simp only at ha
      subst ha
      exact Or.inl (by simp [fail])
  all_goals first
    | exact Or.inl (by simp [fail])
    | (rcases taken with ⟨_, rfl⟩ | rfl | rfl <;> cases ev)

/- RFC 9114 sections 4.1, 4.1.1 and 5.3: a request eventually gets an entire
   response or an error, under TimerFair, AppFair and CreditFair. -/
theorem response_progress (limits : Limits) : ResponseProgress limits := by
  intro run tfair afair cfair start id s found kind delivered
  obtain ⟨m, le, settled⟩ := request_progress limits run tfair start id s found kind delivered
  by_cases done : Eventually start (fun n => Responded (run.state n) id)
  · exact done
  have stays : ∀ n, start ≤ n → ¬ Responded (run.state n) id := fun n le hs => done ⟨n, le, hs⟩
  have openAt : ∀ n, start ≤ n → (run.state n).state = .open := by
    intro n le
    cases hs : (run.state n).state with
    | «open» => rfl
    | closed => exact absurd (Or.inl hs) (stays n le)
  have kinds : ∀ k, ∃ s', (run.state (start + k)).streams id = some s' ∧ s'.kind = .request := by
    intro k
    induction k with
    | zero => exact ⟨s, found, kind⟩
    | succ k ih =>
      obtain ⟨s', row, kind'⟩ := ih
      have live := openAt (start + k) (Nat.le_add_right _ _)
      cases hr : (run.state (start + (k + 1))).streams id with
      | none => exact absurd (Or.inr (Or.inl hr)) (stays _ (by omega))
      | some s'' =>
        exact ⟨s'', rfl, row_kind limits _ _ _ _ id s' s'' live (run.live _ live) row kind'
          (openAt _ (by omega)) hr⟩
  have kindAt : ∀ n, start ≤ n → ∀ s', (run.state n).streams id = some s' →
      s'.kind = .request := by
    intro n le s' row
    obtain ⟨s'', row'', kind''⟩ := kinds (n - start)
    rw [Nat.add_sub_of_le le, row] at row''
    cases row''
    exact kind''
  obtain ⟨s1, row1, answered1, body1, alive1⟩ : ∃ s1, (run.state m).streams id = some s1 ∧
      s1.request.answered = true ∧ s1.request.response = .body ∧
      s1.request.state ≠ .resetting := by
    rcases settled with closed | gone | ⟨s1, row1, answered | reset⟩
    · exact absurd (Or.inl closed) (stays m le)
    · exact absurd (Or.inr (Or.inl gone)) (stays m le)
    · have alive : s1.request.state ≠ .resetting := fun reset =>
        stays m le (Or.inr (Or.inr ⟨s1, row1, Or.inr reset⟩))
      rcases ((run_good run m (openAt m le) id s1 row1 (kindAt m le s1 row1) alive).2
          answered).2 with b | f
      · exact ⟨s1, row1, answered, b, alive⟩
      · exact absurd (Or.inr (Or.inr ⟨s1, row1, Or.inl f⟩)) (stays m le)
    · exact absurd (Or.inr (Or.inr ⟨s1, row1, Or.inr reset⟩)) (stays m le)
  have track : ∀ k, ∃ s', (run.state (m + k)).streams id = some s' ∧ s'.kind = .request ∧
      s'.request.answered = true ∧ s'.request.response = .body ∧
      s'.request.state ≠ .resetting := by
    intro k
    induction k with
    | zero => exact ⟨s1, row1, kindAt m le s1 row1, answered1, body1, alive1⟩
    | succ k ih =>
      obtain ⟨s', row, kind', answered', body', alive'⟩ := ih
      have live := openAt (m + k) (by omega)
      exact response_persists limits _ _ _ _ id s' live (run.live _ live) row kind' answered'
        body' alive' (stays (m + (k + 1)) (by omega))
  have tracked : ∀ n, m ≤ n → ∃ s', (run.state n).streams id = some s' ∧
      s'.kind = .request ∧ s'.request.answered = true ∧ s'.request.response = .body ∧
      s'.request.state ≠ .resetting := by
    intro n le'
    have := track (n - m)
    rwa [Nat.add_sub_of_le le'] at this
  -- The request row at each time from m on.
  let req : Nat → Request := fun n => match (run.state n).streams id with
    | some r => r.request
    | none => {}
  have rowAt : ∀ n, m ≤ n → ∃ s', (run.state n).streams id = some s' ∧ s'.request = req n ∧
      s'.kind = .request ∧ s'.request.answered = true ∧ s'.request.response = .body ∧
      s'.request.state ≠ .resetting ∧ s'.request.pending = false := by
    intro n le'
    obtain ⟨s', row, kind', answered', body', alive'⟩ := tracked n le'
    have good := run_good run n (openAt n (by omega)) id s' row kind' alive'
    exact ⟨s', row, by simp only [req, row], kind', answered', body', alive', (good.2 answered').1⟩
  have next : ∀ n, m ≤ n → BodyNext (run.event n) id (req n) (req (n + 1)) := by
    intro n le'
    obtain ⟨s0, row0, eq0, kind0, _, _, alive0, pending0⟩ := rowAt n le'
    obtain ⟨s1, row1, eq1, _, _, body1, alive1, _⟩ := rowAt (n + 1) (by omega)
    rw [← eq0, ← eq1]
    exact body_step limits _ _ _ _ id s0 s1 (openAt n (by omega))
      (run.live n (openAt n (by omega))) row0 kind0 alive0 pending0 (openAt (n + 1) (by omega))
      row1 body1 alive1
  have open_with : ∀ n, m ≤ n → ∀ P : Request → Prop, P (req n) → BodyOpen (run.state n) id P := by
    intro n le' P hp
    obtain ⟨s', row, eq, kind', answered', body', alive', _⟩ := rowAt n le'
    exact ⟨openAt n (by omega), s', row, kind', answered', body', alive', eq ▸ hp⟩
  have ended : ∀ n, m ≤ n → run.event n = .finishResponse id ∨ run.event n = .reject id →
      False := by
    intro n le' taken
    obtain ⟨s', row, _, kind', answered', body', alive', _⟩ := rowAt n le'
    exact stays (n + 1) (by omega) (response_service limits _ _ _ id s' _ (openAt n (by omega))
      row kind' answered' body' alive' taken (run.live n (openAt n (by omega))))
  -- Whether content may follow, and the declared length, never change.
  have fixed : ∀ k, (req (m + k)).bodyAllowed = (req m).bodyAllowed ∧
      (req (m + k)).responseLength = (req m).responseLength := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      have step := next (m + k) (by omega)
      rw [← Nat.add_assoc, step.1, step.2.1]
      exact ih
  have fixedAt : ∀ n, m ≤ n → (req n).bodyAllowed = (req m).bodyAllowed ∧
      (req n).responseLength = (req m).responseLength := by
    intro n le'
    have := fixed (n - m)
    rwa [Nat.add_sub_of_le le'] at this
  -- Content only grows.
  have grows : ∀ n k, m ≤ n → (req n).written ≤ (req (n + k)).written := by
    intro n k le'
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => exact Nat.le_trans ih (next (n + k) (by omega)).2.2.1
  -- From any time on, the response eventually carries more content.
  have more : ∀ n, m ≤ n → ∃ n', n ≤ n' ∧ (req n).written < (req n').written := by
    intro n le'
    apply Classical.byContradiction
    intro none
    have flat : ∀ k, n ≤ k → (req k).written = (req n).written := by
      intro k lek
      have up := grows n (k - n) le'
      rw [Nat.add_sub_of_le lek] at up
      apply Nat.le_antisymm _ up
      apply Classical.byContradiction
      intro gt
      exact none ⟨k, lek, by omega⟩
    -- With content flat, credit never shrinks.
    have credit : ∀ k j, n ≤ k → (req k).writeCredit ≤ (req (k + j)).writeCredit := by
      intro k j lek
      induction j with
      | zero => exact Nat.le_refl _
      | succ j ih =>
        refine Nat.le_trans ih ((next (k + j) (by omega)).2.2.2.1 ?_)
        rw [flat (k + j + 1) (by omega), flat (k + j) (by omega)]
    have same : ∀ k, n ≤ k → (Complete (req k) ↔ Complete (req n)) := by
      intro k lek
      unfold Complete
      rw [(fixedAt k (by omega)).1, (fixedAt k (by omega)).2, flat k lek,
        (fixedAt n le').1, (fixedAt n le').2]
    by_cases complete : Complete (req n)
    · obtain ⟨k, lek, taken⟩ := (afair id).2.2 n (fun k lek =>
        open_with k (by omega) _ ((same k lek).mpr complete))
      exact ended k (by omega) taken
    · by_cases funded : ∃ k, n ≤ k ∧ 0 < (req k).writeCredit
      · obtain ⟨k, lek, pos⟩ := funded
        obtain ⟨k', lek', taken⟩ := (afair id).2.1 k (fun j lej => by
          refine open_with j (by omega) _ ⟨fun c => complete ((same j (by omega)).mp c), ?_⟩
          have := credit k (j - k) lek
          rw [Nat.add_sub_of_le lej] at this
          omega)
        rcases taken with ⟨bs, ev, nonempty⟩ | ended'
        · have grew := (next k' (by omega)).2.2.2.2.1 bs ev nonempty
          have h1 := flat (k' + 1) (by omega)
          have h2 := flat k' (by omega)
          have : bs.length ≠ 0 := fun z => nonempty (List.eq_nil_of_length_eq_zero z)
          omega
        · exact ended k' (by omega) ended'
      · have dry : ∀ k, n ≤ k → (req k).writeCredit = 0 := fun k lek =>
          Nat.eq_zero_of_not_pos fun pos => funded ⟨k, lek, pos⟩
        obtain ⟨k, lek, taken⟩ := cfair id n (fun k lek =>
          open_with k (by omega) _ ⟨fun c => complete ((same k lek).mp c), dry k lek⟩)
        rcases taken with ⟨amount, ev, pos⟩ | ⟨e, ev⟩ | ev | ev
        · have allowed : (req k).bodyAllowed = true := by
            cases h : (req k).bodyAllowed
            · exact absurd ((same k lek).mp (Or.inl h)) complete
            · rfl
          have := (next k (by omega)).2.2.2.2.2.2 amount ev allowed
          rw [dry k lek, dry (k + 1) (by omega)] at this
          omega
        · obtain ⟨s', row, _, kind', _, body', alive', _⟩ := rowAt k (by omega)
          exact stays (k + 1) (by omega) (credit_service limits _ _ _ id s' _
            (openAt k (by omega)) row kind' body' alive' (Or.inl ⟨e, ev⟩)
            (run.live k (openAt k (by omega))))
        · obtain ⟨s', row, _, kind', _, body', alive', _⟩ := rowAt k (by omega)
          exact stays (k + 1) (by omega) (credit_service limits _ _ _ id s' _
            (openAt k (by omega)) row kind' body' alive' (Or.inr (Or.inl ev))
            (run.live k (openAt k (by omega))))
        · obtain ⟨s', row, _, kind', _, body', alive', _⟩ := rowAt k (by omega)
          exact stays (k + 1) (by omega) (credit_service limits _ _ _ id s' _
            (openAt k (by omega)) row kind' body' alive' (Or.inr (Or.inr ev))
            (run.live k (openAt k (by omega))))
  -- So content grows past the application's bound, which it cannot.
  obtain ⟨bound, bounded⟩ := (afair id).1
  have reach : ∀ j, ∃ n, m ≤ n ∧ j ≤ (req n).written := by
    intro j
    induction j with
    | zero => exact ⟨m, Nat.le_refl _, Nat.zero_le _⟩
    | succ j ih =>
      obtain ⟨n, le', hj⟩ := ih
      obtain ⟨n', le'', lt⟩ := more n le'
      exact ⟨n', by omega, by omega⟩
  obtain ⟨n, le', over⟩ := reach (bound + 1)
  obtain ⟨s', row, eq, _⟩ := rowAt n le'
  have := bounded n s' row
  rw [eq] at this
  omega

/- RFC 9114 sections 5.3 and 6: servicing a transport acknowledgment or
   abort removes the particular outstanding prefix on the very next step. -/
theorem transport_service (limits : Limits) (c after : Connection) (id through : Nat)
    (event : Event) (outputs : List Output) (outstanding : Outstanding c id through)
    (taken : (∃ acknowledged, event = .acknowledged id acknowledged ∧ through ≤ acknowledged) ∨
      event = .transportClosed id ∨ event = .connectionClosed)
    (h : Step limits c event after outputs) : ¬ Outstanding after id through := by
  by_cases closedAfter : after.state = .closed
  · rintro ⟨opened, _⟩
    rw [closedAfter] at opened
    cases opened
  obtain ⟨o', eq⟩ : ∃ o', step limits c event = some (after, o') := by
    rcases step_after limits c after event outputs h with engine | ⟨_, _, _, ev, _⟩ |
        ⟨_, ev, _⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, ev, _⟩ | ⟨_, _, _, _, _, ev, _⟩
    · exact engine
    all_goals first
      | exact (closedAfter (by simp [fail])).elim
      | (rcases taken with ⟨_, rfl, _⟩ | rfl | rfl <;> cases ev)
  rcases outstanding with ⟨opened, s, found, live, unacknowledged, sent⟩
  rcases taken with ⟨acknowledged, rfl, covers⟩ | rfl | rfl
  · by_cases valid : s.request.acknowledged ≤ acknowledged ∧ acknowledged ≤ s.request.sent
    · simp [step, eventStream, opened, found, streamEvent, valid] at eq
      rcases eq with ⟨rfl, rfl⟩
      simp only [Outstanding, put, ite_true] at *
      rintro ⟨_, next, lookup, _, below, _⟩
      have same := Option.some.inj lookup
      subst next
      simp only at below
      omega
    · simp [step, eventStream, opened, found, streamEvent, valid] at eq
      rcases eq with ⟨rfl, rfl⟩
      simp [Outstanding]
  · by_cases critical : Critical s.kind
    · simp [step, eventStream, opened, found, streamEvent, critical] at eq
      rcases eq with ⟨rfl, rfl⟩
      simp [Outstanding]
    · by_cases request : s.kind = .request
      · simp [step, eventStream, opened, found, streamEvent, request, Critical] at eq
        rcases eq with ⟨rfl, rfl⟩
        simp [Outstanding, put]
      · simp [step, eventStream, opened, found, streamEvent, critical, request] at eq
        rcases eq with ⟨rfl, rfl⟩
        simp [Outstanding, put]
  · simp [step, opened] at eq
    rcases eq with ⟨rfl, rfl⟩
    simp [Outstanding]

/- RFC 9114 section 6: under the explicitly stated QUIC service fairness,
   every transmitted prefix eventually is acknowledged or aborted. -/
theorem delivery_progress (limits : Limits) : DeliveryProgress limits := by
  intro run fair start id through _initial
  by_cases eventual : Eventually start (fun n => ¬ Outstanding (run.state n) id through)
  · exact eventual
  · have remains : ∀ n, start ≤ n → Outstanding (run.state n) id through := by
      intro n after
      by_cases outstanding : Outstanding (run.state n) id through
      · exact outstanding
      · exact False.elim (eventual ⟨n, after, outstanding⟩)
    obtain ⟨n, after, taken⟩ := fair id through start remains
    exact ⟨n + 1, Nat.le_trans after (Nat.le_succ n),
      transport_service limits _ _ id through _ _ (remains n after) taken
        (run.live n (remains n after).1)⟩

/- RFC 9114 section 6.2.1: start asks QUIC for the control stream. -/
theorem start_step (limits : Limits) (c a : Connection) (o : List Output)
    (live : c.state = .open) (requested : c.openControl = true)
    (h : Step limits c .start a o) : a.openControl = false ∧ a.openingControl = true := by
  rcases step_after limits c a _ o h with ⟨o', engine⟩ | ⟨_, _, _, ev, _⟩ | ⟨_, ev, _⟩ |
      ⟨_, notStart, _⟩ | ⟨_, _, _, _, _, ev, _⟩ | ⟨_, _, _, _, _, ev, _⟩
  · simp [step, live, requested] at engine
    obtain ⟨rfl, _⟩ := engine
    exact ⟨rfl, rfl⟩
  all_goals first | exact absurd rfl notStart | cases ev

/- RFC 9114 sections 6.2.1 and 7.2.4.2: a local stream opening either fails
   the connection or sends the stream type and SETTINGS as its first frame. -/
theorem opened_local_shape (limits : Limits) (c : Connection) (j : Nat) :
    (opened limits c j true).1.state = .closed ∨
    ((opened limits c j true).2 =
        [.streamType j 0, .send j (.settings (defaultSettings limits.fields))] ∧
      (opened limits c j true).1.state = c.state) := by
  simp only [opened]
  (repeat' split) <;> simp_all [fail, put]

theorem opened_local_step (limits : Limits) (c a : Connection) (o : List Output) (j : Nat)
    (live : c.state = .open) (h : Step limits c (.opened j true) a o) :
    a.state = .closed ∨ ∃ id ss, o = [.streamType id 0, .send id (.settings ss)] := by
  have notClosed : c.state ≠ .closed := by simp [live]
  have hs : step limits c (.opened j true) = some (opened limits c j true) := by
    simp [step, notClosed]
  cases h with
  | rule h' =>
    rw [hs] at h'
    have h'' := Option.some.inj h'
    rcases opened_local_shape limits c j with closed | ⟨outs, _⟩
    · left; rw [h''] at closed; exact closed
    · right; rw [h''] at outs; exact ⟨j, _, outs⟩
  | errorResponse _ _ _ _ h' _ =>
    rw [hs] at h'
    have h'' := Option.some.inj h'
    rcases opened_local_shape limits c j with closed | ⟨outs, _⟩
    · rw [h''] at closed; simp [cancelWith, put, live] at closed
    · rw [h''] at outs
      simp only [cancelWith, abortOutputs] at outs
      split at outs <;> split at outs <;> simp at outs
  | otherStatus _ h' _ =>
    rw [hs] at h'
    have h'' := Option.some.inj h'
    rcases opened_local_shape limits c j with closed | ⟨outs, _⟩
    · rw [h''] at closed; simp [respondEarly, put, live] at closed
    · rw [h''] at outs; simp [respondEarly, responseOutputs] at outs
  | finishAfterPeerReset ev => cases ev
  | settings _ _ => exact Or.inr ⟨_, _, rfl⟩
  | goaway ev => cases ev
  | streamAsConnection _ named => simp [eventStream] at named
  | abortUnknown ev => cases ev
  | duplicateSettings ev => cases ev
  | repairLength ev => cases ev
  | excessiveLoad _ susp => simp [Suspicious] at susp

/- RFC 9114 section 6.2.1: once QUIC reports a fresh server-initiated
   unidirectional stream for the requested control stream, SETTINGS goes out. -/
theorem opened_fresh_step (limits : Limits) (c a : Connection) (o : List Output) (j : Nat)
    (live : c.state = .open) (requested : c.openingControl = true) (unused : c.used j = false)
    (empty : c.streams j = none) (integer : VarInt j) (local3 : j % 4 = 3)
    (h : Step limits c (.opened j true) a o) :
    ∃ id ss, o = [.streamType id 0, .send id (.settings ss)] := by
  rcases opened_local_step limits c a o j live h with closed | sent
  · exfalso
    have opens : (opened limits c j true).1.state = c.state := by
      simp [opened, unused, empty, integer, local3, requested, put]
    rcases step_after limits c a _ o h with ⟨o', engine⟩ | ⟨_, _, _, ev, _⟩ | ⟨_, ev, _⟩ |
        ⟨_, _, notOpened, _⟩ | ⟨_, _, _, _, _, ev, _⟩ | ⟨_, _, _, _, _, ev, _⟩
    · have notClosed : c.state ≠ .closed := by simp [live]
      simp only [step, notClosed, ↓reduceIte, Option.some.injEq] at engine
      have ha := congrArg Prod.fst engine
      simp only at ha
      rw [← ha, opens, live] at closed
      cases closed
    all_goals first | exact absurd rfl (notOpened j) | cases ev
  · exact sent

theorem first_flip (f : Nat → Bool) (h0 : f 0 = true) :
    ∀ n, f n = false → ∃ j, f j = true ∧ f (j + 1) = false := by
  intro n
  induction n with
  | zero => intro h; rw [h0] at h; cases h
  | succ n ih =>
    intro h
    cases hn : f n with
    | false => exact ih hn
    | true => exact ⟨n, hn, h⟩

/- RFC 9114 sections 6.2.1 and 7.2.4.2: under SettingsFair the control
   stream opens and SETTINGS is sent, unless the connection closes first. -/
theorem settings_progress (limits : Limits) : SettingsProgress limits := by
  intro run fair
  by_cases done : Eventually 0 (fun n => (run.state n).state = .closed ∨
      ∃ id ss, run.outputs n = [.streamType id 0, .send id (.settings ss)])
  · exact done
  have openAt : ∀ n, (run.state n).state = .open := fun n => by
    cases hs : (run.state n).state with
    | «open» => rfl
    | closed => exact absurd ⟨n, Nat.zero_le _, Or.inl hs⟩ done
  have noSettings : ∀ n id ss, run.outputs n ≠ [.streamType id 0, .send id (.settings ss)] :=
    fun n id ss hx => done ⟨n, Nat.zero_le _, Or.inr ⟨id, ss, hx⟩⟩
  have init : (run.state 0).openControl = true := by rw [run.initial]
  obtain ⟨n, flipped⟩ : ∃ n, (run.state n).openControl = false := by
    by_cases ex : ∃ n, (run.state n).openControl = false
    · exact ex
    · have all : ∀ n, (run.state n).openControl = true := fun n => by
        cases hc : (run.state n).openControl
        · exact absurd ⟨n, hc⟩ ex
        · rfl
      obtain ⟨k, _, taken⟩ := fair.1 0 (fun n _ => ⟨openAt n, all n⟩)
      have hstep := run.live k (openAt k)
      rw [taken] at hstep
      have := (start_step limits _ _ _ (openAt k) (all k) hstep).1
      rw [all (k + 1)] at this
      cases this
  obtain ⟨j, before, after⟩ := first_flip (fun n => (run.state n).openControl) init n flipped
  have before : (run.state j).openControl = true := before
  have after : (run.state (j + 1)).openControl = false := after
  have startAt : run.event j = .start := by
    by_cases hev : run.event j = .start
    · exact hev
    · have := (step_same limits _ _ _ _ (openAt j) (run.live j (openAt j))).2.1 (Or.inl hev)
      rw [before, after] at this
      cases this
  have opening : (run.state (j + 1)).openingControl = true := by
    have hstep := run.live j (openAt j)
    rw [startAt] at hstep
    exact (start_step limits _ _ _ (openAt j) before hstep).2
  have flag : ∀ k, (run.state (j + 1 + k)).openControl = false := by
    intro k
    induction k with
    | zero => exact after
    | succ k ih =>
      have := (step_same limits _ _ _ _ (openAt _) (run.live _ (openAt _))).2.1 (Or.inr ih)
      rw [← Nat.add_assoc, this, ih]
  have keep : ∀ k, (run.state (j + 1 + k)).openingControl = true := by
    intro k
    induction k with
    | zero => exact opening
    | succ k ih =>
      have live := openAt (j + 1 + k)
      have hstep := run.live _ live
      by_cases hev : ∃ id, run.event (j + 1 + k) = .opened id true
      · obtain ⟨id, hid⟩ := hev
        rw [hid] at hstep
        rcases opened_local_step limits _ _ _ id live hstep with closed | ⟨id', ss, outs⟩
        · rw [openAt] at closed; cases closed
        · exact absurd outs (noSettings _ id' ss)
      · have := (step_same limits _ _ _ _ live hstep).2.2 (fun id h => hev ⟨id, h⟩)
          (Or.inr (flag k))
        rw [← Nat.add_assoc, this, ih]
  obtain ⟨k, le, id, hev, local3, integer, unused, empty⟩ := fair.2 (j + 1) (fun n le => by
    refine ⟨openAt n, ?_⟩
    have := keep (n - (j + 1))
    rwa [Nat.add_sub_of_le le] at this)
  have requested := keep (k - (j + 1))
  rw [Nat.add_sub_of_le le] at requested
  have hstep := run.live k (openAt k)
  rw [hev] at hstep
  obtain ⟨id', ss, outs⟩ := opened_fresh_step limits _ _ _ id (openAt k) requested unused empty
    integer local3 hstep
  exact absurd outs (noSettings k id' ss)


#print axioms transition_total
#print axioms data_only_in_body
#print axioms no_headers_after_trailers
#print axioms terminal_accepts_only_reset
#print axioms put_other
#print axioms put_same
#print axioms cancellation_retains_admission
#print axioms processed_cancellation
#print axioms admission_bounds
#print axioms declared_body_complete
#print axioms settings_unique
#print axioms defaultSettings_permitted
#print axioms settings_not_repeated
#print axioms missing_settings_error
#print axioms accepted_settings_bounded
#print axioms oversized_header_answered
#print axioms data_size_not_excessive
#print axioms critical_stream_fin_error
#print axioms unknown_reset_equivalent
#print axioms unexpected_reset_equivalent
#print axioms control_stop_sending_error
#print axioms goaway_nonincreasing
#print axioms max_push_nondecreasing
#print axioms control_unique
#print axioms encoder_unique
#print axioms decoder_unique
#print axioms no_encoder_instruction
#print axioms zero_capacity_is_an_encoder_instruction
#print axioms decoder_only_cancellation
#print axioms decoded_prefix_zero
#print axioms dynamic_index_rejected
#print axioms literal_roundtrip
#print axioms write_respects_credit
#print axioms write_credit_conserved
#print axioms deliveredData_append
#print axioms drain_preserves
#print axioms drain_credit
#print axioms data_never_lost
#print axioms data_overrun_rejected
#print axioms cookies_joined
#print axioms connect_needs_port
#print axioms stopped_exactly_closed
#print axioms step_permitted
#print axioms open_total
#print axioms closed_no_step
#print axioms respondEarly_state
#print axioms step_after
#print axioms rowNext_same
#print axioms rowStep_self
#print axioms same_put
#print axioms local_put
#print axioms facts_fail
#print axioms facts_rows
#print axioms facts_self
#print axioms facts_of
#print axioms facts_of_kind
#print axioms facts_none
#print axioms facts_cancelWith
#print axioms facts_respondEarly
#print axioms facts_keepResponding
#print axioms facts_controlFrame
#print axioms facts_requestFrame
#print axioms facts_answer
#print axioms facts_write
#print axioms facts_finishRequest
#print axioms facts_finishResponse
#print axioms facts_classifyPrefix
#print axioms facts_streamEvent
#print axioms rowNext_good
#print axioms opened_facts
#print axioms stream_rows
#print axioms step_rows
#print axioms permitted_rows
#print axioms good_step
#print axioms settled_cancelWith
#print axioms due_timer_settles
#print axioms unprocessed_expiry_rejected
#print axioms response_service
#print axioms run_closed
#print axioms run_open_before
#print axioms same_parts
#print axioms step_same
#print axioms run_now_mono
#print axioms run_good
#print axioms not_settled
#print axioms row_persists
#print axioms request_progress
#print axioms response_persists
#print axioms row_kind
#print axioms response_progress
#print axioms transport_service
#print axioms delivery_progress
#print axioms start_step
#print axioms opened_local_shape
#print axioms opened_local_step
#print axioms opened_fresh_step
#print axioms first_flip
#print axioms settings_progress
#print axioms uriChars_mem
#print axioms query_char_visible
#print axioms path_visible
#print axioms scheme_starts_alpha
#print axioms goaway_unprocessed
#print axioms shutdown_permitted
#print axioms sendGoaway_fields
#print axioms shutdown_fields
#print axioms bodyNext_self
#print axioms body_streamEvent
#print axioms step_stream
#print axioms bodyNext_other
#print axioms opened_keeps
#print axioms body_step
#print axioms credit_service
#print axioms engine_same
#print axioms body_engine
#print axioms bodyNext_frame
#print axioms cancel_row
#print axioms too_large_is_stream_error
#print axioms malformed_qpack_stream_error

end
end Http3Spec
