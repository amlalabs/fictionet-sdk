import Http2.Spec.Connection
import Http2.Spec.Connection.Receiving
import Http2.Spec.Connection.Transitions
import Http2.Spec.Layers

section

/-! # HTTP/2: HTTP semantics in HTTP/2 (RFC 9113 sections 6.8, 8, 9.1.1, 10.4)

RFC 9113 section 8 states how HTTP messages are carried in HTTP/2: the frames
of a message on its stream, the fields and pseudo-header fields of its field
sections, malformed messages and how they are treated, the Cookie field,
server push, CONNECT and the Upgrade field. Section 9.1.1 states when a client
reuses a connection, section 10.4 what a pushed response may be used for, and
section 6.8 how a server shuts a connection down gracefully. This file states
those rules over the protocol's own values: the field lists HPACK gives
(`Hpack.Field`), the frames (`Http2.Frame`) and the parts of one message on
its stream (`Part`).

What a field block decodes to is `Http2Connection`'s (RFC 9113 §4.3); the
connection-specific fields and the authority rules for intermediaries are
`Http2Layers`'s (§8.2.2, §8.3.1). -/

namespace Http2.Messages

open Http2.Layers (Bytes Field ascii values one lower connectionSpecific)

/-! ## Field validity (§8.2, §8.2.1) -/

/-- §8.2.1: the octets a field name may not contain: 0x00-0x20, 0x41-0x5a
and 0x7f-0xff. -/
def nameOctetProhibited (b : UInt8) : Bool :=
  b.toNat ≤ 0x20 || (0x41 ≤ b.toNat && b.toNat ≤ 0x5a) || 0x7f ≤ b.toNat

/-- §8.3: a pseudo-header field has a name that starts with a colon. -/
def isPseudo (f : Field) : Bool := f.name.head? == some 0x3a

/- RFC 9113 §8.2.1, verbatim:

   Failure to validate fields can be exploited for request smuggling
   attacks.  In particular, unvalidated fields might enable attacks when
   messages are forwarded using HTTP/1.1 [HTTP/1.1], where characters
   such as carriage return (CR), line feed (LF), and COLON are used as
   delimiters.  Implementations MUST perform the following minimal
   validation of field names and values:

   *  A field name MUST NOT contain characters in the ranges 0x00-0x20,
      0x41-0x5a, or 0x7f-0xff (all ranges inclusive).  This specifically
      excludes all non-visible ASCII characters, ASCII SP (0x20), and
      uppercase characters ('A' to 'Z', ASCII 0x41 to 0x5a).

   *  With the exception of pseudo-header fields (Section 8.3), which
      have a name that starts with a single colon, field names MUST NOT
      include a colon (ASCII COLON, 0x3a).
-/

/-- §8.2.1, the first two items of the minimal validation: no octet of the
name in the prohibited ranges, and no colon, except the single colon that
starts the name of a pseudo-header field. -/
def nameMinimalOk (n : Bytes) : Bool :=
  n.all (fun b => !nameOctetProhibited b) &&
    (match n with
     | 0x3a :: rest => !rest.contains 0x3a
     | _ => !n.contains 0x3a)

/-- §8.2.1: SP (0x20) or HTAB (0x09). -/
def asciiWhitespace (b : UInt8) : Bool := b == 0x20 || b == 0x09

/- RFC 9113 §8.2.1, verbatim:

   *  A field value MUST NOT contain the zero value (ASCII NUL, 0x00),
      line feed (ASCII LF, 0x0a), or carriage return (ASCII CR, 0x0d) at
      any position.

   *  A field value MUST NOT start or end with an ASCII whitespace
      character (ASCII SP or HTAB, 0x20 or 0x09).
-/

/-- §8.2.1, the last two items of the minimal validation: no NUL, LF or CR
at any position, and no SP or HTAB at the start or the end. -/
def valueMinimalOk (v : Bytes) : Bool :=
  !v.contains 0x00 && !v.contains 0x0a && !v.contains 0x0d &&
    !(v.head?.any asciiWhitespace) && !(v.getLast?.any asciiWhitespace)

/- RFC 9113 §8.2.1, verbatim:

   A request or response that contains a field that violates any of
   these conditions MUST be treated as malformed (Section 8.1.1).  In
   particular, an intermediary that does not process fields when
   forwarding messages MUST NOT forward fields that contain any of the
   values that are listed as prohibited above.
-/

/-- §8.2.1: "Implementations MUST perform the following minimal validation of
field names and values". -/
def fieldMinimalOk (f : Field) : Bool := nameMinimalOk f.name && valueMinimalOk f.value

/- RFC 9110 §5.6.2, verbatim:

   Tokens are short textual identifiers that do not include whitespace
   or delimiters.

     token          = 1*tchar

     tchar          = "!" / "#" / "$" / "%" / "&" / "'" / "*"
                    / "+" / "-" / "." / "^" / "_" / "`" / "|" / "~"
                    / DIGIT / ALPHA
                    ; any VCHAR, except delimiters

   Many HTTP field values are defined using common syntax components,
   separated by whitespace or specific delimiting characters.
   Delimiters are chosen from the set of US-ASCII visual characters not
   allowed in a token (DQUOTE and "(),/:;<=>?@[\]{}").
-/

/-- RFC 9110 §5.6.2: tchar. -/
def tchar (b : UInt8) : Bool :=
  (0x30 ≤ b.toNat && b.toNat ≤ 0x39) || (0x41 ≤ b.toNat && b.toNat ≤ 0x5a) ||
    (0x61 ≤ b.toNat && b.toNat ≤ 0x7a) || (ascii "!#$%&'*+-.^_`|~").contains b

/-- RFC 9110 §5.6.2: token = 1*tchar. -/
def token (bs : Bytes) : Bool := !bs.isEmpty && bs.all tchar

/-- RFC 9110 §5.5: field-vchar = VCHAR / obs-text, with VCHAR %x21-7E and
obs-text %x80-FF. -/
def fieldVchar (b : UInt8) : Bool := (0x21 ≤ b.toNat && b.toNat ≤ 0x7e) || 0x80 ≤ b.toNat

/- RFC 9110 §5.5, verbatim:

   HTTP field values consist of a sequence of characters in a format
   defined by the field's grammar.  Each field's grammar is usually
   defined using ABNF ([RFC5234]).

     field-value    = *field-content
     field-content  = field-vchar
                      [ 1*( SP / HTAB / field-vchar ) field-vchar ]
     field-vchar    = VCHAR / obs-text
     obs-text       = %x80-FF

   A field value does not include leading or trailing whitespace.  When
   a specific version of HTTP allows such whitespace to appear in a
   message, a field parsing implementation MUST exclude such whitespace
   prior to evaluating the field value.
-/

/-- RFC 9110 §5.5: field-value = *field-content, field-content = field-vchar
[ 1*( SP / HTAB / field-vchar ) field-vchar ]: every octet is SP, HTAB or a
field-vchar, and the value neither starts nor ends with SP or HTAB. -/
def fieldValue (v : Bytes) : Bool :=
  v.all (fun b => asciiWhitespace b || fieldVchar b) &&
    !(v.head?.any asciiWhitespace) && !(v.getLast?.any asciiWhitespace)

/- RFC 9113 §8.2.1, verbatim:

   The definitions of field names and values in HTTP prohibit some
   characters that HPACK might be able to convey.  HTTP/2
   implementations SHOULD validate field names and values according to
   their definitions in Sections 5.1 and 5.5 of [HTTP], respectively,
   and treat messages that contain prohibited characters as malformed
   (Section 8.1.1).

      |  Note: An implementation that validates fields according to the
      |  definitions in Sections 5.1 and 5.5 of [HTTP] only needs an
      |  additional check that field names do not include uppercase
      |  characters.

      |  Note: Field values that are not valid according to the
      |  definition of the corresponding field do not cause a request to
      |  be malformed; the requirements above only apply to the generic
      |  syntax for fields as defined in Section 5 of [HTTP].
-/

/-- §8.2.1: "HTTP/2 implementations SHOULD validate field names and values
according to their definitions in Sections 5.1 and 5.5 of [HTTP]", and the
note: such an implementation "only needs an additional check that field names
do not include uppercase characters". A regular field name is a token (RFC
9110 §5.1: field-name = token) without uppercase; pseudo-header field names
are checked against the defined ones (`pseudoValid`). -/
def fieldRecommendedOk (f : Field) : Bool :=
  (isPseudo f || (token f.name && !f.name.any (fun b => 0x41 ≤ b.toNat && b.toNat ≤ 0x5a))) &&
    fieldValue f.value

/-! ## Pseudo-header fields (§8.3, §8.3.1, §8.3.2, §8.6) -/

/- RFC 9113 §8.3, verbatim:

   HTTP/2 uses special pseudo-header fields beginning with a ':'
   character (ASCII 0x3a) to convey message control data (see
   Section 6.2 of [HTTP]).
-/

/-- §8.3: the field section a field block carries, which fixes the
pseudo-header fields defined for it. -/
inductive Section where
  | request
  | response
  | trailers
  deriving DecidableEq, Repr

/- RFC 9113 §8.3, verbatim:

   Pseudo-header fields are not HTTP header fields.  Endpoints MUST NOT
   generate pseudo-header fields other than those defined in this
   document.  Note that an extension could negotiate the use of
   additional pseudo-header fields; see Section 5.5.
-/
/- RFC 9113 §8.3.1, verbatim:

   The following pseudo-header fields are defined for HTTP/2 requests:
-/
/- RFC 9113 §8.3.2, verbatim:

   For HTTP/2 responses, a single ":status" pseudo-header field is
   defined that carries the HTTP status code field (see Section 15 of
   [HTTP]).  This pseudo-header field MUST be included in all responses,
   including interim responses; otherwise, the response is malformed
   (Section 8.1.1).
-/

/-- §8.3.1, §8.3.2: the pseudo-header fields this document defines, each for
its section. `negotiated` holds the pseudo-header fields an extension
negotiated for a section (§8.3: "an extension could negotiate the use of
additional pseudo-header fields; see Section 5.5"). -/
def pseudoDefined (negotiated : Section → Bytes → Bool) : Section → Bytes → Bool
  | .request, n =>
    [":method", ":scheme", ":authority", ":path"].any (fun x => n == ascii x) ||
      negotiated .request n
  | .response, n => n == ascii ":status" || negotiated .response n
  | .trailers, _ => false

/- RFC 9113 §8.3, verbatim:

   All pseudo-header fields MUST appear in a field block before all
   regular field lines.  Any request or response that contains a pseudo-
   header field that appears in a field block after a regular field line
   MUST be treated as malformed (Section 8.1.1).
-/

/-- §8.3: pseudo-header fields come first: no pseudo-header field follows a
regular field line. -/
def pseudoFirst : List Field → Bool
  | [] => true
  | f :: rest => if isPseudo f then pseudoFirst rest else rest.all (fun g => !isPseudo g)

/- RFC 9113 §8.3, verbatim:

   The same pseudo-header field name MUST NOT appear more than once in a
   field block.  A field block for an HTTP request or response that
   contains a repeated pseudo-header field name MUST be treated as
   malformed (Section 8.1.1).
-/

/-- §8.3: no pseudo-header field name appears twice. -/
def pseudoUnique (fs : List Field) : Bool :=
  let ns := (fs.filter isPseudo).map (·.name)
  ns.all (fun n => (ns.filter (· == n)).length == 1)

/- RFC 9113 §8.3, verbatim:

   Pseudo-header fields are only valid in the context in which they are
   defined.  Pseudo-header fields defined for requests MUST NOT appear
   in responses; pseudo-header fields defined for responses MUST NOT
   appear in requests.  Pseudo-header fields MUST NOT appear in a
   trailer section.  Endpoints MUST treat a request or response that
   contains undefined or invalid pseudo-header fields as malformed
   (Section 8.1.1).
-/

/-- §8.3: every pseudo-header field is defined for its section, comes before
the regular field lines and appears once. -/
def pseudoValid (negotiated : Section → Bytes → Bool) (s : Section) (fs : List Field) : Bool :=
  (fs.filter isPseudo).all (fun f => pseudoDefined negotiated s f.name) &&
    pseudoFirst fs && pseudoUnique fs

/- RFC 3986 §3.1, verbatim:

      scheme      = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )
-/

/-- RFC 3986 §3.1: scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." ). -/
def schemeValid : Bytes → Bool
  | [] => false
  | b :: rest =>
    ((0x41 ≤ b.toNat && b.toNat ≤ 0x5a) || (0x61 ≤ b.toNat && b.toNat ≤ 0x7a)) &&
      rest.all (fun c => (0x41 ≤ c.toNat && c.toNat ≤ 0x5a) || (0x61 ≤ c.toNat && c.toNat ≤ 0x7a) ||
        (0x30 ≤ c.toNat && c.toNat ≤ 0x39) || c == 0x2b || c == 0x2d || c == 0x2e)

/-- RFC 3986 §2.1: HEXDIG. -/
def hexdig (b : UInt8) : Bool :=
  (0x30 ≤ b.toNat && b.toNat ≤ 0x39) || (0x41 ≤ b.toNat && b.toNat ≤ 0x46) ||
    (0x61 ≤ b.toNat && b.toNat ≤ 0x66)

/-- RFC 3986 §2.3: unreserved = ALPHA / DIGIT / "-" / "." / "_" / "~". -/
def unreserved (b : UInt8) : Bool :=
  (0x41 ≤ b.toNat && b.toNat ≤ 0x5a) || (0x61 ≤ b.toNat && b.toNat ≤ 0x7a) ||
    (0x30 ≤ b.toNat && b.toNat ≤ 0x39) || (ascii "-._~").contains b

/-- RFC 3986 §2.2: sub-delims. -/
def subDelim (b : UInt8) : Bool := (ascii "!$&'()*+,;=").contains b

/- RFC 3986 §3.4, verbatim:

      query       = *( pchar / "/" / "?" )
-/

/- RFC 3986 §3.3, verbatim:

      pchar         = unreserved / pct-encoded / sub-delims / ":" / "@"
-/

/-- RFC 3986 §3.3, §3.4: the octets of path and query, read left to right.
pchar = unreserved / pct-encoded / sub-delims / ":" / "@"; the path also
allows "/", the query "/" and "?". `inQuery` says a "?" has started the
query. -/
def pathQueryChars (inQuery : Bool) : Bytes → Bool
  | [] => true
  | 0x25 :: a :: b :: rest => hexdig a && hexdig b && pathQueryChars inQuery rest
  | 0x25 :: _ => false
  | 0x3f :: rest => pathQueryChars true rest
  | c :: rest =>
    (unreserved c || subDelim c || c == 0x3a || c == 0x40 || c == 0x2f) &&
      pathQueryChars inQuery rest

/- RFC 9113 §8.3.1, verbatim:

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
-/

/-- §8.3.1: ":path" "includes the path and query parts of the target URI (the
absolute-path production and, optionally, a '?' character followed by the
query production; see Section 4.1 of [HTTP]). A request in asterisk form
(for OPTIONS) includes the value '*'". RFC 9110 §4.1: absolute-path = 1*( "/"
segment ). -/
def pathValid (method path : Bytes) : Bool :=
  (path == ascii "*" && method == ascii "OPTIONS") ||
    (path.head? == some 0x2f && pathQueryChars false path)

/-- §8.3.1: the "http" and "https" schemes. -/
def httpScheme (scheme : Bytes) : Bool := scheme == ascii "http" || scheme == ascii "https"

/- RFC 9113 §8.3.1, verbatim:

      ":authority" MUST NOT include the deprecated userinfo subcomponent
      for "http" or "https" schemed URIs.
-/

/-- RFC 3986 §3.2: the userinfo subcomponent is the part of the authority
before an "@". -/
def hasUserinfo (authority : Bytes) : Bool := authority.contains 0x40

/-- RFC 3986 §3.2.3: port = *DIGIT after the last ":" of an authority. A
final piece that is not all digits (such as the end of an IP literal,
"[::1]") is no port. -/
def splitPort (a : Bytes) : Bytes × Option Bytes :=
  match a.reverse.splitOn 0x3a with
  | p :: rest@(_ :: _) =>
    if p.all (fun d => 0x30 ≤ d.toNat && d.toNat ≤ 0x39) then
      (([0x3a] : Bytes).intercalate rest |>.reverse, some p.reverse)
    else (a, none)
  | _ => (a, none)

/- RFC 9113 §8.5, verbatim:

   *  The ":authority" pseudo-header field contains the host and port to
      connect to (equivalent to the authority-form of the request-target
      of CONNECT requests; see Section 3.2.3 of [HTTP/1.1]).
-/

/-- RFC 9113 §8.5: the ":authority" pseudo-header field "contains the host and
port to connect to (equivalent to the authority-form of the request-target of
CONNECT requests; see Section 3.2.3 of [HTTP/1.1])". RFC 9112 §3.2.3:
authority-form = uri-host ":" port. -/
def connectAuthority (a : Bytes) : Bool :=
  !hasUserinfo a && match splitPort a with
    | (host, some _) => !host.isEmpty
    | (_, none) => false

/- RFC 9113 §8.3.1, verbatim:

   *  The ":method" pseudo-header field includes the HTTP method
      (Section 9 of [HTTP]).

   All HTTP/2 requests MUST include exactly one valid value for the
   ":method", ":scheme", and ":path" pseudo-header fields, unless they
   are CONNECT requests (Section 8.5).  An HTTP request that omits
   mandatory pseudo-header fields is malformed (Section 8.1.1).
-/
/- RFC 9113 §8.5, verbatim:

   In HTTP/2, the CONNECT method establishes a tunnel over a single
   HTTP/2 stream to a remote host, rather than converting the entire
   connection to a tunnel.  A CONNECT header section is constructed as
   defined in Section 8.3.1 ("Request Pseudo-Header Fields"), with a few
   differences.  Specifically:

   *  The ":method" pseudo-header field is set to CONNECT.

   *  The ":scheme" and ":path" pseudo-header fields MUST be omitted.

   *  The ":authority" pseudo-header field contains the host and port to
      connect to (equivalent to the authority-form of the request-target
      of CONNECT requests; see Section 3.2.3 of [HTTP/1.1]).

   A CONNECT request that does not conform to these restrictions is
   malformed (Section 8.1.1).
-/

/-- §8.3.1, §8.5: the control data of a request. A CONNECT request has
":method" CONNECT, an ":authority" with host and port and neither ":scheme"
nor ":path". Any other
request has exactly one valid ":method", ":scheme" and ":path", a ":path" that
is not empty for "http" or "https", and no userinfo in an ":authority" for
"http" or "https". -/
def requestControlValid (fs : List Field) : Bool :=
  match one fs ":method" with
  | none => false
  | some m =>
    token m &&
    if m == ascii "CONNECT" then
      values fs ":scheme" == [] && values fs ":path" == [] &&
        (match one fs ":authority" with
         | some a => connectAuthority a
         | none => false)
    else
      match one fs ":scheme", one fs ":path" with
      | some scheme, some path =>
        schemeValid scheme && pathValid m path &&
          (values fs ":authority").length ≤ 1 &&
          !(httpScheme scheme && (values fs ":authority").any hasUserinfo)
      | _, _ => false

/-- RFC 9110 §15: the status code is three digits. -/
def statusCode (v : Bytes) : Option Nat :=
  match v with
  | [a, b, c] =>
    if [a, b, c].all (fun d => 0x30 ≤ d.toNat && d.toNat ≤ 0x39) then
      some ((a.toNat - 0x30) * 100 + (b.toNat - 0x30) * 10 + (c.toNat - 0x30))
    else none
  | _ => none

/- RFC 9113 §8.3.2, verbatim:

   For HTTP/2 responses, a single ":status" pseudo-header field is
   defined that carries the HTTP status code field (see Section 15 of
   [HTTP]).  This pseudo-header field MUST be included in all responses,
   including interim responses; otherwise, the response is malformed
   (Section 8.1.1).

   HTTP/2 responses implicitly have a protocol version of "2.0".
-/
/- RFC 9113 §8.6, verbatim:

   HTTP/2 does not support the 101 (Switching Protocols) informational
   status code (Section 15.2.2 of [HTTP]).
-/

/-- §8.3.2: exactly one ":status". RFC 9113 §8.6: "HTTP/2 does not support the
101 (Switching Protocols) informational status code". RFC 9110 §15: status
codes are 100 to 599. -/
def responseStatus (fs : List Field) : Option Nat :=
  match one fs ":status" with
  | some v => match statusCode v with
    | some n => if 100 ≤ n && n ≤ 599 && n != 101 then some n else none
    | none => none
  | none => none

/-! ## Messages on a stream (§8.1, §8.1.1) -/

/- RFC 9113 §8.1, verbatim:

   An HTTP message (request or response) consists of:

   1.  one HEADERS frame (followed by zero or more CONTINUATION frames)
       containing the header section (see Section 6.3 of [HTTP]),

   2.  zero or more DATA frames containing the message content (see
       Section 6.4 of [HTTP]), and

   3.  optionally, one HEADERS frame (followed by zero or more
       CONTINUATION frames) containing the trailer section, if present
       (see Section 6.5 of [HTTP]).
-/

/-- §8.1: one part of an HTTP message on its stream, in the order the
receiver gets them: a complete field block (a HEADERS frame and its
CONTINUATION frames, decoded, with the END_STREAM flag of the HEADERS frame)
or a DATA frame (its data length, padding not counted, and its END_STREAM
flag). -/
inductive Part where
  | fields (fs : List Field) (endStream : Bool)
  | data (length : Nat) (endStream : Bool)
  deriving DecidableEq, Repr

/-- The parts of one message (§8.1) as the frames give them. -/
def Part.endStream : Part → Bool
  | .fields _ e | .data _ e => e

/- RFC 9110 §8.6, verbatim:

     Content-Length = 1*DIGIT
-/

/-- RFC 9110 §8.6: Content-Length = 1*DIGIT. -/
def decimal (v : Bytes) : Option Nat :=
  if !v.isEmpty && v.all (fun d => 0x30 ≤ d.toNat && d.toNat ≤ 0x39) then
    some (v.foldl (fun n d => 10 * n + (d.toNat - 0x30)) 0)
  else none

/- RFC 9113 §8.1.1, verbatim:

   A request or response that includes message content can include a
   content-length header field.  A request or response is also malformed
   if the value of a content-length header field does not equal the sum
   of the DATA frame payload lengths that form the content, unless the
   message is defined as having no content.  For example, 204 or 304
   responses contain no content, as does the response to a HEAD request.
   A response that is defined to have no content, as described in
   Section 6.4.1 of [HTTP], MAY have a non-zero content-length header
   field, even though no content is included in DATA frames.
-/

/-- RFC 9113 §8.1.1: "A request or response is also malformed if the value of a
content-length header field does not equal the sum of the DATA frame payload
lengths that form the content, unless the message is defined as having no
content." `noContent` says the message is defined to have no content (RFC
9110 §6.4.1: a response to HEAD, a 204 or a 304 response). Only a
content-length value that is a number is compared: §8.2.1, note: "Field
values that are not valid according to the definition of the corresponding
field do not cause a request to be malformed". -/
def lengthMismatch (noContent : Bool) (fs : List Field) (content : Nat) : Bool :=
  !noContent && (values fs "content-length").any (fun v => match decimal v with
    | some n => n != content
    | none => false)

/- RFC 9113 §8.1.1, verbatim:

   A malformed request or response is one that is an otherwise valid
   sequence of HTTP/2 frames but is invalid due to the presence of
   extraneous frames, prohibited fields or pseudo-header fields, the
   absence of mandatory pseudo-header fields, the inclusion of uppercase
   field names, or invalid field names and/or values (in certain
   circumstances; see Section 8.2).
-/

/- RFC 9113 §8.2.2, verbatim:

   The only exception to this is the TE header field, which MAY be
   present in an HTTP/2 request; when it is, it MUST NOT contain any
   value other than "trailers".
-/

/-- §8.2.2: TE "MAY be present in an HTTP/2 request"; anywhere else it is a
connection-specific field like the others (`Http2.Layers.connectionSpecific`
already holds for TE with a value other than "trailers"). -/
def teOutsideRequest (s : Section) (fs : List Field) : Bool :=
  s != .request && fs.any (fun f => lower f.name == ascii "te")

/-- §8.1.1: the field section `fs` of section kind `s` is malformed on its own:
a prohibited or invalid field (§8.2.1 minimal validation, §8.2.2
connection-specific fields), or undefined, invalid, misplaced or repeated
pseudo-header fields (§8.3), or, for a request or a response, invalid control
data (§8.3.1, §8.3.2, §8.5, §8.6). -/
def sectionMalformed (negotiated : Section → Bytes → Bool) (s : Section) (fs : List Field) : Bool :=
  !fs.all fieldMinimalOk || fs.any (connectionSpecific fs) || teOutsideRequest s fs ||
    !pseudoValid negotiated s fs ||
    (match s with
     | .request => !requestControlValid fs
     | .response => (responseStatus fs).isNone
     | .trailers => false)

/-- §8.1: a response status is informational (1xx). -/
def informational (n : Nat) : Bool := 100 ≤ n && n ≤ 199

/- RFC 9113 §8.1, verbatim:

   An HTTP message (request or response) consists of:

   1.  one HEADERS frame (followed by zero or more CONTINUATION frames)
       containing the header section (see Section 6.3 of [HTTP]),

   2.  zero or more DATA frames containing the message content (see
       Section 6.4 of [HTTP]), and

   3.  optionally, one HEADERS frame (followed by zero or more
       CONTINUATION frames) containing the trailer section, if present
       (see Section 6.5 of [HTTP]).

   The last frame in the sequence bears an END_STREAM flag, noting that
   a HEADERS frame with the END_STREAM flag set can be followed by
   CONTINUATION frames that carry any remaining fragments of the field
   block.

   Trailer fields are carried in a field block that also terminates the
   stream.  That is, trailer fields comprise a sequence starting with a
   HEADERS frame, followed by zero or more CONTINUATION frames, where
   the HEADERS frame bears an END_STREAM flag.  Trailers MUST NOT
   include pseudo-header fields (Section 8.3).  An endpoint that
   receives pseudo-header fields in trailers MUST treat the request or
   response as malformed (Section 8.1.1).

   An endpoint that receives a HEADERS frame without the END_STREAM flag
   set after receiving the HEADERS frame that opens a request or after
   receiving a final (non-informational) status code MUST treat the
   corresponding request or response as malformed (Section 8.1.1).
-/

/-- §8.1, §8.1.1: whether the parts received so far of one request show it
malformed. A request is one HEADERS field block (the header section), zero or
more DATA frames, and optionally one HEADERS field block with END_STREAM (the
trailer section). A second HEADERS without END_STREAM, a third, or a part
after END_STREAM is extraneous; a malformed section or a content-length that
the complete content does not match makes it malformed. -/
def requestMalformed (negotiated : Section → Bytes → Bool) : List Part → Bool
  | [] => false
  | .data .. :: _ => true
  | .fields hs e :: rest =>
    sectionMalformed negotiated .request hs || (e && !rest.isEmpty) ||
      bodyMalformed negotiated hs false 0 rest
where
  /-- The parts after a header section `hs`: DATA, then optional trailers.
  `noContent` says the message has no content; `n` is the content so far. -/
  bodyMalformed (negotiated : Section → Bytes → Bool) (hs : List Field) (noContent : Bool)
      (n : Nat) : List Part → Bool
    | [] => false
    | [.data len true] => lengthMismatch noContent hs (n + len)
    | .data len false :: rest => bodyMalformed negotiated hs noContent (n + len) rest
    | .data _ true :: _ :: _ => true
    | [.fields ts true] =>
      sectionMalformed negotiated .trailers ts || lengthMismatch noContent hs n
    | .fields _ _ :: _ => true

/- RFC 9113 §8.1, verbatim:

   For a response only, a server MAY send any number of interim
   responses before the HEADERS frame containing a final response.  An
   interim response consists of a HEADERS frame (which might be followed
   by zero or more CONTINUATION frames) containing the control data and
   header section of an interim (1xx) HTTP response (see Section 15 of
   [HTTP]).  A HEADERS frame with the END_STREAM flag set that carries
   an informational status code is malformed (Section 8.1.1).

   An endpoint that receives a HEADERS frame without the END_STREAM flag
   set after receiving the HEADERS frame that opens a request or after
   receiving a final (non-informational) status code MUST treat the
   corresponding request or response as malformed (Section 8.1.1).
-/

/-- §8.1, §8.1.1: whether the parts received so far of one response show it
malformed. A response is zero or more interim (1xx) responses, each one
HEADERS field block without END_STREAM, then the final response: one HEADERS
field block, zero or more DATA frames, and optionally trailers.
`requestMethod` is the method of the request it answers; a response to HEAD,
and a 204 or 304 response, is defined to have no content (§8.1.1). -/
def responseMalformed (negotiated : Section → Bytes → Bool) (requestMethod : Bytes) :
    List Part → Bool
  | [] => false
  | .data .. :: _ => true
  | .fields hs e :: rest =>
    sectionMalformed negotiated .response hs ||
      match responseStatus hs with
      | none => true
      | some n =>
        if informational n then e || responseMalformed negotiated requestMethod rest
        else
          (e && !rest.isEmpty) ||
            requestMalformed.bodyMalformed negotiated hs
              (requestMethod == ascii "HEAD" || n == 204 || n == 304) 0 rest

/- RFC 9113 §5.4, verbatim:

   If an endpoint detects multiple different errors, it MAY choose to
   report any one of those errors.  If a frame causes a connection
   error, that error MUST be reported.  Additionally, an endpoint MAY
   use any applicable error code when it detects an error condition; a
   generic error code (such as PROTOCOL_ERROR or INTERNAL_ERROR) can
   always be used in place of more specific error codes.
-/

/-- §8.1.1: "Malformed requests or responses that are detected MUST be
treated as a stream error (Section 5.4.2) of type PROTOCOL_ERROR." On the
stream `id` of a message detected malformed, the endpoint sends RST_STREAM
with PROTOCOL_ERROR, or a code §5.4 lets stand in for it, or treats the
stream error as a connection error (§5.4.1: "an endpoint MAY choose to treat
a stream error as a connection error") and sends GOAWAY. §5.4: "a generic
error code (such as PROTOCOL_ERROR or INTERNAL_ERROR) can always be used in
place of more specific error codes" (`Http2.substitutes`). `sent` is what it
sends in response. -/
def ErrorReported (id : Nat) (required : ErrorCode) (sent : List Frame) : Prop :=
  (∃ e, Frame.rstStream id e ∈ sent ∧ substitutes required e = true) ∨
    ∃ last e dbg, Frame.goaway last e dbg ∈ sent ∧ substitutes required e = true

/- RFC 9113 §8.1.1, verbatim:

   Intermediaries that process HTTP requests or responses (i.e., any
   intermediary not acting as a tunnel) MUST NOT forward a malformed
   request or response.  Malformed requests or responses that are
   detected MUST be treated as a stream error (Section 5.4.2) of type
   PROTOCOL_ERROR.
-/

/-- §8.1.1: a detected malformed message on stream `id` is reported as a
stream error of type PROTOCOL_ERROR. -/
def MalformedReported (id : Nat) (sent : List Frame) : Prop :=
  ErrorReported id .protocolError sent

/- RFC 9113 §8.1.1, verbatim:

   For malformed requests, a server MAY send an HTTP response prior to
   closing or resetting the stream.  Clients MUST NOT accept a malformed
   response.
-/

/-- §8.1.1: "Clients MUST NOT accept a malformed response." The parts of a
response a client passes to its application as a complete response are
never malformed. -/
def ClientAccepts (negotiated : Section → Bytes → Bool) (requestMethod : Bytes)
    (accepted : List Part) : Prop :=
  responseMalformed negotiated requestMethod accepted = false

/- RFC 9113 §8.1.1, verbatim:

   Intermediaries that process HTTP requests or responses (i.e., any
   intermediary not acting as a tunnel) MUST NOT forward a malformed
   request or response.  Malformed requests or responses that are
   detected MUST be treated as a stream error (Section 5.4.2) of type
   PROTOCOL_ERROR.

   Endpoints that progressively process messages might have performed
   some processing before identifying a request or response as
   malformed.  For instance, it might be possible to generate an
   informational or 404 status code without having received a complete
   request.  Similarly, intermediaries might forward incomplete messages
   before detecting errors.  A server MAY generate a final response
   before receiving an entire request when the response does not depend
   on the remainder of the request being correct.
-/

/-- §8.1.1: "Intermediaries that process HTTP requests or responses (i.e.,
any intermediary not acting as a tunnel) MUST NOT forward a malformed request
or response", and "intermediaries might forward incomplete messages before
detecting errors". An intermediary that received `received` forwards the
first `forwarded` parts: none of the parts up to one it forwards already shows
the message malformed. `response` is `some requestMethod` for a response,
`none` for a request. -/
def ForwardAllowed (negotiated : Section → Bytes → Bool) (response : Option Bytes)
    (received : List Part) (forwarded : Nat) : Prop :=
  forwarded ≤ received.length ∧
    ∀ k, 1 ≤ k → k ≤ forwarded →
      (match response with
       | none => requestMalformed negotiated (received.take k)
       | some m => responseMalformed negotiated m (received.take k)) = false

/- RFC 9113 §8.2.1, verbatim:

   A request or response that contains a field that violates any of
   these conditions MUST be treated as malformed (Section 8.1.1).  In
   particular, an intermediary that does not process fields when
   forwarding messages MUST NOT forward fields that contain any of the
   values that are listed as prohibited above.
-/

/-- §8.2.1: "an intermediary that does not process fields when forwarding
messages MUST NOT forward fields that contain any of the values that are
listed as prohibited above." -/
def FieldsForwarded (forwarded : List Field) : Prop :=
  ∀ f ∈ forwarded, fieldMinimalOk f = true

/- RFC 9113 §8.2.1, verbatim:

   When a request message violates one of these requirements, an
   implementation SHOULD generate a 400 (Bad Request) status code (see
   Section 15.5.1 of [HTTP]), unless a more suitable status code is
   defined or the status code cannot be sent (e.g., because the error
   occurs in a trailer field).
-/

/-- §8.2.1: "When a request message violates one of these requirements, an
implementation SHOULD generate a 400 (Bad Request) status code ..., unless a
more suitable status code is defined or the status code cannot be sent (e.g.,
because the error occurs in a trailer field)." A server whose received request
header section `hs` fails the minimal validation answers, when it can answer,
with 400 or with a more suitable status it chose (`moreSuitable`). -/
def BadRequestRecommended (hs : List Field) (moreSuitable : Nat → Bool) (status : Option Nat) :
    Prop :=
  hs.all fieldMinimalOk = false → ∀ n, status = some n → n = 400 ∨ moreSuitable n = true

/- RFC 9113 §8.1, verbatim:

   An HTTP response is complete after the server sends -- or the client
   receives -- a frame with the END_STREAM flag set (including any
   CONTINUATION frames needed to complete a field block).  A server can
   send a complete response prior to the client sending an entire
   request if the response does not depend on any portion of the request
   that has not been sent and received.  When this is true, a server MAY
   request that the client abort transmission of a request without error
   by sending a RST_STREAM with an error code of NO_ERROR after sending
   a complete response (i.e., a frame with the END_STREAM flag set).
   Clients MUST NOT discard responses as a result of receiving such a
   RST_STREAM, though clients can always discard responses at their
   discretion for other reasons.
-/

/-- §8.1: "When this is true, a server MAY request that the client abort
transmission of a request without error by sending a RST_STREAM with an error
code of NO_ERROR after sending a complete response (i.e., a frame with the
END_STREAM flag set). Clients MUST NOT discard responses as a result of
receiving such a RST_STREAM, though clients can always discard responses at
their discretion for other reasons." `complete` says the client received the
whole response before a RST_STREAM with code `resetCode`;
`discardedForThatReset` says the client discards the response because of that
RST_STREAM. -/
def ResponseKept (complete : Bool) (resetCode : ErrorCode) (discardedForThatReset : Bool) : Prop :=
  complete = true → resetCode = .noError → discardedForThatReset = false

end Http2.Messages

end
