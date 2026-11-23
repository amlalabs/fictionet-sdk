import Http2Layers
import Http2Connection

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

/-- §8.1.1: "A request or response is also malformed if the value of a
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

/-! ## Examples -/

/-- §8.2.1: an uppercase name, a colon inside a name, and a CR in a value
fail the minimal validation; a pseudo-header name passes it. -/
example : fieldMinimalOk ⟨ascii "Host", ascii "a"⟩ = false ∧
    fieldMinimalOk ⟨ascii "x:y", ascii "a"⟩ = false ∧
    fieldMinimalOk ⟨ascii "x", ascii "a\rb"⟩ = false ∧
    fieldMinimalOk ⟨ascii ":path", ascii "/"⟩ = true := by decide +kernel

/-- §8.3.1, §8.5: a CONNECT request has ":authority" and no ":scheme" or
":path"; a GET request needs all three of ":method", ":scheme", ":path". -/
example : requestControlValid [⟨ascii ":method", ascii "CONNECT"⟩,
      ⟨ascii ":authority", ascii "example.com:443"⟩] = true ∧
    requestControlValid [⟨ascii ":method", ascii "GET"⟩,
      ⟨ascii ":authority", ascii "example.com"⟩] = false := by decide +kernel

/-- §8.3.1, W6 of the audit: Host and ":authority" are compared for CONNECT
too; "Example.COM:443" and "example.com" name the same "https" authority. -/
example : authorityNormal (ascii "https") (ascii "Example.COM:443") =
    authorityNormal (ascii "https") (ascii "example.com") := by decide +kernel

/-- §8.1: a HEADERS with END_STREAM carrying 100 is malformed; trailers
after a final response are not. -/
example :
    responseMalformed (fun _ _ => false) (ascii "GET")
      [.fields [⟨ascii ":status", ascii "100"⟩] true] = true ∧
    responseMalformed (fun _ _ => false) (ascii "GET")
      [.fields [⟨ascii ":status", ascii "200"⟩] false, .data 3 false,
        .fields [⟨ascii "x", ascii "y"⟩] true] = false := by decide +kernel

end Http2.Messages
