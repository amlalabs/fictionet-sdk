import Http3.Spec.ProtoSpec

section

/-!
RFC 9114 sections 4.1.2 and 4.2; RFC 9204 section 7.1.3.

Shared HTTP semantics owns field grammar and repeated Content-Length recovery.
These adapters carry the actual QPACK field lines across that boundary. Their
never-index flags remain attached to the surviving occurrences. Normalization
does not lowercase names, trim pseudo-header values, or repair invalid octets.
The optional repeated-length repair is a receiver choice, not sender permission.
-/

namespace Http3Spec.Fields

abbrev Field := Qpack.FieldLine

def project (field : Field) : HttpSemantics.Field :=
  ⟨semanticsBytes field.name, semanticsBytes field.value⟩

def projectFields (fields : List Field) : List HttpSemantics.Field := fields.map project

/- RFC 9110 §5.1, verbatim:

   A field name labels the corresponding field value as having the
   semantics defined by that name.  For example, the Date header field
   is defined in Section 6.6.1 as containing the origination timestamp
   for the message in which it appears.

     field-name     = token

-/

/- RFC 9110 §5.6.2, verbatim:

   Tokens are short textual identifiers that do not include whitespace
   or delimiters.

     token          = 1*tchar

     tchar          = "!" / "#" / "$" / "%" / "&" / "'" / "*"
                    / "+" / "-" / "." / "^" / "_" / "`" / "|" / "~"
-/

def normalizeOne (field : Field) : Field :=
  { field with value := protocolBytes (HttpSemantics.evaluated (project field)) }

/- RFC 9110 §5.5, verbatim:

   A field value does not include leading or trailing whitespace.  When
   a specific version of HTTP allows such whitespace to appear in a
   message, a field parsing implementation MUST exclude such whitespace
   prior to evaluating the field value.
-/

/- RFC 9114 §10.3, verbatim:

   Similarly, HTTP/3 can transport field values that are not valid.
   While most values that can be encoded will not alter field parsing,
   carriage return (ASCII 0x0d), line feed (ASCII 0x0a), and the null
   character (ASCII 0x00) might be exploited by an attacker if they are
   translated verbatim.  Any request or response that contains a
   character not permitted in a field value MUST be treated as
   malformed.  Valid characters are defined by the "field-content" ABNF
   rule in Section 5.5 of [HTTP].
-/

def normalize (fields : List Field) : List Field := fields.map normalizeOne

def byteSize (fields : List Field) : Nat :=
  (fields.map (fun field => field.name.length + field.value.length)).sum

/-- One linear replacement pass follows one flag scan. The first occurrence
keeps its position. Other names retain their original order and flags. -/
def replaceFirst (target value : Bytes) (never : Bool) : List Field → List Field
  | [] => []
  | field :: rest =>
    if field.name = target then
      { field with value, neverIndex := never } :: rest.filter (fun later => later.name != target)
    else field :: replaceFirst target value never rest

def replaceRepeated (fields : List Field) (target value : Bytes) : List Field :=
  replaceFirst target value (fields.any (fun field => field.name == target && field.neverIndex)) fields

/- RFC 9110 §8.6, verbatim:

   A user agent SHOULD send Content-Length in a request when the method
   defines a meaning for enclosed content and it is not sending
   Transfer-Encoding.  For example, a user agent normally sends Content-
   Length in a POST request even when the value is 0 (indicating empty
   content).  A user agent SHOULD NOT send a Content-Length header field
   when the request message does not contain content and the method
   semantics do not anticipate such data.

   A server MAY send a Content-Length header field in a response to a
   HEAD request (Section 9.3.2); a server MUST NOT send Content-Length
   in such a response unless its field value equals the decimal number
   of octets that would have been sent in the content of a response if
   the same request had used the GET method.

   A server MAY send a Content-Length header field in a 304 (Not
   Modified) response to a conditional GET request (Section 15.4.5); a
   server MUST NOT send Content-Length in such a response unless its
   field value equals the decimal number of octets that would have been
   sent in the content of a 200 (OK) response to the same request.

   A server MUST NOT send a Content-Length header field in any response
   with a status code of 1xx (Informational) or 204 (No Content).  A
   server MUST NOT send a Content-Length header field in any 2xx
   (Successful) response to a CONNECT request (Section 9.3.6).

   Aside from the cases defined above, in the absence of Transfer-
   Encoding, an origin server SHOULD send a Content-Length header field
   when the content size is known prior to sending the complete header
   section.  This will allow downstream recipients to measure transfer
   progress, know when a received message is complete, and potentially
   reuse the connection for additional requests.

   Any Content-Length field value greater than or equal to zero is
   valid.  Since there is no predefined limit to the length of content,
   a recipient MUST anticipate potentially large decimal numerals and
   prevent parsing errors due to integer conversion overflows or
   precision loss due to integer conversion (Section 17.5).

   As a result, a sender MUST NOT forward a message with a Content-
   Length header field value that is known to be incorrect.

   Likewise, a sender MUST NOT forward a message with a Content-Length
   header field value that does not match the ABNF above, with one
   exception: a recipient of a Content-Length header field value
   consisting of the same decimal value repeated as a comma-separated
   list (e.g, "Content-Length: 42, 42") MAY either reject the message as
   invalid or replace that invalid field value with a single instance of
   the decimal value, since this likely indicates that a duplicate was
   generated or combined by an upstream message processor.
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

/- RFC 9114 §4.3, verbatim:

   Like HTTP/2, HTTP/3 employs a series of pseudo-header fields, where
   the field name begins with the : character (ASCII 0x3a).  These
   pseudo-header fields convey message control data; see Section 6.2 of
   [HTTP].

   Pseudo-header fields are not HTTP fields.  Endpoints MUST NOT
   generate pseudo-header fields other than those defined in this
   document.  However, an extension could negotiate a modification of
   this restriction; see Section 9.

   Pseudo-header fields are only valid in the context in which they are
   defined.  Pseudo-header fields defined for requests MUST NOT appear
   in responses; pseudo-header fields defined for responses MUST NOT
   appear in requests.  Pseudo-header fields MUST NOT appear in trailer
   sections.  Endpoints MUST treat a request or response that contains
   undefined or invalid pseudo-header fields as malformed.

   All pseudo-header fields MUST appear in the header section before
   regular header fields.  Any request or response that contains a
   pseudo-header field that appears in a header section after a regular
   header field MUST be treated as malformed.
-/

/-- RFC 9110 section 8.6: only the shared repeated-decimal case authorizes
replacement. In particular, the HTTP/1 empty-member recovery rule is not used.
The field and ordering guard prevents repair from erasing evidence of an
invalid name or pseudo-header placement (RFC 9114 sections 4.1.2 and 4.3). -/
def lengthParts (fields : List Field) : List Wire.Bytes :=
  (HttpSemantics.evaluatedValues (projectFields fields) (HttpSemantics.ascii "content-length")).flatMap
    (fun line => (line.splitOn (Wire.byte 44)).map HttpSemantics.trim)

/- RFC 9110 §7.6.1, verbatim:

   The "Connection" header field allows the sender to list desired
   control options for the current connection.
-/

/- RFC 9114 §4.1, verbatim:

   Transfer codings (see Section 7 of [HTTP/1.1]) are not defined for
   HTTP/3; the Transfer-Encoding header field MUST NOT be used.
-/

/- RFC 9114 §4.2, verbatim:

   HTTP/3 does not use the Connection header field to indicate
   connection-specific fields; in this protocol, connection-specific
   metadata is conveyed by other means.  An endpoint MUST NOT generate
   an HTTP/3 field section containing connection-specific fields; any
   message containing connection-specific fields MUST be treated as
   malformed.
-/

/-- Reuse the first decimal member's exact spelling. Leading zeroes are
legal. No conversion through a bounded machine integer or an unbounded integer
serializer is needed. These parts are a mathematical source-span view. -/
def firstLengthValue (fields : List Field) : Bytes :=
  protocolBytes ((lengthParts fields).headD [])

def repairContentLength (fields : List Field) : List Field :=
  let normalized := normalize fields
  let shared := projectFields normalized
  if shared.all (HttpSemantics.receivedField .http3) && HttpSemantics.pseudoOrder false shared then
    match HttpSemantics.contentLength .http3 shared with
    | .repeated _ => replaceRepeated normalized (Qpack.ascii "content-length") (firstLengthValue normalized)
    | _ => normalized
  else normalized

end Http3Spec.Fields


/-! ## RFC text of rules stated outside this package, or binding other parties

Each block below names the definitions that state it. HTTP field and
pseudo-header rules are stated by the shared HTTP semantics spec
(`specs/http-semantics`, namespace `HttpSemantics`), which this package
imports. -/

/- Binds intermediaries; this specification describes an endpoint, not an intermediary (scope note of `Http3ProtoSpec`). -/
/- RFC 9114 §4.1.2, verbatim:

   Intermediaries that process HTTP requests or responses (i.e., any
   intermediary not acting as a tunnel) MUST NOT forward a malformed
   request or response.  Malformed requests or responses that are
   detected MUST be treated as a stream error of type H3_MESSAGE_ERROR.
-/

/- Stated by: `HttpSemantics.receivedField`, `HttpSemantics.sentField`. -/
/- RFC 9114 §4.2, verbatim:

   Field names are strings containing a subset of ASCII characters.
   Properties of HTTP field names and values are discussed in more
   detail in Section 5.1 of [HTTP].  Characters in field names MUST be
   converted to lowercase prior to their encoding.  A request or
   response containing uppercase characters in field names MUST be
   treated as malformed.
-/

/- Binds intermediaries; this specification describes an endpoint, not an intermediary (scope note of `Http3ProtoSpec`). -/
/- RFC 9114 §4.2, verbatim:

   An intermediary transforming an HTTP/1.x message to HTTP/3 MUST
   remove connection-specific header fields as discussed in
   Section 7.6.1 of [HTTP], or their messages will be treated by other
   HTTP/3 endpoints as malformed.
-/

/- Stated by: `HttpSemantics.pseudoAllowed`. -/
/- RFC 9114 §4.3, verbatim:

   Pseudo-header fields are not HTTP fields.  Endpoints MUST NOT
   generate pseudo-header fields other than those defined in this
   document.  However, an extension could negotiate a modification of
   this restriction; see Section 9.
-/

/- Stated by: `HttpSemantics.sectionValid`. -/
/- RFC 9114 §4.3, verbatim:

   Pseudo-header fields are only valid in the context in which they are
   defined.  Pseudo-header fields defined for requests MUST NOT appear
   in responses; pseudo-header fields defined for responses MUST NOT
   appear in requests.  Pseudo-header fields MUST NOT appear in trailer
   sections.  Endpoints MUST treat a request or response that contains
   undefined or invalid pseudo-header fields as malformed.
-/

/- Stated by: `HttpSemantics.pseudoOrder`. -/
/- RFC 9114 §4.3, verbatim:

   All pseudo-header fields MUST appear in the header section before
   regular header fields.  Any request or response that contains a
   pseudo-header field that appears in a header section after a regular
   header field MUST be treated as malformed.
-/

/- Binds intermediaries; this specification describes an endpoint, not an intermediary (scope note of `Http3ProtoSpec`). -/
/- RFC 9114 §4.3.1, verbatim:

      To ensure that the HTTP/1.1 request line can be reproduced
      accurately, this pseudo-header field MUST be omitted when
      translating from an HTTP/1.1 request that has a request target in
      a method-specific form; see Section 7.1 of [HTTP].  Clients that
      generate HTTP/3 requests directly SHOULD use the :authority
      pseudo-header field instead of the Host header field.  An
      intermediary that converts an HTTP/3 request to HTTP/1.1 MUST
      create a Host field if one is not present in a request by copying
      the value of the :authority pseudo-header field.
-/

/- Stated by: `HttpSemantics.requestPseudo`. -/
/- RFC 9114 §4.3.1, verbatim:

   All HTTP/3 requests MUST include exactly one value for the :method,
   :scheme, and :path pseudo-header fields, unless the request is a
   CONNECT request; see Section 4.4.
-/

/- Stated by: `HttpSemantics.requestPseudo`. -/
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

/- Stated by: `HttpSemantics.responsePseudo`. -/
/- RFC 9114 §4.3.2, verbatim:

   For responses, a single ":status" pseudo-header field is defined that
   carries the HTTP status code; see Section 15 of [HTTP].  This pseudo-
   header field MUST be included in all responses; otherwise, the
   response is malformed (see Section 4.1.2).
-/

/- Stated by: `HttpSemantics.connectAuthority`. -/
/- RFC 9114 §4.4, verbatim:

   A CONNECT request MUST be constructed as follows:

   *  The :method pseudo-header field is set to "CONNECT"

   *  The :scheme and :path pseudo-header fields are omitted

   *  The :authority pseudo-header field contains the host and port to
      connect to (equivalent to the authority-form of the request-target
      of CONNECT requests; see Section 7.1 of [HTTP]).
-/

/- Stated by: `Http3Spec.ConnectTargetRecommended`. -/
/- RFC 9114 §4.4, verbatim:

   Since CONNECT creates a tunnel to an arbitrary server, proxies that
   support CONNECT SHOULD restrict its use to a set of known ports or a
   list of safe request targets; see Section 9.3.6 of [HTTP] for more
   details.
-/

/- Binds the definition of an extension; this specification defines none. -/
/- RFC 9114 §9, verbatim:

   This document does not mandate a specific method for negotiating the
   use of an extension, but it notes that a setting (Section 7.2.4.1)
   could be used for that purpose.  If both peers set a value that
   indicates willingness to use the extension, then the extension can be
   used.  If a setting is used for extension negotiation, the default
   value MUST be defined in such a fashion that the extension is
   disabled if the setting is omitted.
-/

/- Stated by: `HttpSemantics.receivedField`. -/
/- RFC 9114 §10.3, verbatim:

   The HTTP/3 field encoding allows the expression of names that are not
   valid field names in the syntax used by HTTP (Section 5.1 of [HTTP]).
   Requests or responses containing invalid field names MUST be treated
   as malformed.  Therefore, an intermediary cannot translate an HTTP/3
   request or response containing an invalid field name into an HTTP/1.1
   message.
-/

/- QUIC's idle timeout, stated by the QUIC specification. -/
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

end
