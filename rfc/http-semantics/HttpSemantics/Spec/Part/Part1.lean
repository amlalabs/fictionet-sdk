import HttpSemantics.Spec.Exchange

section

/-!
# Shared HTTP semantics

## MUST and MUST NOT table

| RFC section | Rule in this package | Definition |
| --- | --- | --- |
| 9110 2.2, 5.1, 5.5 | Generate syntactically valid field names and values | `fieldName`, `fieldValue`, `sentField` |
| 9110 2.3 | Parse actual generated field/method element lengths; process generated Content-Length numerals exactly | `generatedElements`, `ElementLengths`, `Obligations.generatedLengths` |
| 9110 5.1 | Forward unknown fields except explicit connection/configuration removal | `ForwardFields`, `ForwardedFields` |
| 9110 5.3 | Preserve same-name order; repeat only list-based fields, with Set-Cookie exception | `values`, `SendRepeats`, `SameFields`, `ForwardFields` |
| 9110 5.3 | Do not apply a request until its whole header section is received | `ApplyRequest` |
| 9110 5.4 | Respond with appropriate 4xx for request fields exceeding the server's limits | `RequestFieldLimit` |
| 9110 5.5 | Exclude surrounding whitespace before field evaluation | `trim`, `ReceiveValue`, `evaluated` |
| 9110 5.5 | Reject CR/LF/NUL or replace every occurrence with SP before processing/forwarding | `dangerous`, `repair`, `ReceiveValue`, `ForwardedFields` |
| 9110 5.6.1.1 | Never generate empty list members | `SendList`, `SendListTail` |
| 9110 5.6.1.2 | Parse and ignore reasonable empty list members; count only nonempty members | `ReceiveList`, `ReceiveListTail`, `Conforms.commonLists` |
| 9110 5.6.3 | Never generate BWS; parse and remove received BWS | `SendBws`, `ReceiveBws` |
| 9110 5.6.4 | Interpret quoted-pair as the octet following the backslash | `QuotedBody`, `Quoted` |
| 9110 6.5.1; 9112 7.1.2 | Generate trailers only with field-definition permission and HTTP/1 chunked framing; merge only by explicitly defined safe merge | `SendTrailers`, `SendMessage`, `SentMessageValid`, `MergeTrailer` |
| 9110 6.5.1, 10.1.4; 9112 7.1.2 | Retain advertised trailers; otherwise allow independent trailer discard without removing same-name headers | `ForwardContext`, `ForwardFields`, `ForwardedFields` |
| 9110 6.5.2 | Repeatedly generated trailers have list-based definitions | `RepeatedTrailerDefinition` |
| 9110 7.6.1, 10.1.4 | Name connection-control fields including TE in the actual HTTP/1 Connection; never name end-to-end fields | `SendConnectionOptions`, `SentMessageValid` |
| 9110 7.6.1 | Parse Connection and remove it and all fields it names before forwarding | `ConnectionSyntax`, `ForwardFields` |
| 9110 8.6 | HEAD/304 lengths match hypothetical GET/200; no length in 1xx/204/successful CONNECT | `SendLength` |
| 9112 6.1; 9110 9.3.6 | No Transfer-Encoding in 1xx/204/successful CONNECT responses | `SendTransferEncoding` |
| 9110 8.6 | Exact decimal lengths without overflow or loss of precision; explicit capacity refusal | `decimal`, `contentLength`, `ParseLength` |
| 9110 8.6 | Do not forward known incorrect or invalid lengths; duplicate recovery replaces by one value | `ForwardLength`, `ReceiveLength` |
| 9110 9.1, 15 | Generate token methods and valid status codes on the actual complete message | `method`, `statusValid`, `SentMessageValid` |
| 9110 9.1 | General-purpose servers support GET and HEAD | `GeneralPurposeServer`, `ServerMethods` |
| 9110 9.2.1 | Disable URI-selected unsafe actions when accessed using safe methods | `ResourceAction` |
| 9110 9.2.2 | Proxies do not automatically retry non-idempotent requests | `ProxyRetry` |
| 9110 9.3.2, 9.3.6, 9.3.8, 15.3.6 | HEAD responses, CONNECT requests, TRACE requests and 205 responses have no generated content | `SendContent`, `MethodSend` |
| 9110 9.3.6 | Explicit valid CONNECT port; reject empty or invalid port; ignore successful response length/coding | `connectAuthority`, `ConnectTargetReceived`, `http1Framing` |
| 9110 9.3.7 | OPTIONS content has valid Content-Type on the actual request | `MethodSend`, `SentMessageValid` |
| 9110 9.3.8 | TRACE requests do not disclose sensitive fields | `MethodSend` |
| 9110 15 | Understand classes and treat unknown valid status as class x00 | `statusClass`, `StatusTreatment` |
| 9110 15.2 | Do not send 1xx to the actual HTTP/1.0 peer; clients parse received unsolicited interim sequences | `InterimSend`, `SentMessageValid`, `ResponseSequence`, `ParseResponses`, `Obligations.responseOrder` |
| 9110 15.2 | Proxies forward informational responses unless they requested their generation | `ForwardInterim`, `Obligations.interimForwarding` |
| 9112 6.1, 6.3 items 4, 6, 7 | HTTP/1 request content requires valid Content-Length or final chunked; declared request transfer coding ends in chunked even for empty content | `FinalChunked`, `RequestBodyFramed`, `SendMessage`, `Obligations.sentMessages` |
| 9112 6.1, 6.2 | Do not generate both length and transfer coding; close after answering a request with both | `NoLengthWithTransfer`, `RequestMustClose` |
| 9112 6.1 | Treat an HTTP/1.0 message with Transfer-Encoding as faulty framing and close after processing it, in either role | `OldTransferMustClose`, `Obligations.closeAfterOldTransfer` |
| 9112 6.3 items 2 to 8 | Ordered body-length determination; tunnel ignores length/coding | `http1Framing` |
| 9112 6.3 items 3 to 6 | Remove length when forwarding transfer-coded messages; required error, discard, closure and incomplete actions | `NoLengthWithTransfer`, `FramingFailure`, `ShortBody` |
| 9113 8.2, 8.2.1; 9114 4.2, 10.3 | Lowercase names, mandatory receiver name/value validation; no surrounding whitespace in HTTP/2 | `receivedField`, `sentField`, `sectionFields` |
| 9113 8.2.2; 9114 4.2 | No connection-specific fields; TE only in request headers with sole value trailers | `connectionSpecific`, `sectionFields`, `teValid` |
| 9113 8.2.2; 9114 4.2 | Translating intermediaries remove connection-specific fields | `ToMultiplex` |
| 9113 8.2.3; 9114 4.2.1 | Join split Cookie lines with semicolon SP before leaving HTTP/2 or HTTP/3 context | `cookieValue`, `CookiesDelivered` |
| 9113 8.3; 9114 4.3 | Defined pseudo-headers only, in correct context, before ordinary fields, never in trailers | `pseudoAllowed`, `pseudoOrder`, `sectionFields` |
| 9113 8.3 | Do not repeat a pseudo-header name | `pseudoUnique` |
| 9113 8.3.1; 9114 4.3.1 | Exactly one valid method/scheme/path, except CONNECT; http(s) authority has no userinfo, path nonempty | `requestPseudo`, `RequestControlSent` |
| 9113 8.3.1 | Target authority overrides Host; convey original authority, clients generate matching Host, intermediaries may retain Host and replace it when generating | `targetAuthority`, `AuthorityConveyed`, `RequestControlSent`, `HostFromAuthority` |
| 9113 8.3.1; 9114 4.3.1 | Required authority or Host for a scheme with a mandatory authority, both nonempty; equal when both (HTTP/3); omit method-specific translated authority | `requestPseudo`, `RequestControlSent`, `HostFromAuthority` |
| 9114 4.3.1 | If the target has no authority, omit both :authority and Host; optional-authority schemes allow Host alone when the target has authority | `TargetAuthorityOmitted`, `ReceivedMessageValid`, `RequestControlSent` |
| 9113 8.3.2; 9114 4.3.2 | One valid status in every response, including interim responses | `responsePseudo` |
| 9113 8.5; 9114 4.4 | CONNECT carries authority host/port and omits scheme/path | `requestPseudo` |
| 9113 8.1, 8.1.1; 9114 4.1, 4.1.2 | One header section, DATA, optional terminal trailers; interim before final; length equals content DATA octets except no-content messages | `MessageTail`, `MultiplexMessage`, `ResponseSequence` |
| 9113 8.1.1, 5.4; 9114 4.1.2, 8 | Every malformed message requires version's error; never accept or forward, even after field repair; generic HTTP/2 substitution and connection escalation remain choices | `ReceivedMessageValid`, `ReceiveMessage`, `ForwardedFields`, `MalformedHandling`, `Obligations.receivedMessages` |

## Scope

Generic field syntax (9110 5.1 to 5.6.6), method syntax and common properties
(9.1 to 9.2), status syntax/classes (15 to 15.2), content and framing semantics,
and the unextended HTTP/2 and HTTP/3 control fields. Individual field grammars
(dates, authentication, media types, etc.), resource execution (PUT state changes,
conditional requests, etc.), caching algorithms, URI routing, version negotiation,
compression, frames, stream state, tunnel transport and extension negotiation stay
with their own specifications. This package supplies shared rules those owners
compose with, rather than asserting their implementation obligations are proved.

SHOULDs are separate from MUSTs. The resource-selected empty-list bound, field
limits, extension method properties, extension connection fields, non-http scheme
requirements and field-defined trailer permissions are explicit inputs. None can
override a fixed rule. There is no finite field/method registry, length cap,
implicit Unicode normalization, or implementation translation in this package.

## INTERFACE

Input bytes are exactly `Wire.Bytes`. `Field` carries decoded field-line octets in
order, before generic whitespace evaluation; pseudo-header values stay untouched.
Transport adapters supply complete decompressed sections, unpadded DATA bytes and
explicit termination evidence. They must prove their wire parsing separately.
`Http1FramingInput` is the result of HTTP/1's length and transfer-coding grammars;
it is not permission for conversion glue to implement those grammars. RFC 9112
chunking and HTTP/2/3 frame ordering/error scopes remain in their wire specs.

The resource/application layer supplies which extension methods are safe,
idempotent or cacheable, field-specific safe contexts and trailer/merge permission,
target URI control data, and hypothetical representation lengths. Such information
is outside a generic field parser, and is an argument, never an axiom. HTTP/2
authority normalization is represented by the RFC 3986 relation in `Authority`;
an origin server's additional normalization remains an explicit permitted choice.
`ParseLength` distinguishes a valid numeral exceeding a declared implementation
capacity from an invalid numeral. The semantic value is unbounded Nat; a fixed
machine integer may safely report `exceedsCapacity`, and may never wrap or round.
Actual resource refusal and its response remain visible in the owning engine.

`Implementation` is an observable API for this shared portion. `Conforms` states
its helper obligations. `Obligations`, at the end, also states the requirements on
observable endpoint behavior over every input, including malformed inputs. A future
Rust proof must instantiate those operations with translated functions and pure
type conversion, and discharge each field; this spec does not claim such a proof.
`EndpointInput` and `EndpointResult` separate actual inputs from results. The
total `Implementation.endpoint` operation returns a complete result for every
call, including received malformed messages. Obligations quantify over every
call directly; no independently supplied event list can omit observations.
Generation refusal means no bytes were sent; forwarding refusal means no bytes
were forwarded. A refinement instantiates these results from actual translated
outputs with conversion only. Transport progress remains the engine's duty.

`SendContext` supplies URI provenance, the actual peer's HTTP/1.0 status and
field-specific semantics to the same
`sendMessage` call whose complete output satisfies `SentMessageValid`; it is not
an independent successful helper call. Connection-control and end-to-end metadata
classify the actual generated fields. `forwardFields` supplies the source version,
known length error and `ForwardContext` to `ForwardedFields` on its actual output.
That context records the original message's kind, URI authority, content and
remaining message parts, plus whether this recipient advertised trailer retention
to its source. These are observations of the same message and connection, never
substituted valid input. HTTP/2 and HTTP/3 forwarding requires validity of that
original complete source before cleaning fields. Without advertised retention,
trailers may be discarded independently of same-name headers; retained trailers
remain separate unless an explicit field-defined merge operation is applied.
`completeResponse` consumes the received status octets and returns the parsed
sequence, before an application may ignore unsolicited interim responses.
`Implementation.role` is the actual endpoint configuration. It is not inferred
from a capability result. `receiveElement` is the actual field/method parsing
operation, returning processed octets or refusal, never a synthetic capacity
query. `generatedElements` extracts its length obligations from emitted results;
field-specific and URI parsing capacities remain with those grammar owners.
-/

namespace HttpSemantics

/- RFC 9110 §5.3, verbatim:

   A recipient MAY combine multiple field lines within a field section
   that have the same field name into one field line, without changing
   the semantics of the message, by appending each subsequent field line
   value to the initial field line value in order, separated by a comma
   (",") and optional whitespace (OWS, defined in Section 5.6.3).  For
   consistency, use comma SP.

   The order in which field lines with the same name are received is
   therefore significant to the interpretation of the field value; a
   proxy MUST NOT change the order of these field line values when
   forwarding a message.

   This means that, aside from the well-known exception noted below, a
   sender MUST NOT generate multiple field lines with the same name in a
   message (whether in the headers or trailers) or append a field line
   when a field line of the same name already exists in the message,
   unless that field's definition allows multiple field line values to
   be recombined as a comma-separated list (i.e., at least one
   alternative of the field's definition allows a comma-separated list,
   such as an ABNF rule of #(values) defined in Section 5.6.1).

      |  *Note:* In practice, the "Set-Cookie" header field ([COOKIE])
      |  often appears in a response message across multiple field lines
      |  and does not use the list syntax, violating the above
      |  requirements on multiple field lines with the same field name.
      |  Since it cannot be combined into a single field value,
      |  recipients ought to handle "Set-Cookie" as a special case while
      |  processing fields.  (See Appendix A.2.3 of [Kri2001] for
      |  details.)

   The order in which field lines with differing field names are
   received in a section is not significant.  However, it is good
   practice to send header fields that contain additional control data
   first, such as Host on requests and Date on responses, so that
   implementations can decide when not to handle a message as early as
   possible.

   A server MUST NOT apply a request to the target resource until it
   receives the entire request header section, since later header field
   lines might include conditionals, authentication credentials, or
   deliberately misleading duplicate header fields that could impact
   request processing.
-/

/-- RFC 9110 section 5.3: incomplete headers never authorize application. -/
def ApplyRequest (headerComplete applied : Bool) : Prop := applied = true → headerComplete = true
/- RFC 9110 §5.4, verbatim:

   HTTP does not place a predefined limit on the length of each field
   line, field value, or on the length of a header or trailer section as
   a whole, as described in Section 2.  Various ad hoc limitations on
   individual lengths are found in practice, often depending on the
   specific field's semantics.

   A server that receives a request header field line, field value, or
   set of fields larger than it wishes to process MUST respond with an
   appropriate 4xx (Client Error) status code.  Ignoring such header
   fields would increase the server's vulnerability to request smuggling
   attacks (Section 11.2 of [HTTP/1.1]).

   A client MAY discard or truncate received field lines that are larger
   than the client wishes to process if the field semantics are such
   that the dropped value(s) can be safely ignored without changing the
   message framing or response semantics.
-/

/-- RFC 9110 section 5.4: configured resource limits require an appropriate
client error, never silently ignoring an oversized request field. -/
def RequestFieldLimit (tooLarge : Bool) (response : Option Nat) : Prop :=
  tooLarge = true → ∃ n, response = some n ∧ statusClass n = some .clientError
/- RFC 9110 §6.5.2, verbatim:

   The "Trailer" header field (Section 6.6.2) can be sent to indicate
   fields likely to be sent in the trailer section, which allows
   recipients to prepare for their receipt before processing the
   content.  For example, this could be useful if a field name indicates
   that a dynamic checksum should be calculated as the content is
   received and then immediately checked upon receipt of the trailer
   field value.

   Like header fields, trailer fields with the same name are processed
   in the order received; multiple trailer field lines with the same
   name have the equivalent semantics as appending the multiple values
   as a list of members.  Trailer fields that might be generated more
   than once during a message MUST be defined as a list-based field even
   if each member value is only processed once per field line received.

   At the end of a message, a recipient MAY treat the set of received
   trailer fields as a data structure of name/value pairs, similar to
   (but separate from) the header fields.  Additional processing
   expectations, if any, can be defined within the field specification
   for a field intended for use in trailers.
-/

/-- RFC 9110 section 6.5.2: definitions allowing repeat generation in
trailers are list-based, even when members are processed one per line. -/
def RepeatedTrailerDefinition (repeated listBased : Bool) : Prop := repeated = true → listBased = true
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

   The only exception to this is the TE header field, which MAY be
   present in an HTTP/2 request; when it is, it MUST NOT contain any
   value other than "trailers".

   An intermediary transforming an HTTP/1.x message to HTTP/2 MUST
   remove connection-specific header fields as discussed in
   Section 7.6.1 of [HTTP], or their messages will be treated by other
   HTTP/2 endpoints as malformed (Section 8.1.1).

      |  Note: HTTP/2 purposefully does not support upgrade to another
      |  protocol.  The handshake methods described in Section 3 are
      |  believed sufficient to negotiate the use of alternative
      |  protocols.
-/

/- RFC 9114 §4.2, verbatim:

   HTTP messages carry metadata as a series of key-value pairs called
   "HTTP fields"; see Sections 6.3 and 6.5 of [HTTP].  For a listing of
   registered HTTP fields, see the "Hypertext Transfer Protocol (HTTP)
   Field Name Registry" maintained at <https://www.iana.org/assignments/
   http-fields/>.  Like HTTP/2, HTTP/3 has additional considerations
   related to the use of characters in field names, the Connection
   header field, and pseudo-header fields.

   Field names are strings containing a subset of ASCII characters.
   Properties of HTTP field names and values are discussed in more
   detail in Section 5.1 of [HTTP].  Characters in field names MUST be
   converted to lowercase prior to their encoding.  A request or
   response containing uppercase characters in field names MUST be
   treated as malformed.

   HTTP/3 does not use the Connection header field to indicate
   connection-specific fields; in this protocol, connection-specific
   metadata is conveyed by other means.  An endpoint MUST NOT generate
   an HTTP/3 field section containing connection-specific fields; any
   message containing connection-specific fields MUST be treated as
   malformed.

   The only exception to this is the TE header field, which MAY be
   present in an HTTP/3 request header; when it is, it MUST NOT contain
   any value other than "trailers".

   An intermediary transforming an HTTP/1.x message to HTTP/3 MUST
   remove connection-specific header fields as discussed in
   Section 7.6.1 of [HTTP], or their messages will be treated by other
   HTTP/3 endpoints as malformed.
-/

/-- RFC 9113 section 8.2.2; RFC 9114 section 4.2: translation removes fixed,
Connection-nominated and extension-defined connection fields from both sections.
TE survives only in request headers and only with its permitted value. -/
def ToMultiplex (listBased extra : Bytes → Bool) (site : Section) (source out : List Field) : Prop :=
  SameFields listBased ((source.filter (fun f => !connectionSpecific f.name &&
    !(connectionOptions source).contains (lower f.name) && !extra (lower f.name) &&
    (!sameName f.name (ascii "te") || (site == .request &&
      teValid site [f])))).map (fun f => ⟨lower f.name, trim f.value⟩)) out ∧
  out.all (fun f => f.name == lower f.name) = true
/- RFC 9113 §8.2.3, verbatim:

   To allow for better compression efficiency, the Cookie header field
   MAY be split into separate header fields, each with one or more
   cookie-pairs.  If there are multiple Cookie header fields after
   decompression, these MUST be concatenated into a single octet string
   using the two-octet delimiter of 0x3b, 0x20 (the ASCII string "; ")
   before being passed into a non-HTTP/2 context, such as an HTTP/1.1
   connection, or a generic HTTP server application.
-/

/- RFC 9114 §4.2.1, verbatim:

   [QPACK] describes a variation of HPACK that gives an encoder some
   control over how much head-of-line blocking can be caused by
   compression.  This allows an encoder to balance compression
   efficiency with latency.  HTTP/3 uses QPACK to compress header and
   trailer sections, including the control data present in the header
   section.

   To allow for better compression efficiency, the Cookie header field
   ([COOKIES]) MAY be split into separate field lines, each with one or
   more cookie-pairs, before compression.  If a decompressed field
   section contains multiple cookie field lines, these MUST be
   concatenated into a single byte string using the two-byte delimiter
   of "; " (ASCII 0x3b, 0x20) before being passed into a context other
   than HTTP/2 or HTTP/3, such as an HTTP/1.1 connection, or a generic
   HTTP server application.
-/

/-- RFC 9113 section 8.2.3; RFC 9114 section 4.2.1: Cookie has a special
delimiter and is not a comma-list recombination. -/
def cookieValue (fs : List Field) : Option Bytes :=
  match evaluatedValues fs (ascii "cookie") with
  | [] => none
  | first :: rest => some (rest.foldl (fun acc v => acc ++ ascii "; " ++ v) first)
/- RFC 9113 §8.2.3, verbatim:

   To allow for better compression efficiency, the Cookie header field
   MAY be split into separate header fields, each with one or more
   cookie-pairs.  If there are multiple Cookie header fields after
   decompression, these MUST be concatenated into a single octet string
   using the two-octet delimiter of 0x3b, 0x20 (the ASCII string "; ")
   before being passed into a non-HTTP/2 context, such as an HTTP/1.1
   connection, or a generic HTTP server application.
-/

/- RFC 9114 §4.2.1, verbatim:

   [QPACK] describes a variation of HPACK that gives an encoder some
   control over how much head-of-line blocking can be caused by
   compression.  This allows an encoder to balance compression
   efficiency with latency.  HTTP/3 uses QPACK to compress header and
   trailer sections, including the control data present in the header
   section.

   To allow for better compression efficiency, the Cookie header field
   ([COOKIES]) MAY be split into separate field lines, each with one or
   more cookie-pairs, before compression.  If a decompressed field
   section contains multiple cookie field lines, these MUST be
   concatenated into a single byte string using the two-byte delimiter
   of "; " (ASCII 0x3b, 0x20) before being passed into a context other
   than HTTP/2 or HTTP/3, such as an HTTP/1.1 connection, or a generic
   HTTP server application.
-/

/-- RFC 9113 section 8.2.3; RFC 9114 section 4.2.1: the application/HTTP/1
context receives one Cookie string while all other fields retain their order. -/
def CookiesDelivered (fs out : List Field) : Prop :=
  values out (ascii "cookie") = (cookieValue fs).toList ∧
  ∀ n, sameName n (ascii "cookie") = false → values out n = values fs n
/- RFC 9110 §9.3.6, verbatim:

   A server MUST reject a CONNECT request that targets an empty or
   invalid port number, typically by responding with a 400 (Bad Request)
   status code.
-/

/-- RFC 9110 section 9.3.6: reject an empty or invalid CONNECT port.
The typically recommended 400 is not the only permitted rejection status. -/
def ConnectTargetReceived (target : Bytes) (rejected : Bool) : Prop :=
  connectAuthority target = false → rejected = true
/- RFC 9110 §5, verbatim:

   HTTP uses "fields" to provide data in the form of extensible name/
   value pairs with a registered key namespace.  Fields are sent and
   received within the header and trailer sections of messages
   (Section 6).
-/

/- RFC 9110 §8.6, verbatim:

   The "Content-Length" header field indicates the associated
   representation's data length as a decimal non-negative integer number
   of octets.  When transferring a representation as content, Content-
   Length refers specifically to the amount of data enclosed so that it
   can be used to delimit framing (e.g., Section 6.2 of [HTTP/1.1]).  In
   other cases, Content-Length indicates the selected representation's
   current length, which can be used by recipients to estimate transfer
   time or to compare with previously stored representations.

     Content-Length = 1*DIGIT

   An example is

   Content-Length: 3495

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

   Because Content-Length is used for message delimitation in HTTP/1.1,
   its field value can impact how the message is parsed by downstream
   recipients even when the immediate connection is not using HTTP/1.1.
   If the message is forwarded by a downstream intermediary, a Content-
   Length field value that is inconsistent with the received message
   framing might cause a security failure due to request smuggling or
   response splitting.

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

/- RFC 9110 §15, verbatim:

   The status code of a response is a three-digit integer code that
   describes the result of the request and the semantics of the
   response, including whether the request was successful and what
   content is enclosed (if any).  All valid status codes are within the
   range of 100 to 599, inclusive.

   The first digit of the status code defines the class of response.
   The last two digits do not have any categorization role.  There are
   five values for the first digit:

   *  1xx (Informational): The request was received, continuing process

   *  2xx (Successful): The request was successfully received,
      understood, and accepted

   *  3xx (Redirection): Further action needs to be taken in order to
      complete the request

   *  4xx (Client Error): The request contains bad syntax or cannot be
      fulfilled

   *  5xx (Server Error): The server failed to fulfill an apparently
      valid request

   HTTP status codes are extensible.  A client is not required to
   understand the meaning of all registered status codes, though such
   understanding is obviously desirable.  However, a client MUST
   understand the class of any status code, as indicated by the first
   digit, and treat an unrecognized status code as being equivalent to
   the x00 status code of that class.

   For example, if a client receives an unrecognized status code of 471,
   it can see from the first digit that there was something wrong with
   its request and treat the response as if it had received a 400 (Bad
   Request) status code.  The response message will usually contain a
   representation that explains the status.

   Values outside the range 100..599 are invalid.  Implementations often
   use three-digit integer values outside of that range (i.e., 600..999)
   for internal communication of non-HTTP status (e.g., library errors).
   A client that receives a response with an invalid status code SHOULD
   process the response as if it had a 5xx (Server Error) status code.

   A single request can have multiple associated responses: zero or more
   "interim" (non-final) responses with status codes in the
   "informational" (1xx) range, followed by exactly one "final" response
   with a status code in one of the other ranges.
-/

/-- RFC 9110 sections 5, 8.6, 9 and 15, and the shared version rules above:
operations whose translated implementations must discharge `Conforms`. -/
structure Implementation where
  role : EndpointRole
  endpoint : (input : EndpointInput) → EndpointResult input
  nameValid : Bytes → Bool
  valueValid : Bytes → Bool
  equalName : Bytes → Bytes → Bool
  receiveValue : Bool → Bytes → Option Bytes
  listEmptyLimit : Nat
  receiveList : (Bytes → Bool) → Nat → Option Nat → Bytes → Option (List Bytes)
  lengthCapacity : Option Nat
  length : Version → List Field → ParsedLength
  safeMethod : (Bytes → Bool) → Bytes → Bool
  idempotentMethod : (Bytes → Bool) → (Bytes → Bool) → Bytes → Bool
  cacheableMethod : (Bytes → Bool) → Bytes → Bool
  status : Bytes → Option Nat
  classOf : Nat → Option StatusClass
  treatment : (Nat → Bool) → Nat → Nat
  sectionChoices : SectionChoices
  checkSection : Version → Section → (Bytes → Bool) → (Bytes → Bool) → List Field → Bool
  framing : FramingChoices → Http1FramingInput → Except FramingError BodyFraming
  isComplete : BodyFraming → Completion → Bool
  isStreamComplete : Completion → Bool

end HttpSemantics

end
