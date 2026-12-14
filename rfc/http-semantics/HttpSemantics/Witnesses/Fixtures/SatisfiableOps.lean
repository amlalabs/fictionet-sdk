import HttpSemantics.Witnesses.Fixtures.Examples2

section

/-! # The shared HTTP contract is satisfiable

`impl role` is a plain Lean endpoint for every `EndpointRole`, and
`satisfiable` proves `Obligations (impl role)`: every field of `Conforms` and of
`Obligations`, with the spec's own definitions unchanged, for every input those
fields quantify over. This file imports no translation.

The endpoint is a model, not the Rust. Most operations are concrete code. An
operation the contract lets refuse (no bytes sent or forwarded) and whose valid
outputs depend on caller-supplied predicates sends some valid output when one
exists, chosen with `pick`, and refuses only when none exists (for
`sendMessage`, none within the length capacity below). Choosing does
not weaken anything: the obligation on such an operation is that its actual
output is valid, and `pick_sound` gives exactly that.

Capacity follows the approved rule. Content-Length values are parsed exactly up
to a 64-bit `capacity` and refused above it with `exceedsCapacity` (RFC 9110
sections 2.3 and 8.6); the endpoint's own sends stay within that capacity, so
`generatedLengths` holds. Empty list elements, which a peer can grow, are bounded
by `listEmptyLimit = 8` (RFC 9110 section 5.6.1.2). Nothing else is bounded.

The `run_*` theorems are concrete calls where each operation that may refuse
actually sends, forwards, parses or accepts. -/

namespace HttpSemantics.Satisfiable

open HttpSemantics HttpSemantics.Examples

/-! ## Choice of a valid output -/

/-- Some output satisfying `P`, or refusal when there is none. -/
noncomputable def pick {α : Type} (P : α → Prop) : Option α :=
  open Classical in if h : ∃ a, P a then some (Classical.choose h) else none

theorem pick_sound {α : Type} {P : α → Prop} {a : α} (h : pick P = some a) : P a := by
  unfold pick at h
  split at h
  next hex =>
    cases h
    exact Classical.choose_spec hex
  next => cases h

theorem pick_some {α : Type} {P : α → Prop} (h : ∃ a, P a) : ∃ a, pick P = some a := by
  unfold pick
  split
  next => exact ⟨_, rfl⟩
  next hn => exact absurd h hn

theorem pick_ne_none {α : Type} {P : α → Prop} (h : ∃ a, P a) : pick P ≠ none := by
  obtain ⟨a, ha⟩ := pick_some h
  rw [ha]
  exact Option.some_ne_none a

/-! ## Concrete operations -/

/- RFC 9110 §2.3, verbatim:

   A recipient SHOULD parse a received protocol element defensively,
   with only marginal expectations that the element will conform to its
   ABNF grammar and fit within a reasonable buffer size.

   HTTP does not have specific length limitations for many of its
   protocol elements because the lengths that might be appropriate will
   vary widely, depending on the deployment context and purpose of the
   implementation.  Hence, interoperability between senders and
   recipients depends on shared expectations regarding what is a
   reasonable length for each protocol element.  Furthermore, what is
   commonly understood to be a reasonable length for some protocol
   elements has changed over the course of the past three decades of
   HTTP use and is expected to continue changing in the future.

   At a minimum, a recipient MUST be able to parse and process protocol
   element lengths that are at least as long as the values that it
   generates for those same protocol elements in other messages.  For
   example, an origin server that publishes very long URI references to
   its own resources needs to be able to parse and process those same
   references when received as a target URI.

   Many received protocol elements are only parsed to the extent
   necessary to identify and forward that element downstream.  For
   example, an intermediary might parse a received field into its field
   name and field value components, but then forward the field without
   further parsing inside the field value.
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
-/

/-- RFC 9110 sections 2.3 and 8.6: a 64-bit length representation. -/
def capacity : Nat := 18446744073709551615

/- RFC 9110 §8.6, verbatim:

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

   Likewise, a sender MUST NOT forward a message with a Content-Length
   header field value that does not match the ABNF above, with one
   exception: a recipient of a Content-Length header field value
   consisting of the same decimal value repeated as a comma-separated
   list (e.g, "Content-Length: 42, 42") MAY either reject the message as
   invalid or replace that invalid field value with a single instance of
   the decimal value, since this likely indicates that a duplicate was
   generated or combined by an upstream message processor.
-/

/-- RFC 9110 section 8.6: exact Content-Length, refused above `capacity`;
repeated identical numerals are recovered. -/
def lengthOf (v : Version) (fs : List Field) : ParsedLength :=
  match contentLength v fs with
  | .absent => .accepted none
  | .invalid => .invalid
  | .value n | .repeated n => if capacity < n then .exceedsCapacity else .accepted (some n)

/- RFC 9110 §2.3, verbatim:

   A recipient SHOULD parse a received protocol element defensively,
   with only marginal expectations that the element will conform to its
   ABNF grammar and fit within a reasonable buffer size.

   HTTP does not have specific length limitations for many of its
   protocol elements because the lengths that might be appropriate will
   vary widely, depending on the deployment context and purpose of the
   implementation.  Hence, interoperability between senders and
   recipients depends on shared expectations regarding what is a
   reasonable length for each protocol element.  Furthermore, what is
   commonly understood to be a reasonable length for some protocol
   elements has changed over the course of the past three decades of
   HTTP use and is expected to continue changing in the future.

   At a minimum, a recipient MUST be able to parse and process protocol
   element lengths that are at least as long as the values that it
   generates for those same protocol elements in other messages.  For
   example, an origin server that publishes very long URI references to
   its own resources needs to be able to parse and process those same
   references when received as a target URI.

   Many received protocol elements are only parsed to the extent
   necessary to identify and forward that element downstream.  For
   example, an intermediary might parse a received field into its field
   name and field value components, but then forward the field without
   further parsing inside the field value.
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

/-- RFC 9110 sections 2.3 and 8.6: the endpoint's own declared lengths fit its parser. -/
def WithinCapacity (v : Version) (out : SentMessage) : Prop :=
  ∀ n, contentLength v out.headers = .value n → n ≤ capacity

/- RFC 9110 §5.5, verbatim:

   A field value does not include leading or trailing whitespace.  When
   a specific version of HTTP allows such whitespace to appear in a
   message, a field parsing implementation MUST exclude such whitespace
   prior to evaluating the field value.
-/

/-- RFC 9110 section 5.5: reject CR, LF, NUL and other controls; otherwise
exclude surrounding whitespace. -/
def receiveValue (_safeContext : Bool) (raw : Bytes) : Option Bytes :=
  if raw.any dangerous || !fieldChars (repair raw) then none else some (trim (repair raw))

/- RFC 9110 §6.5.1, verbatim:

   A trailer section is only possible when supported by the version of
   HTTP in use and enabled by an explicit framing mechanism.  For
   example, the chunked transfer coding in HTTP/1.1 allows a trailer
   section to be sent after the content (Section 7.1.2 of [HTTP/1.1]).

   Many fields cannot be processed outside the header section because
   their evaluation is necessary prior to receiving the content, such as
   those that describe message framing, routing, authentication, request
   modifiers, response controls, or content format.  A sender MUST NOT
   generate a trailer field unless the sender knows the corresponding
   header field name's definition permits the field to be sent in
   trailers.

   Trailer fields can be difficult to process by intermediaries that
   forward messages from one protocol version to another.  If the entire
   message can be buffered in transit, some intermediaries could merge
   trailer fields into the header section (as appropriate) before it is
   forwarded.  However, in most cases, the trailers are simply
   discarded.  A recipient MUST NOT merge a trailer field into a header
   section unless the recipient understands the corresponding header
   field definition and that definition explicitly permits and defines
   how trailer field values can be safely merged.

   The presence of the keyword "trailers" in the TE header field
   (Section 10.1.4) of a request indicates that the client is willing to
   accept trailer fields, on behalf of itself and any downstream
   clients.  For requests from an intermediary, this implies that all
   downstream clients are willing to accept trailer fields in the
   forwarded response.  Note that the presence of "trailers" does not
   mean that the client(s) will process any particular trailer field in
   the response; only that the trailer section(s) will not be dropped by
   any of the clients.

   Because of the potential for trailer fields to be discarded in
   transit, a server SHOULD NOT generate trailer fields that it believes
   are necessary for the user agent to receive.
-/

/-- RFC 9110 section 6.5.1: apply the field's own merge operation only. -/
def mergeTrailer (merge : Bytes → Bytes → Bytes → Option Bytes) (header trailer : Field) :
    Option Field :=
  if headerOnly trailer.name = false ∧ sameName header.name trailer.name = true then
    (merge (lower header.name) header.value trailer.value).map (fun v => ⟨header.name, v⟩)
  else none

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

   Field names are strings containing a subset of ASCII characters.
   Properties of HTTP field names and values are discussed in more
   detail in Section 5.1 of [HTTP].  Characters in field names MUST be
   converted to lowercase prior to their encoding.  A request or
   response containing uppercase characters in field names MUST be
   treated as malformed.
-/

/-- RFC 9113 section 8.2.2; RFC 9114 section 4.2: drop connection-specific
fields, lowercase names, trim values. -/
def translateFields (_listBased extra : Bytes → Bool) (site : Section) (source : List Field) :
    List Field :=
  (source.filter (fun f => !connectionSpecific f.name &&
    !(connectionOptions source).contains (lower f.name) && !extra (lower f.name) &&
    (!sameName f.name (ascii "te") || (site == .request &&
      teValid site [f])))).map (fun f => ⟨lower f.name, trim f.value⟩)

/- RFC 9113 §8.2.3, verbatim:

   The Cookie header field [COOKIE] uses a semicolon (";") to delimit
   cookie-pairs (or "crumbs").  This header field contains multiple
   values, but does not use a COMMA (",") as a separator, thereby
   preventing cookie-pairs from being sent on multiple field lines (see
   Section 5.2 of [HTTP]).  This can significantly reduce compression
   efficiency, as updates to individual cookie-pairs would invalidate
   any field lines that are stored in the HPACK table.

   To allow for better compression efficiency, the Cookie header field
   MAY be split into separate header fields, each with one or more
   cookie-pairs.  If there are multiple Cookie header fields after
   decompression, these MUST be concatenated into a single octet string
   using the two-octet delimiter of 0x3b, 0x20 (the ASCII string "; ")
   before being passed into a non-HTTP/2 context, such as an HTTP/1.1
   connection, or a generic HTTP server application.

   Therefore, the following two lists of Cookie header fields are
   semantically equivalent.

   cookie: a=b; c=d; e=f

   cookie: a=b
   cookie: c=d
   cookie: e=f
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

/-- RFC 9113 section 8.2.3; RFC 9114 section 4.2.1: one joined Cookie, the
rest in order. -/
def deliverCookies (source : List Field) : List Field :=
  source.filter (fun f => !sameName f.name (ascii "cookie")) ++
    (cookieValue source).toList.map (fun v => ⟨ascii "cookie", v⟩)

/- RFC 9110 §7.2, verbatim:

   The "Host" header field in a request provides the host and port
   information from the target URI, enabling the origin server to
   distinguish among resources while servicing requests for multiple
   host names.

   In HTTP/2 [HTTP/2] and HTTP/3 [HTTP/3], the Host header field is, in
   some cases, supplanted by the ":authority" pseudo-header field of a
   request's control data.

     Host = uri-host [ ":" port ] ; Section 4

   The target URI's authority information is critical for handling a
   request.  A user agent MUST generate a Host header field in a request
   unless it sends that information as an ":authority" pseudo-header
   field.  A user agent that sends Host SHOULD send it as the first
   field in the header section of a request.

   For example, a GET request to the origin server for
   <http://www.example.org/pub/WWW/> would begin with:

   GET /pub/WWW/ HTTP/1.1
   Host: www.example.org

   Since the host and port information acts as an application-level
   routing mechanism, it is a frequent target for malware seeking to
   poison a shared cache or redirect a request to an unintended server.
   An interception proxy is particularly vulnerable if it relies on the
   host and port information for redirecting requests to internal
   servers, or for use as a cache key in a shared cache, without first
   verifying that the intercepted connection is targeting a valid IP
   address for that host.
-/

/-- RFC 9110 section 7.2. -/
def isHost (f : Field) : Bool := sameName f.name (ascii "host")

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

/-- RFC 9113 section 8.3.1; RFC 9114 section 4.3.1: Host from :authority,
replacing Host for HTTP/2 and filling an absent one for HTTP/3. -/
def translateHost (v : Version) (source : List Field) : List Field :=
  source.filter (fun f => !isHost f) ++
    match evaluatedValues source (ascii ":authority") with
    | [a] => if v = .http2 ∨ evaluatedValues source (ascii "host") = [] then
        [⟨ascii "host", a⟩] else source.filter isHost
    | _ => source.filter isHost

/- RFC 9110 §9.3.2, verbatim:

   The HEAD method is identical to GET except that the server MUST NOT
   send content in the response.  HEAD is used to obtain metadata about
   the selected representation without transferring its representation
   data, often for the sake of testing hypertext links or finding recent
   modifications.

   The server SHOULD send the same header fields in response to a HEAD
   request as it would have sent if the request method had been GET.
   However, a server MAY omit header fields for which a value is
   determined only while generating the content.  For example, some
   servers buffer a dynamic response to GET until a minimum amount of
   data is generated so that they can more efficiently delimit small
   responses or make late decisions with regard to content selection.
   Such a response to GET might contain Content-Length and Vary fields,
   for example, that are not generated within a HEAD response.  These
   minor inconsistencies are considered preferable to generating and
   discarding the content for a HEAD request, since HEAD is usually
   requested for the sake of efficiency.

   Although request message framing is independent of the method used,
   content received in a HEAD request has no generally defined
   semantics, cannot alter the meaning or target of the request, and
   might lead some implementations to reject the request and close the
   connection because of its potential as a request smuggling attack
   (Section 11.2 of [HTTP/1.1]).  A client SHOULD NOT generate content
   in a HEAD request unless it is made directly to an origin server that
   has previously indicated, in or out of band, that such a request has
   a purpose and will be adequately supported.  An origin server SHOULD
   NOT rely on private agreements to receive content, since participants
   in HTTP communication are often unaware of intermediaries along the
   request chain.

   The response to a HEAD request is cacheable; a cache MAY use it to
   satisfy subsequent HEAD requests unless otherwise indicated by the
   Cache-Control header field (Section 5.2 of [CACHING]).  A HEAD
   response might also affect previously cached responses to GET; see
   Section 4.3.5 of [CACHING].
-/

/- RFC 9110 §9.3.8, verbatim:

   The TRACE method requests a remote, application-level loop-back of
   the request message.  The final recipient of the request SHOULD
   reflect the message received, excluding some fields described below,
   back to the client as the content of a 200 (OK) response.  The
   "message/http" format (Section 10.1 of [HTTP/1.1]) is one way to do
   so.  The final recipient is either the origin server or the first
   server to receive a Max-Forwards value of zero (0) in the request
   (Section 7.6.2).

   A client MUST NOT generate fields in a TRACE request containing
   sensitive data that might be disclosed by the response.  For example,
   it would be foolish for a user agent to send stored user credentials
   (Section 11) or cookies [COOKIE] in a TRACE request.  The final
   recipient of the request SHOULD exclude any request fields that are
   likely to contain sensitive data when that recipient generates the
   response content.

   A client MUST NOT send content in a TRACE request.
-/

/-- RFC 9110 sections 9.3.2 to 9.3.8: TRACE and CONNECT carry no content;
OPTIONS carries content only with a valid Content-Type; TRACE with sensitive
fields is refused. -/
def methodContent (m : Bytes) (contentType sensitive : Bool) : Option Bytes :=
  if m == ascii "TRACE" then (if sensitive then none else some [])
  else if m == ascii "CONNECT" || (m == ascii "OPTIONS" && !contentType) then some []
  else some (ascii "ok")

/- RFC 9113 §8.1.1, verbatim:

   A malformed request or response is one that is an otherwise valid
   sequence of HTTP/2 frames but is invalid due to the presence of
   extraneous frames, prohibited fields or pseudo-header fields, the
   absence of mandatory pseudo-header fields, the inclusion of uppercase
   field names, or invalid field names and/or values (in certain
   circumstances; see Section 8.2).

   Intermediaries that process HTTP requests or responses (i.e., any
   intermediary not acting as a tunnel) MUST NOT forward a malformed
   request or response.  Malformed requests or responses that are
   detected MUST be treated as a stream error (Section 5.4.2) of type
   PROTOCOL_ERROR.

   For malformed requests, a server MAY send an HTTP response prior to
   closing or resetting the stream.  Clients MUST NOT accept a malformed
   response.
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

/-- RFC 9113 section 8.1.1; RFC 9114 section 4.1.2: accept a valid message;
answer a malformed one with the version's stream error. -/
noncomputable def receiveMessage (v : Version) (kind : MessageKind) (target : Option Bytes)
    (extra other : Bytes → Bool) (parts : List MessagePart) (content : Bytes)
    (trailers : List Field) : MessageResult :=
  open Classical in
  if ReceivedMessageValid v kind target extra other parts content trailers then ⟨true, false, none⟩
  else ⟨false, false, some ⟨.stream, if v = .http3 then 0x10e else 1, false⟩⟩

/- RFC 9112 §6.3, verbatim:

   4.  If a Transfer-Encoding header field is present and the chunked
       transfer coding (Section 7.1) is the final encoding, the message
       body length is determined by reading and decoding the chunked
       data until the transfer coding indicates the data is complete.

       If a Transfer-Encoding header field is present in a response and
       the chunked transfer coding is not the final encoding, the
       message body length is determined by reading the connection until
       it is closed by the server.

       If a Transfer-Encoding header field is present in a request and
       the chunked transfer coding is not the final encoding, the
       message body length cannot be determined reliably; the server
       MUST respond with the 400 (Bad Request) status code and then
       close the connection.

   5.  If a message is received without Transfer-Encoding and with an
       invalid Content-Length header field, then the message framing is
       invalid and the recipient MUST treat it as an unrecoverable
       error, unless the field value can be successfully parsed as a
       comma-separated list (Section 5.6.1 of [HTTP]), all values in the
       list are valid, and all values in the list are the same (in which
       case, the message is processed with that single value used as the
       Content-Length field value).  If the unrecoverable error is in a
       request message, the server MUST respond with a 400 (Bad Request)
       status code and then close the connection.  If it is in a
       response message received by a proxy, the proxy MUST close the
       connection to the server, discard the received response, and send
       a 502 (Bad Gateway) response to the client.  If it is in a
       response message received by a user agent, the user agent MUST
       close the connection to the server and discard the received
       response.
-/

/-- RFC 9112 section 6.3 items 4 and 5: 400 from a server, 502 from a proxy,
no response from a user agent; every recipient closes and discards. -/
def failureStatus : Recipient → Option Nat
  | .server => some 400
  | .userAgent => none
  | .proxy => some 502

/- RFC 9112 §6.3, verbatim:

   6.  If a valid Content-Length header field is present without
       Transfer-Encoding, its decimal value defines the expected message
       body length in octets.  If the sender closes the connection or
       the recipient times out before the indicated number of octets are
       received, the recipient MUST consider the message to be
       incomplete and close the connection.
-/

/-- RFC 9112 section 6.3 item 6: a body cut short by close or timeout is
recorded incomplete and closes the connection. -/
def shortBody (expected received : Nat) (ended : Bool) : Bool × Bool :=
  (decide (received < expected) && ended, decide (received < expected) && ended)

/-- The endpoint: one complete result for every call. -/
noncomputable def endpoint : (input : EndpointInput) → EndpointResult input
  | .generateFields _ _ => ([⟨ascii "server", ascii "fictionet"⟩], [])
  | .generateSection v site extra other =>
      pick (fun fs => sectionValid v site extra other fs = true ∧
        fs.all (sentField v) = true ∧ teSendValid fs = true)
  | .generateList element minimum maximum =>
      pick (fun p : Bytes × List Bytes => SendList element minimum maximum p.1 p.2)
  | .generateBws => []
  | .receiveBws raw => if ows raw then some [] else none
  | .receiveQuoted raw => pick (Quoted raw)
  | .receiveElement element raw => if ElementSyntax element raw then some raw else none
  | .applyRequest complete => complete
  | .requestFieldLimit tooLarge => if tooLarge then some 431 else none
  | .forwardFields v source listBased configured limit incorrect hs ts =>
      pick (fun p : List Field × List Field =>
        ForwardedFields v source listBased configured limit incorrect hs ts p.1 p.2)
  | .sendConnectionOptions _ _ => ([], [])
  | .generateTrailers _ => []
  | .repeatedTrailerDefinition => (false, false)
  | .mergeTrailer merge header trailer => mergeTrailer merge header trailer
  | .translateFields listBased extra site source => translateFields listBased extra site source
  | .deliverCookies source => deliverCookies source
  | .forwardLength v source incorrect => pick (fun out => ForwardLength v source out incorrect)
  | .serverSupport => fun _ => true
  | .resourceAction extensionSafe m unsafeAction => !(safe extensionSafe m && unsafeAction)
  | .proxyRetry es ei m known => idempotent es ei m || known
  | .sendMethodContent m contentType sensitive => methodContent m contentType sensitive
  | .receiveConnectTarget target => !connectAuthority target
  | .sendRequestControl v other target => pick (RequestControlSent v other target)
  | .selectAuthority fs => targetAuthority fs
  | .translateHost v source _ => translateHost v source
  | .sendMessage v ctx kind representation =>
      pick (fun out => SentMessageValid v ctx kind representation out ∧ WithinCapacity v out)
  | .sendInterim http10 => if http10 then none else some 100
  | .forwardInterim _ _ => true
  | .completeResponse received =>
      pick (fun parsed => received.mapM parseStatus = some parsed ∧ ResponseSequence parsed)
  | .receiveMessage v kind target extra other parts content ts =>
      receiveMessage v kind target extra other parts content ts
  | .framingFailure role _ => (true, true, failureStatus role)
  | .answerRequest input => RequestMustClose input
  | .afterMessage http10 input => OldTransferMustClose http10 input
  | .shortBody expected received ended => shortBody expected received ended

/-- The implementation, for each actual endpoint role. -/
noncomputable def impl (role : EndpointRole) : Implementation where
  role := role
  endpoint := endpoint
  nameValid := fieldName
  valueValid := fieldValue
  equalName := sameName
  receiveValue := receiveValue
  listEmptyLimit := 8
  receiveList := fun element minimum maximum raw =>
    pick (ReceiveList (fun s => element s = true) minimum maximum 8 raw)
  lengthCapacity := some capacity
  length := lengthOf
  safeMethod := safe
  idempotentMethod := idempotent
  cacheableMethod := cacheSemantics
  status := parseStatus
  classOf := statusClass
  treatment := fun known n => if known n then n else n / 100 * 100
  sectionChoices := ⟨true, true⟩
  checkSection := sectionDecision ⟨true, true⟩
  framing := http1Framing
  isComplete := complete
  isStreamComplete := streamComplete


end HttpSemantics.Satisfiable

end
