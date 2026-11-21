import HttpSemantics.Endpoint

namespace HttpSemantics.Examples

/-- RFC 9110 section 5.2: repeated Example-Field lines preserve Foo, Bar, Baz order. -/
theorem combined_example :
    combined [⟨ascii "Example-Field", ascii "Foo, Bar"⟩,
      ⟨ascii "example-field", ascii "Baz"⟩] (ascii "EXAMPLE-FIELD") = some (ascii "Foo, Bar,Baz") := by
  decide +kernel

/-- RFC 9110 sections 5.1 and 5.5: invalid names and dangerous values; obs-text is legal. -/
theorem field_boundaries :
    fieldName [] = false ∧ fieldName (ascii "has space") = false ∧
    fieldName (ascii ":status") = false ∧ fieldName (ascii "Content-Length") = true ∧
    fieldValue [] = true ∧ fieldValue (ascii " a") = false ∧
    fieldValue [Wire.byte 128, Wire.byte 255] = true ∧
    fieldValue [Wire.byte 0] = false ∧ fieldValue [Wire.byte 127] = false := by
  decide +kernel

/-- RFC 9110 section 5.5: every dangerous character is replaced, before trimming. -/
theorem repair_example :
    repair [Wire.byte 97, Wire.byte 0, Wire.byte 10, Wire.byte 13, Wire.byte 98] = ascii "a   b" ∧
    ¬ ReceiveValue false [Wire.byte 0] (some [Wire.byte 0]) := by
  constructor
  · decide +kernel
  · unfold ReceiveValue
    decide +kernel

/-- RFC 9110 section 8.6: the RFC's decimal example is read exactly. -/
theorem length_example :
    contentLength .http3 [⟨ascii "Content-Length", ascii "3495"⟩] = .value 3495 ∧
    contentLength .http3 [⟨ascii "content-length", ascii "42, 42"⟩] = .repeated 42 ∧
    contentLength .http3 [⟨ascii "content-length", ascii "42, 43"⟩] = .invalid ∧
    decimal (ascii "18446744073709551616") = some 18446744073709551616 := by
  decide +kernel

/-- RFC 9110 section 8.6: a valid numeral exceeding machine capacity
remains valid and reports capacity refusal; wrapping it to zero is forbidden. -/
theorem length_capacity_example :
    ParseLength (some 18446744073709551615) (.value 18446744073709551616) .exceedsCapacity ∧
    ¬ ParseLength (some 18446744073709551615) (.value 18446744073709551616) (.accepted (some 0)) := by
  unfold ParseLength
  decide +kernel

/-- RFC 9110 section 5.6.1.2: the first of the RFC's example lists. -/
theorem list_example :
    ReceiveList (fun s => fieldName s = true) 1 none 8 (ascii "foo,bar")
      [ascii "foo", ascii "bar"] := by
  refine ⟨by decide, by simp, ascii "foo", ascii ",bar", some (ascii "foo"),
    [ascii "bar"], 0, by decide +kernel, ?_, ?_, by decide +kernel, by decide⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel, rfl⟩
  · rw [show ascii ",bar" = [] ++ [Wire.byte 44] ++ [] ++ ascii "bar" ++ [] by decide +kernel]
    apply ReceiveListTail.cons (before := []) (after := []) (item := ascii "bar")
      (raw := []) (value := some (ascii "bar")) (items := []) (empties := 0)
    · decide
    · decide
    · exact Or.inr ⟨by decide +kernel, by decide +kernel, rfl⟩
    · exact .nil

/-- RFC 9110 section 5.6.1.2: a trailing empty element is ignored. -/
theorem trailing_empty_example :
    ReceiveList (fun s => fieldName s = true) 1 none 8 (ascii "foo ,bar,")
      [ascii "foo", ascii "bar"] := by
  refine ⟨by decide, by simp, ascii "foo", ascii " ,bar,", some (ascii "foo"),
    [ascii "bar"], 1, by decide +kernel, ?_, ?_, by decide +kernel, by decide⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel, rfl⟩
  · rw [show ascii " ,bar," = ascii " " ++ [Wire.byte 44] ++ [] ++ ascii "bar" ++ ascii "," by decide +kernel]
    apply ReceiveListTail.cons (before := ascii " ") (after := []) (item := ascii "bar")
      (raw := ascii ",") (value := some (ascii "bar")) (items := []) (empties := 1)
    · decide +kernel
    · decide
    · exact Or.inr ⟨by decide +kernel, by decide +kernel, rfl⟩
    · rw [show ascii "," = [] ++ [Wire.byte 44] ++ [] ++ [] ++ [] by decide +kernel]
      apply ReceiveListTail.cons (before := []) (after := []) (item := [])
        (raw := []) (value := none) (items := []) (empties := 0)
      · decide
      · decide
      · exact Or.inl ⟨rfl, rfl⟩
      · exact .nil

/-- RFC 9110 section 5.6.1.2: an interior empty element is ignored, without
changing the order or cardinality of foo, bar, charlie. -/
theorem interior_empty_example :
    ReceiveList (fun s => fieldName s = true) 1 none 8 (ascii "foo , ,bar,charlie")
      [ascii "foo", ascii "bar", ascii "charlie"] := by
  refine ⟨by decide, by simp, ascii "foo", ascii " , ,bar,charlie", some (ascii "foo"),
    [ascii "bar", ascii "charlie"], 1, by decide +kernel, ?_, ?_, by decide +kernel, by decide⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel, rfl⟩
  · rw [show ascii " , ,bar,charlie" = ascii " " ++ [Wire.byte 44] ++ ascii " " ++ [] ++
      ascii ",bar,charlie" by decide +kernel]
    apply ReceiveListTail.cons (before := ascii " ") (after := ascii " ") (item := [])
      (raw := ascii ",bar,charlie") (value := none)
      (items := [ascii "bar", ascii "charlie"]) (empties := 0)
    · decide +kernel
    · decide +kernel
    · exact Or.inl ⟨rfl, rfl⟩
    · rw [show ascii ",bar,charlie" = [] ++ [Wire.byte 44] ++ [] ++ ascii "bar" ++ ascii ",charlie" by decide +kernel]
      apply ReceiveListTail.cons (before := []) (after := []) (item := ascii "bar")
        (raw := ascii ",charlie") (value := some (ascii "bar")) (items := [ascii "charlie"]) (empties := 0)
      · decide
      · decide
      · exact Or.inr ⟨by decide +kernel, by decide +kernel, rfl⟩
      · rw [show ascii ",charlie" = [] ++ [Wire.byte 44] ++ [] ++ ascii "charlie" ++ [] by decide +kernel]
        apply ReceiveListTail.cons (before := []) (after := []) (item := ascii "charlie")
          (raw := []) (value := some (ascii "charlie")) (items := []) (empties := 0)
        · decide
        · decide
        · exact Or.inr ⟨by decide +kernel, by decide +kernel, rfl⟩
        · exact .nil

/-- RFC 9110 section 5.6.1.2: empty elements cannot satisfy a nonzero minimum. -/
theorem empty_members_do_not_count (raw : Bytes) :
    ¬ ReceiveList (fun s => fieldName s = true) 1 none 8 raw [] := by
  intro h
  have := h.1
  simp at this

/-- RFC 9110 section 5.6.4: ordinary quoted text retains every octet. -/
theorem quoted_plain (raw : Bytes) (h : raw.all qdtext = true) : QuotedBody raw raw := by
  induction raw with
  | nil => exact .nil
  | cons b rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact .plain h.1 (ih h.2)

/-- RFC 9110 section 5.5: the example date contains a comma inside one
quoted value. It is not two comma-separated elements. -/
theorem quoted_date_example :
    Quoted (ascii "\"Sat, 04 May 1996\"") (ascii "Sat, 04 May 1996") := by
  refine ⟨ascii "Sat, 04 May 1996", by decide +kernel, ?_⟩
  exact quoted_plain _ (by decide +kernel)

/-- RFC 9110 section 5.6.4: the escaped quote loses its backslash in meaning. -/
theorem quoted_pair_example :
    Quoted [Wire.byte 34, Wire.byte 97, Wire.byte 92, Wire.byte 34, Wire.byte 98, Wire.byte 34]
      [Wire.byte 97, Wire.byte 34, Wire.byte 98] := by
  refine ⟨[Wire.byte 97, Wire.byte 92, Wire.byte 34, Wire.byte 98], rfl, ?_⟩
  exact .plain (by decide +kernel) (.pair (by decide +kernel) (.plain (by decide +kernel) .nil))

/-- RFC 9110 sections 9.1 to 9.2.3: methods are case-sensitive, POST has caching
semantics but is neither safe nor inherently idempotent. -/
theorem method_examples :
    safe (fun _ => false) (ascii "GET") = true ∧
    safe (fun _ => false) (ascii "get") = false ∧
    safe (fun _ => true) (ascii "POST") = false ∧
    idempotent (fun _ => false) (fun _ => false) (ascii "DELETE") = true ∧
    idempotent (fun _ => true) (fun _ => true) (ascii "POST") = false ∧
    cacheSemantics (fun _ => false) (ascii "POST") = true ∧
    cacheSemantics (fun _ => true) (ascii "OPTIONS") = false := by
  decide +kernel

/-- RFC 9110 section 15: unknown 471 is treated as 400, not 500. -/
theorem status_example : StatusTreatment (fun _ => false) 471 400 := by
  unfold StatusTreatment
  decide +kernel

/-- RFC 9113 section 8.2.1; RFC 9114 section 4.2: whitespace at the ends
of a field value is forbidden only by HTTP/2's additional rule. -/
theorem version_whitespace :
    receivedField .http2 ⟨ascii "example", ascii " a "⟩ = false ∧
    receivedField .http3 ⟨ascii "example", ascii " a "⟩ = true ∧
    evaluated ⟨ascii "example", ascii " a "⟩ = ascii "a" ∧
    evaluated ⟨ascii ":method", ascii " GET "⟩ = ascii " GET " := by decide +kernel

/-- RFC 9113 section 8.2.1: mandatory minimum and recommended generic
validation differ for delimiters and other controls. -/
theorem h2_minimum :
    h2NameMinimum (ascii "x(y)") = true ∧ multiplexName (ascii "x(y)") = false ∧
    h2ValueMinimum [Wire.byte 1] = true ∧ fieldChars [Wire.byte 1] = false ∧
    h2NameMinimum (ascii "x:y") = false ∧ h2ValueMinimum [Wire.byte 13] = false := by decide +kernel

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

/-- RFC 9113 section 8.3.1; RFC 9114 section 4.3.1: an ordinary request. -/
def getRequest : List Field :=
  [⟨ascii ":method", ascii "GET"⟩, ⟨ascii ":scheme", ascii "https"⟩,
    ⟨ascii ":authority", ascii "www.example.com"⟩, ⟨ascii ":path", ascii "/"⟩]

/-- RFC 9113 sections 8.2 and 8.3; RFC 9114 sections 4.2 and 4.3:
a valid request and independently invalid pseudo-header/connection cases. -/
theorem request_examples :
    sectionValid .http2 .request (fun _ => false) (fun _ => false) getRequest = true ∧
    sectionValid .http3 .request (fun _ => false) (fun _ => false) getRequest = true ∧
    sectionValid .http3 .request (fun _ => false) (fun _ => false)
      (getRequest ++ [⟨ascii "connection", ascii "close"⟩]) = false ∧
    sectionValid .http3 .trailers (fun _ => false) (fun _ => false)
      [⟨ascii ":status", ascii "200"⟩] = false ∧
    sectionValid .http2 .request (fun _ => false) (fun _ => false)
      (⟨ascii "x", ascii "y"⟩ :: getRequest) = false := by decide +kernel

/-- RFC 9113 section 8.2.2; RFC 9114 section 4.2; RFC 9110 sections 5.6.1
and 10.1.4: token case and list combination do not change the TE restriction.
Empty members are tolerated on receipt and forbidden on generation. -/
theorem te_examples :
    teValid .request [⟨ascii "te", ascii "Trailers, trailers"⟩] = true ∧
    teValid .request [⟨ascii "te", ascii ", trailers,"⟩] = true ∧
    teValid .request [⟨ascii "te", ascii "trailers, gzip"⟩] = false ∧
    teValid .response [⟨ascii "te", ascii "trailers"⟩] = false ∧
    teSendValid [⟨ascii "te", ascii ", trailers,"⟩] = false := by decide +kernel

/-- RFC 9113 section 8.3.1; RFC 3986 sections 2.1 and 3.3: a leading
slash alone cannot establish that a :path has valid URI syntax. -/
theorem uri_rejections :
    requestPath .http2 true (ascii "GET") (ascii "/a%zz") = false ∧
    requestPath .http2 true (ascii "GET") (ascii "/a b") = false ∧
    connectAuthority (ascii "[garbage]:443") = false := by decide +kernel

/-- RFC 9110 section 8.6: receiver exemptions do not allow a sender to
generate these Content-Length declarations. -/
theorem sender_length_rejections :
    ¬ SendLength (.response (ascii "GET") 204) none [⟨ascii "content-length", ascii "1"⟩] ∧
    ¬ SendLength (.response (ascii "CONNECT") 200) none [⟨ascii "content-length", ascii "1"⟩] ∧
    ¬ SendLength (.response (ascii "HEAD") 200) (some 2) [⟨ascii "content-length", ascii "1"⟩] ∧
    ¬ SendLength (.response (ascii "GET") 200) none [⟨ascii "content-length", ascii "1, 1"⟩] := by
  have one : contentLength .http3 [⟨ascii "content-length", ascii "1"⟩] = .value 1 := by decide +kernel
  have repeated : contentLength .http3 [⟨ascii "content-length", ascii "1, 1"⟩] = .repeated 1 := by decide +kernel
  simp only [SendLength, one, repeated]
  decide +kernel

/-- RFC 9113 section 8.3; RFC 9114 section 4.3.1: HTTP/2 has a blanket
pseudo-header uniqueness rule; HTTP/3's additional authority rejection is explicit. -/
theorem repeated_authority_choice :
    sectionDecision ⟨false, false⟩ .http2 .request (fun _ => false) (fun _ => false)
      (getRequest.take 3 ++ [⟨ascii ":authority", ascii "www.example.com"⟩] ++ getRequest.drop 3) = false ∧
    sectionDecision ⟨false, false⟩ .http3 .request (fun _ => false) (fun _ => false)
      (getRequest.take 3 ++ [⟨ascii ":authority", ascii "www.example.com"⟩] ++ getRequest.drop 3) = true ∧
    sectionDecision ⟨false, true⟩ .http3 .request (fun _ => false) (fun _ => false)
      (getRequest.take 3 ++ [⟨ascii ":authority", ascii "www.example.com"⟩] ++ getRequest.drop 3) = false := by
  decide +kernel

/-- RFC 9113 section 5.4; RFC 9114 section 8: reporting a malformed
message allows generic HTTP/2 code substitution and connection escalation. -/
theorem malformed_error_choices :
    MalformedHandling .http2 ⟨.stream, 2, false⟩ false false ∧
    MalformedHandling .http3 ⟨.connection, 0x10e, true⟩ false false ∧
    ¬ MalformedHandling .http3 ⟨.connection, 0x10e, false⟩ false false := by
  unfold MalformedHandling
  decide +kernel

/-- RFC 9110 section 9.3.6: the RFC CONNECT example, with valid and invalid ports. -/
theorem connect_examples :
    connectAuthority (ascii "server.example.com:80") = true ∧
    connectAuthority (ascii "[2001:db8::1]:443") = true ∧
    connectAuthority (ascii "example.com:") = false ∧
    connectAuthority (ascii "example.com:65536") = false ∧
    connectAuthority (ascii "user@example.com:443") = false := by decide +kernel

/-- RFC 9112 section 6.3: HEAD ignores a conflicting declaration, CONNECT
hands off, and a coding other than final chunked cannot delimit a request. -/
theorem framing_examples :
    http1Framing ⟨true, true⟩ ⟨.response (ascii "HEAD") 200, .invalid, .invalid⟩ = .ok .none ∧
    http1Framing ⟨true, true⟩ ⟨.response (ascii "CONNECT") 204, .invalid, .invalid⟩ = .ok .tunnel ∧
    http1Framing ⟨false, false⟩ ⟨.request (ascii "POST"), .value 5, .codings [ascii "gzip"]⟩ =
      .error .transferNotFinalChunked ∧
    http1Framing ⟨false, false⟩ ⟨.response (ascii "GET") 205, .value 0, .absent⟩ = .ok (.length 0) := by
  decide +kernel

/-- RFC 9110 section 6.1: close-delimited completion differs from an explicit
length cut short by a clean close. -/
theorem completion_examples :
    complete .untilClose ⟨3, false, false, true, false⟩ = true ∧
    complete (.length 4) ⟨3, false, false, true, false⟩ = false ∧
    complete .untilClose ⟨3, false, false, true, true⟩ = false ∧
    complete (.length 4) ⟨4, false, false, false, true⟩ = true := by decide +kernel

/-- RFC 3986 section 6.2.3; RFC 9113 section 8.3.1: normalized authority,
including default port and compressed/embedded IPv4 IPv6 literals. -/
theorem authority_examples :
    authorityKey (ascii "https") (ascii "WWW.%65xample.com:443") =
      authorityKey (ascii "https") (ascii "www.example.com") ∧
    authorityKey (ascii "http") (ascii "[::ffff:192.0.2.1]:80") =
      authorityKey (ascii "http") (ascii "[0:0:0:0:0:ffff:c000:201]") ∧
    requestPath .http2 true (ascii "GET") (ascii "//x") = true ∧
    requestPath .http3 true (ascii "GET") (ascii "//x") = false := by decide +kernel

/-- RFC 9113 section 8.1; RFC 9114 section 4.1: one accepted semantic run. -/
theorem empty_get_message : MultiplexMessage .http3 (.request (ascii "GET"))
    (fun _ => false) (fun _ => false) [.headers getRequest] [] [] := by
  refine ⟨getRequest, [], rfl, .nil, by decide +kernel, ?_, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro h
    constructor <;> rfl
  · intro h
    exact Or.inr (by decide +kernel)

/-- RFC 9113 section 8.1; RFC 9114 section 4.1: a DATA part after trailers
cannot be interpreted as another part of the same message. -/
theorem data_after_trailers_rejected (body : Bytes) (ts : List Field) :
    ¬ MessageTail [.trailers [], .data (ascii "x")] body ts := by
  intro h
  cases h

/-- RFC 9110 section 5.5: safe context permits retaining a control character
but never removes the recipient's choice to reject it. -/
theorem safe_control_choices :
    ReceiveValue true [Wire.byte 1] none ∧
    ReceiveValue true [Wire.byte 1] (some [Wire.byte 1]) ∧
    ¬ ReceiveValue false [Wire.byte 1] (some [Wire.byte 1]) := by
  unfold ReceiveValue
  decide +kernel

/-- RFC 9110 section 5.3: trailer permission does not make a singleton field
repeatable. Header and trailer checks must use their concatenation. -/
theorem singleton_across_sections :
    SendTrailers (fun _ => true) [⟨ascii "x-singleton", ascii "b"⟩] ∧
    ¬ SendRepeats (fun _ => false)
      ([⟨ascii "x-singleton", ascii "a"⟩] ++ [⟨ascii "X-Singleton", ascii "b"⟩]) := by
  constructor
  · simp only [SendTrailers, List.mem_singleton, forall_eq]
    decide +kernel
  · intro h
    have repeated := h ⟨ascii "x-singleton", ascii "a"⟩ (by simp)
    revert repeated
    decide +kernel

/-- RFC 9112 section 6.3: POST content is framed in HTTP/1 even though
HTTP/2 and HTTP/3 can carry the same content without Content-Length. -/
theorem request_body_framing :
    ¬ SendMessage .http1 (.request (ascii "POST")) none [] (ascii "x") [] ∧
    SendMessage .http3 (.request (ascii "POST")) none [] (ascii "x") [] ∧
    RequestBodyFramed [⟨ascii "content-length", ascii "1"⟩] (ascii "x") ∧
    RequestBodyFramed [⟨ascii "transfer-encoding", ascii "gzip, chunked"⟩] (ascii "x") ∧
    ¬ RequestBodyFramed [⟨ascii "transfer-encoding", ascii "gzip"⟩] (ascii "x") := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rcases (h.2.2.2.1 rfl).1 (by decide +kernel) with h | ⟨raw, h, _⟩
    · contradiction
    · contradiction
  · have permitted : contentPermitted (.request (ascii "POST")) = true := by decide +kernel
    simp [SendMessage, SendContent, SendLength, SendTransferEncoding, contentLength,
      evaluatedValues, lengthApplies, permitted]
  · refine ⟨fun _ => Or.inl (by decide +kernel), ?_⟩
    have absent : values [⟨ascii "content-length", ascii "1"⟩] (ascii "transfer-encoding") = [] := by decide +kernel
    simp [absent]
  · exact ⟨fun _ => Or.inr ⟨ascii "gzip, chunked", by decide +kernel, by decide +kernel⟩,
      fun _ => ⟨ascii "gzip, chunked", by decide +kernel, by decide +kernel⟩⟩
  · intro h
    rcases h.1 (by decide +kernel) with h | ⟨raw, h, final⟩
    · have absent : contentLength .http1 [⟨ascii "transfer-encoding", ascii "gzip"⟩] = .absent := by decide +kernel
      rw [absent] at h
      contradiction
    · have combinedValue : combined [⟨ascii "transfer-encoding", ascii "gzip"⟩]
          (ascii "transfer-encoding") = some (ascii "gzip") := by decide +kernel
      rw [combinedValue] at h
      have rawEq : raw = ascii "gzip" := Option.some.inj h.symm
      subst raw
      revert final
      decide +kernel

/-- RFC 9112 section 6.3 item 5; RFC 9110 section 5.6.1.2: HTTP/1 list
recovery forwards a single numeral. HTTP/3 cannot recover the empty member. -/
theorem length_forwarding_versions :
    ForwardLength .http1 [⟨ascii "content-length", ascii "42,"⟩]
      [⟨ascii "content-length", ascii "42"⟩] false ∧
    ¬ ForwardLength .http3 [⟨ascii "content-length", ascii "42,"⟩]
      [⟨ascii "content-length", ascii "42"⟩] false := by
  have recovered : contentLength .http1 [⟨ascii "content-length", ascii "42,"⟩] = .repeated 42 := by decide +kernel
  have invalid : contentLength .http3 [⟨ascii "content-length", ascii "42,"⟩] = .invalid := by decide +kernel
  constructor
  · refine ⟨rfl, ?_, ?_⟩
    · rw [recovered]
      exact ⟨ascii "42", by decide +kernel, by decide +kernel⟩
    · intro fname different
      have unequal : lower (ascii "content-length") ≠ lower fname := by
        intro equal
        have : sameName fname (ascii "content-length") = true := by
          simp [sameName, equal]
        simp_all
      simp [values, sameName, unequal]
  · simp only [ForwardLength, invalid, and_false, false_and, not_false_eq_true]

/-- RFC 9114 section 4.3.1: optional-authority schemes permit Host alone
when the target URI has authority. Omission of both fields remains permitted. -/
theorem optional_authority_requests :
    requestPseudo .http3 (fun _ => false)
      [⟨ascii ":method", ascii "GET"⟩, ⟨ascii ":scheme", ascii "x"⟩,
       ⟨ascii ":path", ascii "/"⟩, ⟨ascii "host", ascii "example.com"⟩] = true ∧
    requestPseudo .http3 (fun _ => false)
      [⟨ascii ":method", ascii "GET"⟩, ⟨ascii ":scheme", ascii "x"⟩,
       ⟨ascii ":path", ascii "/"⟩] = true := by decide +kernel

/-- RFC 9113 section 8.3.1; RFC 9114 section 4.3.1: an empty HTTP(S)
path becomes slash without losing its query, including an empty query. -/
theorem query_without_path :
    targetPath ⟨ascii "GET", ascii "https", some (ascii "example.com"), ascii "?q", .direct⟩ = ascii "/?q" ∧
    targetPath ⟨ascii "GET", ascii "https", some (ascii "example.com"), ascii "?", .direct⟩ = ascii "/?" ∧
    requestPath .http2 true (ascii "GET") (ascii "/?q") = true ∧
    requestPath .http3 true (ascii "GET") (ascii "/?q") = true := by decide +kernel

/-- RFC 9114 section 4.3.1: the target with only a query has a generated
control section satisfying the complete sender contract. -/
theorem query_control_sent :
    RequestControlSent .http3 (fun _ => false)
      ⟨ascii "GET", ascii "https", some (ascii "example.com"), ascii "?q", .direct⟩
      [⟨ascii ":method", ascii "GET"⟩, ⟨ascii ":scheme", ascii "https"⟩,
       ⟨ascii ":path", ascii "/?q"⟩, ⟨ascii "host", ascii "example.com"⟩] := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, ?_⟩
  · intro _
    exact ⟨ascii "example.com", rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rw [ite_eq_right (by decide +kernel : ascii "GET" ≠ ascii "CONNECT")]
    refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      contradiction
    · intro _ h
      contradiction
    · intro _ _ a h
      have absent : evaluatedValues
          [⟨ascii ":method", ascii "GET"⟩, ⟨ascii ":scheme", ascii "https"⟩,
           ⟨ascii ":path", ascii "/?q"⟩, ⟨ascii "host", ascii "example.com"⟩]
          (ascii ":authority") = [] := by decide +kernel
      rw [absent] at h
      contradiction
    · intro _ h
      contradiction
    · intro _
      decide +kernel
  · intro h
    contradiction

/-- RFC 9114 section 4.3.1: Host-only optional-authority requests are
permitted for a target with authority, but forbidden for a target without it. -/
theorem target_authority_context :
    TargetAuthorityOmitted .http3 (some (ascii "example.com"))
      [⟨ascii "host", ascii "example.com"⟩] ∧
    ¬ TargetAuthorityOmitted .http3 none [⟨ascii "host", ascii "example.com"⟩] := by
  unfold TargetAuthorityOmitted
  decide +kernel

/-- RFC 9110 section 15.2: forwarding is compulsory for unsolicited 1xx;
proxy-solicited responses may be forwarded or suppressed. -/
theorem interim_forwarding_choices :
    ForwardInterim 103 false true ∧ ¬ ForwardInterim 103 false false ∧
    ForwardInterim 100 true false ∧ ForwardInterim 100 true true := by
  unfold ForwardInterim
  decide +kernel

/-- RFC 9113 section 8.1.1; RFC 9114 section 4.1.2: an empty received
message cannot disappear without a protocol error, even if nothing is accepted
or forwarded. Both version-specific error outputs satisfy the contract. -/
theorem malformed_requires_output :
    ¬ ReceiveMessage .http3 (.request (ascii "GET")) none (fun _ => false) (fun _ => false)
      [] [] [] ⟨false, false, none⟩ ∧
    ReceiveMessage .http3 (.request (ascii "GET")) none (fun _ => false) (fun _ => false)
      [] [] [] ⟨false, false, some ⟨.stream, 0x10e, false⟩⟩ ∧
    ReceiveMessage .http2 (.request (ascii "GET")) none (fun _ => false) (fun _ => false)
      [] [] [] ⟨false, false, some ⟨.stream, 1, false⟩⟩ := by
  simp [ReceiveMessage, ReceivedMessageValid, MultiplexMessage, MalformedHandling]

/-- RFC 9110 section 9.3.6; RFC 9112 section 6.3: CONNECT requests have
method-independent framing, including the octet required by a declared length. -/
theorem connect_request_length :
    ¬ SendMessage .http1 (.request (ascii "CONNECT")) none
      [⟨ascii "content-length", ascii "1"⟩] [] [] ∧
    SendMessage .http1 (.request (ascii "CONNECT")) none
      [⟨ascii "content-length", ascii "0"⟩] [] [] := by
  have one : contentLength .http3 [⟨ascii "content-length", ascii "1"⟩] = .value 1 := by decide +kernel
  have zero : contentLength .http3 [⟨ascii "content-length", ascii "0"⟩] = .value 0 := by decide +kernel
  have forbidden : contentPermitted (.request (ascii "CONNECT")) = false := by decide +kernel
  have absentOne : values [⟨ascii "content-length", ascii "1"⟩] (ascii "transfer-encoding") = [] := by decide +kernel
  have absentZero : values [⟨ascii "content-length", ascii "0"⟩] (ascii "transfer-encoding") = [] := by decide +kernel
  simp [SendMessage, SendContent, SendLength, SendTransferEncoding, lengthApplies,
    RequestBodyFramed, absentOne, absentZero, one, zero, forbidden]

/-- RFC 9113 section 8.3.1: a forwarded Host may differ; direct clients
cannot generate that disagreement. Both use the actual original authority. -/
theorem forwarded_host_retention :
    RequestControlSent .http2 (fun _ => false)
      ⟨ascii "GET", ascii "https", some (ascii "example.com"), ascii "/", .forwarded⟩
      [⟨ascii ":method", ascii "GET"⟩, ⟨ascii ":scheme", ascii "https"⟩,
       ⟨ascii ":authority", ascii "example.com"⟩, ⟨ascii ":path", ascii "/"⟩,
       ⟨ascii "host", ascii "other.example"⟩] ∧
    ¬ RequestControlSent .http2 (fun _ => false)
      ⟨ascii "GET", ascii "https", some (ascii "example.com"), ascii "/", .direct⟩
      [⟨ascii ":method", ascii "GET"⟩, ⟨ascii ":scheme", ascii "https"⟩,
       ⟨ascii ":authority", ascii "example.com"⟩, ⟨ascii ":path", ascii "/"⟩,
       ⟨ascii "host", ascii "other.example"⟩] := by
  constructor
  · refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, ?_⟩
    · intro _
      exact ⟨ascii "example.com", rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · rw [ite_eq_right (by decide +kernel : ascii "GET" ≠ ascii "CONNECT")]
      refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_, ?_⟩
      · intro _
        unfold AuthorityConveyed
        decide +kernel
      · intro h
        contradiction
      · intro h
        contradiction
      · intro h
        contradiction
      · intro h
        have present : evaluatedValues
          [⟨ascii ":method", ascii "GET"⟩, ⟨ascii ":scheme", ascii "https"⟩,
           ⟨ascii ":authority", ascii "example.com"⟩, ⟨ascii ":path", ascii "/"⟩,
           ⟨ascii "host", ascii "other.example"⟩] (ascii ":authority") ≠ [] := by decide +kernel
        exact False.elim (present h)
    · intro _ h
      contradiction
  · intro h
    have same := h.2.2.2.2 rfl rfl (ascii "example.com") (by decide +kernel)
      (ascii "other.example") (by decide +kernel)
    have leftKey : authorityKey (ascii "https") (ascii "example.com") =
        some (.name (ascii "example.com"), none) := by decide +kernel
    have rightKey : authorityKey (ascii "https") (ascii "other.example") =
        some (.name (ascii "other.example"), none) := by decide +kernel
    rcases same with ⟨key, hk, hl⟩
    rw [leftKey] at hk
    rw [rightKey] at hl
    have different : (some (HostKey.name (ascii "example.com"), (none : Option Nat))) ≠
        some (.name (ascii "other.example"), none) := by decide +kernel
    exact different (hk.trans hl.symm)

/-- RFC 9110 section 5.5: an evaluated field value never ends in whitespace. -/
theorem trim_last_not_wsp (bs : Bytes) (b : Byte) (h : (trim bs).getLast? = some b) :
    wsp b = false := by
  unfold trim at h
  rw [List.getLast?_reverse] at h
  have := List.head?_dropWhile_not wsp ((bs.dropWhile wsp).reverse)
  rw [h] at this
  exact this

/-- RFC 9110 sections 5.1 and 7.2: a field named Host is not a pseudo-header. -/
theorem host_name_not_pseudo (n : Bytes) (h : sameName n (ascii "host") = true) :
    pseudo n = false := by
  cases n with
  | nil => revert h; decide +kernel
  | cons b rest =>
    by_cases hb : b = Wire.byte 58
    · subst hb
      exfalso
      have folded : lower (ascii "host") =
          [Wire.byte 104, Wire.byte 111, Wire.byte 115, Wire.byte 116] := by decide +kernel
      have colon : lowerByte (Wire.byte 58) = Wire.byte 58 := by decide +kernel
      simp only [sameName, lower, List.map_cons, colon] at h
      rw [show List.map lowerByte (ascii "host") = lower (ascii "host") from rfl, folded] at h
      simp only [beq_iff_eq, List.cons.injEq] at h
      exact (by decide +kernel : Wire.byte 58 ≠ Wire.byte 104) h.1
    · simp [pseudo, hb]

/-- RFC 9110 section 5.5: no output, whatever its fields, has a Host whose
evaluated value ends in whitespace. -/
theorem no_host_with_trailing_space (out : List Field) :
    evaluatedValues out (ascii "host") ≠ [ascii "example.com "] := by
  intro h
  unfold evaluatedValues at h
  obtain ⟨f, single, value⟩ := List.map_eq_singleton_iff.mp h
  have member : f ∈ out.filter (fun g => sameName g.name (ascii "host")) := by
    rw [single]
    exact List.mem_singleton_self f
  have named := (List.mem_filter.mp member).2
  simp only [evaluated, host_name_not_pseudo f.name named, Bool.false_eq_true, ite_false] at value
  have last : (trim f.value).getLast? = some (Wire.byte 32) := by
    rw [value]
    decide +kernel
  exact (by decide +kernel : wsp (Wire.byte 32) ≠ false) (trim_last_not_wsp _ _ last)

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

/-- RFC 9113 section 8.3.1; RFC 9114 section 4.3.1: the request whose
:authority carries a trailing space. -/
def spacedAuthority : List Field := [⟨ascii ":authority", ascii "example.com "⟩]

/-- RFC 9113 section 8.3.1: the Host rule as it stood before 2026-11-16
demanded `evaluatedValues out host = [a]` for every single :authority value `a`.
For `a = "example.com "` no output satisfies it, so no endpoint, hence no `Implementation`, met the
`hostTranslation` field of `Obligations`, whose endpoint is `impl.endpoint`. -/
theorem host_translation_conflict (endpoint : (input : EndpointInput) → EndpointResult input) :
    ¬ ∀ (v : Version) (source : List Field) (changed : Bool), changed = false →
      ∀ a, evaluatedValues source (ascii ":authority") = [a] →
        (v = .http2 ∨ evaluatedValues source (ascii "host") = [] →
          evaluatedValues (endpoint (.translateHost v source changed)) (ascii "host") = [a]) := by
  intro h
  exact no_host_with_trailing_space _
    (h .http2 spacedAuthority false rfl (ascii "example.com ") (by decide +kernel) (Or.inl rfl))

/-- RFC 9113 sections 8.1.1 and 8.2.1; RFC 9114 section 4.1.2: that
request is malformed, so it is never translated. The fixed rule asks nothing
of it, and still binds the well-formed value. -/
theorem host_translation_counterexample_rejected :
    sectionValid .http2 .request (fun _ => false) (fun _ => false)
      (getRequest.take 2 ++ spacedAuthority ++ getRequest.drop 3) = false ∧
    sectionValid .http3 .request (fun _ => false) (fun _ => false)
      (getRequest.take 2 ++ spacedAuthority ++ getRequest.drop 3) = false ∧
    HostFromAuthority .http2 spacedAuthority [] false ∧
    ¬ HostFromAuthority .http2 [⟨ascii ":authority", ascii "example.com"⟩] [] false := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro _ a single trimmed
    have eqA : a = ascii "example.com " := by
      have : evaluatedValues spacedAuthority (ascii ":authority") = [ascii "example.com "] := by
        decide +kernel
      rw [this] at single
      exact (List.cons.inj single).1.symm
    subst eqA
    exact absurd trimmed (by decide +kernel)
  · intro h
    have := h rfl (ascii "example.com") (by decide +kernel) (by decide +kernel) (Or.inl rfl)
    revert this
    decide +kernel

/-- RFC 9110 section 15.2: unsolicited 103 and 100 must both be parsed;
returning just the final status, refusing, or accepting final-then-interim fails. -/
theorem received_interim_parsing :
    ParseResponses [ascii "103", ascii "100", ascii "200"] (some [103, 100, 200]) ∧
    ¬ ParseResponses [ascii "103", ascii "100", ascii "200"] (some [200]) ∧
    ¬ ParseResponses [ascii "103", ascii "100", ascii "200"] none ∧
    ¬ ParseResponses [ascii "200", ascii "103"] (some [200, 103]) := by
  have valid : ResponseSequence [103, 100, 200] :=
    ⟨[103, 100], 200, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have bad : ¬ ResponseSequence [200, 103] := by
    rintro ⟨interim, final, eqs, all, _⟩
    cases interim with
    | nil => simp at eqs
    | cons first rest =>
      have eqFirst : first = 200 := (List.cons.inj eqs).1.symm
      subst first
      simp [List.all_cons, informational] at all
  simp [ParseResponses, valid, bad, show
    [ascii "103", ascii "100", ascii "200"].mapM parseStatus = some [103, 100, 200]
      from by decide +kernel, show
    [ascii "200", ascii "103"].mapM parseStatus = some [200, 103] from by decide +kernel]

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

/-- RFC 9110 section 2.3: this concrete endpoint sends a complete message.
Its receive operation either parses the actual element or refuses it. -/
def elementEndpoint (accept : Bool) : (input : EndpointInput) → EndpointResult input
  | .generateFields _ _ => ([], [])
  | .sendMessage _ _ _ _ => some ⟨[⟨ascii "x", ascii "y"⟩], [], []⟩
  | .receiveElement element raw => if accept && ElementSyntax element raw then some raw else none
  | .generateSection _ _ _ _ | .generateList _ _ _ | .receiveBws _ | .receiveQuoted _ |
      .forwardFields _ _ _ _ _ _ _ _ | .mergeTrailer _ _ _ | .forwardLength _ _ _ |
      .sendMethodContent _ _ _ | .sendRequestControl _ _ _ | .selectAuthority _ |
      .sendInterim _ | .completeResponse _ | .requestFieldLimit _ => none
  | .generateBws | .generateTrailers _ | .translateFields _ _ _ _ | .deliverCookies _ |
      .translateHost _ _ _ => []
  | .applyRequest _ | .resourceAction _ _ _ | .proxyRetry _ _ _ _ | .receiveConnectTarget _ |
      .forwardInterim _ _ | .answerRequest _ | .afterMessage _ _ => false
  | .sendConnectionOptions _ _ => ([], [])
  | .repeatedTrailerDefinition | .shortBody _ _ _ => (false, false)
  | .serverSupport => fun _ => false
  | .receiveMessage _ _ _ _ _ _ _ _ => ⟨false, false, none⟩
  | .framingFailure _ _ => (false, false, none)

/-- RFC 9110 section 2.3: accepting grammar elements satisfies the length
rule; refusing everything cannot hide the actual generated field. -/
theorem actual_element_lengths (ctx : SendContext) :
    ElementLengths (elementEndpoint true) ∧ ¬ ElementLengths (elementEndpoint false) := by
  constructor
  · intro input element sent _ raw validSyntax _
    simp [elementEndpoint, validSyntax]
    rfl
  · intro h
    have accepted := h (.sendMessage .http1 ctx (.response (ascii "GET") 200) none)
      (.name .http1) (ascii "x")
      (by
        change (Element.name .http1, ascii "x") ∈
          [(.name .http1, ascii "x"), (.value, ascii "y")]
        decide +kernel) (ascii "x") (by decide +kernel) (by decide +kernel)
    simp [elementEndpoint] at accepted

/-- RFC 9113 sections 8.2.2 and 8.3; RFC 9114 sections 4.2 and 4.3:
the complete sender contract rejects a connection field in the actual response. -/
theorem complete_send_connection_rejected (ctx : SendContext) :
    ¬ SentMessageValid .http2 ctx (.response (ascii "GET") 200) none
      ⟨[⟨ascii ":status", ascii "200"⟩, ⟨ascii "connection", ascii "close"⟩], [], []⟩ ∧
    ¬ SentMessageValid .http3 ctx (.response (ascii "GET") 200) none
      ⟨[⟨ascii ":status", ascii "200"⟩, ⟨ascii "connection", ascii "close"⟩], [], []⟩ := by
  constructor <;> intro h <;>
    have validSection := (h.2.2.2.2.2.1 (by decide)).1 <;>
    simp [sectionValid, sectionFields, connectionSpecific, ascii, sameName, lower] at validSection

/-- RFC 9110 section 5.5: a forwarded unknown field cannot retain CR. -/
theorem forwarded_cr_rejected (v : Version) (source : ForwardContext) (listBased configured : Bytes → Bool)
    (limit : Nat) (incorrect : Bool) :
    ¬ ForwardedFields v source listBased configured limit incorrect
      [⟨ascii "x-unknown", ascii "a\rb"⟩] [] [⟨ascii "x-unknown", ascii "a\rb"⟩] [] := by
  intro h
  have safe := h.1
  exact (by decide +kernel :
    ([⟨ascii "x-unknown", ascii "a\rb"⟩] : List Field).all
      (fun f => !(f.value.any dangerous)) = true → False) safe

/-- RFC 9110 section 8.6: an invalid Content-Length cannot be carried
unchanged even when every generic field value is syntactically valid. -/
theorem forwarded_invalid_length_rejected (source : ForwardContext) :
    ¬ ForwardedFields .http1 source (fun _ => false) (fun _ => false) 0 false
      [⟨ascii "content-length", ascii "bad"⟩] [] [⟨ascii "content-length", ascii "bad"⟩] [] := by
  intro h
  rcases h.2.2.2.1 with ⟨framed, hf, _⟩
  have noTransfer : values (cleanFields [⟨ascii "content-length", ascii "bad"⟩])
      (ascii "transfer-encoding") = [] := by decide +kernel
  have invalid : contentLength .http1 (cleanFields [⟨ascii "content-length", ascii "bad"⟩]) =
      .invalid := by decide +kernel
  simp [noTransfer, ForwardLength, invalid] at hf

/-- RFC 9112 section 6.3 item 3: an actual forwarded transfer-coded
message must lose Content-Length, including an invalid declaration. -/
theorem forwarded_transfer_length_rejected (source : ForwardContext) :
    ¬ ForwardedFields .http1 source (fun _ => false) (fun _ => false) 0 false
      [⟨ascii "transfer-encoding", ascii "chunked"⟩, ⟨ascii "content-length", ascii "bad"⟩] []
      [⟨ascii "transfer-encoding", ascii "chunked"⟩, ⟨ascii "content-length", ascii "bad"⟩] [] := by
  intro h
  rcases h.2.2.2.1 with ⟨framed, hf, _⟩
  have present : values (cleanFields
      [⟨ascii "transfer-encoding", ascii "chunked"⟩, ⟨ascii "content-length", ascii "bad"⟩])
      (ascii "transfer-encoding") ≠ [] := by decide +kernel
  rw [ite_eq_left ⟨rfl, present⟩] at hf
  have absent := hf.2
  exact (by decide +kernel : values
    [⟨ascii "transfer-encoding", ascii "chunked"⟩, ⟨ascii "content-length", ascii "bad"⟩]
      (ascii "content-length") = [] → False) absent

/-- RFC 9110 section 9.1: capability obligations depend on the actual role. -/
theorem server_method_roles :
    ServerMethods .client (fun _ => false) ∧
    ServerMethods .specializedServer (fun _ => false) ∧
    ¬ ServerMethods .generalPurposeServer (fun _ => false) ∧
    ServerMethods .generalPurposeServer
      (fun m => m == ascii "GET" || m == ascii "HEAD") := by
  unfold ServerMethods GeneralPurposeServer
  decide +kernel

/-- RFC 9110 section 9.3.7: complete OPTIONS requests carrying content
cannot bypass Content-Type by refusing a separate content helper call. -/
theorem complete_options_type_rejected (ctx : SendContext) :
    ¬ SentMessageValid .http1 {ctx with contentTypeValid := fun _ => false}
      (.request (ascii "OPTIONS")) none
      ⟨[⟨ascii "content-length", ascii "1"⟩], ascii "x", []⟩ := by
  intro h
  have required := h.2.2.2.2.2.2.1.2.1 rfl (by decide +kernel)
  exact (by decide +kernel : ∀ b : Bool, (b && false) = true → False) _ required

/-- RFC 9110 section 9.3.7: field-owner metadata cannot authorize an absent
Content-Type on an actual OPTIONS request carrying content. -/
theorem complete_options_type_absent (ctx : SendContext) :
    ¬ SentMessageValid .http1 {ctx with contentTypeValid := fun _ => true}
      (.request (ascii "OPTIONS")) none
      ⟨[⟨ascii "content-length", ascii "1"⟩], ascii "x", []⟩ := by
  intro h
  have required := h.2.2.2.2.2.2.1.2.1 rfl (by decide +kernel)
  have absent : evaluatedValues [⟨ascii "content-length", ascii "1"⟩]
      (ascii "content-type") = [] := by decide +kernel
  rw [absent] at required
  contradiction

/-- RFC 9110 section 6.5.1: complete messages enforce the field definition's
trailer permission on their actual trailer section. -/
theorem complete_trailer_permission_rejected (ctx : SendContext) :
    ¬ SentMessageValid .http2 {ctx with trailerPermitted := fun _ => false}
      (.response (ascii "GET") 200) none
      ⟨[⟨ascii ":status", ascii "200"⟩], [], [⟨ascii "x-result", ascii "ok"⟩]⟩ := by
  intro h
  have permitted := h.2.2.2.2.1 ⟨ascii "x-result", ascii "ok"⟩ (by simp)
  exact Bool.noConfusion permitted.2

/-- RFC 9110 section 5.3: preserving every field is permitted, with the
list-based branch witnessed by its actual comma recombination. -/
theorem same_fields_self (listBased : Bytes → Bool) (fs : List Field) :
    SameFields listBased fs fs := by
  intro fname
  refine ⟨Iff.rfl, ?_⟩
  split
  · intro nonempty
    have joinable : ∀ vs : List Bytes, vs ≠ [] → ∃ raw, Join vs raw := by
      intro vs
      induction vs with
      | nil => simp
      | cons first rest ih =>
        intro _
        cases rest with
        | nil => exact ⟨first, .one first⟩
        | cons next tail =>
          obtain ⟨raw, hraw⟩ := ih (by simp)
          exact ⟨first ++ [Wire.byte 44] ++ [] ++ raw, .more rfl hraw⟩
    obtain ⟨raw, hraw⟩ := joinable (values fs fname) nonempty
    exact ⟨raw, hraw, hraw⟩
  · rfl

/-- RFC 9110 section 5.5: the actual output may carry the repaired unknown
field, preserving its value after the mandatory replacement of CR by SP. -/
theorem forwarded_cr_repaired (source : ForwardContext) :
    ForwardedFields .http1 source (fun _ => false) (fun _ => false) 0 false
      [⟨ascii "x-unknown", ascii "a\rb"⟩] [] [⟨ascii "x-unknown", ascii "a b"⟩] [] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by simp⟩
  · intro raw h
    have absent : combined (cleanFields [⟨ascii "x-unknown", ascii "a\rb"⟩])
        (ascii "connection") = none := by decide +kernel
    rw [absent] at h
    contradiction
  · refine ⟨[⟨ascii "x-unknown", ascii "a b"⟩], ?_, ?_⟩
    · have noTransfer : values (cleanFields [⟨ascii "x-unknown", ascii "a\rb"⟩])
          (ascii "transfer-encoding") = [] := by decide +kernel
      have cleaned : cleanFields [⟨ascii "x-unknown", ascii "a\rb"⟩] =
          [⟨ascii "x-unknown", ascii "a b"⟩] := by decide +kernel
      have noLength : contentLength .http1 [⟨ascii "x-unknown", ascii "a b"⟩] = .absent := by decide +kernel
      simp only [noTransfer, ne_eq, not_true_eq_false, and_false, ite_false]
      refine ⟨rfl, ?_, ?_⟩
      · rw [cleaned, noLength]
        decide +kernel
      · intro fname _
        rw [cleaned]
    · have preserved : ([⟨ascii "x-unknown", ascii "a b"⟩] : List Field).filter
          (fun f => !(sameName f.name (ascii "connection") ||
            (connectionOptions [⟨ascii "x-unknown", ascii "a b"⟩]).contains (lower f.name) ||
            (fun _ => false) (lower f.name))) = [⟨ascii "x-unknown", ascii "a b"⟩] := by decide +kernel
      unfold ForwardFields
      dsimp only
      rw [preserved]
      exact ⟨same_fields_self _ _, [], .refl _, fun _ => rfl, same_fields_self _ _⟩

/-- RFC 9112 section 6.3 item 3: stripping Content-Length permits forwarding
the transfer coding even when the discarded length was invalid. -/
theorem forwarded_transfer_length_removed (source : ForwardContext) :
    ForwardedFields .http1 source (fun _ => false) (fun _ => false) 0 false
      [⟨ascii "transfer-encoding", ascii "chunked"⟩, ⟨ascii "content-length", ascii "bad"⟩] []
      [⟨ascii "transfer-encoding", ascii "chunked"⟩] [] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by simp⟩
  · intro raw h
    have absent : combined (cleanFields
      [⟨ascii "transfer-encoding", ascii "chunked"⟩, ⟨ascii "content-length", ascii "bad"⟩])
        (ascii "connection") = none := by decide +kernel
    rw [absent] at h
    contradiction
  · refine ⟨[⟨ascii "transfer-encoding", ascii "chunked"⟩], ?_, ?_⟩
    · have present : values (cleanFields
        [⟨ascii "transfer-encoding", ascii "chunked"⟩, ⟨ascii "content-length", ascii "bad"⟩])
          (ascii "transfer-encoding") ≠ [] := by decide +kernel
      rw [ite_eq_left ⟨rfl, present⟩]
      exact ⟨by decide +kernel, by decide +kernel⟩
    · have preserved : ([⟨ascii "transfer-encoding", ascii "chunked"⟩] : List Field).filter
          (fun f => !(sameName f.name (ascii "connection") ||
            (connectionOptions [⟨ascii "transfer-encoding", ascii "chunked"⟩]).contains (lower f.name) ||
            (fun _ => false) (lower f.name))) = [⟨ascii "transfer-encoding", ascii "chunked"⟩] := by decide +kernel
      unfold ForwardFields
      dsimp only
      rw [preserved]
      exact ⟨same_fields_self _ _, [], .refl _, fun _ => rfl, same_fields_self _ _⟩

/-- RFC 9113 sections 8.1 to 8.3: an ordinary empty 200 response satisfies
the full sender relation, with no connection extensions or trailer permission. -/
theorem complete_response_sent (ctx : SendContext) :
    SentMessageValid .http2 {ctx with extraConnection := fun _ => false}
      (.response (ascii "GET") 200) none ⟨[⟨ascii ":status", ascii "200"⟩], [], []⟩ := by
  refine ⟨?_, ?_, ?_, by decide +kernel, ?_, ?_, ?_, by simp⟩
  · have absent : contentLength .http3 [⟨ascii ":status", ascii "200"⟩] = .absent := by decide +kernel
    refine ⟨?_, ?_, ?_, ?_, ?_, by simp⟩
    · unfold SendContent
      decide +kernel
    · unfold SendLength
      rw [absent]
      trivial
    · unfold SendTransferEncoding
      decide +kernel
    · intro impossible
      contradiction
    · intro _ n h
      rw [absent] at h
      contradiction
  · unfold NoLengthWithTransfer
    decide +kernel
  · unfold SendRepeatsFor
    simp only [reduceCtorEq, ite_false, List.append_nil]
    intro f member
    have singleton : ([⟨ascii ":status", ascii "200"⟩] : List Field).filter
        (fun f => !sameName f.name (ascii "cookie")) = [⟨ascii ":status", ascii "200"⟩] := by decide +kernel
    rw [singleton] at member ⊢
    simp only [List.mem_singleton] at member
    subst f
    exact Or.inl (by decide +kernel)
  · intro f member
    contradiction
  · intro _
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold sectionValid sectionFields
      simp only [Bool.and_eq_true]
      exact ⟨by decide +kernel, by decide +kernel⟩
    · change (true : Bool) = true
      rfl
    · decide +kernel
    · exact ⟨ascii "200", by decide +kernel, by decide +kernel⟩
  · exact (by decide +kernel : statusValid 200 = true)

/-- RFC 9113 section 8.3.1: the method in the actual request must agree
with the original target context, regardless of independent helper results. -/
theorem complete_request_context_rejected (ctx : SendContext) :
    ¬ SentMessageValid .http2 {ctx with target := {ctx.target with method := ascii "POST"}}
      (.request (ascii "GET")) none ⟨getRequest, [], []⟩ := by
  intro h
  have eqMethod := (h.2.2.2.2.2.1 (by decide)).2.2.2.1
  exact (by decide +kernel : ascii "POST" = ascii "GET" → False) eqMethod

/-- RFC 9110 sections 9.1 and 15: complete HTTP/1 sends also obey method
and status syntax even though they do not carry multiplexed pseudo-headers. -/
theorem complete_http1_control_syntax (ctx : SendContext) :
    ¬ SentMessageValid .http1 ctx (.request (ascii "BAD METHOD")) none ⟨[], [], []⟩ ∧
    ¬ SentMessageValid .http1 ctx (.response (ascii "GET") 700) none ⟨[], [], []⟩ := by
  constructor
  · intro h
    exact (by decide +kernel : method (ascii "BAD METHOD") = true → False) h.2.2.2.2.2.2.1.1
  · intro h
    exact (by decide +kernel : statusValid 700 = true → False) h.2.2.2.2.2.2.1

/-- RFC 9110 sections 7.6.1 and 10.1.4: complete HTTP/1 sends cannot
nominate Content-Length or omit the Connection nomination for TE. -/
theorem complete_http1_connection_rejected (ctx : SendContext) :
    ¬ SentMessageValid .http1 ctx (.request (ascii "GET")) none
      ⟨[⟨ascii "connection", ascii "content-length"⟩], [], []⟩ ∧
    ¬ SentMessageValid .http1 ctx (.request (ascii "GET")) none
      ⟨[⟨ascii "te", ascii "trailers"⟩], [], []⟩ := by
  constructor
  · intro h
    have forbidden := ((h.2.2.2.2.2.2.2 rfl).1.2.2 (ascii "content-length")
      (by decide +kernel)).2
    exact (by decide +kernel : _ = true → False) forbidden
  · intro h
    have nominated := (h.2.2.2.2.2.2.2 rfl).1.2.1
      ⟨ascii "te", ascii "trailers"⟩ (by simp)
      (by
        have teControl : ["te", "upgrade", "keep-alive"].any
            (fun n => sameName (ascii "te") (ascii n)) = true := by decide +kernel
        rw [teControl]
        rfl) (by decide +kernel)
    exact (by decide +kernel : _ = true → False) nominated

/-- RFC 9112 sections 6.1, 6.3 and 7.1.2: neither an empty body nor
trailer permission makes a nonchunked request framing valid. -/
theorem complete_http1_framing_rejected (ctx : SendContext) :
    ¬ SentMessageValid .http1 ctx (.request (ascii "POST")) none
      ⟨[⟨ascii "transfer-encoding", ascii "gzip"⟩], [], []⟩ ∧
    ¬ SentMessageValid .http1 {ctx with trailerPermitted := fun _ => true}
      (.request (ascii "POST")) none
      ⟨[⟨ascii "content-length", ascii "0"⟩], [], [⟨ascii "x-example", ascii "b"⟩]⟩ := by
  constructor
  · intro h
    obtain ⟨raw, eqRaw, chunked⟩ := (h.1.2.2.2.1 rfl).2 (by decide +kernel)
    have value : combined [⟨ascii "transfer-encoding", ascii "gzip"⟩]
        (ascii "transfer-encoding") = some (ascii "gzip") := by decide +kernel
    rw [value] at eqRaw
    cases eqRaw
    exact (by decide +kernel : _ = true → False) chunked
  · intro h
    obtain ⟨raw, eqRaw, _⟩ := h.1.2.2.2.2.2 rfl (by decide +kernel)
    have absent : combined [⟨ascii "content-length", ascii "0"⟩]
        (ascii "transfer-encoding") = none := by decide +kernel
    rw [absent] at eqRaw
    contradiction

/-- RFC 9110 section 15.2: the complete-message path uses the actual
HTTP/1.0 peer context, independently of any sendInterim result. -/
theorem complete_http10_interim_rejected (ctx : SendContext) :
    ¬ SentMessageValid .http1 {ctx with peerHttp10 := true}
      (.response (ascii "GET") 100) none ⟨[], [], []⟩ := by
  intro h
  exact (by decide +kernel : informational 100 = false → False)
    ((h.2.2.2.2.2.2.2 rfl).2 rfl)

/-- RFC 9113 sections 8.1.1 and 8.2.1; RFC 9114 sections 4.1.2 and 10.3:
a valid-looking repaired output never authorizes a malformed original field. -/
theorem forwarded_multiplex_repair_rejected (v : Version) (source : ForwardContext)
    (multiplex : v ≠ .http1) :
    ¬ ForwardedFields v {source with kind := .response (ascii "GET") 200}
      (fun _ => false) (fun _ => false) 0 false
      [⟨ascii ":status", ascii "200"⟩, ⟨ascii "x-unknown", ascii "a\rb"⟩] []
      [⟨ascii ":status", ascii "200"⟩, ⟨ascii "x-unknown", ascii "a b"⟩] [] := by
  intro h
  obtain ⟨hs, tail, eqParts, _, valid, _⟩ := (h.2.2.2.2 multiplex).1
  cases eqParts
  have invalidFields : [⟨ascii ":status", ascii "200"⟩, ⟨ascii "x-unknown", ascii "a\rb"⟩].all
      (receivedField v) = false := by
    cases v with
    | http1 => exact False.elim (multiplex rfl)
    | http2 => decide +kernel
    | http3 => decide +kernel
  simp only [sectionValid, sectionFields, invalidFields, Bool.and_false, Bool.false_and] at valid
  contradiction

/-- RFC 9110 section 15.2: HTTP/1.1 peers can receive interim responses;
HTTP/1.0 peers can receive final responses through the same complete path. -/
theorem complete_http1_response_choices (ctx : SendContext) :
    SentMessageValid .http1 {ctx with peerHttp10 := false}
      (.response (ascii "GET") 100) none ⟨[], [], []⟩ ∧
    SentMessageValid .http1 {ctx with peerHttp10 := true}
      (.response (ascii "GET") 200) none ⟨[], [], []⟩ := by
  constructor <;>
    simp [SentMessageValid, SendMessage, SendContent, SendLength, SendTransferEncoding,
      contentLength, evaluatedValues, NoLengthWithTransfer, SendRepeatsFor, SendRepeats,
      SendTrailers, SendConnectionOptions, SendConnectionSyntax, connectionOptions,
      combined, values, statusValid, InterimSend, informational]

/-- RFC 9112 sections 6.1 and 7.1.2: final chunked framing permits an
empty request with trailers when their field definition allows them. -/
theorem complete_http1_chunked_trailer_sent (ctx : SendContext) :
    SentMessageValid .http1
      {ctx with extraConnection := fun _ => false, trailerPermitted := fun _ => true}
      (.request (ascii "POST")) none
      ⟨[⟨ascii "transfer-encoding", ascii "chunked"⟩], [], [⟨ascii "x-example", ascii "b"⟩]⟩ := by
  have chunked : FinalChunked [⟨ascii "transfer-encoding", ascii "chunked"⟩] :=
    ⟨ascii "chunked", by decide +kernel, by decide +kernel⟩
  have absent : contentLength .http3 [⟨ascii "transfer-encoding", ascii "chunked"⟩] = .absent := by decide +kernel
  refine ⟨?_, by unfold NoLengthWithTransfer; decide +kernel, ?_, by decide +kernel, ?_, by simp, ?_, ?_⟩
  · simp [SendMessage, SendContent, SendLength, SendTransferEncoding, RequestBodyFramed,
      absent, chunked, contentPermitted, lengthApplies]
    decide +kernel
  · intro f member
    change f ∈ [⟨ascii "transfer-encoding", ascii "chunked"⟩, ⟨ascii "x-example", ascii "b"⟩] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> exact Or.inl (by decide +kernel)
  · intro f member
    simp only [List.mem_singleton] at member
    subst f
    exact ⟨by decide +kernel, rfl⟩
  · have validMethod : ∀ valid sensitive, MethodSend (ascii "POST") [] valid sensitive := by
      unfold MethodSend
      decide +kernel
    exact ⟨by decide +kernel, validMethod _ _⟩
  · intro _
    refine ⟨⟨?_, ?_, ?_⟩, trivial⟩
    · intro raw h
      have noConnection : combined [⟨ascii "transfer-encoding", ascii "chunked"⟩]
          (ascii "connection") = none := by decide +kernel
      rw [noConnection] at h
      contradiction
    · intro f member
      change f ∈ [⟨ascii "transfer-encoding", ascii "chunked"⟩, ⟨ascii "x-example", ascii "b"⟩] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> dsimp only <;> decide +kernel
    · have noOptions : connectionOptions [⟨ascii "transfer-encoding", ascii "chunked"⟩] = [] := by decide +kernel
      simp [noOptions]

/-- RFC 9110 section 6.5.1 and RFC 9112 section 7.1.2: an unadvertised
trailer may be retained or discarded while its same-name header survives. -/
theorem forwarded_trailer_choices (source : ForwardContext) (keep : Bool) :
    ForwardedFields .http1 {source with retainTrailers := false}
      (fun _ => true) (fun _ => false) 0 false
      [⟨ascii "x-example", ascii "a"⟩] [⟨ascii "x-example", ascii "b"⟩]
      [⟨ascii "x-example", ascii "a"⟩]
      (if keep then [⟨ascii "x-example", ascii "b"⟩] else []) := by
  refine ⟨?_, by decide +kernel, ?_, ?_, by simp⟩
  · cases keep <;> decide +kernel
  · intro raw h
    have absent : combined (cleanFields [⟨ascii "x-example", ascii "a"⟩])
        (ascii "connection") = none := by decide +kernel
    rw [absent] at h
    contradiction
  · refine ⟨[⟨ascii "x-example", ascii "a"⟩], ?_, ?_⟩
    · have noTransfer : values (cleanFields [⟨ascii "x-example", ascii "a"⟩])
          (ascii "transfer-encoding") = [] := by decide +kernel
      have noLength : contentLength .http1 (cleanFields [⟨ascii "x-example", ascii "a"⟩]) = .absent := by decide +kernel
      have unchanged : cleanFields [⟨ascii "x-example", ascii "a"⟩] =
          [⟨ascii "x-example", ascii "a"⟩] := by decide +kernel
      simp only [noTransfer, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
      exact ⟨rfl, by rw [noLength]; decide +kernel, by rw [unchanged]; exact fun _ _ => rfl⟩
    · have cleanTrailer : cleanFields [⟨ascii "x-example", ascii "b"⟩] =
          [⟨ascii "x-example", ascii "b"⟩] := by decide +kernel
      rw [cleanTrailer]
      refine ⟨?_, (if keep then [⟨ascii "x-example", ascii "b"⟩] else []), ?_, by simp, ?_⟩
      · convert same_fields_self (fun _ => true) [⟨ascii "x-example", ascii "a"⟩] using 1
        decide +kernel
      · cases keep
        · exact List.nil_sublist _
        · exact .refl _
      · cases keep
        · exact same_fields_self _ _
        · convert same_fields_self (fun _ => true) [⟨ascii "x-example", ascii "b"⟩] using 1 <;> decide +kernel

/-- RFC 9110 sections 6.5.1 and 10.1.4: advertised retention prevents
the same discard when no configuration or connection option removes the field. -/
theorem advertised_trailer_discard_rejected (source : ForwardContext) :
    ¬ ForwardedFields .http1 {source with retainTrailers := true}
      (fun _ => true) (fun _ => false) 0 false
      [⟨ascii "x-example", ascii "a"⟩] [⟨ascii "x-example", ascii "b"⟩]
      [⟨ascii "x-example", ascii "a"⟩] [] := by
  intro h
  obtain ⟨framed, frameValid, _, retained, _, allRetained, equivalent⟩ := h.2.2.2.1
  have noTransfer : values (cleanFields [⟨ascii "x-example", ascii "a"⟩])
      (ascii "transfer-encoding") = [] := by decide +kernel
  simp only [noTransfer, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at frameValid
  have noConnection := frameValid.2.2 (ascii "connection") (by decide +kernel)
  have absent : values (cleanFields [⟨ascii "x-example", ascii "a"⟩])
      (ascii "connection") = [] := by decide +kernel
  rw [absent] at noConnection
  have noOptions : connectionOptions framed = [] := by simp [connectionOptions, noConnection]
  rw [allRetained rfl] at equivalent
  have missing := (equivalent (ascii "x-example")).1.mpr rfl
  simp only [noOptions] at missing
  exact (by decide +kernel : _ ≠ []) missing

/-- RFC 9110 sections 7.6.1 and 10.1.4: TE with its Connection nomination
is permitted on the actual complete HTTP/1 request. -/
theorem complete_http1_te_sent (ctx : SendContext) :
    SentMessageValid .http1
      {ctx with extraConnection := fun _ => false, endToEnd := fun _ => false}
      (.request (ascii "GET")) none
      ⟨[⟨ascii "connection", ascii "te"⟩, ⟨ascii "te", ascii "trailers"⟩], [], []⟩ := by
  have absent : contentLength .http3
      [⟨ascii "connection", ascii "te"⟩, ⟨ascii "te", ascii "trailers"⟩] = .absent := by decide +kernel
  have noTransfer : values
      [⟨ascii "connection", ascii "te"⟩, ⟨ascii "te", ascii "trailers"⟩]
      (ascii "transfer-encoding") = [] := by decide +kernel
  refine ⟨?_, by unfold NoLengthWithTransfer; decide +kernel, ?_, by decide +kernel, by simp [SendTrailers], by simp, ?_, ?_⟩
  · simp [SendMessage, SendContent, SendLength, SendTransferEncoding,
      RequestBodyFramed, absent, noTransfer]
  · intro f member
    change f ∈ [⟨ascii "connection", ascii "te"⟩, ⟨ascii "te", ascii "trailers"⟩] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> exact Or.inl (by decide +kernel)
  · have validMethod : ∀ valid sensitive, MethodSend (ascii "GET") [] valid sensitive := by
      unfold MethodSend
      decide +kernel
    exact ⟨by decide +kernel, validMethod _ _⟩
  · intro _
    refine ⟨⟨?_, ?_, ?_⟩, trivial⟩
    · intro raw eqRaw
      have actual : combined
          [⟨ascii "connection", ascii "te"⟩, ⟨ascii "te", ascii "trailers"⟩]
          (ascii "connection") = some (ascii "te") := by decide +kernel
      rw [actual] at eqRaw
      cases eqRaw
      refine ⟨[ascii "te"], by decide, by simp, Or.inr ?_⟩
      exact ⟨ascii "te", [], [], by simp, rfl, by decide +kernel, by decide +kernel, .nil⟩
    · intro f member
      change f ∈ [⟨ascii "connection", ascii "te"⟩, ⟨ascii "te", ascii "trailers"⟩] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> dsimp only <;> decide +kernel
    · have options : connectionOptions
          [⟨ascii "connection", ascii "te"⟩, ⟨ascii "te", ascii "trailers"⟩] = [ascii "te"] := by decide +kernel
      intro n hn
      rw [options] at hn
      simp only [List.mem_singleton] at hn
      subst n
      exact ⟨rfl, by decide +kernel⟩

/-- RFC 9113 section 8.1.1 and RFC 9114 section 4.1.2: complete source
validation permits forwarding a valid empty response in either version. -/
theorem forwarded_multiplex_response (v : Version) (source : ForwardContext) (multiplex : v ≠ .http1) :
    ForwardedFields v
      {source with
        kind := .response (ascii "GET") 200
        extraConnection := fun _ => false
        otherMandatory := fun _ => false
        tail := []
        content := []}
      (fun _ => false) (fun _ => false) 0 false
      [⟨ascii ":status", ascii "200"⟩] [] [⟨ascii ":status", ascii "200"⟩] [] := by
  have unchanged : cleanFields [⟨ascii ":status", ascii "200"⟩] =
      [⟨ascii ":status", ascii "200"⟩] := by decide +kernel
  have noLength : contentLength v [⟨ascii ":status", ascii "200"⟩] = .absent := by
    cases v <;> decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · intro raw h
    have absent : combined (cleanFields [⟨ascii ":status", ascii "200"⟩])
        (ascii "connection") = none := by decide +kernel
    rw [absent] at h
    contradiction
  · refine ⟨[⟨ascii ":status", ascii "200"⟩], ?_, ?_⟩
    · simp only [multiplex, false_and, ↓reduceIte, unchanged]
      exact ⟨rfl, by rw [noLength]; decide +kernel, fun _ _ => rfl⟩
    · refine ⟨?_, [], .refl _, fun _ => rfl, same_fields_self _ _⟩
      convert same_fields_self (fun _ => false) [⟨ascii ":status", ascii "200"⟩] using 1
      decide +kernel
  · intro _
    refine ⟨⟨[⟨ascii ":status", ascii "200"⟩], [], rfl, .nil, ?_, ?_, ?_, ?_, ?_⟩, trivial⟩
    · dsimp only
      cases v with
      | http1 => exact False.elim (multiplex rfl)
      | http2 => decide +kernel
      | http3 => decide +kernel
    · exact ⟨ascii "200", by decide +kernel, by decide +kernel⟩
    · dsimp only
      cases v with
      | http1 => exact False.elim (multiplex rfl)
      | http2 => decide +kernel
      | http3 => decide +kernel
    · exact fun _ => ⟨rfl, rfl⟩
    · exact fun _ => Or.inr noLength

/-- RFC 9113 section 8.1.1 and RFC 9114 section 4.1.2: correct generic
fields do not excuse an original complete source with a wrong body length. -/
theorem forwarded_source_length_rejected (v : Version) (source : ForwardContext)
    (multiplex : v ≠ .http1) :
    ¬ ForwardedFields v
      {source with kind := .response (ascii "GET") 200, tail := [], content := []}
      (fun _ => false) (fun _ => false) 0 false
      [⟨ascii ":status", ascii "200"⟩, ⟨ascii "content-length", ascii "1"⟩] []
      [⟨ascii ":status", ascii "200"⟩, ⟨ascii "content-length", ascii "1"⟩] [] := by
  intro h
  obtain ⟨hs, tail, eqParts, _, _, _, _, _, length⟩ := (h.2.2.2.2 multiplex).1
  cases eqParts
  have one : contentLength v
      [⟨ascii ":status", ascii "200"⟩, ⟨ascii "content-length", ascii "1"⟩] = .value 1 := by
    cases v <;> decide +kernel
  have applies : lengthApplies (.response (ascii "GET") 200) = true := by decide +kernel
  have invalid := length applies
  rw [one] at invalid
  simp [ReceiveLength] at invalid

#print axioms complete_http1_te_sent
#print axioms forwarded_multiplex_response
#print axioms forwarded_source_length_rejected
#print axioms complete_http1_response_choices
#print axioms complete_http1_chunked_trailer_sent
#print axioms forwarded_trailer_choices
#print axioms advertised_trailer_discard_rejected
#print axioms complete_http1_connection_rejected
#print axioms complete_http1_framing_rejected
#print axioms complete_http10_interim_rejected
#print axioms forwarded_multiplex_repair_rejected
#print axioms complete_options_type_absent
#print axioms complete_http1_control_syntax
#print axioms complete_request_context_rejected
#print axioms complete_response_sent
#print axioms same_fields_self
#print axioms forwarded_cr_repaired
#print axioms forwarded_transfer_length_removed

#print axioms forwarded_invalid_length_rejected
#print axioms forwarded_transfer_length_rejected
#print axioms server_method_roles
#print axioms complete_options_type_rejected
#print axioms complete_trailer_permission_rejected

#print axioms connect_request_length
#print axioms forwarded_host_retention
#print axioms host_translation_conflict
#print axioms host_translation_counterexample_rejected
#print axioms received_interim_parsing
#print axioms actual_element_lengths
#print axioms complete_send_connection_rejected
#print axioms forwarded_cr_rejected
#print axioms safe_control_choices
#print axioms singleton_across_sections
#print axioms request_body_framing
#print axioms length_forwarding_versions
#print axioms optional_authority_requests
#print axioms query_without_path
#print axioms query_control_sent
#print axioms target_authority_context
#print axioms interim_forwarding_choices
#print axioms malformed_requires_output
#print axioms combined_example
#print axioms field_boundaries
#print axioms repair_example
#print axioms length_example
#print axioms length_capacity_example
#print axioms list_example
#print axioms trailing_empty_example
#print axioms interior_empty_example
#print axioms empty_members_do_not_count
#print axioms quoted_plain
#print axioms quoted_date_example
#print axioms quoted_pair_example
#print axioms method_examples
#print axioms status_example
#print axioms version_whitespace
#print axioms h2_minimum
#print axioms request_examples
#print axioms te_examples
#print axioms uri_rejections
#print axioms sender_length_rejections
#print axioms repeated_authority_choice
#print axioms malformed_error_choices
#print axioms connect_examples
#print axioms framing_examples
#print axioms completion_examples
#print axioms authority_examples
#print axioms empty_get_message
#print axioms data_after_trailers_rejected

end HttpSemantics.Examples
