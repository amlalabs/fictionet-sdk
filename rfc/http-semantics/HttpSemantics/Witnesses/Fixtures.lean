import HttpSemantics.Spec.Part

section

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

end HttpSemantics.Examples

end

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

/-! ## Lemmas -/

theorem single_repeats (listBased : Bytes → Bool) (f : Field) : SendRepeats listBased ([f] ++ []) := by
  intro g member
  left
  simp only [List.append_nil, List.mem_singleton] at member ⊢
  subst member
  unfold values
  rw [List.filter_cons]
  split <;> simp

theorem receive_value_ok (safeContext : Bool) (raw : Bytes) :
    ReceiveValue safeContext raw (receiveValue safeContext raw) := by
  unfold ReceiveValue receiveValue
  split
  next h =>
    left
    refine ⟨rfl, ?_⟩
    simpa only [Bool.or_eq_true, Bool.not_eq_true'] using h
  next h =>
    right
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at h
    simp [h.2]

theorem length_ok (v : Version) (fs : List Field) :
    ParseLength (some capacity) (contentLength v fs) (lengthOf v fs) := by
  unfold ParseLength lengthOf
  cases contentLength v fs <;> simp [Option.any]

theorem lowerByte_idem (b : Byte) : lowerByte (lowerByte b) = lowerByte b := by
  unfold lowerByte
  by_cases hu : upper b = true
  · have range := hu
    simp only [upper, Bool.and_eq_true, decide_eq_true_eq] at range
    have hv : (Wire.byte (b.val + 32)).val = b.val + 32 := by
      rw [Wire.byte_val]
      omega
    have notUpper : upper (Wire.byte (b.val + 32)) = false := by
      simp only [upper, hv]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp [hu, notUpper]
  · simp [hu]

theorem lower_idem (bs : Bytes) : lower (lower bs) = lower bs := by
  unfold lower
  rw [List.map_map]
  congr 1
  funext b
  exact lowerByte_idem b

theorem translate_ok (listBased extra : Bytes → Bool) (site : Section) (source : List Field) :
    ToMultiplex listBased extra site source (translateFields listBased extra site source) := by
  refine ⟨same_fields_self _ _, ?_⟩
  unfold translateFields
  simp [List.all_map, lower_idem]

theorem sameName_symm (a b : Bytes) : sameName a b = sameName b a := by
  unfold sameName
  by_cases h : lower a = lower b
  · simp [h]
  · simp [h, Ne.symm h]

theorem cookies_ok (source : List Field) : CookiesDelivered source (deliverCookies source) := by
  unfold CookiesDelivered deliverCookies
  constructor
  · simp only [values, List.filter_append, List.map_append]
    have dropped : (source.filter (fun f => !sameName f.name (ascii "cookie"))).filter
        (fun f => sameName f.name (ascii "cookie")) = [] := by
      rw [List.filter_filter]
      simp
    rw [dropped]
    cases cookieValue source <;> simp [sameName]
  · intro n different
    simp only [values, List.filter_append, List.map_append]
    have kept : (source.filter (fun f => !sameName f.name (ascii "cookie"))).filter
        (fun f => sameName f.name n) = source.filter (fun f => sameName f.name n) := by
      rw [List.filter_filter]
      congr 1
      funext f
      cases hf : sameName f.name n
      · simp
      · have : sameName f.name (ascii "cookie") = false := by
          unfold sameName at hf different ⊢
          simp only [beq_iff_eq] at hf
          rw [hf]
          exact different
        simp [this]
    rw [kept]
    have absent : ((cookieValue source).toList.map
        (fun v => (⟨ascii "cookie", v⟩ : Field))).filter (fun f => sameName f.name n) = [] := by
      cases cookieValue source with
      | none => rfl
      | some v =>
        simp only [Option.toList_some, List.map_cons, List.map_nil, List.filter_cons,
          List.filter_nil]
        rw [sameName_symm, different]
        rfl
    rw [absent]
    simp

theorem trim_of_value {a : Bytes} (h : trim a = a) : evaluated ⟨ascii "host", a⟩ = a := by
  have notPseudo : pseudo (ascii "host") = false := by decide +kernel
  simp [evaluated, notPseudo, h]

theorem host_ok (v : Version) (source : List Field) (changed : Bool) :
    HostFromAuthority v source (translateHost v source) changed := by
  intro _ a single trimmed choice
  unfold translateHost
  rw [single]
  have hostFirst : evaluatedValues (source.filter (fun f => !isHost f)) (ascii "host") = [] := by
    unfold evaluatedValues isHost
    rw [List.filter_filter]
    simp
  have decided : (v = .http2 ∨ evaluatedValues source (ascii "host") = []) := choice
  simp only [decided, ite_true]
  unfold evaluatedValues at hostFirst ⊢
  rw [List.filter_append, List.map_append, hostFirst]
  have named : sameName (ascii "host") (ascii "host") = true := by decide +kernel
  simp only [List.filter_cons, named, List.filter_nil, ite_true, List.map_cons, List.map_nil,
    List.nil_append]
  rw [trim_of_value trimmed]

theorem merge_ok (merge : Bytes → Bytes → Bytes → Option Bytes) (h t out : Field)
    (result : mergeTrailer merge h t = some out) : MergeTrailer merge h t out := by
  unfold mergeTrailer at result
  split at result
  next ok =>
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp result
    exact ⟨ok.1, ok.2, by simp [sameName], hv⟩
  next => cases result

theorem method_ok (m : Bytes) (contentType sensitive : Bool) (content : Bytes)
    (result : methodContent m contentType sensitive = some content) :
    MethodSend m content contentType sensitive := by
  unfold methodContent at result
  by_cases trace : m = ascii "TRACE"
  · subst trace
    cases sensitive
    · simp at result
      subst result
      refine ⟨fun h => absurd h (by decide +kernel), fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    · simp at result
  · have notTrace : (m == ascii "TRACE") = false := by simpa using trace
    rw [notTrace] at result
    simp only [Bool.false_eq_true, ite_false] at result
    split at result
    next =>
      cases result
      exact ⟨fun _ h => absurd rfl h, fun h => absurd h trace, fun _ => rfl⟩
    next short =>
      cases result
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true', not_or,
        not_and, Bool.not_eq_false] at short
      refine ⟨fun hm _ => short.2 hm, fun h => absurd h trace, fun hm => absurd hm short.1⟩

theorem responses_ok (received : List Bytes) :
    ParseResponses received
      (pick (fun parsed => received.mapM parseStatus = some parsed ∧ ResponseSequence parsed)) := by
  constructor
  · intro parsed h
    have r := pick_sound h
    exact r
  · intro parsed parses sequence
    obtain ⟨q, hq⟩ := pick_some (P := fun parsed =>
      received.mapM parseStatus = some parsed ∧ ResponseSequence parsed) ⟨parsed, parses, sequence⟩
    have r := pick_sound hq
    have same := r.1
    rw [parses] at same
    rw [hq, Option.some.inj same]

theorem receive_message_ok (v : Version) (multiplexed : v ≠ .http1) (kind : MessageKind)
    (target : Option Bytes) (extra other : Bytes → Bool) (parts : List MessagePart)
    (content : Bytes) (trailers : List Field) :
    ReceiveMessage v kind target extra other parts content trailers
      (receiveMessage v kind target extra other parts content trailers) := by
  unfold receiveMessage
  split
  next valid =>
    exact ⟨fun _ => valid, fun h => absurd valid h⟩
  next valid =>
    refine ⟨fun h => by simp at h, fun _ => ⟨_, rfl, ?_⟩⟩
    cases v with
    | http1 => exact absurd rfl multiplexed
    | http2 => unfold MalformedHandling; decide
    | http3 => unfold MalformedHandling; decide

theorem framing_ok (role : Recipient) (error : FramingError) :
    FramingFailure role error true true (failureStatus role) := by
  cases role <;> cases error <;> simp [FramingFailure, failureStatus]

theorem short_ok (expected received : Nat) (ended : Bool) :
    ShortBody expected received ended (shortBody expected received ended).1
      (shortBody expected received ended).2 := by
  intro short stopped
  simp [shortBody, short, stopped]

/-! ## The witness -/

/-- Every field of `Obligations`, including all of `Conforms`, holds for
`impl role`, for every role and every input. -/
theorem satisfiable (role : EndpointRole) : Obligations (impl role) where
  names _ := rfl
  values _ := rfl
  caseInsensitive _ _ := rfl
  receivedValues := receive_value_ok
  listSound _ _ _ _ _ h := by have r := pick_sound h; exact r
  listComplete _ _ _ _ h := pick_some h
  commonLists raw member := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact pick_some ⟨_, list_example⟩
    · exact pick_some ⟨_, trailing_empty_example⟩
    · exact pick_some ⟨_, interior_empty_example⟩
  lengths := length_ok
  safeMethods _ _ := rfl
  idempotentMethods _ _ _ := rfl
  cacheMethods _ _ := rfl
  statuses _ := rfl
  classes _ := rfl
  unknownStatuses _ _ _ := rfl
  sections _ _ _ _ _ := rfl
  bodyFraming _ _ := rfl
  completeness _ _ := rfl
  streamCompleteness _ := rfl
  generatedFields v listBased := by
    show (([⟨ascii "server", ascii "fictionet"⟩] ++ []) : List Field).all (sentField v) = true ∧
      SendRepeatsFor v listBased ([⟨ascii "server", ascii "fictionet"⟩] ++ [])
    refine ⟨by cases v <;> decide +kernel, ?_⟩
    have kept : ([⟨ascii "server", ascii "fictionet"⟩] ++ [] : List Field).filter
        (fun f => !sameName f.name (ascii "cookie")) = [⟨ascii "server", ascii "fictionet"⟩] := by
      decide +kernel
    unfold SendRepeatsFor
    split
    · exact single_repeats _ _
    · rw [kept]
      exact single_repeats _ _
  generatedSections _ _ _ _ _ h := by have r := pick_sound h; exact r
  generatedLists _ _ _ _ _ h := by have r := pick_sound h; exact r
  generatedWhitespace := rfl
  receivedWhitespace raw := by
    have e : ((impl role).endpoint (.receiveBws raw) : Option Bytes) =
        (if ows raw then some [] else none) := rfl
    split
    next h =>
      rw [e] at h
      split at h
      next => cases h
      next hw => simpa using hw
    next meaning h =>
      rw [e] at h
      split at h
      next hw =>
        cases h
        exact ⟨hw, rfl⟩
      next => cases h
  quotedPairs _ := ⟨fun _ h => pick_sound h, fun h => pick_some h⟩
  lengthSupport := by
    intro input element sent _ raw valid _
    show (if ElementSyntax element raw then some raw else none) = some raw
    simp [valid]
  generatedLengths v ctx kind representation out n sent declared := by
    have fits := (pick_sound sent).2 n declared
    show lengthOf v out.headers = .accepted (some n)
    simp [lengthOf, declared, Nat.not_lt.mpr fits]
  parsedElements element raw out parsed := by
    change (if ElementSyntax element raw then some raw else none) = some out at parsed
    split at parsed
    next h => exact ⟨h, (Option.some.inj parsed).symm⟩
    next => cases parsed
  requestApplication _ := fun h => h
  oversizedRequests tooLarge := by
    cases tooLarge
    · intro h
      cases h
    · intro _
      exact ⟨431, rfl, by decide⟩
  forwarding _ _ _ _ _ _ _ _ _ _ h := by have r := pick_sound h; exact r
  connectionOptions control endToEnd := by
    show SendConnectionOptions control endToEnd [] []
    refine ⟨?_, fun f member => absurd member (List.not_mem_nil), ?_⟩
    · intro raw h
      cases h
    · intro n member
      simp [connectionOptions, values] at member
  trailerGeneration _ := fun _ member => absurd member (List.not_mem_nil)
  trailerDefinitions := fun h => h
  trailerMerging merge h t out result := merge_ok merge h t out result
  translation := translate_ok
  cookies := cookies_ok
  lengthForwarding _ _ _ _ h := by have r := pick_sound h; exact r
  serverMethods := fun _ => ⟨rfl, rfl⟩
  safeActions extensionSafe m unsafeAction := by
    intro hs hu
    show (!(safe extensionSafe m && unsafeAction)) = false
    simp [hs, hu]
  retries es ei m known := by
    intro h
    change (idempotent es ei m || known) = true at h
    simpa only [Bool.or_eq_true] using h
  methodContent m contentType sensitive content result :=
    method_ok m contentType sensitive content result
  connectTargets target := by
    intro h
    show (!connectAuthority target) = true
    simp [h]
  requestControl _ _ _ _ h := by have r := pick_sound h; exact r
  authoritySelection _ := rfl
  hostTranslation v source changed := host_ok v source changed
  sentMessages _ _ _ _ _ h := by have r := pick_sound h; exact r.1
  interimResponses http10 status sent := by
    cases http10
    · change some 100 = some status at sent
      cases sent
      exact ⟨fun h => absurd h (by decide), by decide⟩
    · cases sent
  interimForwarding _ _ := fun _ _ => rfl
  responseOrder _ received := responses_ok received
  receivedMessages v kind target extra other parts content ts multiplexed :=
    receive_message_ok v multiplexed kind target extra other parts content ts
  framingErrors role error := framing_ok role error
  closeAfterAmbiguity _ h := h
  closeAfterOldTransfer _ _ h := h
  incompleteBodies expected received ended := short_ok expected received ended

/-- The contract has a model in every role, a proxy included. -/
theorem obligations_satisfiable : ∀ role, ∃ i : Implementation, i.role = role ∧ Obligations i :=
  fun role => ⟨impl role, rfl, satisfiable role⟩

/-- The old Host rule had no model: `host_translation_conflict` for any implementation. -/
theorem old_host_rule_unsatisfiable (i : Implementation) :
    ¬ ∀ (v : Version) (source : List Field) (changed : Bool), changed = false →
      ∀ a, evaluatedValues source (ascii ":authority") = [a] →
        (v = .http2 ∨ evaluatedValues source (ascii "host") = [] →
          evaluatedValues (i.endpoint (.translateHost v source changed)) (ascii "host") = [a]) :=
  host_translation_conflict i.endpoint

/-! ## Non-vacuity runs -/

theorem endpoint_mergeTrailer (merge : Bytes → Bytes → Bytes → Option Bytes) (h t : Field) :
    (endpoint (.mergeTrailer merge h t) : Option Field) = mergeTrailer merge h t := rfl
theorem endpoint_translateFields (listBased extra : Bytes → Bool) (site : Section) (fs : List Field) :
    (endpoint (.translateFields listBased extra site fs) : List Field) =
      translateFields listBased extra site fs := rfl
theorem endpoint_deliverCookies (fs : List Field) :
    (endpoint (.deliverCookies fs) : List Field) = deliverCookies fs := rfl
theorem endpoint_translateHost (v : Version) (fs : List Field) (changed : Bool) :
    (endpoint (.translateHost v fs changed) : List Field) = translateHost v fs := rfl
theorem endpoint_methodContent (m : Bytes) (contentType sensitive : Bool) :
    (endpoint (.sendMethodContent m contentType sensitive) : Option Bytes) =
      methodContent m contentType sensitive := rfl
theorem endpoint_receiveMessage (v : Version) (kind : MessageKind) (target : Option Bytes)
    (extra other : Bytes → Bool) (parts : List MessagePart) (content : Bytes) (ts : List Field) :
    (endpoint (.receiveMessage v kind target extra other parts content ts) : MessageResult) =
      receiveMessage v kind target extra other parts content ts := rfl

/-- A context with no extension metadata. -/
def plainContext : SendContext where
  listBased _ := false
  extraConnection _ := false
  endToEnd _ := false
  peerHttp10 := false
  otherMandatory _ := false
  trailerPermitted _ := false
  contentTypeValid _ := true
  sensitive _ := false
  target := ⟨ascii "GET", ascii "https", some (ascii "example.com"), ascii "/", .direct⟩

/-- A received request context for forwarding. -/
def plainSource : ForwardContext :=
  ⟨.request (ascii "GET"), none, fun _ => false, fun _ => false, [], [], false⟩

/-- RFC 9110 section 5.5: a value is trimmed; CR is rejected. -/
theorem run_receive_value :
    receiveValue false (ascii " foo ") = some (ascii "foo") ∧
    receiveValue false (ascii "a\rb") = none := by decide +kernel

/-- RFC 9110 section 5.6.1.2: the RFC's list with an empty element parses. -/
theorem run_receive_list (role : EndpointRole) :
    (impl role).receiveList fieldName 1 none (ascii "foo , ,bar,charlie") ≠ none :=
  pick_ne_none ⟨_, interior_empty_example⟩

/-- RFC 9110 section 8.6: exact length within capacity, refusal above it. -/
theorem run_length_capacity :
    lengthOf .http1 [⟨ascii "content-length", ascii "3495"⟩] = .accepted (some 3495) ∧
    lengthOf .http1 [⟨ascii "content-length", ascii "18446744073709551616"⟩] = .exceedsCapacity := by
  decide +kernel

/-- RFC 9110 section 2.3: a valid method is parsed; an invalid one is refused. -/
theorem run_receive_element :
    endpoint (.receiveElement .method (ascii "GET")) = some (ascii "GET") ∧
    endpoint (.receiveElement .method (ascii "G T")) = none := by
  constructor
  · show (if ElementSyntax .method (ascii "GET") then some (ascii "GET") else none) = some (ascii "GET")
    decide +kernel
  · show (if ElementSyntax .method (ascii "G T") then some (ascii "G T") else none) = none
    decide +kernel

/-- RFC 9110 sections 5.3 and 5.4: a complete request applies; an oversized
field is answered with 431. -/
theorem run_request_handling :
    endpoint (.applyRequest true) = true ∧ endpoint (.requestFieldLimit true) = some 431 :=
  ⟨rfl, rfl⟩

/-- RFC 9113 section 8.3: a valid HTTP/2 response section is generated. -/
theorem run_generate_section :
    endpoint (.generateSection .http2 .response (fun _ => false) (fun _ => false)) ≠ none :=
  pick_ne_none ⟨[⟨ascii ":status", ascii "200"⟩], by decide +kernel⟩

/-- RFC 9110 section 5.6.1.1: a one-element list is generated. -/
theorem run_generate_list :
    endpoint (.generateList (fun s => fieldName s = true) 1 none) ≠ none := by
  refine pick_ne_none ⟨(ascii "foo", [ascii "foo"]), ?_⟩
  refine ⟨by decide, by simp, Or.inr ⟨ascii "foo", [], [], by simp, rfl, by decide +kernel,
    by decide +kernel, .nil⟩⟩

/-- RFC 9110 section 5.6.4: a quoted string with a quoted-pair parses. -/
theorem run_receive_quoted :
    endpoint (.receiveQuoted
      [Wire.byte 34, Wire.byte 97, Wire.byte 92, Wire.byte 34, Wire.byte 98, Wire.byte 34]) ≠ none :=
  pick_ne_none ⟨_, quoted_pair_example⟩

/-- RFC 9110 section 5.5: an unknown field with CR is forwarded, repaired. -/
theorem run_forward_fields :
    endpoint (.forwardFields .http1 plainSource (fun _ => false) (fun _ => false) 0 false
      [⟨ascii "x-unknown", ascii "a\rb"⟩] []) ≠ none :=
  pick_ne_none (P := fun p : List Field × List Field => ForwardedFields .http1 plainSource
    (fun _ => false) (fun _ => false) 0 false [⟨ascii "x-unknown", ascii "a\rb"⟩] [] p.1 p.2)
    ⟨([⟨ascii "x-unknown", ascii "a b"⟩], []), forwarded_cr_repaired plainSource⟩

/-- RFC 9110 section 8.6: a recovered HTTP/1 length is forwarded as one numeral. -/
theorem run_forward_length :
    endpoint (.forwardLength .http1 [⟨ascii "content-length", ascii "42,"⟩] false) ≠ none :=
  pick_ne_none ⟨_, length_forwarding_versions.1⟩

/-- RFC 9110 section 6.5.1: a trailer merges by its field's own operation. -/
theorem run_merge_trailer :
    endpoint (.mergeTrailer (fun _ a b => some (a ++ ascii ", " ++ b))
      ⟨ascii "x-total", ascii "1"⟩ ⟨ascii "x-total", ascii "2"⟩) =
      some ⟨ascii "x-total", ascii "1, 2"⟩ :=
  Eq.trans (α := Option Field) (endpoint_mergeTrailer _ _ _) (by decide +kernel)

/-- RFC 9113 section 8.2.2: Connection and the field it names are dropped. -/
theorem run_translate_fields :
    endpoint (.translateFields (fun _ => false) (fun _ => false) .request
      [⟨ascii "Connection", ascii "keep-alive"⟩, ⟨ascii "Keep-Alive", ascii "timeout=5"⟩,
       ⟨ascii "X-Trace", ascii " a "⟩]) = [⟨ascii "x-trace", ascii "a"⟩] :=
  Eq.trans (α := List Field) (endpoint_translateFields _ _ _ _) (by decide +kernel)

/-- RFC 9113 section 8.2.3: split Cookie lines are joined with "; ". -/
theorem run_cookies :
    endpoint (.deliverCookies [⟨ascii "cookie", ascii "a=1"⟩, ⟨ascii "x", ascii "y"⟩,
      ⟨ascii "cookie", ascii "b=2"⟩]) =
      [⟨ascii "x", ascii "y"⟩, ⟨ascii "cookie", ascii "a=1; b=2"⟩] :=
  Eq.trans (α := List Field) (endpoint_deliverCookies _) (by decide +kernel)

/-- RFC 9113 section 8.3.1: Host is replaced by the :authority value. -/
theorem run_translate_host :
    endpoint (.translateHost .http2
      [⟨ascii ":authority", ascii "example.com"⟩, ⟨ascii "host", ascii "other.example"⟩] false) =
      [⟨ascii ":authority", ascii "example.com"⟩, ⟨ascii "host", ascii "example.com"⟩] :=
  Eq.trans (α := List Field) (endpoint_translateHost _ _ _) (by decide +kernel)

/-- RFC 9110 section 9.3: GET carries content; sensitive TRACE is refused. -/
theorem run_method_content :
    endpoint (.sendMethodContent (ascii "GET") false false) = some (ascii "ok") ∧
    endpoint (.sendMethodContent (ascii "TRACE") false true) = none :=
  ⟨Eq.trans (α := Option Bytes) (endpoint_methodContent _ _ _) (by decide +kernel),
    Eq.trans (α := Option Bytes) (endpoint_methodContent _ _ _) (by decide +kernel)⟩

/-- RFC 9113 section 8.3.1: forwarded request control data is generated. -/
theorem run_request_control :
    endpoint (.sendRequestControl .http2 (fun _ => false)
      ⟨ascii "GET", ascii "https", some (ascii "example.com"), ascii "/", .forwarded⟩) ≠ none :=
  pick_ne_none ⟨_, forwarded_host_retention.1⟩

/-- RFC 9113 section 8: a complete 200 response is sent. -/
theorem run_send_message :
    endpoint (.sendMessage .http2 plainContext (.response (ascii "GET") 200) none) ≠ none := by
  refine pick_ne_none ⟨_, complete_response_sent plainContext, ?_⟩
  intro n h
  have absent : contentLength .http2 [⟨ascii ":status", ascii "200"⟩] = .absent := by decide +kernel
  rw [absent] at h
  cases h

/-- RFC 9110 section 15.2: a 1.1 peer gets an interim response; a 1.0 peer none. -/
theorem run_send_interim :
    endpoint (.sendInterim false) = some 100 ∧ endpoint (.sendInterim true) = none := ⟨rfl, rfl⟩

/-- RFC 9110 section 15.2: interim and final statuses are all parsed, in order. -/
theorem run_complete_response :
    endpoint (.completeResponse [ascii "103", ascii "100", ascii "200"]) = some [103, 100, 200] := by
  have sequence : ResponseSequence [103, 100, 200] :=
    ⟨[103, 100], 200, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact (responses_ok _).2 _ (by decide +kernel) sequence

/-- RFC 9114 sections 4.1 and 4.1.2: a valid GET is accepted; an empty
message gets H3_MESSAGE_ERROR. -/
theorem run_receive_message :
    (endpoint (.receiveMessage .http3 (.request (ascii "GET")) (some (ascii "www.example.com"))
      (fun _ => false) (fun _ => false) [.headers getRequest] [] [])).accepted = true ∧
    endpoint (.receiveMessage .http3 (.request (ascii "GET")) none
      (fun _ => false) (fun _ => false) [] [] []) = ⟨false, false, some ⟨.stream, 0x10e, false⟩⟩ := by
  constructor
  · have valid : ReceivedMessageValid .http3 (.request (ascii "GET")) (some (ascii "www.example.com"))
        (fun _ => false) (fun _ => false) [.headers getRequest] [] [] :=
      ⟨empty_get_message, fun _ _ _ _ none => by cases none⟩
    rw [endpoint_receiveMessage]
    unfold receiveMessage
    simp [valid]
  · have invalid : ¬ ReceivedMessageValid .http3 (.request (ascii "GET")) none
        (fun _ => false) (fun _ => false) [] [] [] := by
      rintro ⟨⟨headers, tail, eq, _⟩, _⟩
      cases eq
    refine Eq.trans (α := MessageResult) (endpoint_receiveMessage _ _ _ _ _ _ _ _) ?_
    unfold receiveMessage
    simp [invalid]

/-- RFC 9112 section 6.3 item 6: a short body is recorded and closes. -/
theorem run_short_body : endpoint (.shortBody 5 3 true) = (true, true) := rfl

end HttpSemantics.Satisfiable

end

section

/-! # The do-nothing endpoint does not meet the contract

`HttpSemantics.Satisfiable.satisfiable` proves `Obligations (impl role)` for an
endpoint that does the work (the `run_*` theorems there are concrete calls
where it sends, forwards, parses and accepts). `silent role` keeps that
endpoint's helper operations and replaces every endpoint operation with doing
nothing: no output, no action, no flag set. Each theorem below is one RFC rule
that requires an action, refused for the silent endpoint. The obligations the
silent endpoint meets are prohibitions (MUST NOT) or rules on what an output
must be when there is one.
-/

namespace HttpSemantics.Properties

open HttpSemantics

/-- Every endpoint operation does nothing. -/
def silentEndpoint : (input : EndpointInput) → EndpointResult input
  | .generateFields _ _ => ([], [])
  | .generateSection _ _ _ _ => none
  | .generateList _ _ _ => none
  | .generateBws => []
  | .receiveBws _ => none
  | .receiveQuoted _ => none
  | .receiveElement _ _ => none
  | .applyRequest _ => false
  | .requestFieldLimit _ => none
  | .forwardFields _ _ _ _ _ _ _ _ => none
  | .sendConnectionOptions _ _ => ([], [])
  | .generateTrailers _ => []
  | .repeatedTrailerDefinition => (false, false)
  | .mergeTrailer _ _ _ => none
  | .translateFields _ _ _ _ => []
  | .deliverCookies _ => []
  | .forwardLength _ _ _ => none
  | .serverSupport => fun _ => false
  | .resourceAction _ _ _ => false
  | .proxyRetry _ _ _ _ => false
  | .sendMethodContent _ _ _ => none
  | .receiveConnectTarget _ => false
  | .sendRequestControl _ _ _ => none
  | .selectAuthority _ => none
  | .translateHost _ _ _ => []
  | .sendMessage _ _ _ _ => none
  | .sendInterim _ => none
  | .forwardInterim _ _ => false
  | .completeResponse _ => none
  | .receiveMessage _ _ _ _ _ _ _ _ => ⟨false, false, none⟩
  | .framingFailure _ _ => (false, false, none)
  | .answerRequest _ => false
  | .afterMessage _ _ => false
  | .shortBody _ _ _ => (false, false)

/-- The working implementation's helpers, with the silent endpoint. -/
noncomputable def silent (role : EndpointRole) : Implementation :=
  { Satisfiable.impl role with endpoint := silentEndpoint }

/-- RFC 9112 6.3 items 4 and 5: on a framing error a server closes after a
400. -/
theorem silent_framingErrors (role : EndpointRole) :
    ¬ ∀ r e, FramingFailure r e ((silent role).endpoint (.framingFailure r e)).1
      ((silent role).endpoint (.framingFailure r e)).2.1
      ((silent role).endpoint (.framingFailure r e)).2.2 := by
  intro h
  have := (h .server .invalidLength).1
  simp [silent, silentEndpoint] at this

/-- A request with both Content-Length and Transfer-Encoding. -/
def bothFraming : Http1FramingInput :=
  ⟨.request (ascii "POST"), .value 5, .codings [ascii "chunked"]⟩

/-- RFC 9112 6.1: the server closes after answering a request with both
Content-Length and Transfer-Encoding. -/
theorem silent_closeAfterAmbiguity (role : EndpointRole) :
    RequestMustClose bothFraming = true ∧
      (silent role).endpoint (.answerRequest bothFraming) = false :=
  ⟨by decide, rfl⟩

/-- RFC 9112 6.1: a recipient closes after an HTTP/1.0 message with
Transfer-Encoding. -/
theorem silent_closeAfterOldTransfer (role : EndpointRole) :
    OldTransferMustClose true bothFraming = true ∧
      (silent role).endpoint (.afterMessage true bothFraming) = false :=
  ⟨by decide, rfl⟩

/-- RFC 9112 6.3 item 6: a body cut short is recorded incomplete and the
connection closed. -/
theorem silent_incompleteBodies (role : EndpointRole) :
    ¬ ShortBody 5 2 true ((silent role).endpoint (.shortBody 5 2 true)).1
      ((silent role).endpoint (.shortBody 5 2 true)).2 := by
  intro h
  have := (h (by decide) rfl).1
  simp [silent, silentEndpoint] at this

/-- RFC 9110 9.1: a general-purpose server supports GET and HEAD. -/
theorem silent_serverMethods :
    ¬ ServerMethods .generalPurposeServer ((silent .generalPurposeServer).endpoint .serverSupport) := by
  intro h
  have := (h rfl).1
  simp [silent, silentEndpoint] at this

/-- RFC 9110 5.4: request fields larger than the server processes get a 4xx. -/
theorem silent_oversizedRequests (role : EndpointRole) :
    ¬ RequestFieldLimit true ((silent role).endpoint (.requestFieldLimit true)) := by
  intro h
  obtain ⟨n, hn, _⟩ := h rfl
  simp [silent, silentEndpoint] at hn

/-- RFC 9110 5.6.4: a recipient interprets a quoted-string. -/
theorem silent_quotedPairs (role : EndpointRole) :
    ¬ ((∃ meaning, Quoted (ascii "\"a\"") meaning) →
      ∃ meaning, (silent role).endpoint (.receiveQuoted (ascii "\"a\"")) = some meaning) := by
  intro h
  have hq : Quoted (ascii "\"a\"") (ascii "a") :=
    ⟨ascii "a", by decide +kernel, Examples.quoted_plain _ (by decide +kernel)⟩
  obtain ⟨_, hm⟩ := h ⟨_, hq⟩
  simp [silent, silentEndpoint] at hm

/-- RFC 9110 5.6.3: a recipient parses and removes bad whitespace. -/
theorem silent_receivedWhitespace (role : EndpointRole) :
    ¬ (match (silent role).endpoint (.receiveBws (ascii " ")) with
      | none => ows (ascii " ") = false
      | some meaning => ReceiveBws (ascii " ") meaning) := by
  simp only [silent, silentEndpoint]
  decide +kernel

/-- RFC 9110 9.3.6: a server rejects a CONNECT with an empty port. -/
theorem silent_connectTargets (role : EndpointRole) :
    ¬ ConnectTargetReceived (ascii "a:") ((silent role).endpoint (.receiveConnectTarget (ascii "a:"))) := by
  intro h
  have := h (by decide +kernel)
  simp [silent, silentEndpoint] at this

/-- RFC 9110 15.2: a proxy forwards an informational response it did not ask
for. -/
theorem silent_interimForwarding (role : EndpointRole) :
    ¬ ForwardInterim 100 false ((silent role).endpoint (.forwardInterim 100 false)) := by
  intro h
  have := h (by decide) rfl
  simp [silent, silentEndpoint] at this

/-- RFC 9110 15: a client parses the responses it receives. -/
theorem silent_responseOrder (role : EndpointRole) :
    ¬ ParseResponses [ascii "200"] ((silent role).endpoint (.completeResponse [ascii "200"])) := by
  intro h
  have := h.2 [200] (by decide +kernel) ⟨[], 200, rfl, rfl, by decide +kernel, by decide +kernel⟩
  simp [silent, silentEndpoint] at this

/-- RFC 9113 8.2.3, RFC 9114 4.2.1: split cookies are delivered joined. -/
theorem silent_cookies (role : EndpointRole) :
    ¬ CookiesDelivered [⟨ascii "cookie", ascii "a=1"⟩]
      ((silent role).endpoint (.deliverCookies [⟨ascii "cookie", ascii "a=1"⟩])) := by
  intro h
  have := h.1
  simp only [silent, silentEndpoint] at this
  revert this
  decide +kernel

/-- RFC 9113 8.3.1: the target authority is taken from :authority, or from
Host. -/
theorem silent_authoritySelection (role : EndpointRole) :
    (silent role).endpoint (.selectAuthority [⟨ascii "host", ascii "a"⟩]) ≠
      targetAuthority [⟨ascii "host", ascii "a"⟩] := by
  have : targetAuthority [⟨ascii "host", ascii "a"⟩] = some (ascii "a") := by decide +kernel
  rw [this]
  exact (Option.some_ne_none _).symm

/-- RFC 9113 8.3.1: an intermediary translating a request with :authority to
HTTP/1.1 generates Host from it when the request has none. -/
theorem silent_hostTranslation (role : EndpointRole) :
    ¬ HostFromAuthority .http1 [⟨ascii ":authority", ascii "a"⟩]
      ((silent role).endpoint (.translateHost .http1 [⟨ascii ":authority", ascii "a"⟩] false)) false := by
  intro h
  have := h rfl (ascii "a") (by decide +kernel) (by decide +kernel) (Or.inr (by decide +kernel))
  simp only [silent, silentEndpoint] at this
  revert this
  decide +kernel

/-- So the silent endpoint does not meet the contract, in any role. -/
theorem silent_refused (role : EndpointRole) : ¬ Obligations (silent role) :=
  fun h => silent_framingErrors role h.framingErrors

end HttpSemantics.Properties

end
