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


end HttpSemantics.Examples

end
