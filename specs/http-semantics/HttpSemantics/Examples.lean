import HttpSemantics.Authority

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
