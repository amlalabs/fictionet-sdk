import Http1ProtoSpec.Tail2

namespace Http1Spec

private theorem unfold_plain (fold : Bool) (ls : List Bytes)
    (h : ∀ l ∈ ls, startsWs l = false) : Unfold fold ls ls := by
  induction ls with
  | nil => exact Unfold.nil
  | cons l ls ih =>
    refine Unfold.line (conts := []) (ks := []) (h l (by simp)) rfl ?_
      (Or.inr rfl) rfl rfl (ih (fun l hl => h l (by simp [hl])))
    intro r hr
    exact h r (by simp [List.mem_of_head? hr])

private theorem plain_fields (fold : Bool) (fs : List Field)
    (hc : ∀ l ∈ exampleLines fs, bCR ∉ l)
    (hw : ∀ l ∈ exampleLines fs, startsWs l = false)
    (hf : ∀ f ∈ fs, RecvFieldLine strictChoices (f.name ++ str ": " ++ f.value) f) :
    RecvFieldSectionL strictChoices true fold (exampleLines fs)
      (exampleLines fs) (exampleLines fs) fs := by
  refine ⟨exampleLines fs, ?_, ?_, unfold_plain fold _ hw, ?_⟩
  · have identity : ∀ ls : List Bytes, (∀ l ∈ ls, bCR ∉ l) →
        Each2 (NormCR strictChoices) ls ls := by
      intro ls h
      induction ls with
      | nil => exact Each2.nil
      | cons l ls ih =>
        exact Each2.cons ⟨h l (by simp), rfl⟩ (ih (fun l hl => h l (by simp [hl])))
    exact identity _ hc
  · refine ⟨[], rfl, rfl, ?_, Or.inr rfl⟩
    intro r hr
    exact hw r (List.mem_of_head? hr)
  · induction fs with
    | nil => exact Each2.nil
    | cons f fs ih =>
      exact Each2.cons (hf f (by simp))
        (ih (fun l hl => hc l (by simp [exampleLines] at hl ⊢; exact Or.inr hl))
          (fun l hl => hw l (by simp [exampleLines] at hl ⊢; exact Or.inr hl))
          (fun f hf' => hf f (by simp [hf'])))

private theorem head_from_lines (server : Bool) (start : Bytes) (ls : List Bytes) (body : Bytes)
    (hs : start ≠ []) (hlf : bLF ∉ start)
    (hl : ∀ l ∈ ls, l ≠ [] ∧ bLF ∉ l) :
    HeadSplit strictChoices server (start ++ CRLF ++ joinLines ls ++ CRLF ++ body)
      start ls body := by
  refine ⟨⟨[], 0, CRLF, joinLines ls, CRLF, rfl, rfl, Nat.zero_le _,
    by simp, fun h => False.elim (hs h), hlf, Or.inl rfl, ?_, Or.inl rfl⟩, hs⟩
  induction ls with
  | nil => exact Lines.nil
  | cons l ls ih =>
    exact Lines.cons (hl l (by simp)).1 (hl l (by simp)).2 (Or.inl rfl)
      (ih (fun l hl' => hl l (by simp [hl'])))

/-- `head_from_lines` for octets written out whole: the octets equal the
split form, which evaluation checks. -/
private theorem head_from_lines_of_eq (server : Bool) (start : Bytes) (ls : List Bytes)
    (body raw : Bytes) (hs : start ≠ []) (hlf : bLF ∉ start)
    (hl : ∀ l ∈ ls, l ≠ [] ∧ bLF ∉ l)
    (hraw : start ++ CRLF ++ joinLines ls ++ CRLF ++ body = raw) :
    HeadSplit strictChoices server raw start ls body :=
  hraw ▸ head_from_lines server start ls body hs hlf hl

private def helloRequest : Request :=
  ⟨str "GET", .origin (str "/hello.txt") none, http11,
    [⟨str "User-Agent", str "curl/7.64.1"⟩, ⟨str "Host", str "www.example.com"⟩,
     ⟨str "Accept-Language", str "en, mi"⟩], [], [], [], some (str "www.example.com")⟩

private def helloResponse : Response :=
  ⟨http11, 200, str "OK",
    [⟨str "Date", str "Mon, 27 Jul 2009 12:28:53 GMT"⟩,
     ⟨str "Server", str "Apache"⟩,
     ⟨str "Last-Modified", str "Wed, 22 Jul 2009 19:15:56 GMT"⟩,
     ⟨str "ETag", str "\"34aa387-d-1568eb00\""⟩,
     ⟨str "Accept-Ranges", str "bytes"⟩, ⟨str "Content-Length", str "51"⟩,
     ⟨str "Vary", str "Accept-Encoding"⟩, ⟨str "Content-Type", str "text/plain"⟩],
    str "Hello World! My content includes a trailing CRLF.\r\n", some [], []⟩

private theorem hello_request_fields :
    RecvFieldSectionL strictChoices true false (exampleLines helloRequest.headers)
      (exampleLines helloRequest.headers) (exampleLines helloRequest.headers) helloRequest.headers := by
  apply plain_fields <;> try decide
  intro f hf
  simp only [helloRequest, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  all_goals
    apply plain_field
    · exact token_of _ (by decide) (by decide)
    · first
      | apply visible_value; decide
      | apply spaced_value <;> decide
    · decide
    · decide
    · decide

private theorem hello_response_fields :
    RecvFieldSectionL strictChoices true true (exampleLines helloResponse.headers)
      (exampleLines helloResponse.headers) (exampleLines helloResponse.headers) helloResponse.headers := by
  apply plain_fields <;> try decide
  intro f hf
  simp only [helloResponse, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    apply plain_field
    · exact token_of _ (by decide) (by decide)
    · first
      | apply visible_value; decide
      | apply spaced_value <;> decide
    · decide
    · decide
    · decide

/-- RFC 9110 3.9: decode the literal request octets, including all fields. -/
example : RecvRequest bigLimits strictChoices
    (str "GET /hello.txt HTTP/1.1\r\nUser-Agent: curl/7.64.1\r\nHost: www.example.com\r\nAccept-Language: en, mi\r\n\r\n")
    .open helloRequest [] (closeRequired strictChoices http11 helloRequest.headers) := by
  refine ⟨str "GET /hello.txt HTTP/1.1", exampleLines helloRequest.headers, [],
    ⟨str "GET", .origin (str "/hello.txt") none, http11⟩, .none, 0,
    ?_, ?_,
    ⟨_, _, hello_request_fields, ?_⟩, rfl, rfl, rfl, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_, ReadBody.none, rfl, by decide, ?_, Iff.rfl⟩
  · apply head_from_lines true (str "GET /hello.txt HTTP/1.1")
      (exampleLines helloRequest.headers) [] <;> decide
  · refine ⟨⟨token_of _ (by decide) (by decide), ⟨?_, by simp⟩,
      ⟨by decide, by decide⟩, by dsimp [Target.fitsMethod]; decide⟩,
      Or.inl ⟨_, ⟨by decide, rfl⟩, rfl⟩⟩
    exact ⟨1, by decide, plain_path [str "hello.txt"] (by decide)⟩
  · dsimp [FieldLinesWithin]; decide
  · refine ⟨fun _ => by decide, by decide, ?_⟩
    intro v hv
    have h : valuesOf helloRequest.headers (str "Host") = [str "www.example.com"] := by decide
    rw [h] at hv
    have heq : v = str "www.example.com" := by simpa using hv
    subst v
    exact ⟨str "www.example.com", [], rfl, named_host _ (by decide), Or.inl rfl⟩
  · intro h p hp; cases hp
  · intro u hu; cases hu
  · refine ⟨.absent, ?_, rfl⟩
    show ContentLength strictChoices helloRequest.headers .absent
    simp only [ContentLength, show combinedValue helloRequest.headers (str "Content-Length") = none by decide]
  · intro others h; cases h

/-- RFC 9110 3.9: decode the complete response octets and consume exactly
the declared content, including its trailing CRLF. -/
example : RecvResponse strictChoices (str "GET")
    (str "HTTP/1.1 200 OK\r\nDate: Mon, 27 Jul 2009 12:28:53 GMT\r\nServer: Apache\r\nLast-Modified: Wed, 22 Jul 2009 19:15:56 GMT\r\nETag: \"34aa387-d-1568eb00\"\r\nAccept-Ranges: bytes\r\nContent-Length: 51\r\nVary: Accept-Encoding\r\nContent-Type: text/plain\r\n\r\nHello World! My content includes a trailing CRLF.\r\n")
    .open helloResponse (.next []) := by
  refine ⟨str "HTTP/1.1 200 OK", exampleLines helloResponse.headers, helloResponse.content,
    ⟨http11, 200, str "OK"⟩, .length 51, some [],
    ?_, ?_, ?_,
    rfl, rfl, rfl, ?_, ⟨0, ?_⟩, rfl, ?_⟩
  · apply head_from_lines_of_eq false (str "HTTP/1.1 200 OK")
      (exampleLines helloResponse.headers) helloResponse.content <;> decide +kernel
  · exact ⟨⟨⟨by decide, by decide⟩, by decide,
      Or.inr (repMin1_oneOf _ (str "OK") (by decide) (by decide))⟩,
      Or.inl ⟨_, ⟨by decide, rfl⟩, rfl⟩⟩
  · rcases hello_response_fields with ⟨norms, hn, hd, hu, hf⟩
    exact ⟨norms, _, _, hn, hd, hu, hf⟩
  · refine ⟨.value 51, ?_, rfl⟩
    show ContentLength strictChoices helloResponse.headers (.value 51)
    simp only [ContentLength, show combinedValue helloResponse.headers (str "Content-Length") =
      some (str "51") by decide]
    exact Or.inl ⟨repMin1_oneOf isDigit (str "51") (by decide) (by decide), rfl⟩
  · exact ReadBody.length (body := helloResponse.content) (rest := []) (by decide)
  · refine ⟨fun _ => rfl, ?_⟩
    intro h
    exact False.elim (h ⟨⟨by rintro ⟨v, opts, hv, _, _⟩; contradiction,
      Or.inl rfl⟩, by decide⟩)

/-- RFC 9110 6.6.1: the literal Date line is received without its leading SP. -/
example : RecvFieldLine strictChoices (str "Date: Tue, 15 Nov 1994 08:12:31 GMT")
    ⟨str "Date", str "Tue, 15 Nov 1994 08:12:31 GMT"⟩ := by
  apply plain_field ⟨str "Date", str "Tue, 15 Nov 1994 08:12:31 GMT"⟩
  · exact token_of _ (by decide) (by decide)
  · apply spaced_value <;> decide
  all_goals decide

/-- RFC 9110 9.3.2: HEAD framing ignores even a nonzero Content-Length. -/
example : Framing strictChoices
    ⟨false, str "HEAD", 200, [⟨str "Content-Length", str "51"⟩]⟩ (.ok .none) := by
  simp [Framing, isInformational, isSuccessful, str, chr]

/-- RFC 9110 9.3.6: CONNECT port errors require an error response;
400 is the existing recommended answer. -/
example : ErrorStatusOk .connectPort 400 ∧ ¬ ErrorStatusOk .connectPort 200 ∧
    RecommendedAnswer .connectPort 400 true := by
  dsimp [ErrorStatusOk, RecommendedAnswer]
  decide

private def upgradeRequiredResponse : Response :=
  ⟨http11, 426, str "Upgrade Required",
    [⟨str "Upgrade", str "HTTP/3.0"⟩, ⟨str "Connection", str "Upgrade"⟩,
     ⟨str "Content-Length", str "53"⟩, ⟨str "Content-Type", str "text/plain"⟩],
    str "This service requires use of the HTTP/3.0 protocol.\r\n", some [], []⟩

private theorem upgrade_required_fields :
    RecvFieldSectionL strictChoices true true (exampleLines upgradeRequiredResponse.headers)
      (exampleLines upgradeRequiredResponse.headers) (exampleLines upgradeRequiredResponse.headers)
      upgradeRequiredResponse.headers := by
  apply plain_fields <;> try decide
  intro f hf
  simp only [upgradeRequiredResponse, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  all_goals
    apply plain_field
    · exact token_of _ (by decide) (by decide)
    · apply visible_value; decide
    · decide
    · decide
    · decide

private theorem recipient_without_comma {p : Lang} {raw : Bytes} {es : List Bytes}
    (hc : bComma ∉ raw) (hn : raw ≠ []) (h : RecipientList p raw es) : es = [raw] := by
  rcases h with ⟨x, rest, e, tail, heq, he, ht, hopt⟩
  cases ht with
  | cons hw1 hw2 helem htail =>
    exact False.elim (hc (by rw [heq]; simp))
  | nil =>
    simp only [List.append_nil] at heq
    subst raw
    rcases he with ⟨rfl, _⟩ | ⟨_, _, rfl⟩
    · exact False.elim (hn rfl)
    · exact hopt

/-- RFC 9110 15.5.22: decode the literal 426 response, preserving the
required Upgrade, its Connection option and exactly 53 content octets. -/
example : RecvResponse strictChoices (str "GET")
    (str "HTTP/1.1 426 Upgrade Required\r\nUpgrade: HTTP/3.0\r\nConnection: Upgrade\r\nContent-Length: 53\r\nContent-Type: text/plain\r\n\r\nThis service requires use of the HTTP/3.0 protocol.\r\n")
    .open upgradeRequiredResponse (.next []) := by
  refine ⟨str "HTTP/1.1 426 Upgrade Required", exampleLines upgradeRequiredResponse.headers,
    upgradeRequiredResponse.content, ⟨http11, 426, str "Upgrade Required"⟩, .length 53, some [],
    ?_, ?_, ?_, rfl, rfl, rfl, ?_, ⟨0, ?_⟩, rfl, ?_⟩
  · apply head_from_lines_of_eq false (str "HTTP/1.1 426 Upgrade Required")
      (exampleLines upgradeRequiredResponse.headers) upgradeRequiredResponse.content <;> decide +kernel
  · exact ⟨⟨⟨by decide, by decide⟩, by decide,
      Or.inr (repMin1_oneOf _ (str "Upgrade Required") (by decide) (by decide))⟩,
      Or.inl ⟨_, ⟨by decide, rfl⟩, rfl⟩⟩
  · rcases upgrade_required_fields with ⟨norms, hn, hd, hu, hf⟩
    exact ⟨norms, _, _, hn, hd, hu, hf⟩
  · refine ⟨.value 53, ?_, rfl⟩
    show ContentLength strictChoices upgradeRequiredResponse.headers (.value 53)
    simp only [ContentLength, show combinedValue upgradeRequiredResponse.headers
      (str "Content-Length") = some (str "53") by decide]
    exact Or.inl ⟨repMin1_oneOf isDigit (str "53") (by decide) (by decide), rfl⟩
  · exact ReadBody.length (body := upgradeRequiredResponse.content) (rest := []) (by decide)
  · refine ⟨fun _ => rfl, ?_⟩
    intro h
    exfalso
    apply h
    refine ⟨⟨?_, Or.inl rfl⟩, by decide⟩
    rintro ⟨v, opts, hv, hp, o, ho, hci⟩
    have hv' : v = str "Upgrade" := by simpa [upgradeRequiredResponse, combinedValue,
      valuesOf, ciEq, lowerBytes, str, lowerByte, bComma, chr] using hv.symm
    subst v
    have optsEq := recipient_without_comma (by decide) (by decide) hp
    subst opts
    simp only [List.mem_singleton] at ho
    subst o
    contradiction

/-- RFC 9110 15.5.22 and 7.8: the advertised protocol parses as HTTP
version 3.0 and is marked connection-specific. -/
example : upgradeList upgradeRequiredResponse.headers [str "HTTP/3.0"] ∧
    hasConnectionOption upgradeRequiredResponse.headers (str "Upgrade") := by
  constructor
  · refine ⟨str "HTTP/3.0", by decide, recipient_single (by decide) ?_⟩
    exact ⟨str "HTTP", str "/3.0", rfl, token_of _ (by decide) (by decide),
      Or.inr ⟨[bSlash], str "3.0", rfl, rfl, token_of _ (by decide) (by decide)⟩⟩
  · exact ⟨str "Upgrade", [str "Upgrade"], by decide,
      recipient_single (by decide) (token_of _ (by decide) (by decide)),
      str "Upgrade", by simp, by decide⟩

private theorem example_host_ok (h : Bytes) (hh : hostValue h) :
    HostOk http11 [⟨str "Host", h⟩] := by
  refine ⟨fun _ => ?_, ?_, ?_⟩
  · simp [countOf, valuesOf, ciEq, lowerBytes, str, chr, lowerByte]
  · simp [countOf, valuesOf, ciEq, lowerBytes, str, chr, lowerByte]
  case refine_3 =>
    intro v hv
    have heq : v = h := by simpa [valuesOf, ciEq, lowerBytes, str, chr, lowerByte] using hv
    subst v
    exact hh

/-- RFC 9112 3.2.1: the Host line accompanying GET /where?q=now. -/
example : HostOk http11 [⟨str "Host", str "www.example.org"⟩] ∧
    RecvFieldLine strictChoices (str "Host: www.example.org")
      ⟨str "Host", str "www.example.org"⟩ := by
  constructor
  · exact example_host_ok _
      ⟨str "www.example.org", [], rfl, named_host _ (by decide), Or.inl rfl⟩
  · apply plain_field ⟨str "Host", str "www.example.org"⟩
    · exact token_of _ (by decide) (by decide)
    · exact visible_value _ (by decide)
    all_goals decide

/-- RFC 9112 3.2.3: the Host line accompanying CONNECT www.example.com:80. -/
example : HostOk http11 [⟨str "Host", str "www.example.com"⟩] ∧
    RecvFieldLine strictChoices (str "Host: www.example.com")
      ⟨str "Host", str "www.example.com"⟩ := by
  constructor
  · exact example_host_ok _
      ⟨str "www.example.com", [], rfl, named_host _ (by decide), Or.inl rfl⟩
  · apply plain_field ⟨str "Host", str "www.example.com"⟩
    · exact token_of _ (by decide) (by decide)
    · exact visible_value _ (by decide)
    all_goals decide

/-- RFC 9110 9.3.6: the explicit destination port and the unported Host. -/
example :
    let r : RequestLine :=
      ⟨str "CONNECT", .authority (str "server.example.com") (str "80"), http11⟩
    r.Valid ∧ connectPortValid (str "80") ∧
      r.render ++ CRLF ++ str "Host: server.example.com" =
        str "CONNECT server.example.com:80 HTTP/1.1\r\nHost: server.example.com" ∧
      HostOk http11 [⟨str "Host", str "server.example.com"⟩] ∧
      RecvFieldLine strictChoices (str "Host: server.example.com")
        ⟨str "Host", str "server.example.com"⟩ := by
  refine ⟨⟨token_of _ (by decide) (by decide),
    ⟨named_host _ (by decide), star_oneOf _ _ (by decide)⟩,
    ⟨by decide, by decide⟩, rfl⟩, by dsimp [connectPortValid]; decide, by decide,
    example_host_ok _
      ⟨str "server.example.com", [], rfl, named_host _ (by decide), Or.inl rfl⟩, ?_⟩
  apply plain_field ⟨str "Host", str "server.example.com"⟩
  · exact token_of _ (by decide) (by decide)
  · exact visible_value _ (by decide)
  all_goals decide

/-- RFC 9110 9.3.6: the secured destination's explicit port and Host. -/
example :
    let r : RequestLine :=
      ⟨str "CONNECT", .authority (str "server.example.com") (str "443"), http11⟩
    r.Valid ∧ connectPortValid (str "443") ∧
      r.render ++ CRLF ++ str "Host: server.example.com:443" =
        str "CONNECT server.example.com:443 HTTP/1.1\r\nHost: server.example.com:443" ∧
      HostOk http11 [⟨str "Host", str "server.example.com:443"⟩] ∧
      RecvFieldLine strictChoices (str "Host: server.example.com:443")
        ⟨str "Host", str "server.example.com:443"⟩ ∧
      RecvFieldLine strictChoices (str "Proxy-Authorization: basic aGVsbG86d29ybGQ=")
        ⟨str "Proxy-Authorization", str "basic aGVsbG86d29ybGQ="⟩ := by
  refine ⟨⟨token_of _ (by decide) (by decide),
    ⟨named_host _ (by decide), star_oneOf _ _ (by decide)⟩,
    ⟨by decide, by decide⟩, rfl⟩, by dsimp [connectPortValid]; decide, by decide,
    example_host_ok _ ⟨str "server.example.com", str ":443", rfl,
      named_host _ (by decide), Or.inr ⟨str ":", str "443", rfl, rfl,
        star_oneOf _ _ (by decide)⟩⟩, ?_, ?_⟩
  · apply plain_field ⟨str "Host", str "server.example.com:443"⟩
    · exact token_of _ (by decide) (by decide)
    · exact visible_value _ (by decide)
    all_goals decide
  · apply plain_field ⟨str "Proxy-Authorization", str "basic aGVsbG86d29ybGQ="⟩
    · exact token_of _ (by decide) (by decide)
    · apply spaced_value <;> decide
    all_goals decide

private def hostRoutingRequest : Request :=
  ⟨str "GET", .origin (str "/pub/WWW/") none, http11,
    [⟨str "Host", str "www.example.org"⟩], [], [], [], some (str "www.example.org")⟩

/-- RFC 9110 7.2: receive the example request with its routing Host. -/
example : HostOk http11 hostRoutingRequest.headers ∧
    RecvRequest bigLimits strictChoices
      (str "GET /pub/WWW/ HTTP/1.1\r\nHost: www.example.org\r\n\r\n")
      .open hostRoutingRequest []
      (closeRequired strictChoices http11 hostRoutingRequest.headers) := by
  have hh : HostOk http11 hostRoutingRequest.headers := example_host_ok _
    ⟨str "www.example.org", [], rfl, named_host _ (by decide), Or.inl rfl⟩
  refine ⟨hh, str "GET /pub/WWW/ HTTP/1.1", exampleLines hostRoutingRequest.headers, [],
    ⟨str "GET", .origin (str "/pub/WWW/") none, http11⟩, .none, 0,
    ?_, ?_, ⟨exampleLines hostRoutingRequest.headers,
      exampleLines hostRoutingRequest.headers, ?_, ?_⟩, rfl, rfl, rfl, by decide,
    by decide, by decide, hh, ?_, ?_, ?_, ReadBody.none, rfl, by decide, ?_, Iff.rfl⟩
  · apply head_from_lines true (str "GET /pub/WWW/ HTTP/1.1")
      (exampleLines hostRoutingRequest.headers) [] <;> decide
  · refine ⟨⟨token_of _ (by decide) (by decide), ⟨?_, by simp⟩,
      ⟨by decide, by decide⟩, by dsimp [Target.fitsMethod]; decide⟩,
      Or.inl ⟨_, ⟨by decide, rfl⟩, rfl⟩⟩
    exact ⟨3, by decide, plain_path [str "pub", str "WWW", []] (by decide)⟩
  · apply plain_fields <;> try decide
    intro f hf
    have heq : f = ⟨str "Host", str "www.example.org"⟩ := by simpa [hostRoutingRequest] using hf
    subst f
    apply plain_field
    · exact token_of _ (by decide) (by decide)
    · exact visible_value _ (by decide)
    all_goals decide
  · dsimp [FieldLinesWithin]; decide
  · intro h p hp; cases hp
  · intro u hu; cases hu
  · refine ⟨.absent, ?_, rfl⟩
    show ContentLength strictChoices hostRoutingRequest.headers .absent
    simp only [ContentLength, show combinedValue hostRoutingRequest.headers
      (str "Content-Length") = none by decide]
  · intro others h; cases h

private def hostRoutingContext : ClientSendCtx :=
  { peerIs11 := true
    toProxy := false
    targetUri := ⟨str "http", some ⟨none, str "www.example.org", none⟩,
      str "/pub/WWW/", none⟩
    serverWide := false
    otherDefaultPort := fun _ => none
    listBased := fun _ => false
    trailerAllowed := fun _ => false
    persistent := true
    connectionSpecific := fun _ => false
    endToEnd := fun _ => false
    waitsFor100 := false
    ownLimits := bigLimits }

/-- RFC 9110 7.2: generate the example request for its stated target URI. -/
example : RequestSendOk hostRoutingContext hostRoutingRequest
    (str "GET /pub/WWW/ HTTP/1.1\r\nHost: www.example.org\r\n\r\n") := by
  have hp : absolutePath (str "/pub/WWW/") :=
    ⟨3, by decide, plain_path [str "pub", str "WWW", []] (by decide)⟩
  have hh : hostValue (str "www.example.org") :=
    ⟨str "www.example.org", [], rfl, named_host _ (by decide), Or.inl rfl⟩
  refine ⟨[str "Host: www.example.org"], [], by decide,
    ⟨token_of _ (by decide) (by decide), ⟨hp, by simp⟩,
      ⟨by decide, by decide⟩, by change str "GET" ≠ str "CONNECT"; decide⟩,
    Or.inl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨str "h", str "ttp", rfl, ⟨chr 'h', rfl, by decide⟩,
      star_oneOf _ _ (by decide)⟩,
      ⟨example_authority, ⟨3, plain_path [str "pub", str "WWW", []] (by decide)⟩⟩,
      by intro q h; cases h⟩
  · exact fun _ => ⟨_, rfl, by decide⟩
  · exact Each2.cons ⟨[bSP], [], by decide, token_of _ (by decide) (by decide),
      star_oneOf _ _ (by decide), visible_value _ (by decide), ⟨0, rfl⟩⟩ Each2.nil
  · simpa [KnownFieldsGrammar, hostRoutingRequest, countOf, valuesOf,
      ciEq, lowerBytes, str, chr, lowerByte] using hh
  · simp [hostRoutingRequest, hostRoutingContext, NoForbiddenRepeats, valuesOf,
      countOf, combinedValue, SendBody, ConnectionOptionsOk, connectionSpecificKnown,
      endToEndKnown, forAllRecipients, forNextRecipient, hasExpect100, hasConnectionOption, ciEq,
      lowerBytes, str, chr, lowerByte, AbsUri.hostInfo, Authority.withoutUserinfo, Authority.render, SectionWithin,
      bigLimits, joinLines, CRLF]


end Http1Spec
