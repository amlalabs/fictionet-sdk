import Http1ProtoSpec.Tail1

namespace Http1Spec

/- RFC 9112 §5.1, verbatim:

   Messages are parsed using a generic algorithm, independent of the
   individual field names.  The contents within a given field line value
   are not parsed until a later stage of message interpretation (usually
   after the message's entire field section has been processed).

   No whitespace is allowed between the field name and colon.  In the
   past, differences in the handling of such whitespace have led to
   security vulnerabilities in request routing and response handling.  A
   server MUST reject, with a response status code of 400 (Bad Request),
   any received request message that contains whitespace between a
   header field name and colon.  A proxy MUST remove any such whitespace
   from a response message before forwarding the message downstream.

   A field line value might be preceded and/or followed by optional
   whitespace (OWS); a single SP preceding the field line value is
   preferred for consistent readability by humans.  The field line value
   does not include that leading or trailing whitespace: OWS occurring
   before the first non-whitespace octet of the field line value, or
   after the last non-whitespace octet of the field line value, is
   excluded by parsers when extracting the field line value from a field
   line.
-/

/- RFC 9112 §6.3, verbatim:

   Since there is no way to distinguish a successfully completed, close-
   delimited response message from a partially received message
   interrupted by network failure, a server SHOULD generate encoding or
   length-delimited messages whenever possible.  The close-delimiting
   feature exists primarily for backwards compatibility with HTTP/1.0.
-/

/- RFC 9112 §9.6, verbatim:

   The "close" connection option is defined as a signal that the sender
   will close this connection after completion of the response.  A
   sender SHOULD send a Connection header field (Section 7.6.1 of
   [HTTP]) containing the "close" connection option when it intends to
   close a connection.  For example,
-/

/- RFC 9110 §5.6.3, verbatim:

   The OWS rule is used where zero or more linear whitespace octets
   might appear.  For protocol elements where optional whitespace is
   preferred to improve readability, a sender SHOULD generate the
   optional whitespace as a single SP; otherwise, a sender SHOULD NOT
   generate optional whitespace except as needed to overwrite invalid or
   unwanted protocol elements during in-place message filtering.

   The RWS rule is used when at least one linear whitespace octet is
   required to separate field tokens.  A sender SHOULD generate RWS as a
   single SP.

   OWS and RWS have the same semantics as a single SP.  Any content
   known to be defined as OWS or RWS MAY be replaced with a single SP
   before interpreting it or forwarding the message downstream.

   The BWS rule is used where the grammar allows optional whitespace
   only for historical reasons.  A sender MUST NOT generate BWS in
   messages.  A recipient MUST parse for such bad whitespace and remove
   it before interpreting the protocol element.

   BWS has no semantics.  Any content known to be defined as BWS MAY be
   removed before interpreting it or forwarding the message downstream.
-/

/- RFC 9110 §5.6.4, verbatim:

   A sender SHOULD NOT generate a quoted-pair in a quoted-string except
   where necessary to quote DQUOTE and backslash octets occurring within
   that string.  A sender SHOULD NOT generate a quoted-pair in a comment
   except where necessary to quote parentheses ["(" and ")"] and
   backslash octets occurring within that comment.
-/

/- RFC 9110 §6.6.1, verbatim:

   A sender that generates a Date header field SHOULD generate its field
   value as the best available approximation of the date and time of
   message generation.  In theory, the date ought to represent the
   moment just before generating the message content.  In practice, a
   sender can generate the date value at any time during message
   origination.
-/

/- RFC 9110 §9.3.2, verbatim:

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
-/

/- RFC 9110 §10.1.1, verbatim:

   Requirements for servers:

   *  A server that receives a 100-continue expectation in an HTTP/1.0
      request MUST ignore that expectation.

   *  A server MAY omit sending a 100 (Continue) response if it has
      already received some or all of the content for the corresponding
      request, or if the framing indicates that there is no content.

   *  A server that sends a 100 (Continue) response MUST ultimately send
      a final status code, once it receives and processes the request
      content, unless the connection is closed prematurely.

   *  A server that responds with a final status code before reading the
      entire request content SHOULD indicate whether it intends to close
      the connection (e.g., see Section 9.6 of [HTTP/1.1]) or continue
      reading the request content.
-/

/- RFC 9110 §15.5, verbatim:

   The 4xx (Client Error) class of status code indicates that the client
   seems to have erred.  Except when responding to a HEAD request, the
   server SHOULD send a representation containing an explanation of the
   error situation, and whether it is a temporary or permanent
   condition.  These status codes are applicable to any request method.
   User agents SHOULD display any included representation to the user.
-/

/- RFC 9110 §15.5.14, verbatim:

   If the condition is temporary, the server SHOULD generate a
   Retry-After header field to indicate that it is temporary and after
   what time the client MAY try again.
-/

/- RFC 9110 §15.6.6, verbatim:

   The 505 (HTTP Version Not Supported) status code indicates that the
   server does not support, or refuses to support, the major version of
   HTTP that was used in the request message.  The server is indicating
   that it is unable or unwilling to complete the request using the same
   major version as the client, as described in Section 2.5, other than
   with this error message.  The server SHOULD generate a representation
   for the 505 response that describes why that version is not supported
   and what other protocols are supported by that server.
-/

/-- The SHOULD-level response: `ResponseSendOk` with every field line written
as `FieldLineSpare` (RFC 9112 5.1; RFC 9110 5.6.3), and
* RFC 9110 6.6.1: "A sender that generates a Date header field SHOULD generate
  its field value as the best available approximation of the date and time of
  message generation": the clock's reading.
* RFC 9110 10.1.1: "A server that responds with a final status code before
  reading the entire request content SHOULD indicate whether it intends to close
  the connection (e.g., see Section 9.6 of [HTTP/1.1]) or continue reading the
  request content": it sends "close" exactly when it closes.
* RFC 9112 9.6: "A sender SHOULD send a Connection header field (Section 7.6.1
  of [HTTP]) containing the "close" connection option when it intends to close
  a connection": every final response the server closes after says "close".
* RFC 9110 5.6.3, 5.6.4: known field values without whitespace or quoted-pairs
  they could do without (`SpareFields`).
* RFC 9112 6.3: "a server SHOULD generate encoding or length-delimited messages
  whenever possible." A response with a body is delimited by a final chunked
  coding or by Content-Length. A length is possible when the content's length
  is known (`lengthKnown`); chunked is possible when the request and the
  response are HTTP/1.1 (6.1). Only when neither is does the response end by
  closing, and one that has Transfer-Encoding always ends in chunked.
* RFC 9110 9.3.2: "The server SHOULD send the same header fields in response
  to a HEAD request as it would have sent if the request method had been GET.
  However, a server MAY omit header fields for which a value is determined
  only while generating the content" (`fieldsAsGet`).
* RFC 9110 15.5 (and 15.6 in the same words for 5xx): "Except when responding
  to a HEAD request, the server SHOULD send a representation containing an
  explanation of the error situation, and whether it is a temporary or
  permanent condition" (`explainsError`), judged on the content the server
  generates; for a body that runs to the close, the content it writes before
  closing. RFC 9110 15.6.6: "The server SHOULD
  generate a representation for the 505 response that describes why that
  version is not supported and what other protocols are supported by that
  server" (`explainsError` too).
* RFC 9110 15.5.14: "If the condition is temporary, the server SHOULD generate
  a Retry-After header field to indicate that it is temporary and after what
  time the client MAY try again" (`conditionTemporary`). -/
def ResponseSendRecommended (ctx : ServerSendCtx) (resp : Response) (bytes : Bytes)
    (closes : Bool) : Prop :=
  let fs := resp.headers
  let te := combinedValue fs (str "Transfer-Encoding")
  let noBody := ctx.method = str "HEAD" ∨ isInformational resp.status = true ∨
    resp.status = 204 ∨ resp.status = 304
  let connect2xx := ctx.method = str "CONNECT" ∧ isSuccessful resp.status = true
  ResponseSendWith FieldLineSpare ctx resp bytes closes ∧
  (∀ now, ctx.clockNow = some now → ∀ v ∈ valuesOf fs (str "Date"),
    v = now.renderImf) ∧
  (ctx.beforeContentRead = true → isInformational resp.status = false →
    closes = true → hasConnectionOption fs (str "close")) ∧
  (closes = true → isInformational resp.status = false →
    hasConnectionOption fs (str "close")) ∧
  SpareFields (fs ++ resp.trailers) ∧
  (¬ noBody ∧ ¬ connect2xx →
    (∀ tv tcs, te = some tv → SenderTransferEncoding tv tcs → chunkedFinal tcs = true) ∧
    (te = none ∧ countOf fs (str "Content-Length") = 0 →
      ctx.lengthKnown = false ∧
      (ctx.requestVersion.atLeast11 = false ∨ resp.version.atLeast11 = false))) ∧
  (ctx.method = str "HEAD" → isInformational resp.status = false →
    ctx.fieldsAsGet (fs.map (·.name)) = true) ∧
  (isErrorStatus resp.status = true → ctx.method ≠ str "HEAD" →
    resp.content ≠ [] ∧ ctx.explainsError resp.content = true) ∧
  (resp.status = 413 → ctx.conditionTemporary = true →
    countOf fs (str "Retry-After") > 0)

/-- The SHOULD-level response meets the MUST-level rules. -/
theorem ResponseSendRecommended.ok {ctx : ServerSendCtx} {resp : Response} {bytes : Bytes}
    {closes : Bool} (h : ResponseSendRecommended ctx resp bytes closes) :
    ResponseSendOk ctx resp bytes closes :=
  h.1.mono fun _ _ => FieldLineSpare.fieldLine

/-! ## Checks that the definitions are not vacuous

A plain request, `GET / HTTP/1.1` with one Host line, decodes to the expected
request. -/

theorem rep_oneOf (p : Byte → Bool) : ∀ s : Bytes, s.all p = true → rep s.length (oneOf p) s
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact ⟨[x], xs, rfl, ⟨x, rfl, h.1⟩, rep_oneOf p xs h.2⟩

theorem star_oneOf (p : Byte → Bool) (s : Bytes) (h : s.all p = true) : star (oneOf p) s :=
  ⟨s.length, rep_oneOf p s h⟩

theorem repMin1_oneOf (p : Byte → Bool) (s : Bytes) (hne : s ≠ []) (h : s.all p = true) :
    repMin 1 (oneOf p) s := by
  refine ⟨s.length, ?_, rep_oneOf p s h⟩
  cases s with
  | nil => exact absurd rfl hne
  | cons _ _ => simp

theorem token_of (s : Bytes) (hne : s ≠ []) (h : s.all isTchar = true) : token s :=
  repMin1_oneOf isTchar s hne h

/-- A strict, conservative set of choices. -/
def strictChoices : Choices :=
  ⟨false, .reject, 1, 0, false, .reject, .reject, .reject, .reject, .reject, .reject, false, false,
    65536⟩

/-- RFC 9112 6.1: Transfer-Encoding = #transfer-coding, so the grammar has the
empty list. No request carries it (`RequestSendOk`: a request with
Transfer-Encoding ends in chunked, RFC 9112 6.3), and a server answers one
with 400 (6.3 item 4). -/
theorem empty_transfer_encoding_sender : SenderTransferEncoding [] [] :=
  ⟨[], Or.inl ⟨rfl, rfl⟩, Each2.nil⟩


/-- RFC 9110 9.3.6: a successful CONNECT with no HTTP content still tunnels. -/
theorem connect_no_content_tunnels :
    Framing strictChoices ⟨false, str "CONNECT", 204, []⟩ (.ok .tunnel) := by
  simp [Framing, isInformational, isSuccessful, str, chr]


def bigLimits : Limits := ⟨8000, 65536, 64, 65536, 8192, 65536, 8074⟩

def exInput : Bytes := str "GET / HTTP/1.1\r\nHost: a\r\n\r\n"

def exRequest : Request :=
  ⟨str "GET", .origin (str "/") none, http11, [⟨str "Host", str "a"⟩], [], [], [], some (str "a")⟩

theorem ex_requestLine_valid : (RequestLine.mk (str "GET") (.origin (str "/") none) http11).Valid := by
  refine ⟨token_of _ (by decide) (by decide), ⟨?_, ?_⟩, ⟨by decide, by decide⟩, ?_⟩
  · refine ⟨1, Nat.le_refl _, ?_⟩
    exact ⟨str "/", [], rfl, ⟨[bSlash], [], rfl, rfl, ⟨0, rfl⟩⟩, rfl⟩
  · intro x hx; cases hx
  · show str "GET" ≠ str "CONNECT"; decide

theorem ex_fieldValue : fieldValue (str "a") :=
  ⟨1, str "a", [], rfl, ⟨str "a", [], rfl, ⟨chr 'a', rfl, by decide⟩, Or.inl rfl⟩, rfl⟩

theorem ex_hostValue : hostValue (str "a") :=
  ⟨str "a", [], rfl, Or.inr (Or.inr (Or.inl
    ⟨1, str "a", [], rfl, Or.inl ⟨chr 'a', rfl, by decide⟩, rfl⟩)), Or.inl rfl⟩

theorem ex_recv :
    RecvRequest bigLimits strictChoices exInput .open exRequest []
      (closeRequired strictChoices http11 exRequest.headers) := by
  refine ⟨str "GET / HTTP/1.1", [str "Host: a"], [], ⟨str "GET", .origin (str "/") none, http11⟩,
    .none, 0, ?head, ?rline, ?fields, rfl, rfl, rfl, by decide, by decide, by decide, ?host, ?conn,
    ?abs, ?fr,
    ReadBody.none, rfl, by decide, ?trailerLimits, Iff.rfl⟩
  case trailerLimits => intro others h; cases h
  case head =>
    refine ⟨⟨[], 0, CRLF, str "Host: a\r\n", CRLF, by decide, rfl, by decide,
      by simp, fun h => absurd h (by decide), by decide, Or.inl rfl, ?_, Or.inl rfl⟩, by decide⟩
    exact Lines.cons (l := str "Host: a") (t := CRLF) (rest := []) (by decide) (by decide)
      (Or.inl rfl) Lines.nil
  case rline => exact ⟨ex_requestLine_valid, Or.inl ⟨_, ⟨by decide, rfl⟩, rfl⟩⟩
  case fields =>
    refine ⟨[str "Host: a"], [str "Host: a"], ⟨[str "Host: a"],
      Each2.cons ⟨by decide, rfl⟩ Each2.nil,
      ⟨[], rfl, rfl, fun r hr => by simp at hr; subst hr; decide, Or.inr rfl⟩, ?_, ?_⟩, ?_⟩
    · exact Unfold.line (conts := []) (rest := []) (ks := []) (by decide) rfl (by simp)
        (Or.inr rfl) rfl rfl Unfold.nil
    · refine Each2.cons ?_ Each2.nil
      refine ⟨[bSP], str "a", [], rfl, token_of _ (by decide) (by decide),
        ⟨1, [bSP], [], rfl, ⟨bSP, rfl, rfl⟩, rfl⟩, ⟨0, rfl⟩, Or.inr ⟨rfl, rfl⟩, ?_⟩
      show RecvFieldValue strictChoices (str "a") (str "a")
      simp only [RecvFieldValue, strictChoices]
      exact ⟨rfl, Or.inl ex_fieldValue⟩
    · intro l hl; simp at hl; subst hl; decide
  case host =>
    refine ⟨fun _ => by decide, by decide, ?_⟩
    intro v hv
    have : valuesOf exRequest.headers (str "Host") = [str "a"] := by decide
    rw [this] at hv; simp at hv; subst hv; exact ex_hostValue
  case conn => intro h p hp; cases hp
  case abs => intro u hu; cases hu
  case fr =>
    have hte : combinedValue exRequest.headers (str "Transfer-Encoding") = none := by decide
    have hcl : combinedValue exRequest.headers (str "Content-Length") = none := by decide
    simp only [Framing, hte]
    refine ⟨.absent, ?_, ?_⟩
    · simp only [ContentLength, hcl]
    · simp

/-! ## RFC examples

These checks use the grammar and message relations above, with the RFC's
literal octets. Rejection checks below exercise the same relations.
-/

theorem rep_mono {p q : Lang} (h : ∀ s, p s → q s) :
    ∀ n s, rep n p s → rep n q s
  | 0, _, hs => hs
  | n + 1, _, ⟨a, b, hs, ha, hb⟩ => ⟨a, b, hs, h a ha, rep_mono h n b hb⟩

theorem plain_segment (s : Bytes) (h : s.all isUnreserved = true) : segment s := by
  refine ⟨s.length, rep_mono ?_ _ _ (rep_oneOf _ s h)⟩
  rintro _ ⟨x, rfl, hx⟩
  exact Or.inl ⟨x, rfl, by simp [hx]⟩

theorem plain_query (s : Bytes) (h : s.all
    (fun x => isUnreserved x || isSubDelim x) = true) : query s := by
  refine ⟨s.length, rep_mono ?_ _ _ (rep_oneOf _ s h)⟩
  rintro _ ⟨x, rfl, hx⟩
  exact Or.inl (Or.inl ⟨x, rfl, by simp [hx]⟩)

theorem named_host (s : Bytes) (h : s.all isUnreserved = true) : host s := by
  refine Or.inr (Or.inr (Or.inl ⟨s.length, rep_mono ?_ _ _ (rep_oneOf _ s h)⟩))
  rintro _ ⟨x, rfl, hx⟩
  exact Or.inl ⟨x, rfl, by simp [hx]⟩

theorem plain_path : ∀ parts : List Bytes,
    (∀ p ∈ parts, p.all isUnreserved = true) →
    rep parts.length (cat (lit [bSlash]) segment)
      (concat (parts.map (fun p => bSlash :: p)))
  | [], _ => rfl
  | p :: ps, h =>
    ⟨bSlash :: p, concat (ps.map (fun p => bSlash :: p)), rfl,
      ⟨[bSlash], p, rfl, rfl, plain_segment p (h p (by simp))⟩,
      plain_path ps (fun p hp => h p (by simp [hp]))⟩

theorem example_authority :
    (Authority.mk none (str "www.example.org") none).Valid :=
  ⟨by simp, named_host _ (by decide), by simp⟩

theorem example_path : absolutePath (str "/pub/WWW/TheProject.html") := by
  exact ⟨3, by decide, plain_path
    [str "pub", str "WWW", str "TheProject.html"] (by decide)⟩

theorem example_uri (secure : Bool) :
    (AbsUri.mk (if secure then str "https" else str "http")
      (some ⟨none, str "www.example.org", none⟩)
      (str "/pub/WWW/TheProject.html") none).Valid := by
  refine ⟨?_, ⟨example_authority, ⟨3, plain_path
    [str "pub", str "WWW", str "TheProject.html"] (by decide)⟩⟩, by simp⟩
  cases secure
  · exact ⟨str "h", str "ttp", rfl, ⟨chr 'h', rfl, by decide⟩,
      star_oneOf _ _ (by decide)⟩
  · exact ⟨str "h", str "ttps", rfl, ⟨chr 'h', rfl, by decide⟩,
      star_oneOf _ _ (by decide)⟩

/-- RFC 9112 3.2.1: the origin-form request for the example resource. -/
example :
    let r : RequestLine := ⟨str "GET", .origin (str "/where") (some (str "q=now")), http11⟩
    r.Valid ∧ r.render = str "GET /where?q=now HTTP/1.1" := by
  refine ⟨⟨token_of _ (by decide) (by decide), ⟨?_, ?_⟩, ⟨by decide, by decide⟩,
    by dsimp [Target.fitsMethod]; decide⟩, by decide⟩
  · exact ⟨1, by decide, plain_path [str "where"] (by decide)⟩
  · intro q h; cases h
    exact plain_query _ (by decide)

/-- RFC 9112 3.2.2: absolute-form is valid even at an origin server. -/
example :
    let u : AbsUri := ⟨str "http", some ⟨none, str "www.example.org", none⟩,
      str "/pub/WWW/TheProject.html", none⟩
    let r : RequestLine := ⟨str "GET", .absolute u, http11⟩
    r.Valid ∧ r.render = str "GET http://www.example.org/pub/WWW/TheProject.html HTTP/1.1" ∧
      hostInfoOf r.target [⟨str "Host", str "other.example"⟩] = some (str "www.example.org") := by
  exact ⟨⟨token_of _ (by decide) (by decide), example_uri false,
    ⟨by decide, by decide⟩, by dsimp [Target.fitsMethod]; decide⟩, by decide, by decide⟩

/-- RFC 9112 3.2.3: CONNECT supplies port 80 for the example http URI. -/
example :
    let r : RequestLine := ⟨str "CONNECT", .authority (str "www.example.com") (str "80"), http11⟩
    r.Valid ∧ connectPortValid (str "80") ∧
      defaultPortOf (fun _ => none) (str "http") = some (str "80") ∧
      r.render = str "CONNECT www.example.com:80 HTTP/1.1" := by
  exact ⟨⟨token_of _ (by decide) (by decide),
    ⟨named_host _ (by decide), star_oneOf _ _ (by decide)⟩,
    ⟨by decide, by decide⟩, rfl⟩, by dsimp [connectPortValid]; decide, by decide, by decide⟩

/-- RFC 9112 3.2.4: server-wide OPTIONS uses the asterisk. -/
example :
    let r : RequestLine := ⟨str "OPTIONS", .asterisk, http11⟩
    r.Valid ∧ r.render = str "OPTIONS * HTTP/1.1" := by
  exact ⟨⟨token_of _ (by decide) (by decide), trivial, ⟨by decide, by decide⟩, rfl⟩, by decide⟩

/-- RFC 9112 3.3: secure origin-form reconstructs an https target URI. -/
example :
    ReconstructedTarget { fixedScheme := none, secured := true, defaultAuthority := none }
      { exRequest with
        target := .origin (str "/pub/WWW/TheProject.html") none
        headers := [⟨str "Host", str "www.example.org"⟩] }
      ⟨str "https", some ⟨none, str "www.example.org", none⟩,
        str "/pub/WWW/TheProject.html", none⟩ := by
  refine ⟨⟨none, str "www.example.org", none⟩, example_authority, rfl,
    Or.inl ⟨by decide, ?_, by decide⟩, rfl, example_uri true, ?_⟩
  · exact ⟨str "www.example.org", [], rfl, named_host _ (by decide), Or.inl rfl⟩
  · exact fun _ => ⟨_, rfl, by decide⟩

/-- RFC 9112 3.3: insecure server-wide OPTIONS reconstructs no path. -/
example :
    ReconstructedTarget { fixedScheme := none, secured := false, defaultAuthority := none }
      { exRequest with
        method := str "OPTIONS", target := .asterisk
        headers := [⟨str "Host", str "www.example.org:8080"⟩] }
      ⟨str "http", some ⟨none, str "www.example.org", some (str "8080")⟩, [], none⟩ := by
  have ha : (Authority.mk none (str "www.example.org") (some (str "8080"))).Valid := by
    refine ⟨by simp, named_host _ (by decide), ?_⟩
    intro p hp; cases hp
    exact star_oneOf _ _ (by decide)
  refine ⟨_, ha, rfl, Or.inl ⟨by decide, ?_, by decide⟩, rfl, ?_, ?_⟩
  · exact ⟨str "www.example.org", str ":8080", rfl, named_host _ (by decide),
      Or.inr ⟨str ":", str "8080", rfl, rfl, star_oneOf _ _ (by decide)⟩⟩
  · exact ⟨⟨str "h", str "ttp", rfl, ⟨chr 'h', rfl, by decide⟩,
      star_oneOf _ _ (by decide)⟩, ⟨ha, ⟨0, rfl⟩⟩, by simp⟩
  · exact fun _ => ⟨_, rfl, by decide⟩

theorem coding_token (s : Bytes) (h : token s) :
    TransferCodingParseB BWS s ⟨s, []⟩ := ⟨[], by simp, h, TransferParams.nil⟩

theorem encoding_example :
    TransferEncodingValue (str "gzip, chunked")
      [⟨str "gzip", []⟩, ⟨str "chunked", []⟩] := by
  have hg := coding_token _ (token_of (str "gzip") (by decide) (by decide))
  have hc := coding_token _ (token_of (str "chunked") (by decide) (by decide))
  refine ⟨[str "gzip", str "chunked"], ?_, Each2.cons hg (Each2.cons hc Each2.nil)⟩
  refine ⟨str "gzip", str ", chunked", some (str "gzip"), [str "chunked"], rfl,
    Or.inr ⟨by decide, ⟨_, hg⟩, rfl⟩, ?_, rfl⟩
  exact RecipientListTail.cons (w1 := []) (w2 := [bSP]) (x := str "chunked") (rest := [])
    ⟨0, rfl⟩ (star_oneOf _ _ (by decide)) (Or.inr ⟨by decide, ⟨_, hc⟩, rfl⟩) RecipientListTail.nil

/-- RFC 9112 6.1: remove final chunked, retaining gzip on the content. -/
example : Framing strictChoices
    ⟨true, str "POST", 0, [⟨str "Transfer-Encoding", str "gzip, chunked"⟩]⟩
    (.ok (.chunked [⟨str "gzip", []⟩])) := by
  simp only [Framing, combinedValue, valuesOf, ciEq, lowerBytes, str]
  exact Or.inr ⟨Or.inl (by decide), Or.inr ⟨_, encoding_example, rfl⟩⟩

/-- RFC 9112 7.4: the empty TE example is a valid empty list. -/
example : TEValue [] [] :=
  ⟨[], ⟨[], [], none, [], rfl, Or.inl ⟨rfl, rfl⟩, RecipientListTail.nil, rfl⟩, Each2.nil⟩

theorem recipient_single {p : Lang} {s : Bytes} (hne : s ≠ []) (h : p s) :
    RecipientList p s [s] :=
  ⟨s, [], some s, [], by simp, Or.inr ⟨hne, h, rfl⟩, RecipientListTail.nil, rfl⟩

/-- RFC 9110 5.2 and 5.3: combine the repeated field with comma SP in order. -/
example :
    let fs : List Field := [⟨str "Example-Field", str "Foo, Bar"⟩,
      ⟨str "Example-Field", str "Baz"⟩]
    valuesOf fs (str "example-field") = [str "Foo, Bar", str "Baz"] ∧
    JoinRel (valuesOf fs (str "example-field")) (str "Foo, Bar, Baz") := by
  refine ⟨by decide, ?_⟩
  exact JoinRel.more (w := [bSP]) (star_oneOf _ _ (by decide)) (JoinRel.one _)

theorem quoted_plain (s : Bytes) (h : s.all isQdtext = true) :
    QuotedString ([bDQUOTE] ++ s ++ [bDQUOTE]) s := by
  refine ⟨s, rfl, ?_⟩
  induction s with
  | nil => exact QuotedBody.nil
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact QuotedBody.qdtext h.1 (ih h.2)

theorem quoted_list_pair (a b : Bytes)
    (ha : a.all isQdtext = true) (hb : b.all isQdtext = true) :
    let qa := [bDQUOTE] ++ a ++ [bDQUOTE]
    let qb := [bDQUOTE] ++ b ++ [bDQUOTE]
    RecipientList quotedString (qa ++ [bComma, bSP] ++ qb) [qa, qb] ∧
      Each2 QuotedString [qa, qb] [a, b] := by
  let qa := [bDQUOTE] ++ a ++ [bDQUOTE]
  let qb := [bDQUOTE] ++ b ++ [bDQUOTE]
  change RecipientList quotedString (qa ++ [bComma, bSP] ++ qb) [qa, qb] ∧
    Each2 QuotedString [qa, qb] [a, b]
  have hqa := quoted_plain a ha
  have hqb := quoted_plain b hb
  refine ⟨⟨qa, [bComma, bSP] ++ qb, some qa, [qb], by simp [List.append_assoc],
    Or.inr ⟨by simp [qa], ⟨a, hqa⟩, rfl⟩, ?_, rfl⟩,
    Each2.cons hqa (Each2.cons hqb Each2.nil)⟩
  simpa [qb] using RecipientListTail.cons (p := quotedString)
    (w1 := []) (w2 := [bSP]) (x := [bDQUOTE] ++ b ++ [bDQUOTE]) (rest := [])
    (e := some ([bDQUOTE] ++ b ++ [bDQUOTE]))
    ⟨0, rfl⟩ (star_oneOf _ _ (by decide))
    (Or.inr ⟨by simp, ⟨b, hqb⟩, rfl⟩) RecipientListTail.nil

/-- RFC 9110 5.5: Example-URIs has two quoted members; the first URI's
comma stays inside its decoded value. -/
example :
    RecipientList quotedString
      (str "\"http://example.com/a.html,foo\", \"http://without-a-comma.example.com/\"")
      [str "\"http://example.com/a.html,foo\"", str "\"http://without-a-comma.example.com/\""] ∧
    Each2 QuotedString
      [str "\"http://example.com/a.html,foo\"", str "\"http://without-a-comma.example.com/\""]
      [str "http://example.com/a.html,foo", str "http://without-a-comma.example.com/"] := by
  exact quoted_list_pair (str "http://example.com/a.html,foo")
    (str "http://without-a-comma.example.com/") (by decide) (by decide)

/-- RFC 9110 5.5: Example-Dates has two quoted members, preserving each
date's embedded comma in its decoded value. -/
example :
    RecipientList quotedString (str "\"Sat, 04 May 1996\", \"Wed, 14 Sep 2005\"")
      [str "\"Sat, 04 May 1996\"", str "\"Wed, 14 Sep 2005\""] ∧
    Each2 QuotedString [str "\"Sat, 04 May 1996\"", str "\"Wed, 14 Sep 2005\""]
      [str "Sat, 04 May 1996", str "Wed, 14 Sep 2005"] := by
  exact quoted_list_pair (str "Sat, 04 May 1996") (str "Wed, 14 Sep 2005")
    (by decide) (by decide)

theorem media_with_parameter (ty sub name raw : Bytes)
    (space : Bytes) (ht : token ty) (hs : token sub) (hn : token name)
    (hv : token raw ∨ quotedString raw) (hw : OWS space) :
    mediaType (ty ++ [bSlash] ++ sub ++ [bSemi] ++ space ++ name ++ [bEq] ++ raw) := by
  let ps := [bSemi] ++ space ++ name ++ [bEq] ++ raw
  refine ⟨ty, [bSlash] ++ sub ++ ps, by simp [ps, List.append_assoc], ht,
    [bSlash], sub ++ ps, rfl, rfl, sub, ps, rfl, hs, ps, [], by simp, ?_, rfl⟩
  refine ⟨1, ps, [], by simp, ?_, rfl⟩
  exact ⟨[], [bSemi] ++ space ++ (name ++ [bEq] ++ raw), by simp [ps, List.append_assoc],
    ⟨0, rfl⟩, [bSemi], space ++ (name ++ [bEq] ++ raw), rfl, rfl,
    space, name ++ [bEq] ++ raw, rfl, hw, name ++ [bEq] ++ raw, [], by simp,
    Or.inr ⟨name, [bEq] ++ raw, by simp [List.append_assoc], hn,
      [bEq], raw, rfl, rfl, raw, [], by simp, hv, rfl⟩, rfl⟩

/-- RFC 9110 5.6.6 and 8.3.1: quoted and token parameter values carry
the same octets; case comparisons use the existing ASCII relation. -/
example : TokenOrQuoted (str "utf-8") (str "utf-8") ∧
    TokenOrQuoted (str "\"utf-8\"") (str "utf-8") ∧
    ciEq (str "Text") (str "text") = true ∧
    ciEq (str "HTML") (str "html") = true ∧
    ciEq (str "Charset") (str "charset") = true ∧
    ciEq (str "UTF-8") (str "utf-8") = true := by
  exact ⟨Or.inl ⟨token_of _ (by decide) (by decide), rfl⟩,
    Or.inr (quoted_plain (str "utf-8") (by decide)), by decide, by decide, by decide, by decide⟩

/-- RFC 9110 8.3 and 8.3.1: the Content-Type example and all four
media-type spellings belong to the existing grammar. -/
example : mediaType (str "text/html; charset=ISO-8859-4") ∧
    mediaType (str "text/html;charset=utf-8") ∧
    mediaType (str "Text/HTML;Charset=\"utf-8\"") ∧
    mediaType (str "text/html; charset=\"utf-8\"") ∧
    mediaType (str "text/html;charset=UTF-8") := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact media_with_parameter (str "text") (str "html") (str "charset")
      (str "ISO-8859-4") [bSP] (token_of _ (by decide) (by decide))
      (token_of _ (by decide) (by decide)) (token_of _ (by decide) (by decide))
      (Or.inl (token_of _ (by decide) (by decide))) (star_oneOf _ _ (by decide))
  · exact media_with_parameter (str "text") (str "html") (str "charset")
      (str "utf-8") [] (token_of _ (by decide) (by decide))
      (token_of _ (by decide) (by decide)) (token_of _ (by decide) (by decide))
      (Or.inl (token_of _ (by decide) (by decide))) ⟨0, rfl⟩
  · exact media_with_parameter (str "Text") (str "HTML") (str "Charset")
      (str "\"utf-8\"") [] (token_of _ (by decide) (by decide))
      (token_of _ (by decide) (by decide)) (token_of _ (by decide) (by decide))
      (Or.inr ⟨_, quoted_plain (str "utf-8") (by decide)⟩) ⟨0, rfl⟩
  · exact media_with_parameter (str "text") (str "html") (str "charset")
      (str "\"utf-8\"") [bSP] (token_of _ (by decide) (by decide))
      (token_of _ (by decide) (by decide)) (token_of _ (by decide) (by decide))
      (Or.inr ⟨_, quoted_plain (str "utf-8") (by decide)⟩) (star_oneOf _ _ (by decide))
  · exact media_with_parameter (str "text") (str "html") (str "charset")
      (str "UTF-8") [] (token_of _ (by decide) (by decide))
      (token_of _ (by decide) (by decide)) (token_of _ (by decide) (by decide))
      (Or.inl (token_of _ (by decide) (by decide))) ⟨0, rfl⟩

/-- RFC 9110 6.6.1: the Date field example denotes Tuesday's stated instant. -/
example : ImfFixdate (str "Tue, 15 Nov 1994 08:12:31 GMT")
    ⟨1, 15, 11, 1994, 8, 12, 31⟩ := by
  exact ⟨by dsimp [HttpDate.Valid]; decide, by decide⟩

/-- RFC 9110 5.6.1.2: list examples ignore empty elements and preserve order. -/
example :
    RecipientList token (str "foo,bar") [str "foo", str "bar"] ∧
    RecipientList token (str "foo ,bar,") [str "foo", str "bar"] ∧
    RecipientList token (str "foo , ,bar,charlie") [str "foo", str "bar", str "charlie"] := by
  have hf : OptElem token (str "foo") (some (str "foo")) :=
    Or.inr ⟨by decide, token_of _ (by decide) (by decide), rfl⟩
  have hb : OptElem token (str "bar") (some (str "bar")) :=
    Or.inr ⟨by decide, token_of _ (by decide) (by decide), rfl⟩
  have hc : OptElem token (str "charlie") (some (str "charlie")) :=
    Or.inr ⟨by decide, token_of _ (by decide) (by decide), rfl⟩
  have he : OptElem token [] none := Or.inl ⟨rfl, rfl⟩
  have ws : OWS [bSP] := star_oneOf _ _ (by decide)
  have empty : OWS [] := ⟨0, rfl⟩
  refine ⟨⟨str "foo", str ",bar", some (str "foo"), [str "bar"], rfl, hf, ?_, rfl⟩,
    ⟨str "foo", str " ,bar,", some (str "foo"), [str "bar"], rfl, hf, ?_, rfl⟩,
    ⟨str "foo", str " , ,bar,charlie", some (str "foo"), [str "bar", str "charlie"], rfl, hf, ?_, rfl⟩⟩
  · exact RecipientListTail.cons (w1 := []) (w2 := []) (rest := []) empty empty hb
      RecipientListTail.nil
  · exact RecipientListTail.cons (w1 := [bSP]) (w2 := []) ws empty hb
      (RecipientListTail.cons (w1 := []) (w2 := []) (rest := []) empty empty he
        RecipientListTail.nil)
  · exact RecipientListTail.cons (w1 := [bSP]) (w2 := [bSP]) ws ws he
      (RecipientListTail.cons (w1 := []) (w2 := []) empty empty hb
        (RecipientListTail.cons (w1 := []) (w2 := []) (rest := []) empty empty hc
          RecipientListTail.nil))

theorem te_deflate : TEMemberParse (str "deflate")
    (.coding ⟨str "deflate", []⟩ none) := by
  refine Or.inr ⟨by dsimp [litCI]; decide, str "deflate", [], ⟨str "deflate", []⟩, none, by simp,
    coding_token _ (token_of _ (by decide) (by decide)), ?_, Or.inl ⟨rfl, rfl⟩, rfl⟩
  intro p hp; cases hp

theorem te_weighted : TEMemberParse (str "deflate;q=0.5")
    (.coding ⟨str "deflate", []⟩ (some 500)) := by
  refine Or.inr ⟨by dsimp [litCI]; decide, str "deflate", str ";q=0.5", ⟨str "deflate", []⟩, some 500,
    rfl, coding_token _ (token_of _ (by decide) (by decide)), ?_, Or.inr ?_, rfl⟩
  · intro p hp; cases hp
  · refine ⟨500, ⟨[], [], str "q=", str "0.5", rfl, ⟨0, rfl⟩, ⟨0, rfl⟩,
      by dsimp [litCI]; decide, Or.inl ?_⟩, rfl⟩
    exact ⟨str "5", Or.inr rfl, by decide, by decide, by decide⟩

/-- RFC 9112 7.4: the nonempty TE examples preserve coding and weight. -/
example :
    TEValue (str "deflate") [.coding ⟨str "deflate", []⟩ none] ∧
    TEValue (str "trailers, deflate;q=0.5") [.trailers, .coding ⟨str "deflate", []⟩ (some 500)] := by
  refine ⟨⟨[str "deflate"], recipient_single (by decide) ⟨_, te_deflate⟩,
    Each2.cons te_deflate Each2.nil⟩, ?_⟩
  have ht : TEMemberParse (str "trailers") .trailers :=
    Or.inl ⟨by dsimp [litCI]; decide, rfl⟩
  refine ⟨[str "trailers", str "deflate;q=0.5"], ?_,
    Each2.cons ht (Each2.cons te_weighted Each2.nil)⟩
  refine ⟨str "trailers", str ", deflate;q=0.5", some (str "trailers"),
    [str "deflate;q=0.5"], rfl, Or.inr ⟨by decide, ⟨_, ht⟩, rfl⟩, ?_, rfl⟩
  exact RecipientListTail.cons (w1 := []) (w2 := [bSP]) (x := str "deflate;q=0.5")
    (rest := []) ⟨0, rfl⟩ (star_oneOf _ _ (by decide))
    (Or.inr ⟨by decide, ⟨_, te_weighted⟩, rfl⟩) RecipientListTail.nil

/-- RFC 9112 9.6: Connection close is a parsed connection option. -/
example : ConnectionValue (str "close") [str "close"] :=
  recipient_single (by decide) (token_of _ (by decide) (by decide))

/-- RFC 9110 12.4.2: fractional quality has at most three digits. -/
example : QValue (str "0.5") 500 ∧ QValue (str "1.000") 1000 := by
  exact ⟨Or.inl ⟨str "5", Or.inr rfl, by decide, by decide, by decide⟩,
    Or.inr ⟨str "000", Or.inr rfl, by decide, by decide, rfl⟩⟩

/-- RFC 9110 8.6, RFC 5234 3.6: every octet of a repeated byte class is in
that class. Shared-meaning bridges use this fact rather than copying it. -/
theorem rep_oneOf_all (p : Byte → Bool) :
    ∀ n s, rep n (oneOf p) s → s.all p = true
  | 0, _, rfl => rfl
  | n + 1, _, ⟨_, rest, rfl, ⟨x, rfl, hx⟩, hr⟩ => by
    simpa [hx] using rep_oneOf_all p n rest hr

theorem repeated_length_list : RecipientList contentLengthValue (str "42, 42")
    [str "42", str "42"] := by
  have ht : contentLengthValue (str "42") := repMin1_oneOf _ _ (by decide) (by decide)
  refine ⟨str "42", str ", 42", some (str "42"), [str "42"], rfl,
    Or.inr ⟨by decide, ht, rfl⟩, ?_, rfl⟩
  exact RecipientListTail.cons (w1 := []) (w2 := [bSP]) (x := str "42") (rest := [])
    ⟨0, rfl⟩ (star_oneOf _ _ (by decide)) (Or.inr ⟨by decide, ht, rfl⟩) RecipientListTail.nil

/-- RFC 9110 8.6: a repeated length can be accepted as a single value or rejected. -/
example :
    ContentLength { strictChoices with repeatedCl := .accept }
      [⟨str "Content-Length", str "42, 42"⟩] (.value 42) ∧
    ContentLength strictChoices [⟨str "Content-Length", str "42, 42"⟩] .rejected := by
  have hn : ¬ contentLengthValue (str "42, 42") := by
    rintro ⟨n, _, h⟩
    have := rep_oneOf_all isDigit n _ h
    contradiction
  have hall : ∀ e ∈ [str "42", str "42"], decValue e = 42 := by decide
  constructor
  · exact Or.inr ⟨hn, Or.inl ⟨_, 42, repeated_length_list, by decide, hall,
      Or.inl ⟨rfl, rfl⟩⟩⟩
  · exact Or.inr ⟨hn, Or.inl ⟨_, 42, repeated_length_list, by decide, hall,
      Or.inr ⟨rfl, rfl⟩⟩⟩

/-- RFC 9110 8.6: the example Content-Length is a valid decimal numeral. -/
example : contentLengthValue (str "3495") ∧ decValue (str "3495") = 3495 :=
  ⟨repMin1_oneOf _ _ (by decide) (by decide), by decide⟩

/-- RFC 9110 5.6.7: all three date examples denote the same instant. -/
example :
    let d : HttpDate := ⟨6, 6, 11, 1994, 8, 49, 37⟩
    ImfFixdate (str "Sun, 06 Nov 1994 08:49:37 GMT") d ∧
    HttpDateRecv d (str "Sunday, 06-Nov-94 08:49:37 GMT") d ∧
    HttpDateRecv d (str "Sun Nov  6 08:49:37 1994") d := by
  have hd : HttpDate.Valid ⟨6, 6, 11, 1994, 8, 49, 37⟩ := by dsimp [HttpDate.Valid]; decide
  refine ⟨⟨hd, by decide⟩, ⟨hd, Or.inr (Or.inl ?_)⟩,
    ⟨hd, Or.inr (Or.inr ?_)⟩⟩
  · exact ⟨94, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨str " 6", Or.inr ⟨by decide, by decide⟩, by decide⟩

/-- RFC 9110 15: the unknown status example is treated as its class's 400. -/
example : StatusTreatment (fun _ => false) 471 400 := by
  intro _
  decide

/-- RFC 9112 7.1: chunk sizes use exact hexadecimal arithmetic. -/
example : ChunkSizeLine BWS (str "A") 10 [] ∧
    hexValue (str "10000000000000000") = 18446744073709551616 := by
  exact ⟨⟨str "A", [], by simp, repMin1_oneOf _ _ (by decide) (by decide),
    by decide, ⟨[], rfl, Each2.nil⟩⟩, by decide⟩

/-! Rejected inputs: missing and repeated Host, invalid method/target
combinations, empty http hosts, invalid dates, NUL in a field, and short bodies. -/

theorem token_needs_tchar {s : Bytes}
    (h : ∀ b ∈ s, isTchar b = false) : ¬ token s := by
  rintro ⟨n, hn, hs⟩
  cases n with
  | zero => omega
  | succ n =>
    rcases hs with ⟨a, rest, rfl, ⟨x, rfl, hx⟩, hr⟩
    have := h x (by simp)
    simp_all

theorem empty_option_of_no_tchar {s : Bytes} {e : Option Bytes}
    (h : OptElem token s e) (hs : ∀ b ∈ s, isTchar b = false) : e = none := by
  rcases h with ⟨_, he⟩ | ⟨_, ht, _⟩
  · exact he
  · exact False.elim (token_needs_tchar hs ht)

theorem empty_tail_of_no_tchar {s : Bytes} {es : List Bytes}
    (h : RecipientListTail token s es) (hs : ∀ b ∈ s, isTchar b = false) : es = [] := by
  induction h with
  | nil => rfl
  | cons hw1 hw2 he ht ih =>
    have he' := empty_option_of_no_tchar he (fun b hb => hs b (by simp [hb]))
    have ht' := ih (fun b hb => hs b (by simp [hb]))
    simp [he', ht']

theorem empty_list_of_no_tchar {s : Bytes} {es : List Bytes}
    (h : RecipientList token s es) (hs : ∀ b ∈ s, isTchar b = false) : es = [] := by
  rcases h with ⟨x, rest, e, tail, rfl, he, ht, rfl⟩
  have he' := empty_option_of_no_tchar he (fun b hb => hs b (by simp [hb]))
  have ht' := empty_tail_of_no_tchar ht (fun b hb => hs b (by simp [hb]))
  simp [he', ht']

/-- RFC 9110 5.6.1.2: none of the three invalid examples has the
nonempty element required by the example list grammar. -/
example : ∀ raw ∈ [str "", str ",", str ",   ,"],
    ¬ ∃ es, RecipientList token raw es ∧ es ≠ [] := by
  intro raw hraw
  have hs : ∀ b ∈ raw, isTchar b = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hraw
    rcases hraw with rfl | rfl | rfl
    all_goals decide
  rintro ⟨es, h, hne⟩
  exact hne (empty_list_of_no_tchar h hs)

example : ¬ HostOk http11 [] := by
  intro h
  have := h.1 (by decide)
  contradiction

example : ¬ HostOk http11 [⟨str "Host", str "a"⟩, ⟨str "Host", str "b"⟩] := by
  intro h
  have := h.2.1
  contradiction

example : ¬ Target.fitsMethod (str "GET") (.authority (str "www.example.com") (str "80")) ∧
    ¬ Target.fitsMethod (str "GET") .asterisk ∧ ¬ connectPortValid [] := by
  dsimp [Target.fitsMethod, connectPortValid]
  decide

example : ¬ (AbsUri.mk (str "http") (some ⟨none, [], none⟩) [] none).httpHostOk := by
  intro h
  rcases h (by decide) with ⟨a, ha, hn⟩
  cases ha
  exact hn rfl

example : ¬ HttpDate.Valid ⟨6, 30, 2, 1994, 8, 49, 37⟩ := by
  dsimp [HttpDate.Valid]
  decide

example : ¬ RecvFieldValue strictChoices [bNUL] [bNUL] := by
  simp [RecvFieldValue, strictChoices]

theorem fixed_body_length {ch : Choices} {fold : Bool} {conn : ConnEnd}
    {n : Nat} {input content : Bytes} {trailers : List Field} {after : Option Bytes} {tlen : Nat}
    (h : ReadBody ch fold conn (.length n) input content trailers after tlen) :
    content.length = n := by
  cases h with
  | length hn => exact hn

example : ¬ ReadBody strictChoices false .closed (.length 5) (str "four")
    (str "four") [] (some []) 0 := by
  intro h
  have := fixed_body_length h
  contradiction

theorem visible_value (s : Bytes) (h : s.all isFieldVchar = true) : fieldValue s := by
  refine ⟨s.length, rep_mono ?_ _ _ (rep_oneOf _ s h)⟩
  rintro _ ⟨x, rfl, hx⟩
  exact ⟨[x], [], rfl, ⟨x, rfl, hx⟩, Or.inl rfl⟩

theorem spaced_value (s : Bytes)
    (heq : s = [s.head!] ++ s.tail.dropLast ++ [s.getLast!])
    (hf : isFieldVchar s.head! = true) (hl : isFieldVchar s.getLast! = true)
    (hne : s.tail.dropLast ≠ [])
    (hm : s.tail.dropLast.all (fun x => isWsp x || isFieldVchar x) = true) : fieldValue s := by
  refine ⟨1, s, [], by simp, ?_, rfl⟩
  exact ⟨[s.head!], s.tail.dropLast ++ [s.getLast!], heq,
    ⟨_, rfl, hf⟩, Or.inr ⟨s.tail.dropLast, [s.getLast!], rfl,
      repMin1_oneOf _ _ hne hm, ⟨_, rfl, hl⟩⟩⟩

def exampleLines (fs : List Field) : List Bytes :=
  fs.map (fun f => f.name ++ str ": " ++ f.value)

theorem plain_field (f : Field) (hn : token f.name) (hv : fieldValue f.value)
    (hnul : bNUL ∉ f.value)
    (htrim : dropWsRight (dropWsLeft f.value) = f.value)
    (hw : startsWs f.value = false ∧ startsWs f.value.reverse = false) :
    RecvFieldLine strictChoices (f.name ++ str ": " ++ f.value) f := by
  refine ⟨[bSP], f.value, [], by simp [str, chr, bColon, bSP, List.append_assoc], hn,
    star_oneOf _ _ (by decide), ⟨0, rfl⟩, Or.inr hw, ?_⟩
  simp only [RecvFieldValue, strictChoices, ite_eq_right hnul]
  exact ⟨htrim.symm, Or.inl hv⟩


end Http1Spec
