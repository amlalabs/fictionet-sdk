import HttpSemantics.Witnesses.Fixtures.Examples1

section

namespace HttpSemantics.Examples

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
