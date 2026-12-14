import HttpSemantics.Witnesses.Fixtures.SatisfiableOps

section

namespace HttpSemantics.Satisfiable

open HttpSemantics HttpSemantics.Examples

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
