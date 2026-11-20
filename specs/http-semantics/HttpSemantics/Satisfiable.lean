import HttpSemantics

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

/-- RFC 9110 sections 2.3 and 8.6: a 64-bit length representation. -/
def capacity : Nat := 18446744073709551615

/-- RFC 9110 section 8.6: exact Content-Length, refused above `capacity`;
repeated identical numerals are recovered. -/
def lengthOf (v : Version) (fs : List Field) : ParsedLength :=
  match contentLength v fs with
  | .absent => .accepted none
  | .invalid => .invalid
  | .value n | .repeated n => if capacity < n then .exceedsCapacity else .accepted (some n)

/-- RFC 9110 sections 2.3 and 8.6: the endpoint's own declared lengths fit its parser. -/
def WithinCapacity (v : Version) (out : SentMessage) : Prop :=
  ∀ n, contentLength v out.headers = .value n → n ≤ capacity

/-- RFC 9110 section 5.5: reject CR, LF, NUL and other controls; otherwise
exclude surrounding whitespace. -/
def receiveValue (_safeContext : Bool) (raw : Bytes) : Option Bytes :=
  if raw.any dangerous || !fieldChars (repair raw) then none else some (trim (repair raw))

/-- RFC 9110 section 6.5.1: apply the field's own merge operation only. -/
def mergeTrailer (merge : Bytes → Bytes → Bytes → Option Bytes) (header trailer : Field) :
    Option Field :=
  if headerOnly trailer.name = false ∧ sameName header.name trailer.name = true then
    (merge (lower header.name) header.value trailer.value).map (fun v => ⟨header.name, v⟩)
  else none

/-- RFC 9113 section 8.2.2; RFC 9114 section 4.2: drop connection-specific
fields, lowercase names, trim values. -/
def translateFields (_listBased extra : Bytes → Bool) (site : Section) (source : List Field) :
    List Field :=
  (source.filter (fun f => !connectionSpecific f.name &&
    !(connectionOptions source).contains (lower f.name) && !extra (lower f.name) &&
    (!sameName f.name (ascii "te") || (site == .request &&
      teValid site [f])))).map (fun f => ⟨lower f.name, trim f.value⟩)

/-- RFC 9113 section 8.2.3; RFC 9114 section 4.2.1: one joined Cookie, the
rest in order. -/
def deliverCookies (source : List Field) : List Field :=
  source.filter (fun f => !sameName f.name (ascii "cookie")) ++
    (cookieValue source).toList.map (fun v => ⟨ascii "cookie", v⟩)

/-- RFC 9110 section 7.2. -/
def isHost (f : Field) : Bool := sameName f.name (ascii "host")

/-- RFC 9113 section 8.3.1; RFC 9114 section 4.3.1: Host from :authority,
replacing Host for HTTP/2 and filling an absent one for HTTP/3. -/
def translateHost (v : Version) (source : List Field) : List Field :=
  source.filter (fun f => !isHost f) ++
    match evaluatedValues source (ascii ":authority") with
    | [a] => if v = .http2 ∨ evaluatedValues source (ascii "host") = [] then
        [⟨ascii "host", a⟩] else source.filter isHost
    | _ => source.filter isHost

/-- RFC 9110 sections 9.3.2 to 9.3.8: TRACE and CONNECT carry no content;
OPTIONS carries content only with a valid Content-Type; TRACE with sensitive
fields is refused. -/
def methodContent (m : Bytes) (contentType sensitive : Bool) : Option Bytes :=
  if m == ascii "TRACE" then (if sensitive then none else some [])
  else if m == ascii "CONNECT" || (m == ascii "OPTIONS" && !contentType) then some []
  else some (ascii "ok")

/-- RFC 9113 section 8.1.1; RFC 9114 section 4.1.2: accept a valid message;
answer a malformed one with the version's stream error. -/
noncomputable def receiveMessage (v : Version) (kind : MessageKind) (target : Option Bytes)
    (extra other : Bytes → Bool) (parts : List MessagePart) (content : Bytes)
    (trailers : List Field) : MessageResult :=
  open Classical in
  if ReceivedMessageValid v kind target extra other parts content trailers then ⟨true, false, none⟩
  else ⟨false, false, some ⟨.stream, if v = .http3 then 0x10e else 1, false⟩⟩

/-- RFC 9112 section 6.3 items 4 and 5: 400 from a server, 502 from a proxy,
no response from a user agent; every recipient closes and discards. -/
def failureStatus : Recipient → Option Nat
  | .server => some 400
  | .userAgent => none
  | .proxy => some 502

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

#print axioms satisfiable
#print axioms obligations_satisfiable
#print axioms old_host_rule_unsatisfiable
#print axioms run_receive_value
#print axioms run_receive_list
#print axioms run_length_capacity
#print axioms run_receive_element
#print axioms run_request_handling
#print axioms run_generate_section
#print axioms run_generate_list
#print axioms run_receive_quoted
#print axioms run_forward_fields
#print axioms run_forward_length
#print axioms run_merge_trailer
#print axioms run_translate_fields
#print axioms run_cookies
#print axioms run_translate_host
#print axioms run_method_content
#print axioms run_request_control
#print axioms run_send_message
#print axioms run_send_interim
#print axioms run_complete_response
#print axioms run_receive_message
#print axioms run_short_body

end HttpSemantics.Satisfiable
