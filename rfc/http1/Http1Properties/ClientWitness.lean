import Http1Properties.RoundTrip

/-! # The client's message rules are met by a client that does the work

`ClientConforms` is the user agent side of the message rules: the limits it
generates its requests within (RFC 9110 2.3), a field-line limit that holds
them, and an allowed outcome for every request it awaits and every input.

* Never stuck: for a client that rejects a repeated Content-Length (one of the
  choices RFC 9110 8.6 gives it), every input has an allowed outcome
  (`client_never_stuck`).
* Satisfiable with real work: the client that delivers every response it may
  deliver and otherwise takes an allowed outcome conforms
  (`deliveringClient_conforms`), and on the 204 a server may write
  (`noContent_sendOk`) it delivers that response (`deliveringClient_delivers`).
* RFC 9110 2.3, "a recipient MUST be able to parse and process protocol element
  lengths that are at least as long as the values that it generates": closing
  on its own initiative (RFC 9112 9.5) does not let a client drop a complete
  valid response within the lengths it generates. The 204 is received as that
  response with any choices (`noContent_recv`) and is within any limits of at
  least two octets of header section (`noContent_within`), so the client that
  closes whatever arrives does not conform (`abortingClient_refused`). With
  limits shorter than that response's header section, closing on it is
  allowed (`noContent_abort_beyond`): RFC 9110 2.3 asks nothing of a client
  beyond its own lengths. The same holds with a status-line limit shorter than
  its status-line (`noContent_not_within_status`, `noContent_abort_beyond_status`).
-/

namespace Http1Spec.Properties

open Http1Spec.Ref

set_option autoImplicit false

/-! ## Never stuck -/

/-- Every input has an allowed outcome, for a user agent that replaces obs-fold
(RFC 9112 5.2), reads no request-line, and rejects a repeated Content-Length. -/
theorem client_never_stuck (lim : Limits) (ch : Choices) (known : Nat → Bool)
    (cl : ClientFieldLimit) (defs : FieldDefs) (method : Bytes) (rf : List Field)
    (input : Bytes) (conn : ConnEnd) (h1 : ch.obsFold = .replaceWithSP)
    (h2 : ch.emptyLinesBeforeRequest = 0) (hrep : ch.repeatedCl = .reject) :
    ∃ out, ClientAllowedUnder lim ch known cl defs method rf input conn out := by
  classical
  by_cases hR : ∃ r a, RecvResponse ch method input conn r a
  · obtain ⟨r, a, hr⟩ := hR
    by_cases hs : FieldsSafe defs (r.headers ++ r.trailers)
    · have hn : ¬ ∃ n, NeedsClNormalization (method ≠ str "HEAD" ∧
          isInformational r.status = false ∧ r.status ≠ 204 ∧ r.status ≠ 304 ∧
          ¬ (method = str "CONNECT" ∧ isSuccessful r.status = true)) r.headers n := by
        obtain ⟨_, _, _, sl, kind, _, _, _, _, _, hst, _, hF, _⟩ := hr
        rw [← hst] at hF
        exact ClientFacts.no_cl_normalization ch hrep method r.status r.headers kind hF
      exact ⟨_, ClientFacts.allowed_response h1 h2 hr
        (ClientFacts.deliversResponse_refl cl defs method rf r hs hn)
        (t := if known r.status then r.status else r.status / 100 * 100) (fun _ => rfl)⟩
    · refine ⟨.discard, ?_⟩
      unfold ClientAllowedUnder
      exact ⟨h1, h2, Or.inr (Or.inr (Or.inr (Or.inl ⟨r, a, hr, hs, rfl⟩)))⟩
  by_cases hE : ∃ sl fs ah e, respHeadDecodes ch input sl fs ah ∧
      Framing ch ⟨false, method, sl.code, fs⟩ (.error e)
  · obtain ⟨sl, fs, ah, e, hd, hF⟩ := hE
    exact ⟨.discard, ClientFacts.allowed_discard_framing h1 h2 hd hF⟩
  by_cases hB : ∃ sl fs ah others, respHeadDecodes ch input sl fs ah ∧
      Framing ch ⟨false, method, sl.code, fs⟩ (.ok (.chunked others)) ∧ ChunkedBroken ch true ah
  · obtain ⟨sl, fs, ah, others, hd, hF, hb⟩ := hB
    exact ⟨.incomplete, ClientFacts.allowed_incomplete_broken h1 h2 hd hF hb⟩
  by_cases hc : conn = .open
  · exact ⟨.abort, ClientFacts.allowed_abort h1 h2 hE hB (Or.inl hc) (fun h => hR h.1)⟩
  by_cases hH : ClientAllowedUnder.headCompleteResp ch input
  · by_cases hD : ∃ sl fs ah, respHeadDecodes ch input sl fs ah
    · exact ⟨.incomplete, ClientFacts.allowed_incomplete_closed h1 h2 hc hR hE (fun _ => hD)⟩
    · exact ⟨.discard, ClientFacts.allowed_discard_malformed h1 h2 hH hD⟩
  · exact ⟨.incomplete,
      ClientFacts.allowed_incomplete_closed h1 h2 hc hR hE (fun h => absurd h hH)⟩

/-! ## The 204, received with any choices -/

/-- Its status-line. -/
def noContentLine : StatusLine := ⟨http11, 204, str "No Content"⟩

theorem noContent_split (ch : Choices) :
    HeadSplit ch false noContentInput (str "HTTP/1.1 204 No Content") [] [] :=
  ⟨⟨[], 0, CRLF, [], CRLF, by decide, rfl, Nat.zero_le _, by simp,
    fun h => absurd h (by decide), by decide, Or.inl rfl, .nil, Or.inl rfl⟩, by decide⟩

theorem noContent_statusLine (ch : Choices) :
    RecvStatusLine ch (str "HTTP/1.1 204 No Content") noContentLine := by
  refine ⟨⟨ServerFacts.http11_valid, by decide, (reasonB_iff _).mp (by decide)⟩,
    Or.inl ⟨str "HTTP/1.1 204 No Content", ?_, by decide⟩⟩
  unfold NormCR
  split
  · exact ⟨by decide, rfl⟩
  · decide

theorem noContent_fields (ch : Choices) : RecvFieldSection ch true true [] [] :=
  ⟨[], [], [], .nil, by simp [DropLeadingWs], .nil, .nil⟩

theorem framing_204 (ch : Choices) (fs : List Field) (r : Except FramingError BodyKind)
    (h : Framing ch ⟨false, str "GET", 204, fs⟩ r) : r = .ok .none := by
  unfold Framing at h
  dsimp only at h
  rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide)] at h
  exact h

theorem noContent_framing (ch : Choices) :
    Framing ch ⟨false, str "GET", 204, []⟩ (.ok .none) := by
  unfold Framing
  dsimp only
  rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]

/-- With any choices, the 204 on an open connection is received as `noContent`,
with the connection kept for the next response. -/
theorem noContent_recv (ch : Choices) :
    RecvResponse ch (str "GET") noContentInput .open noContent (.next []) := by
  refine ⟨_, [], [], noContentLine, .none, some [], noContent_split ch, noContent_statusLine ch,
    noContent_fields ch, rfl, rfl, rfl, noContent_framing ch, ⟨0, .none⟩, rfl, ?_⟩
  rw [ite_eq_right (by decide)]
  have hp : persists ch noContentLine.version noContent.headers := by
    refine ⟨?_, Or.inl rfl⟩
    rintro ⟨v, _, hv, _⟩
    simp [combinedValue, valuesOf, noContent] at hv
  exact ⟨fun _ => rfl, fun hk => absurd ⟨hp, by decide⟩ hk⟩

theorem noContent_headDecodes (ch : Choices) :
    respHeadDecodes ch noContentInput noContentLine [] [] :=
  ⟨_, [], noContent_split ch, noContent_statusLine ch, noContent_fields ch⟩

theorem no_trailers_in_nothing (ch : Choices) (tlines : List Bytes) :
    ¬ ChunkedTrailerLines ch [] tlines := by
  rintro ⟨parts, chunks, lastRaw, lastLine, exts, tsect, endT, rest, hs, -⟩
  have := congrArg List.length hs
  simp [CRLF] at this

/-- The 204 is within any limits that hold a header section of two octets (its
empty line) and a status-line of 23 octets (`HTTP/1.1 204 No Content`): it has
no field lines and no trailer section. -/
theorem noContent_within (ch : Choices) (lim : Limits) (h : 2 ≤ lim.maxHeader)
    (hs : 23 ≤ lim.maxStatusLine) :
    ResponseWithin lim ch (str "GET") noContentInput :=
  ⟨_, [], [], noContent_split ch,
    by have h23 : (str "HTTP/1.1 204 No Content").length = 23 := by decide
       omega,
    ⟨by simpa [joinLines, CRLF] using h, by simp⟩,
    fun _ _ _ tlines _ _ _ ht => absurd ht (no_trailers_in_nothing ch tlines)⟩

/-- Negative witness for the status-line bound of `ResponseWithin` (RFC 9110
2.3, "fit within a reasonable buffer size"): with a status-line limit one octet
shorter than the 204's status-line, the 204 is not within the limits, whatever
the other limits are. -/
theorem noContent_not_within_status (lim : Limits) (hs : lim.maxStatusLine = 22) :
    ¬ ResponseWithin lim clientChoices (str "GET") noContentInput := by
  rintro ⟨start, fls, ah, hsplit, hlen, -⟩
  have hst := (respHead_same clientChoices_strict hsplit (noContent_split clientChoices)).1
  subst hst
  rw [hs] at hlen
  exact absurd hlen (by decide)

/-! ## A conforming client that delivers -/

/-- A client's field-line limit equal to the field lines it generates, with no
field it may trim and no clock. -/
def exampleFieldLimit : ClientFieldLimit := ⟨serverLimits.maxFieldLine, fun _ => false, none⟩

/-- The status codes the example client recognizes. -/
def exampleKnown (c : Nat) : Bool := c == 200 || c == 204 || c == 404

/-- Deliver the response when delivering is allowed; otherwise an allowed
outcome. Strict choices. -/
noncomputable def deliveringClient (lim : Limits) (known : Nat → Bool) (cl : ClientFieldLimit)
    (defs : FieldDefs) (method : Bytes) (rf : List Field) (input : Bytes) (conn : ConnEnd) :
    ClientOutcome :=
  open Classical in
  if h : ∃ out, (∃ d t a, out = ClientOutcome.response d t a) ∧
      ClientAllowedUnder lim clientChoices known cl defs method rf input conn out then
    Classical.choose h
  else Classical.choose (client_never_stuck lim clientChoices known cl defs method rf input conn
    clientChoices_strict.fold clientChoices_strict.noRequestLines clientChoices_strict.repeated)

theorem deliveringClient_allowed (lim : Limits) (known : Nat → Bool) (cl : ClientFieldLimit)
    (defs : FieldDefs) (method : Bytes) (rf : List Field) (input : Bytes) (conn : ConnEnd) :
    ClientAllowedUnder lim clientChoices known cl defs method rf input conn
      (deliveringClient lim known cl defs method rf input conn) := by
  unfold deliveringClient
  split
  next h => exact (Classical.choose_spec h).2
  next => exact Classical.choose_spec (client_never_stuck lim clientChoices known cl defs method
    rf input conn clientChoices_strict.fold clientChoices_strict.noRequestLines
    clientChoices_strict.repeated)

/-- The client's message rules are satisfiable: the delivering client, with
strict choices, generating within the example limits and processing field
lines as long as those, conforms. -/
theorem deliveringClient_conforms :
    ClientConforms (deliveringClient serverLimits exampleKnown exampleFieldLimit plainDefs)
      serverLimits exampleKnown exampleFieldLimit plainDefs :=
  ⟨Nat.le_refl _, fun method rf input conn =>
    ⟨clientChoices, deliveringClient_allowed _ _ _ _ method rf input conn⟩⟩

/-- Delivering the 204 is allowed, as itself, treated as 204. -/
theorem noContent_delivered (lim : Limits) :
    ClientAllowedUnder lim clientChoices exampleKnown exampleFieldLimit plainDefs (str "GET") []
      noContentInput .open (.response noContent 204 (.next [])) :=
  ClientFacts.allowed_response clientChoices_strict.fold clientChoices_strict.noRequestLines
    (noContent_recv clientChoices)
    (ClientFacts.deliversResponse_refl _ _ _ _ _ (fun f hf => by simp [noContent] at hf)
      (ClientFacts.no_cl_normalization clientChoices clientChoices_strict.repeated _ _ _ _
        (noContent_framing clientChoices)))
    (fun _ => rfl)

/-- And it does the work: on the 204 it delivers a response. -/
theorem deliveringClient_delivers : ∃ d t a,
    deliveringClient serverLimits exampleKnown exampleFieldLimit plainDefs (str "GET") []
      noContentInput .open = .response d t a := by
  have hex : ∃ out, (∃ d t a, out = ClientOutcome.response d t a) ∧
      ClientAllowedUnder serverLimits clientChoices exampleKnown exampleFieldLimit plainDefs
        (str "GET") [] noContentInput .open out :=
    ⟨_, ⟨_, _, _, rfl⟩, noContent_delivered serverLimits⟩
  unfold deliveringClient
  split
  next hh => exact (Classical.choose_spec hh).1
  next hn => exact absurd hex hn

/-! ## RFC 9110 2.3: closing does not drop a response within the client's lengths -/

/-- The client that closes whatever arrives. -/
def abortingClient : Bytes → List Field → Bytes → ConnEnd → ClientOutcome :=
  fun _ _ _ _ => .abort

/-- It does not conform, whatever its limits (of at least two octets of header
section and a 23-octet status-line), status codes, field limit, field
definitions and choices: the 204 is a complete valid response within its own
lengths, and RFC 9110 2.3 requires it to be able to parse and process it. -/
theorem abortingClient_refused (lim : Limits) (hlim : 2 ≤ lim.maxHeader)
    (hsl : 23 ≤ lim.maxStatusLine) (known : Nat → Bool)
    (cl : ClientFieldLimit) (defs : FieldDefs) :
    ¬ ClientConforms abortingClient lim known cl defs := by
  rintro ⟨-, h⟩
  obtain ⟨ch, hc⟩ := h (str "GET") [] noContentInput .open
  unfold abortingClient ClientAllowedUnder at hc
  obtain ⟨-, -, hc⟩ := hc
  rcases hc with ⟨_, _, _, _, _, hout, _⟩ | ⟨-, -, -, -, hw⟩ | ⟨_, _, _, _, _, _, hout⟩ |
      ⟨_, _, _, _, hout⟩ | ⟨_, _, _, _, _, _, _, hout⟩ | ⟨_, _, hout⟩ | ⟨_, _, _, _, hout⟩ |
      ⟨_, _, _, _, _, hout⟩
  all_goals first
    | exact absurd hout (by simp)
    | exact hw ⟨⟨_, _, noContent_recv ch⟩, noContent_within ch lim hlim hsl⟩

/-- With limits shorter than the 204's header section, closing on it is
allowed: RFC 9110 2.3 asks a client to process only the lengths it generates. -/
theorem noContent_abort_beyond (known : Nat → Bool) (cl : ClientFieldLimit) (defs : FieldDefs) :
    ClientAllowedUnder { serverLimits with maxHeader := 1 } clientChoices known cl defs
      (str "GET") [] noContentInput .open .abort := by
  have hsame : ∀ sl fs ah, respHeadDecodes clientChoices noContentInput sl fs ah →
      sl = noContentLine := fun sl fs ah hd =>
    (ClientFacts.respHeadDecodes_same clientChoices clientChoices_strict.toStrictLines
      clientChoices_strict.lenient _ _ _ _ _ _ _ (noContent_headDecodes clientChoices) hd).1
  refine ClientFacts.allowed_abort clientChoices_strict.fold clientChoices_strict.noRequestLines
    ?_ ?_ (Or.inl rfl) ?_
  · rintro ⟨sl, fs, ah, e, hd, hF⟩
    rw [hsame sl fs ah hd] at hF
    cases framing_204 _ _ _ hF
  · rintro ⟨sl, fs, ah, others, hd, hF, -⟩
    rw [hsame sl fs ah hd] at hF
    cases framing_204 _ _ _ hF
  · rintro ⟨-, start, fls, ah, -, -, ⟨hlen, -⟩, -⟩
    simp [CRLF] at hlen

/-- With a status-line limit shorter than the 204's status-line, closing on it
is allowed: RFC 9110 2.3 lets a client expect a received element to "fit within
a reasonable buffer size", and a client generates no status-line. -/
theorem noContent_abort_beyond_status (known : Nat → Bool) (cl : ClientFieldLimit)
    (defs : FieldDefs) :
    ClientAllowedUnder { serverLimits with maxStatusLine := 22 } clientChoices known cl defs
      (str "GET") [] noContentInput .open .abort := by
  have hsame : ∀ sl fs ah, respHeadDecodes clientChoices noContentInput sl fs ah →
      sl = noContentLine := fun sl fs ah hd =>
    (ClientFacts.respHeadDecodes_same clientChoices clientChoices_strict.toStrictLines
      clientChoices_strict.lenient _ _ _ _ _ _ _ (noContent_headDecodes clientChoices) hd).1
  refine ClientFacts.allowed_abort clientChoices_strict.fold clientChoices_strict.noRequestLines
    ?_ ?_ (Or.inl rfl) ?_
  · rintro ⟨sl, fs, ah, e, hd, hF⟩
    rw [hsame sl fs ah hd] at hF
    cases framing_204 _ _ _ hF
  · rintro ⟨sl, fs, ah, others, hd, hF, -⟩
    rw [hsame sl fs ah hd] at hF
    cases framing_204 _ _ _ hF
  · rintro ⟨-, hw⟩
    exact noContent_not_within_status _ rfl hw

end Http1Spec.Properties
