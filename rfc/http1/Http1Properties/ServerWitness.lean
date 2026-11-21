import Http1Properties.ServerNeverStuck

/-! # The server's message rules are met by a server that does the work

`ServerConforms` is the server side of the message rules: one set of limits,
at least the ones the server generates within (RFC 9110 2.3), and for every
progress, input and connection state an allowed outcome. A
server that delivers every request it may deliver and otherwise takes an
allowed outcome (`server_never_stuck`) conforms (`deliveringServer_conforms`),
and on a valid GET it delivers the request (`deliveringServer_delivers`). That
delivery is allowed (`get_accepted`): the GET is received as a request
(`get_recv`, RFC 9112 2-7) and no error the server must answer applies to it
(`noMandatory_complete`), each decided on the octets.

The server that does nothing, waiting whatever arrives, does not conform: once
the stream has ended it may not wait (`waitingServer_refused`); and on a whole
valid request on an open stream, waiting is not allowed either
(`get_not_wait`). A server that answers a request without Host by closing,
with no 400, is refused (`noHost_not_close`; RFC 9112 3.2: "A server MUST
respond with a 400 (Bad Request) status code to any HTTP/1.1 request message
that lacks a Host header field").
-/

namespace Http1Spec.Properties

open Http1Spec.Ref

theorem serverChoices_strict : StrictServer serverChoices :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- A whole HTTP/1.1 GET. -/
def getInput : Bytes := str "GET / HTTP/1.1\r\nHost: a\r\n\r\n"

/-- Its request-line. -/
def getLine : RequestLine := ⟨str "GET", .origin (str "/") none, http11⟩

/-- Its fields. -/
def getFields : List Field := [⟨str "Host", str "a"⟩]

/-- The request it carries. -/
def getRequest : Request :=
  ⟨str "GET", .origin (str "/") none, http11, [⟨str "Host", str "a"⟩], [], [], [], some (str "a")⟩

theorem get_head :
    headOf serverChoices true getInput = .complete (str "GET / HTTP/1.1") [str "Host: a"] [] := by
  decide

theorem get_decode : decodeHead (str "GET / HTTP/1.1") [str "Host: a"] = some (getLine, getFields) := by
  decide

theorem get_framing : framingF serverChoices ⟨true, [], 0, getFields⟩ = .ok .none := by
  rfl

/-- Every mandatory check passes on the GET's head. -/
theorem get_passed :
    ServerOkFacts.Passed serverLimits serverChoices plainConnection
      (headerTooLargeB serverLimits serverChoices getInput) (str "GET / HTTP/1.1") [str "Host: a"]
      getLine getFields .none where
  target := by decide
  ws := by decide
  fold := by decide
  decode := get_decode
  host := by decide
  framing := get_framing
  large := by decide
  connect := fun _ _ ht => by cases ht
  http := fun _ ht => by cases ht
  misdirected := by decide

/-- RFC 9112 2-7: the GET is received as `getRequest`, with nothing after it. -/
theorem get_recv :
    RecvRequest serverLimits serverChoices getInput .open getRequest []
      (closeRequired serverChoices http11 getFields) :=
  ServerOkFacts.recvRequest_passed serverChoices_strict get_head get_passed .open ReadBody.none
    (Nat.zero_le _) (fun _ h => by cases h)

/-- Delivering the GET is allowed. -/
theorem get_accepted : ∃ r rest close,
    ServerAllowedUnder serverLimits serverChoices chunkedOnly plainConnection plainDefs .fresh
      getInput .open (.accept r rest close) := by
  have hno := ServerOkFacts.noMandatory_complete serverChoices_strict get_head serverLimits
    (by decide) chunkedOnly .open (tctx := plainConnection) (by decide) (by decide) (by decide)
    get_decode (by decide) get_framing (by decide) (fun _ _ ht => by cases ht)
    (fun _ ht => by cases ht) (by decide) (fun _ h => by cases h)
  have hd := ServerOkFacts.delivers_request (defs := plainDefs) serverChoices_strict get_decode
    get_framing [] [] (fun _ hf => absurd hf List.not_mem_nil)
  refine ⟨{ deliverRequest getLine getFields .none with content := [], trailers := [] }, [], true, ?_⟩
  unfold ServerAllowedUnder
  dsimp only
  exact Or.inl ⟨getRequest, [], closeRequired serverChoices http11 getFields, _, _, get_recv, hno,
    rfl, hd, fun _ => rfl⟩

/-- An allowed delivery of a request means the request is received. -/
theorem recv_of_accept {lim : Limits} {ch : Choices} {u : TransferCoding → Bool}
    {tctx : TargetContext} {defs : FieldDefs} {input : Bytes} {conn : ConnEnd} {r : Request}
    {rest : Bytes} {close : Bool}
    (h : ServerAllowedUnder lim ch u tctx defs .fresh input conn (.accept r rest close)) :
    ∃ req rest mc, RecvRequest lim ch input conn req rest mc := by
  unfold ServerAllowedUnder at h
  dsimp only at h
  rcases h with ⟨req, rest, mc, _, _, hr, _⟩ | h | h | h | h | h | h | h
  · exact ⟨req, rest, mc, hr⟩
  all_goals (exfalso; simp [AnswersError] at h)

/-- The do-nothing server, waiting, is refused on the whole GET. -/
theorem get_not_wait :
    ¬ ServerAllowedUnder serverLimits serverChoices chunkedOnly plainConnection plainDefs .fresh
      getInput .open .wait := by
  intro hw
  unfold ServerAllowedUnder at hw
  dsimp only at hw
  rcases hw with h | h | h | h | h | ⟨_, ⟨hn, _⟩, _⟩ | h | h
  all_goals first
    | exact hn ⟨_, _, _, get_recv⟩
    | (exfalso; simp [AnswersError] at h)

/-- The server that waits whatever arrives. -/
def waitingServer : Progress → Bytes → ConnEnd → ServerOutcome := fun _ _ _ => .wait

/-- It does not conform, for any coding, target context or field definitions:
once the client has closed, waiting is not an allowed outcome. -/
theorem waitingServer_refused (understood : TransferCoding → Bool) (tctx : TargetContext)
    (defs : FieldDefs) (own : Limits) : ¬ ServerConforms waitingServer understood tctx defs own := by
  rintro ⟨_, lim, -, h⟩
  obtain ⟨ch, hw⟩ := h .fresh [] .closed
  unfold waitingServer ServerAllowedUnder at hw
  dsimp only at hw
  rcases hw with h | h | h | h | h | h | h | h
  all_goals (exfalso; simp [AnswersError] at h)

/-- An HTTP/1.1 request without Host. -/
def noHostInput : Bytes := str "GET / HTTP/1.1\r\n\r\n"

theorem noHost_error :
    RequestErrorAt serverLimits serverChoices chunkedOnly plainConnection noHostInput .open .host := by
  have hc : headOf serverChoices true noHostInput = .complete (str "GET / HTTP/1.1") [] [] := by
    decide
  have hd : decodeHead (str "GET / HTTP/1.1") [] =
      some (⟨str "GET", .origin (str "/") none, http11⟩, []) := by decide
  refine ⟨_, _, _, ServerOkFacts.decodes_intro serverChoices_strict hc hd, ?_⟩
  rintro ⟨h, _, _⟩
  exact absurd (h rfl) (by decide)

/-- Closing, with no 400, is refused on the request without Host. -/
theorem noHost_not_close :
    ¬ ServerAllowedUnder serverLimits serverChoices chunkedOnly plainConnection plainDefs .fresh
      noHostInput .open .closeQuietly := by
  intro hw
  unfold ServerAllowedUnder at hw
  dsimp only at hw
  rcases hw with h | h | h | ⟨_, hn, _⟩ | h | h | h | h
  all_goals first
    | exact hn ⟨.host, noHost_error, rfl⟩
    | (exfalso; simp [AnswersError] at h)

/-! ## A conforming server that delivers -/

/-- Deliver the request when delivering is allowed; otherwise an allowed
outcome. -/
noncomputable def deliveringServer (lim : Limits) (understood : TransferCoding → Bool)
    (tctx : TargetContext) (defs : FieldDefs) (ch : Choices) (prog : Progress) (input : Bytes)
    (conn : ConnEnd) : ServerOutcome :=
  open Classical in
  if h : ∃ out, (∃ r rest c, out = .accept r rest c) ∧
      ServerAllowedUnder lim ch understood tctx defs prog input conn out then
    Classical.choose h
  else Classical.choose (server_never_stuck lim ch understood tctx defs prog input conn)

theorem deliveringServer_allowed (lim : Limits) (understood : TransferCoding → Bool)
    (tctx : TargetContext) (defs : FieldDefs) (ch : Choices) (prog : Progress) (input : Bytes)
    (conn : ConnEnd) :
    ServerAllowedUnder lim ch understood tctx defs prog input conn
      (deliveringServer lim understood tctx defs ch prog input conn) := by
  unfold deliveringServer
  split
  next h => exact (Classical.choose_spec h).2
  next => exact Classical.choose_spec (server_never_stuck lim ch understood tctx defs prog input conn)

/-- The server's message rules are satisfiable: the delivering server, with
strict choices and the example limits, generating within those limits,
conforms. -/
theorem deliveringServer_conforms :
    ServerConforms
      (deliveringServer serverLimits chunkedOnly plainConnection plainDefs serverChoices)
      chunkedOnly plainConnection plainDefs serverLimits :=
  ⟨fun tc ⟨hc, hp⟩ => by simp [chunkedOnly, hc, hp],
    serverLimits, ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩, fun prog input conn =>
      ⟨serverChoices, deliveringServer_allowed _ _ _ _ _ prog input conn⟩⟩

/-- And it does the work: it delivers the GET. -/
theorem deliveringServer_delivers : ∃ r rest c,
    deliveringServer serverLimits chunkedOnly plainConnection plainDefs serverChoices .fresh
      getInput .open = .accept r rest c := by
  obtain ⟨r, rest, close, h⟩ := get_accepted
  have hex : ∃ out, (∃ r rest c, out = .accept r rest c) ∧
      ServerAllowedUnder serverLimits serverChoices chunkedOnly plainConnection plainDefs .fresh
        getInput .open out :=
    ⟨_, ⟨r, rest, close, rfl⟩, h⟩
  unfold deliveringServer
  split
  next hh => exact (Classical.choose_spec hh).1
  next hn => exact absurd hex hn

end Http1Spec.Properties
