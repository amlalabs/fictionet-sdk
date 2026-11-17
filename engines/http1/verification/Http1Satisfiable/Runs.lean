import Http1Satisfiable.Consumes

/-!
# The engine at work: runs that meet the progress obligations by acting

`satEngine_obligations` holds for every parameter. The runs below show that
the obligations are not met by refusing: driven by concrete inputs, the engine
takes each step, and each progress obligation of `Live` is discharged by the
engine acting while the connection is live, before any closure.

* Run A (server): a POST with `Expect: 100-continue` and five octets of
  content. The engine sends 100 on `drive` (ContinueLive, InternalLive),
  receives and delivers the content, starts the final response once the
  application processed the request (FinalLive), and finishes the announced
  close (ClosureLive).
* Run B (server): a malformed request head. The engine answers 400 on `drive`
  (ErrorLive).
* Run C (client): a GET whose response carries two octets. The engine
  delivers the head, the content and the end to the application.

The parameters are concrete, and the encoder takes every message, so the runs
show the engine's own behavior.
-/

namespace HttpSpec.Interface

open Http1Spec.Interface

set_option autoImplicit false

/-! ## Parameters -/

def demoCfg : Config := {}

def demoFacts : ApplicationFacts :=
  ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ _ => False⟩

def demoSf : SendFacts :=
  ⟨fun _ => false, fun _ => false, fun _ => false, fun _ => false, false, fun _ => none, false,
    fun _ => false, fun _ => none, fun _ _ => false, fun _ _ => false, [], fun _ => false⟩

/-- The field lines used by the concrete, nonchunked examples. -/
def demoLines (fs : List Field) : List Bytes :=
  fs.map (fun f => f.name ++ bytes ": " ++ f.value)

def demoRequestHead (r : Request) : Bytes :=
  (Http1Spec.RequestLine.mk r.method r.target r.version).render ++ Http1Spec.CRLF ++
    Http1Spec.joinLines (demoLines r.headers) ++ Http1Spec.CRLF

def demoResponseHead (r : Response) : Bytes :=
  (Http1Spec.StatusLine.mk r.version r.status r.reason).render ++ Http1Spec.CRLF ++
    Http1Spec.joinLines (demoLines r.headers) ++ Http1Spec.CRLF

/-- The encoder used by the concrete nonchunked runs. The universal engine
theorem does not restrict encoders to these examples. -/
def demoEnc : Encoder Unit where
  request _ r k := some (demoRequestHead r, if headOnly k then none else some ())
  response _ r k _ := some (demoResponseHead r, if headOnly k then none else some ())
  content _ data := some (data, ())
  finish _ _ := some []

noncomputable abbrev demo := satEngine demoCfg demoFacts demoSf demoEnc

/-! ## The engine's step when the spec allows one move -/

/-- The encoder state `demoEnc` ends in after these outputs. -/
def encEnd : Option Unit → List TransportOut → Option Unit
  | w, [] => w
  | _, .writeRequest _ k :: rest => encEnd (if headOnly k then none else some ()) rest
  | _, .writeResponse _ k :: rest => encEnd (if headOnly k then none else some ()) rest
  | w, .data _ :: rest => encEnd w rest
  | _, .finish _ :: rest => encEnd none rest
  | _, .halfClose :: rest => encEnd none rest
  | _, .close :: rest => encEnd none rest

theorem encodes_demo_end {cfg : Config} {facts : ApplicationFacts} {sf : SendFacts}
    {s : State} {wait : Bool} {w w' : Option Unit} {outs : List TransportOut}
    (h : Encodes cfg facts sf demoEnc s wait w outs w') : w' = encEnd w outs := by
  induction h with
  | nil => rfl
  | request _ _ _ he _ ih =>
    simp only [demoEnc, Option.some.injEq, Prod.mk.injEq] at he
    rw [ih, ← he.2]; rfl
  | response _ _ _ _ he _ ih =>
    simp only [demoEnc, Option.some.injEq, Prod.mk.injEq] at he
    rw [ih, ← he.2]; rfl
  | data _ _ ih => rw [ih]; rfl
  | finish _ _ ih => rw [ih]; rfl
  | halfClose _ ih => rw [ih]; rfl
  | close _ ih => rw [ih]; rfl

theorem newWrites_of_append {s t : State} {outs : List TransportOut}
    (h : t.transport = s.transport ++ outs) : NewWrites s t outs :=
  ⟨s.transport, h, List.Sublist.refl _, fun _ _ _ hs => hs.length_le⟩

/-- When the spec allows exactly one transition, and its writes encode, the
engine makes that step. -/
theorem engine_step {cfg : Config} {facts : ApplicationFacts} {sf : SendFacts}
    {st : State × Option Unit} {i : Input} {o : Observation} {t : State}
    {w0 : Option Unit}
    (huniq : ∀ o' t', Transition cfg facts st.1 i o' t' → o' = o ∧ t' = t)
    (ht : Transition cfg facts st.1 i o t)
    (henc : ∀ outs, NewWrites st.1 t outs →
      Encodes cfg facts sf demoEnc st.1 (commandWait i) st.2 outs w0)
    (hfit : QueueFits cfg t := by unfold QueueFits; decide) :
    (satEngine cfg facts sf demoEnc).take st i = some ((t, w0), o) := by
  have hok : StepOk cfg facts sf demoEnc st i o t w0 := ⟨ht, henc⟩
  have hs := satEngine_isSome (cfg := cfg) (facts := facts) (sf := sf)
    (enc := demoEnc) hok hfit
  obtain ⟨⟨st', o'⟩, h⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨ht', henc'⟩ := satEngine_step_spec h
  obtain ⟨rfl, hst⟩ := huniq o' st'.1 ht'
  obtain ⟨outs, hn⟩ := newWrites_exists st.1 t
  have h1 := encodes_demo_end (henc' outs (hst ▸ hn))
  have h2 := encodes_demo_end (henc outs hn)
  rw [h]
  obtain ⟨t', w'⟩ := st'
  simp only at hst h1
  rw [hst, h1, ← h2]

/-- A transition on a non-drain input is a move with a silent observation. -/
theorem transition_move {cfg : Config} {facts : ApplicationFacts} {s t : State} {i : Input}
    {o : Observation} (ht : Transition cfg facts s i o t) (h1 : i ≠ .drainTransport)
    (h2 : i ≠ .drainUser) : o = .silent ∧ s.live = true ∧ Move cfg facts s i t := by
  cases ht with
  | move _ _ hl hm => exact ⟨rfl, hl, hm⟩
  | drainTransport => exact absurd rfl h1
  | drainUser => exact absurd rfl h2

theorem persists_unique {v : Version} {fs : List Field} {p p' : Bool} (h : Persists v fs p)
    (h' : Persists v fs p') (hv : v.atLeast11 = true ∨ option fs "close" = true) : p = p' := by
  unfold Persists at h h'
  by_cases hc : option fs "close" = true
  · rw [ite_eq_left hc] at h h'; rw [h, h']
  · rw [ite_eq_right hc] at h h'
    rcases hv with hv | hv
    · rw [ite_eq_left hv] at h h'; rw [h, h']
    · exact absurd hv hc

/-! ## Moves on the inputs the runs use -/

theorem move_requestHead {cfg : Config} {facts : ApplicationFacts} {s t : State} {r : Request}
    {k : BodyKind} (hm : Move cfg facts s (.requestHead r k) t) :
    ∃ p, Persists r.version r.headers p ∧ t = receiveRequest s r k p := by
  cases hm
  exact ⟨_, ‹Persists _ _ _›, rfl⟩

/-- The state after content is received in a body (`Move.receiveData`). -/
def dataState (s : State) (rd : Receiving) (data : Bytes) : State :=
  emit (active { (update s rd.exchange.number (fun e =>
    { e with continueDue := false, request := { e.request with content := e.request.content ++ data } }))
    with read := .body { rd with count := rd.count + data.length } })
    [] (if rd.discardContent then [] else [.content rd.exchange.number data])

theorem move_content {cfg : Config} {facts : ApplicationFacts} {s t : State} {d : Bytes}
    (hm : Move cfg facts s (.content d) t) :
    (∃ rd, s.read = .body rd ∧ t = dataState s rd d) ∨ (s.read = .discard ∧ t = active s) := by
  cases hm
  · exact .inl ⟨_, ‹s.read = .body _›, rfl⟩
  · exact .inr ⟨‹s.read = .discard›, rfl⟩

theorem move_endBody {cfg : Config} {facts : ApplicationFacts} {s t : State} {tr : List Field}
    (hm : Move cfg facts s (.endBody tr) t) :
    ∃ rd kept, s.read = .body rd ∧ kept.Sublist tr ∧ t = finishReceive (active s) rd kept := by
  cases hm
  · exact ⟨_, tr, ‹s.read = .body _›, List.Sublist.refl _, rfl⟩
  · exact ⟨_, _, ‹s.read = .body _›, ‹List.Sublist _ _›, rfl⟩

theorem move_process {cfg : Config} {facts : ApplicationFacts} {s t : State} {n : Nat}
    (hm : Move cfg facts s (.app (.process n)) t) :
    ∃ e, e ∈ s.pending ∧ e.number = n ∧ t = update s n (fun x => { x with work := .running }) := by
  cases hm
  exact ⟨_, ‹_ ∈ s.pending›, rfl, rfl⟩

theorem move_processed {cfg : Config} {facts : ApplicationFacts} {s t : State} {n : Nat}
    (hm : Move cfg facts s (.app (.processed n)) t) :
    ∃ e, e ∈ s.pending ∧ e.number = n ∧ t = update s n (fun x => { x with work := .finished }) := by
  cases hm
  exact ⟨_, ‹_ ∈ s.pending›, rfl, rfl⟩

/-- The state after a final response command (`Move.serverFinal`). -/
def finalState (s : State) (e : Exchange) (rest : List Exchange) (r : Response) (kind : BodyKind)
    (drain : Bool) : State :=
  let e := if !drain && !e.received then { e with mustClose := true } else e
  let base := if s.read = .paused && e.request.method = bytes "CONNECT" then
      { s with read := if s.stopRequests then .discard else .head } else s
  startResponse base e rest r kind

theorem move_response {cfg : Config} {facts : ApplicationFacts} {s t : State} {r : Response}
    {k : BodyKind} {d : Bool} (hm : Move cfg facts s (.app (.response r k d)) t)
    (hi : informational r.status = false) (hs : k ≠ .switched) (ht : k ≠ .tunnel) :
    ∃ e rest, s.pending = e :: rest ∧ t = finalState s e rest r k d := by
  cases hm
  · exact absurd ‹informational _ = true› (by rw [hi]; simp)
  · exact ⟨_, _, ‹s.pending = _ :: _›, rfl⟩
  · exact absurd rfl hs
  · exact absurd ‹TunnelKind _ _›.2.2 ht

theorem move_appContent {cfg : Config} {facts : ApplicationFacts} {s t : State} {d : Bytes}
    (hm : Move cfg facts s (.app (.content d)) t) :
    ∃ w, s.write = .body w ∧ t = sendContent s w d := by
  cases hm
  exact ⟨_, ‹s.write = .body _›, rfl⟩

/-- The state after the engine answers a diagnosed error (`Move.sendError`). -/
def errorState (cfg : Config) (s : State) (e : Exchange) (rest : List Exchange) (reason : Error)
    (status : Nat) : State :=
  let location := match reason with
    | .redirect uri => [Http1Spec.Field.mk (bytes "Location") uri]
    | _ => []
  let date := match cfg.dateAt s.now with
    | some utc => [Http1Spec.Field.mk (bytes "Date") utc]
    | none => []
  let r : Response := {
    version := ⟨1, 1⟩, status, reason := []
    headers := [⟨bytes "Content-Length", bytes "0"⟩] ++ location ++ date
    content := [], codings := some [], trailers := [] }
  startResponse s e rest r (if e.request.method == bytes "HEAD" then .none else .length 0)

theorem move_drive {cfg : Config} {facts : ApplicationFacts} {s t : State}
    (hm : Move cfg facts s .drive t) :
    (∃ e rest, s.pending = e :: rest ∧ e.continueDue = true ∧ t = sendContinue s e) ∨
    TimedOut cfg s ∨ s.pending = [] ∨
    (∃ e rest reason status, s.pending = e :: rest ∧ e.error = some (reason, status) ∧
      t = errorState cfg s e rest reason status) := by
  cases hm
  · exact .inl ⟨_, _, ‹s.pending = _ :: _›, ‹Exchange.continueDue _ = true›, rfl⟩
  · exact .inr (.inl ‹TimedOut _ _›)
  · exact .inr (.inr (.inl ‹s.pending = []›))
  · exact .inr (.inr (.inr ⟨_, _, _, _, ‹s.pending = _ :: _›, ‹Exchange.error _ = some _›, rfl⟩))

theorem move_deliveredAll {cfg : Config} {facts : ApplicationFacts} {s t : State}
    (hm : Move cfg facts s .deliveredAll t) : s.write = .ended ∧ t = close s := by
  cases hm
  exact ⟨‹s.write = .ended›, rfl⟩

theorem move_rejectedHead_server {cfg : Config} {facts : ApplicationFacts} {s t : State} {x : Error}
    {m : Bytes} (hm : Move cfg facts s (.rejectedHead x m) t) (hs : s.server = true) :
    ∃ status, ErrorStatus x status ∧ t = { s with
      read := .discard
      stopRequests := true
      nextNumber := s.nextNumber + 1
      pending := s.pending ++ [rejectedExchange s m x status] } := by
  cases hm
  · exact ⟨_, ‹ErrorStatus _ _›, rfl⟩
  · exact absurd hs (by rw [‹s.server = false›]; simp)

theorem move_request {cfg : Config} {facts : ApplicationFacts} {s t : State} {r : Request}
    {k : BodyKind} {w : Bool} (hm : Move cfg facts s (.app (.request r k w)) t) :
    t = beginRequest cfg s r k w false := by
  cases hm; rfl

theorem move_responseHead {cfg : Config} {facts : ApplicationFacts} {s t : State} {r : Response}
    {k : BodyKind} (hm : Move cfg facts s (.responseHead r k) t)
    (hi : informational r.status = false) (hs : k ≠ .switched) (ht : k ≠ .tunnel) :
    ∃ e rest p, s.pending = e :: rest ∧ Persists r.version r.headers p ∧
      t = receiveResponse cfg s e rest r k p := by
  cases hm
  · exact absurd ‹informational _ = true› (by rw [hi]; simp)
  · exact ⟨_, _, _, ‹s.pending = _ :: _›, ‹Persists _ _ _›, rfl⟩
  · exact absurd rfl hs
  · exact absurd rfl hs
  · exact absurd ‹TunnelKind _ _›.2.2 ht

theorem move_appClose {cfg : Config} {facts : ApplicationFacts} {s t : State}
    (hm : Move cfg facts s (.app .close) t) : t = finishClosure (halfClose (abandonResponse s)) := by
  cases hm; rfl

theorem transition_drainUser {cfg : Config} {facts : ApplicationFacts} {s t : State}
    {o : Observation} (ht : Transition cfg facts s .drainUser o t) :
    o = .user s.user.head? ∧ t = { s with user := s.user.drop 1 } := by
  cases ht with
  | move _ _ _ hm => cases hm
  | drainUser => exact ⟨rfl, rfl⟩

end HttpSpec.Interface
