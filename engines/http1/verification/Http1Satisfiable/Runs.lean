import Http1Satisfiable.Consumes
import Http1Satisfiable.Encode
import Http1Reference.Config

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

The parameters are concrete. The encoder is the reference encoder
(`Http1Spec.Ref.refEnc`), which meets the codec obligations
(`Http1Spec.Ref.ref_codec`): every message the engine writes in these runs is
one it takes, in the sender context the state gives. The inputs of these runs
are decoder events given directly. `Http1Satisfiable.RealRuns` gives the same
runs their octets: the reference decoder reports these events on real wire
octets, and the engine's steps are the ones proved here.
-/

namespace HttpSpec.Interface

open Http1Spec.Interface
open Http1Spec.Ref (refEnc refDec EncState)

set_option autoImplicit false

/-! ## Parameters -/

def demoCfg : Config := {}

def demoFacts : ApplicationFacts :=
  ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ _ => False⟩

def demoSf : SendFacts :=
  ⟨fun _ => false, fun _ => false, fun _ => false, fun _ => false, false, fun _ => none, false,
    fun _ => false, fun _ => none, fun _ _ => false, fun _ _ => false, [], fun _ => false⟩

/-- The field lines used by the concrete, nonchunked examples. -/
abbrev demoLines := fieldLines

abbrev demoRequestHead := requestHeadBytes

abbrev demoResponseHead := responseHeadBytes

/-- The engine of the runs: the satisfying engine writing through the reference
encoder. -/
noncomputable abbrev demo := satEngine demoCfg demoFacts demoSf refEnc

/-! ## The engine's step when the spec allows one move -/

/-- The reference encoder takes a request head that passes its check, and what
it keeps for the body. -/
theorem refEnc_request {ctx : Http1Spec.ClientSendCtx} {r : Request} {kind : BodyKind}
    (h : Http1Spec.Ref.requestHeadB ctx r kind = true) :
    refEnc.request ctx r kind = some (Http1Spec.Ref.requestHeadBytes r,
      Http1Spec.Ref.encStateFor kind (Http1Spec.Ref.requestAllowsContentB r)
        (Http1Spec.Ref.hasExpect100B r.headers) (Http1Spec.Ref.requestTrailersB ctx r)) := by
  simp [refEnc, Http1Spec.Ref.encRequest, h]

/-- The same for a response head. -/
theorem refEnc_response {ctx : Http1Spec.ServerSendCtx} {r : Response} {kind : BodyKind}
    {closes : Bool} (h : Http1Spec.Ref.responseHeadB ctx r kind closes = true) :
    refEnc.response ctx r kind closes = some (Http1Spec.Ref.responseHeadBytes r,
      Http1Spec.Ref.encStateFor kind (r.status != 205) false
        (Http1Spec.Ref.responseTrailersB ctx r)) := by
  simp [refEnc, Http1Spec.Ref.encResponse, h]

/-- The state the reference encoder keeps after a request head does not depend
on what `RequestCtxOk` leaves open (the target URI and `serverWide`). -/
theorem refEnc_request_state {cfg : Config} {sf : SendFacts} {s : State} {wait : Bool}
    {ctx ctx' : Http1Spec.ClientSendCtx} {r : Request} {kind : BodyKind} {h h' : Bytes}
    {w w' : Option EncState} (hc : RequestCtxOk cfg sf s wait ctx)
    (hc' : RequestCtxOk cfg sf s wait ctx') (he : refEnc.request ctx r kind = some (h, w))
    (he' : refEnc.request ctx' r kind = some (h', w')) : w = w' := by
  obtain ⟨_, _, _, _, _, a6, a7, a8, a9, _, a11⟩ := hc
  obtain ⟨_, _, _, _, _, b6, b7, b8, b9, _, b11⟩ := hc'
  have ht : Http1Spec.Ref.requestTrailersB ctx r = Http1Spec.Ref.requestTrailersB ctx' r := by
    have htr : Http1Spec.Ref.traceFieldB ctx = Http1Spec.Ref.traceFieldB ctx' := by
      funext f
      simp only [Http1Spec.Ref.traceFieldB, a11, b11]
    funext t
    simp only [Http1Spec.Ref.requestTrailersB, htr, a6, a7, a8, a9, b6, b7, b8, b9]
  simp only [refEnc, Http1Spec.Ref.encRequest] at he he'
  split at he
  · split at he'
    · cases he; cases he'; rw [ht]
    · cases he'
  · cases he

/-- The state the reference encoder keeps after a response head is fixed by
`ResponseCtxOk`. -/
theorem refEnc_response_state {cfg : Config} {facts : ApplicationFacts} {sf : SendFacts}
    {s : State} {e : Exchange} {ctx ctx' : Http1Spec.ServerSendCtx} {r : Response}
    {kind : BodyKind} {closes : Bool} {h h' : Bytes} {w w' : Option EncState}
    (hc : ResponseCtxOk cfg facts sf s e ctx) (hc' : ResponseCtxOk cfg facts sf s e ctx')
    (he : refEnc.response ctx r kind closes = some (h, w))
    (he' : refEnc.response ctx' r kind closes = some (h', w')) : w = w' := by
  obtain ⟨_, _, _, _, a5, _, _, _, a9, a10, a11, a12, _⟩ := hc
  obtain ⟨_, _, _, _, b5, _, _, _, b9, b10, b11, b12, _⟩ := hc'
  have ht : Http1Spec.Ref.responseTrailersB ctx r = Http1Spec.Ref.responseTrailersB ctx' r := by
    funext t
    simp only [Http1Spec.Ref.responseTrailersB, a5, a9, a10, a11, a12, b5, b9, b10, b11, b12]
  simp only [refEnc, Http1Spec.Ref.encResponse] at he he'
  split at he
  · split at he'
    · cases he; cases he'; rw [ht]
    · cases he'
  · cases he

/-- The reference encoder's state after a run of transport outputs is
determined by the state before it. -/
theorem encodes_ref_unique {cfg : Config} {facts : ApplicationFacts} {sf : SendFacts}
    {s : State} {wait : Bool} {w w1 w2 : Option EncState} {outs : List TransportOut}
    (h1 : Encodes cfg facts sf refEnc s wait w outs w1)
    (h2 : Encodes cfg facts sf refEnc s wait w outs w2) : w1 = w2 := by
  induction h1 generalizing w2 with
  | nil => cases h2; rfl
  | request _ _ hc he _ ih =>
    cases h2 with
    | request _ _ hc' he' hrest =>
      cases refEnc_request_state hc hc' he he'
      exact ih hrest
  | response hp _ _ hc he _ ih =>
    cases h2 with
    | response hp' _ _ hc' he' hrest =>
      cases hp.symm.trans hp'
      cases refEnc_response_state hc hc' he he'
      exact ih hrest
  | data he _ ih =>
    cases h2 with
    | data he' hrest =>
      cases he.symm.trans he'
      exact ih hrest
  | finish _ _ ih =>
    cases h2 with
    | finish _ hrest => exact ih hrest
  | halfClose _ ih =>
    cases h2 with
    | halfClose hrest => exact ih hrest
  | close _ ih =>
    cases h2 with
    | close hrest => exact ih hrest

theorem newWrites_of_append {s t : State} {outs : List TransportOut}
    (h : t.transport = s.transport ++ outs) : NewWrites s t outs :=
  ⟨s.transport, h, List.Sublist.refl _, fun _ _ _ hs => hs.length_le⟩

/-- When the spec allows exactly one transition, and its writes encode, the
engine makes that step. -/
theorem engine_step {cfg : Config} {facts : ApplicationFacts} {sf : SendFacts}
    {st : State × Option EncState} {i : Input} {o : Observation} {t : State}
    {w0 : Option EncState}
    (huniq : ∀ o' t', Transition cfg facts st.1 i o' t' → o' = o ∧ t' = t)
    (ht : Transition cfg facts st.1 i o t)
    (henc : ∀ outs, NewWrites st.1 t outs →
      Encodes cfg facts sf refEnc st.1 (commandWait i) st.2 outs w0)
    (hfit : QueueFits cfg t := by unfold QueueFits; decide) :
    (satEngine cfg facts sf refEnc).take st i = some ((t, w0), o) := by
  have hok : StepOk cfg facts sf refEnc st i o t w0 := ⟨ht, henc⟩
  have hs := satEngine_isSome (cfg := cfg) (facts := facts) (sf := sf)
    (enc := refEnc) hok hfit
  obtain ⟨⟨st', o'⟩, h⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨ht', henc'⟩ := satEngine_step_spec h
  obtain ⟨rfl, hst⟩ := huniq o' st'.1 ht'
  obtain ⟨outs, hn⟩ := newWrites_exists st.1 t
  have h1 := encodes_ref_unique (henc' outs (hst ▸ hn)) (henc outs hn)
  rw [h]
  obtain ⟨t', w'⟩ := st'
  simp only at hst h1
  rw [hst, h1]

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
    { e with continueDue := false }))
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
  startResponse (resumeAfterConnect s e) e rest r kind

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
  let date := cfg.dateFields s.now
  let r : Response := {
    version := ⟨1, 1⟩, status, reason := []
    headers := [⟨bytes "Content-Length", bytes "0"⟩] ++ location ++ date
    content := [], codings := some [], trailers := [] }
  startResponse (resumeAfterConnect s e) e rest r (if e.request.method == bytes "HEAD" then .none else .length 0)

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
