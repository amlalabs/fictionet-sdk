import Http1Satisfiable.Runs

/-!
# Run A: 100-continue, a processed request, a final response that closes

A server receives `POST / HTTP/1.1` with `Expect: 100-continue` and
`Content-Length: 5`. On `drive` the engine sends 100 at once (RFC 9110
10.1.1). It receives the five octets, delivers the request to the
application, which processes it; the final response announces close and the
engine finishes it and closes its side (RFC 9112 9.6). Then the transport
reports delivery and the connection closes.
-/

namespace HttpSpec.Interface

open Http1Spec.Interface
open Http1Spec.Ref (refEnc refDec EncState)

set_option autoImplicit false

/-! ## Driving the engine -/

/-- The engine's states under a sequence of inputs. -/
noncomputable def engRun (inputs : Nat → Input) (st0 : State × Option EncState) :
    Nat → State × Option EncState
  | 0 => st0
  | n + 1 => match demo.take (engRun inputs st0 n) (inputs n) with
    | some (st', _) => st'
    | none => engRun inputs st0 n

noncomputable def engObs (inputs : Nat → Input) (st0 : State × Option EncState) (n : Nat) :
    Observation :=
  match demo.take (engRun inputs st0 n) (inputs n) with
  | some (_, o) => o
  | none => .silent

theorem engRun_succ {inputs : Nat → Input} {st0 : State × Option EncState} {n : Nat}
    {st' : State × Option EncState} {o : Observation}
    (h : demo.take (engRun inputs st0 n) (inputs n) = some (st', o)) :
    engRun inputs st0 (n + 1) = st' ∧ engObs inputs st0 n = o := by
  constructor
  · show (match demo.take (engRun inputs st0 n) (inputs n) with
      | some (st', _) => st' | none => engRun inputs st0 n) = st'
    rw [h]
  · unfold engObs; rw [h]

/-- The run of the spec the engine makes when it takes every input. -/
noncomputable def engineRun (inputs : Nat → Input) (st0 : State × Option EncState)
    (h0 : ∃ srv rec, st0.1 = initial srv rec)
    (hsome : ∀ n, (demo.take (engRun inputs st0 n) (inputs n)).isSome = true) :
    Run demoCfg demoFacts where
  state n := (engRun inputs st0 n).1
  input := inputs
  observation := engObs inputs st0
  start := by obtain ⟨srv, rec, h⟩ := h0; exact ⟨srv, rec, h⟩
  step n := by
    obtain ⟨⟨st', o⟩, h⟩ := Option.isSome_iff_exists.mp (hsome n)
    obtain ⟨h1, h2⟩ := engRun_succ h
    rw [h1, h2]
    exact (satEngine_step_spec h).1

/-- Every run that ends the connection meets `Live`: each obligation is met at
the latest when the connection is no longer live. -/
theorem live_of_dead (r : Run demoCfg demoFacts) (K : Nat) (hd : ∀ n, K ≤ n → (r.state n).live = false) :
    Live r := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n _ _; exact ⟨max n K, Nat.le_max_left _ _, .inr (.inl (hd _ (Nat.le_max_right _ _)))⟩
  · intro n _ _ _ _ _; exact ⟨max n K, Nat.le_max_left _ _, .inl (hd _ (Nat.le_max_right _ _))⟩
  · intro n _ _ _ _; exact ⟨max n K, Nat.le_max_left _ _, .inl (hd _ (Nat.le_max_right _ _))⟩
  · intro n _ _ _ _ _; exact ⟨max n K, Nat.le_max_left _ _, .inl (hd _ (Nat.le_max_right _ _))⟩
  · intro n _ _ _; exact ⟨max n K, Nat.le_max_left _ _, .inr (hd _ (Nat.le_max_right _ _))⟩
  · intro n _ _ _ _ _ _; exact ⟨max n K, Nat.le_max_left _ _, .inl (hd _ (Nat.le_max_right _ _))⟩

/-- After the connection closed, draining the application FIFO is the only step. -/
theorem drain_step (st : State × Option EncState) (hf : QueueFits demoCfg st.1) :
    demo.take st .drainUser = some (({ st.1 with user := st.1.user.drop 1 }, st.2),
      .user st.1.user.head?) := by
  refine engine_step (fun o' t' h => transition_drainUser h) (.drainUser _) ?_
    (CapacityExamples.drain_user_fits _ _ hf)
  intro outs hn
  rw [newWrites_unique hn (newWrites_of_append (outs := []) (by simp))]
  exact .nil _

/-- The sender context of a response is the request it answers (no clock). -/
def respCtx (e : Exchange) : Http1Spec.ServerSendCtx :=
  { method := e.request.method, requestVersion := e.request.version,
    requestFields := e.request.headers,
    getLength := if e.error.isSome then some 0 else demoSf.getLength e.request,
    listBased := demoSf.listBased, trailerAllowed := demoSf.trailerAllowed, persistent := true,
    connectionSpecific := demoSf.connectionSpecific, endToEnd := demoSf.endToEnd,
    layerBelow := demoSf.layerBelow, prefers := demoSf.prefers,
    upgradeAcceptable := demoSf.upgradeAcceptable, hasClock := false, clockNow := none,
    beforeContentRead := !e.received,
    clientNeedsDowngrade := demoSf.clientNeedsDowngrade e.request, honorsRequest := fun _ => false }

theorem respCtx_ok (s : State) (e : Exchange) : ResponseCtxOk demoCfg demoFacts demoSf s e (respCtx e) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ => ⟨(fun h => Bool.noConfusion h), (fun h => False.elim h)⟩⟩

/-! ## The scenario -/

def postReq : Request :=
  { method := bytes "POST", target := .origin (bytes "/") none, version := ⟨1, 1⟩,
    headers := [⟨bytes "Host", bytes "a"⟩, ⟨bytes "Expect", bytes "100-continue"⟩,
      ⟨bytes "Content-Length", bytes "5"⟩],
    content := [], codings := [], trailers := [], hostInfo := some (bytes "a") }

def okClose : Response :=
  { version := ⟨1, 1⟩, status := 200, reason := bytes "OK",
    headers := [⟨bytes "Content-Length", bytes "2"⟩, ⟨bytes "Connection", bytes "close"⟩],
    content := [], codings := some [], trailers := [] }

def inputsA : Nat → Input
  | 0 => .requestHead postReq (.length 5)
  | 1 => .drive
  | 2 => .content (bytes "hello")
  | 3 => .endBody []
  | 4 => .app (.process 0)
  | 5 => .app (.processed 0)
  | 6 => .app (.response okClose (.length 2) true)
  | 7 => .app (.content (bytes "ok"))
  | 8 => .deliveredAll
  | _ => .drainUser

/-- The steps of a state on its oldest exchange. -/
def onHead (f : State → Exchange → List Exchange → State) (s : State) : State :=
  match s.pending with
  | e :: rest => f s e rest
  | [] => s

def onWrite (f : State → Sending → State) (s : State) : State :=
  match s.write with
  | .body w => f s w
  | _ => s

def onRead (f : State → Receiving → State) (s : State) : State :=
  match s.read with
  | .body rd => f s rd
  | _ => s

def a0 : State := initial true none
def a1 : State := receiveRequest a0 postReq (.length 5) true
def a2 : State := onHead (fun s e _ => sendContinue s e) a1
def a3 : State := onRead (fun s rd => dataState s rd (bytes "hello")) a2
def a4 : State := onRead (fun s rd => finishReceive (active s) rd []) a3
def a5 : State := update a4 0 (fun x => { x with work := .running })
def a6 : State := update a5 0 (fun x => { x with work := .finished })
def a7 : State := onHead (fun s e rest => finalState s e rest okClose (.length 2) true) a6
def a8 : State := onWrite (fun s w => sendContent s w (bytes "ok")) a7
def a9 : State := close a8

theorem persists_post : Persists postReq.version postReq.headers true := by
  unfold Persists; rw [ite_eq_right (by decide), ite_eq_left (by decide)]

theorem stepA0 : demo.take (a0, none) (inputsA 0) = some ((a1, none), .silent) := by
  have hmv : ∀ t, Move demoCfg demoFacts a0 (inputsA 0) t → t = a1 := by
    intro t hm
    obtain ⟨p, hp, rfl⟩ := move_requestHead hm
    rw [persists_unique hp persists_post (.inl (by decide))]
    rfl
  refine engine_step (fun o' t' h => ?_) (.move _ _ _ rfl (.serverHead a0 postReq (.length 5) true
    rfl rfl rfl rfl rfl persists_post (by decide) (by decide) rfl)) ?_
  · obtain ⟨ho, _, hm⟩ := transition_move h (by decide) (by decide)
    exact ⟨ho, hmv t' hm⟩
  · intro outs hn
    rw [newWrites_unique hn (newWrites_of_append (outs := []) (by rfl))]
    exact .nil _


def rdA : Receiving := { exchange := exchange a0 postReq (.length 5) true, kind := .length 5 }
def rdA3 : Receiving := { rdA with count := rdA.count + (bytes "hello").length }

theorem a1_pending : a1.pending = [exchange a0 postReq (.length 5) true] := rfl
theorem a2_read : a2.read = .body rdA := rfl
theorem a3_read : a3.read = .body rdA3 := rfl

theorem stepA1 : demo.take (a1, none) (inputsA 1) = some ((a2, none), .silent) := by
  have hmv : ∀ t, Move demoCfg demoFacts a1 (inputsA 1) t → t = a2 := by
    intro t hm
    rcases move_drive hm with ⟨e, rest, hp, _, rfl⟩ | ⟨d, hd, _⟩ | hp | ⟨e, rest, r, st, hp, he, rfl⟩
    · rw [a1_pending] at hp; cases hp; rfl
    · cases hd
    · cases hp
    · rw [a1_pending] at hp; cases hp; cases he
  refine engine_step (fun o' t' h => ?_) (.move _ _ _ rfl
    (.continueNow a1 (exchange a0 postReq (.length 5) true) [] rfl rfl a1_pending rfl rfl)) ?_
  · obtain ⟨ho, _, hm⟩ := transition_move h (by decide) (by decide)
    exact ⟨ho, hmv t' hm⟩
  · intro outs hn
    rw [newWrites_unique hn (newWrites_of_append (outs := [.writeResponse continueResponse .none]) rfl)]
    exact .response (e := exchange a0 postReq (.length 5) true) (rest := []) a1_pending rfl rfl
      (respCtx_ok _ _) (refEnc_response (by decide +kernel)) (.nil _)

theorem stepA2 : demo.take (a2, none) (inputsA 2) = some ((a3, none), .silent) := by
  have hmv : ∀ t, Move demoCfg demoFacts a2 (inputsA 2) t → t = a3 := by
    intro t hm
    rcases move_content hm with ⟨rd, hr, rfl⟩ | ⟨hr, _⟩
    · rw [a2_read] at hr; cases hr; rfl
    · rw [a2_read] at hr; cases hr
  refine engine_step (fun o' t' h => ?_) (.move _ _ _ rfl
    (.receiveData a2 rdA (bytes "hello") a2_read (by simp [CanTakeData, rdA]; decide))) ?_
  · obtain ⟨ho, _, hm⟩ := transition_move h (by decide) (by decide)
    exact ⟨ho, hmv t' hm⟩
  · intro outs hn
    rw [newWrites_unique hn (newWrites_of_append (outs := []) rfl)]
    exact .nil _

theorem stepA3 : demo.take (a3, none) (inputsA 3) = some ((a4, none), .silent) := by
  have hmv : ∀ t, Move demoCfg demoFacts a3 (inputsA 3) t → t = a4 := by
    intro t hm
    obtain ⟨rd, kept, hr, hk, rfl⟩ := move_endBody hm
    rw [a3_read] at hr; cases hr
    rw [List.sublist_nil.mp hk]
    rfl
  refine engine_step (fun o' t' h => ?_) (.move _ _ _ rfl
    (.receiveEnd a3 rdA3 [] a3_read (by simp [CanEnd, rdA3, rdA]; decide))) ?_
  · obtain ⟨ho, _, hm⟩ := transition_move h (by decide) (by decide)
    exact ⟨ho, hmv t' hm⟩
  · intro outs hn
    rw [newWrites_unique hn (newWrites_of_append (outs := []) rfl)]
    exact .nil _

/-- The default exchange the definitions below never use: every pending list
they read is non-empty. -/
def dflt : Exchange := exchange a0 postReq (.length 5) true

def e4 : Exchange := a4.pending.headD dflt
def e5 : Exchange := a5.pending.headD dflt
def e6 : Exchange := a6.pending.headD dflt
def w7 : Sending :=
  match a7.write with
  | .body w => w
  | _ => ⟨dflt, .none, 0, false, none, false, true⟩

theorem a4_pending : a4.pending = [e4] := rfl
theorem a5_pending : a5.pending = [e5] := rfl
theorem a6_pending : a6.pending = [e6] := rfl
theorem a7_write : a7.write = .body w7 := rfl

theorem canTake_length (n c s : Nat) (h1 : 0 < s) (h2 : c + s ≤ n) :
    CanTakeData (.length n) c s := ⟨h1, h2⟩

theorem stepA4 : demo.take (a4, none) (inputsA 4) = some ((a5, none), .silent) := by
  have hmv : ∀ t, Move demoCfg demoFacts a4 (inputsA 4) t → t = a5 := by
    intro t hm
    obtain ⟨e, _, _, rfl⟩ := move_process hm
    rfl
  have hcan : CanProcess demoFacts a4 e4 := by
    refine ⟨rfl, (fun l hl => by cases hl), rfl, rfl, ?_, ?_⟩
    · intro x hx hlt; rw [a4_pending] at hx; simp at hx; subst hx; exact absurd hlt (Nat.lt_irrefl _)
    · intro x hx hrun; rw [a4_pending] at hx; simp at hx; subst hx; cases hrun
  have hmove : Move demoCfg demoFacts a4 (inputsA 4) a5 :=
    Move.process a4 e4 rfl (by rw [a4_pending]; simp) hcan
  refine engine_step (fun o' t' h => ?_) (.move _ _ _ rfl hmove) ?_
  · obtain ⟨ho, _, hm⟩ := transition_move h (by decide) (by decide)
    exact ⟨ho, hmv t' hm⟩
  · intro outs hn
    rw [newWrites_unique hn (newWrites_of_append (outs := []) rfl)]
    exact .nil _

theorem stepA5 : demo.take (a5, none) (inputsA 5) = some ((a6, none), .silent) := by
  have hmv : ∀ t, Move demoCfg demoFacts a5 (inputsA 5) t → t = a6 := by
    intro t hm
    obtain ⟨e, _, _, rfl⟩ := move_processed hm
    rfl
  have hmove : Move demoCfg demoFacts a5 (inputsA 5) a6 :=
    Move.processed a5 e5 rfl (by rw [a5_pending]; simp) rfl rfl
  refine engine_step (fun o' t' h => ?_) (.move _ _ _ rfl hmove) ?_
  · obtain ⟨ho, _, hm⟩ := transition_move h (by decide) (by decide)
    exact ⟨ho, hmv t' hm⟩
  · intro outs hn
    rw [newWrites_unique hn (newWrites_of_append (outs := []) rfl)]
    exact .nil _

/-- What the reference encoder keeps after the head of the final response: two
octets of content are owed. -/
def encA7 : Option EncState :=
  Http1Spec.Ref.encStateFor (.length 2) (okClose.status != 205) false
    (Http1Spec.Ref.responseTrailersB (respCtx e6) okClose)

theorem stepA6 : demo.take (a6, none) (inputsA 6) = some ((a7, encA7), .silent) := by
  have hmv : ∀ t, Move demoCfg demoFacts a6 (inputsA 6) t → t = a7 := by
    intro t hm
    obtain ⟨e, rest, hp, rfl⟩ := move_response hm (by decide) (by decide) (by decide)
    rw [a6_pending] at hp
    cases hp
    rfl
  have hmay : MayCloseLocally a6 :=
    .inr (by intro x hx; rw [a6_pending] at hx; simp at hx; subst hx; rfl)
  have hmove : Move demoCfg demoFacts a6 (inputsA 6) a7 :=
    Move.serverFinal a6 e6 [] okClose (.length 2) true rfl rfl a6_pending rfl (by decide)
      (by decide) (by decide) rfl (fun _ => hmay) (fun h => absurd h (by decide))
  refine engine_step (fun o' t' h => ?_) (.move _ _ _ rfl hmove) ?_
  · obtain ⟨ho, _, hm⟩ := transition_move h (by decide) (by decide)
    exact ⟨ho, hmv t' hm⟩
  · intro outs hn
    have ht : a7.transport = a6.transport ++ [.writeResponse okClose (.length 2)] := rfl
    rw [newWrites_unique hn (newWrites_of_append ht)]
    exact .response (e := e6) (rest := []) a6_pending rfl rfl (respCtx_ok _ _)
      (refEnc_response (by decide +kernel)) (.nil _)

theorem stepA7 : demo.take (a7, encA7) (inputsA 7) = some ((a8, none), .silent) := by
  have hmv : ∀ t, Move demoCfg demoFacts a7 (inputsA 7) t → t = a8 := by
    intro t hm
    obtain ⟨w', hw', rfl⟩ := move_appContent hm
    rw [a7_write] at hw'
    cases hw'
    rfl
  have hmove : Move demoCfg demoFacts a7 (inputsA 7) a8 :=
    Move.sendData a7 w7 (bytes "ok") a7_write rfl (canTake_length 2 0 _ (by decide) (by decide))
  refine engine_step (fun o' t' h => ?_) (.move _ _ _ rfl hmove) ?_
  · obtain ⟨ho, _, hm⟩ := transition_move h (by decide) (by decide)
    exact ⟨ho, hmv t' hm⟩
  · intro outs hn
    have ht : a8.transport = a7.transport ++ [.data (bytes "ok"), .finish [], .halfClose] := rfl
    rw [newWrites_unique hn (newWrites_of_append ht)]
    exact .data rfl (.finish rfl (.halfClose (.nil _)))

theorem a8_write : a8.write = .ended ∧ a8.live = true ∧ a8.server = true := ⟨rfl, rfl, rfl⟩

theorem stepA8 : demo.take (a8, none) (inputsA 8) = some ((a9, none), .silent) := by
  have hmv : ∀ t, Move demoCfg demoFacts a8 (inputsA 8) t → t = a9 := by
    intro t hm
    obtain ⟨_, rfl⟩ := move_deliveredAll hm
    rfl
  refine engine_step (fun o' t' h => ?_) (.move _ _ _ a8_write.2.1 (.finishTransport a8 a8_write.1)) ?_
  · obtain ⟨ho, _, hm⟩ := transition_move h (by decide) (by decide)
    exact ⟨ho, hmv t' hm⟩
  · intro outs hn
    have ht : a9.transport = a8.transport ++ [.close] := rfl
    rw [newWrites_unique hn (newWrites_of_append ht)]
    exact .close (.nil _)

/-! ## Run A -/

def stA : Nat → State × Option EncState
  | 0 => (a0, none)
  | 1 => (a1, none)
  | 2 => (a2, none)
  | 3 => (a3, none)
  | 4 => (a4, none)
  | 5 => (a5, none)
  | 6 => (a6, none)
  | 7 => (a7, encA7)
  | 8 => (a8, none)
  | n + 9 => ({ a9 with user := a9.user.drop n }, none)

theorem engRunA : ∀ n, engRun inputsA (a0, none) n = stA n
  | 0 => rfl
  | 1 => (engRun_succ (by rw [engRunA 0]; exact stepA0)).1
  | 2 => (engRun_succ (by rw [engRunA 1]; exact stepA1)).1
  | 3 => (engRun_succ (by rw [engRunA 2]; exact stepA2)).1
  | 4 => (engRun_succ (by rw [engRunA 3]; exact stepA3)).1
  | 5 => (engRun_succ (by rw [engRunA 4]; exact stepA4)).1
  | 6 => (engRun_succ (by rw [engRunA 5]; exact stepA5)).1
  | 7 => (engRun_succ (by rw [engRunA 6]; exact stepA6)).1
  | 8 => (engRun_succ (by rw [engRunA 7]; exact stepA7)).1
  | 9 => (engRun_succ (by rw [engRunA 8]; exact stepA8)).1
  | n + 10 => by
    rw [(engRun_succ (n := n + 9) (by rw [engRunA (n + 9)]; exact drain_step _ (CapacityExamples.drop_user_fits demoCfg a9 n (by unfold QueueFits; decide)))).1]
    simp [stA, List.drop_drop]

theorem stepA_some (n : Nat) : (demo.take (engRun inputsA (a0, none) n) (inputsA n)).isSome = true := by
  rw [engRunA n]
  match n with
  | 0 => show (demo.take (a0, none) _).isSome = true; rw [stepA0]; rfl
  | 1 => show (demo.take (a1, none) _).isSome = true; rw [stepA1]; rfl
  | 2 => show (demo.take (a2, none) _).isSome = true; rw [stepA2]; rfl
  | 3 => show (demo.take (a3, none) _).isSome = true; rw [stepA3]; rfl
  | 4 => show (demo.take (a4, none) _).isSome = true; rw [stepA4]; rfl
  | 5 => show (demo.take (a5, none) _).isSome = true; rw [stepA5]; rfl
  | 6 => show (demo.take (a6, none) _).isSome = true; rw [stepA6]; rfl
  | 7 => show (demo.take (a7, encA7) _).isSome = true; rw [stepA7]; rfl
  | 8 => show (demo.take (a8, none) _).isSome = true; rw [stepA8]; rfl
  | n + 9 => rw [show inputsA (n + 9) = .drainUser by rfl, drain_step _ (CapacityExamples.drop_user_fits demoCfg a9 n (by unfold QueueFits; decide))]; rfl

noncomputable def runA : Run demoCfg demoFacts :=
  engineRun inputsA (a0, none) ⟨true, none, rfl⟩ stepA_some

theorem runA_state (n : Nat) : runA.state n = (stA n).1 := by
  show (engRun inputsA (a0, none) n).1 = _
  rw [engRunA]


/-! ## What Run A shows -/

/-- Run A meets every progress obligation. -/
theorem runA_live : Live runA := by
  refine live_of_dead runA 9 (fun n hn => ?_)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
  rw [runA_state]
  rfl

/-- InternalLive and ContinueLive by action: in state 1 the request with
`Expect: 100-continue` owes a 100 and `drive` is enabled; the input at 1 is
`drive`; in state 2, still live, the 100 is queued and nothing is owed. -/
theorem runA_continue :
    (runA.state 1).live = true ∧ (runA.state 1).pending = [dflt] ∧ dflt.continueDue = true ∧
    (∃ t, Move demoCfg demoFacts (runA.state 1) .drive t) ∧ runA.input 1 = .drive ∧
    (runA.state 2).live = true ∧
    (∀ x ∈ (runA.state 2).pending, x.number = dflt.number → x.continueDue = false) ∧
    (runA.state 2).transport = [.writeResponse continueResponse .none] := by
  rw [runA_state 1, runA_state 2]
  refine ⟨rfl, rfl, rfl, ⟨_, .continueNow a1 dflt [] rfl rfl a1_pending rfl rfl⟩, rfl, rfl, ?_, rfl⟩
  decide

/-- The request reaches the application: head, content and end, in order. -/
theorem runA_delivered :
    (runA.state 4).user = [.requestHead 0 postReq, .content 0 (bytes "hello"), .endMessage 0 []] := by
  rw [runA_state 4]
  rfl

/-- FinalLive by action: in state 4 the exchange got 100 and its content; in
state 7, still live, its final response is queued and nothing is owed. -/
theorem runA_final :
    e4 ∈ (runA.state 4).pending ∧ e4.sent100 = true ∧ e4.received = true ∧
    (runA.state 7).live = true ∧ (runA.state 7).pending = [] ∧
    (runA.state 7).transport =
      [.writeResponse continueResponse .none, .writeResponse okClose (.length 2)] := by
  rw [runA_state 4, runA_state 7]
  exact ⟨by rw [show (stA 4).1 = a4 from rfl, a4_pending]; simp, rfl, rfl, rfl, rfl, rfl⟩

/-- ClosureLive by action: the response announced close; once its content is
written the engine ends its writing side, while the connection is still live. -/
theorem runA_closure :
    (runA.state 7).write = .body w7 ∧ w7.closing = true ∧
    (runA.state 8).write = .ended ∧ (runA.state 8).live = true ∧
    (runA.state 8).transport = [.writeResponse continueResponse .none,
      .writeResponse okClose (.length 2), .data (bytes "ok"), .finish [], .halfClose] := by
  rw [runA_state 7, runA_state 8]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end HttpSpec.Interface
