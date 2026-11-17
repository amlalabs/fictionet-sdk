import Http1Satisfiable.RunA

/-!
# Run B: a malformed request is answered; Run C: a client receives a response

Run B: a server's decoder rejects a request head (RFC 9112 2.2). On `drive`
the engine sends 400 with `Connection: close` and ends its writing side
(RFC 9112 2.2, 9.6). Then the transport reports delivery and the connection
closes.

Run C: a client sends `GET / HTTP/1.1`; the response has
`Content-Length: 2`. The engine delivers the response head, its content and
its end to the application. Then the application closes the connection.
-/

namespace HttpSpec.Interface

open Http1Spec.Interface
open Http1Spec.Ref (refEnc refDec EncState)

set_option autoImplicit false

/-! ## Run B -/

def inputsB : Nat → Input
  | 0 => .rejectedHead .malformed (bytes "GET")
  | 1 => .drive
  | 2 => .deliveredAll
  | _ => .drainUser

def b0 : State := initial true none
def eB : Exchange := rejectedExchange b0 (bytes "GET") .malformed 400
def b1 : State :=
  { b0 with
    read := .discard
    stopRequests := true
    nextNumber := b0.nextNumber + 1
    pending := b0.pending ++ [eB] }
def b2 : State := errorState demoCfg b1 eB [] .malformed 400
def b3 : State := close b2

theorem b1_pending : b1.pending = [eB] := rfl

/-- The response `Move.sendError` builds for this error, with close announced. -/
def r400 : Response :=
  withClose
    { version := ⟨1, 1⟩, status := 400, reason := []
      headers := [⟨bytes "Content-Length", bytes "0"⟩] ++ [] ++ []
      content := [], codings := some [], trailers := [] }

theorem stepB0 : demo.take (b0, none) (inputsB 0) = some ((b1, none), .silent) := by
  have hmv : ∀ t, Move demoCfg demoFacts b0 (inputsB 0) t → t = b1 := by
    intro t hm
    obtain ⟨status, hst, rfl⟩ := move_rejectedHead_server hm rfl
    have : status = 400 := hst
    subst this
    rfl
  refine engine_step (fun o' t' h => ?_) (.move _ _ _ rfl
    (.serverRejected b0 .malformed (bytes "GET") 400 rfl rfl rfl rfl)) ?_
  · obtain ⟨ho, _, hm⟩ := transition_move h (by decide) (by decide)
    exact ⟨ho, hmv t' hm⟩
  · intro outs hn
    rw [newWrites_unique hn (newWrites_of_append (outs := []) rfl)]
    exact .nil _

theorem stepB1 : demo.take (b1, none) (inputsB 1) = some ((b2, none), .silent) := by
  have hmv : ∀ t, Move demoCfg demoFacts b1 (inputsB 1) t → t = b2 := by
    intro t hm
    rcases move_drive hm with ⟨e, rest, hp, hc, rfl⟩ | ⟨d, hd, _⟩ | hp | ⟨e, rest, r, st, hp, he, rfl⟩
    · rw [b1_pending] at hp; cases hp; cases hc
    · cases hd
    · cases hp
    · rw [b1_pending] at hp; cases hp; cases he; rfl
  refine engine_step (fun o' t' h => ?_) (.move _ _ _ rfl
    (.sendError b1 eB [] .malformed 400 rfl rfl b1_pending rfl)) ?_
  · obtain ⟨ho, _, hm⟩ := transition_move h (by decide) (by decide)
    exact ⟨ho, hmv t' hm⟩
  · intro outs hn
    have ht : b2.transport = b1.transport ++ [.writeResponse r400 (.length 0), .halfClose] := rfl
    rw [newWrites_unique hn (newWrites_of_append ht)]
    exact .response (e := eB) (rest := []) b1_pending rfl rfl (respCtx_ok _ _)
      (refEnc_response (by decide +kernel)) (.halfClose (.nil _))

theorem b2_facts : b2.write = .ended ∧ b2.live = true ∧ b2.server = true ∧ b2.pending = [] :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem stepB2 : demo.take (b2, none) (inputsB 2) = some ((b3, none), .silent) := by
  have hmv : ∀ t, Move demoCfg demoFacts b2 (inputsB 2) t → t = b3 := by
    intro t hm
    obtain ⟨_, rfl⟩ := move_deliveredAll hm
    rfl
  refine engine_step (fun o' t' h => ?_) (.move _ _ _ b2_facts.2.1 (.finishTransport b2 b2_facts.1)) ?_
  · obtain ⟨ho, _, hm⟩ := transition_move h (by decide) (by decide)
    exact ⟨ho, hmv t' hm⟩
  · intro outs hn
    have ht : b3.transport = b2.transport ++ [.close] := rfl
    rw [newWrites_unique hn (newWrites_of_append ht)]
    exact .close (.nil _)

def stB : Nat → State × Option EncState
  | 0 => (b0, none)
  | 1 => (b1, none)
  | 2 => (b2, none)
  | n + 3 => ({ b3 with user := b3.user.drop n }, none)

theorem engRunB : ∀ n, engRun inputsB (b0, none) n = stB n
  | 0 => rfl
  | 1 => (engRun_succ (by rw [engRunB 0]; exact stepB0)).1
  | 2 => (engRun_succ (by rw [engRunB 1]; exact stepB1)).1
  | 3 => (engRun_succ (by rw [engRunB 2]; exact stepB2)).1
  | n + 4 => by
    rw [(engRun_succ (n := n + 3) (by rw [engRunB (n + 3)]; exact drain_step _ (CapacityExamples.drop_user_fits demoCfg b3 n (by unfold QueueFits; decide)))).1]
    simp [stB, List.drop_drop]

theorem stepB_some (n : Nat) : (demo.take (engRun inputsB (b0, none) n) (inputsB n)).isSome = true := by
  rw [engRunB n]
  match n with
  | 0 => show (demo.take (b0, none) _).isSome = true; rw [stepB0]; rfl
  | 1 => show (demo.take (b1, none) _).isSome = true; rw [stepB1]; rfl
  | 2 => show (demo.take (b2, none) _).isSome = true; rw [stepB2]; rfl
  | n + 3 => rw [show inputsB (n + 3) = .drainUser by rfl, drain_step _ (CapacityExamples.drop_user_fits demoCfg b3 n (by unfold QueueFits; decide))]; rfl

noncomputable def runB : Run demoCfg demoFacts :=
  engineRun inputsB (b0, none) ⟨true, none, rfl⟩ stepB_some

theorem runB_state (n : Nat) : runB.state n = (stB n).1 := by
  show (engRun inputsB (b0, none) n).1 = _
  rw [engRunB]

theorem runB_live : Live runB := by
  refine live_of_dead runB 3 (fun n hn => ?_)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [runB_state]
  rfl

/-- ErrorLive by action: in state 1 the diagnosed error is owed a response; in
state 2, still live, the 400 with `Connection: close` is queued, the writing
side is ended, and nothing is owed. -/
theorem runB_error :
    eB ∈ (runB.state 1).pending ∧ eB.error = some (.malformed, 400) ∧
    (runB.state 2).live = true ∧ (runB.state 2).pending = [] ∧
    (runB.state 2).transport = [.writeResponse r400 (.length 0), .halfClose] ∧
    r400.status = 400 ∧ option r400.headers "close" = true := by
  rw [runB_state 1, runB_state 2]
  exact ⟨by simp [stB, b1_pending], rfl, rfl, rfl, rfl, rfl, by decide⟩

/-! ## Run C -/

def getReq : Request :=
  { method := bytes "GET", target := .origin (bytes "/") none, version := ⟨1, 1⟩,
    headers := [⟨bytes "Host", bytes "a"⟩], content := [], codings := [], trailers := [],
    hostInfo := some (bytes "a") }

def ok2 : Response :=
  { version := ⟨1, 1⟩, status := 200, reason := bytes "OK",
    headers := [⟨bytes "Content-Length", bytes "2"⟩], content := [], codings := some [], trailers := [] }

def inputsC : Nat → Input
  | 0 => .app (.request getReq .none false)
  | 1 => .responseHead ok2 (.length 2)
  | 2 => .content (bytes "ok")
  | 3 => .endBody []
  | 4 => .app .close
  | 5 => .deliveredAll
  | _ => .drainUser

def c0 : State := initial false none
def c1 : State := beginRequest demoCfg c0 getReq .none false false
def eC : Exchange := c1.pending.headD dflt
def c2 : State := receiveResponse demoCfg c1 eC [] ok2 (.length 2) true
def rdC : Receiving :=
  match c2.read with
  | .body rd => rd
  | _ => { exchange := dflt, kind := .none }
def c3 : State := dataState c2 rdC (bytes "ok")
def rdC3 : Receiving := { rdC with count := rdC.count + (bytes "ok").length }
def c4 : State := finishReceive (active c3) rdC3 []
def c5 : State := finishClosure (halfClose (abandonResponse c4))
def c6 : State := close c5

theorem c1_pending : c1.pending = [eC] := rfl
theorem c2_read : c2.read = .body rdC := rfl
theorem c3_read : c3.read = .body rdC3 := rfl

/-- The sender context of a request on this connection. -/
def reqCtx : Http1Spec.ClientSendCtx :=
  { peerIs11 := false, toProxy := demoSf.toProxy,
    targetUri := ⟨bytes "http", some ⟨none, bytes "a", none⟩, bytes "/", none⟩, serverWide := false,
    otherDefaultPort := demoSf.otherDefaultPort, listBased := demoSf.listBased,
    trailerAllowed := demoSf.trailerAllowed, persistent := true,
    connectionSpecific := demoSf.connectionSpecific, endToEnd := demoSf.endToEnd,
    waitsFor100 := false, serverRejectedHigherVersion := demoSf.serverRejectedHigherVersion,
    sensitiveField := demoSf.sensitiveField }

theorem reqCtx_ok : RequestCtxOk demoCfg demoSf c0 false reqCtx :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem canSend_get : CanSendRequest demoCfg demoFacts c0 getReq .none false := by
  refine ⟨rfl, rfl, .inl rfl, rfl, ⟨fun _ => rfl, .inl (fun e he => by cases he)⟩, rfl, rfl,
    by decide, by decide, rfl, (fun h => by cases h), (fun h => ?_), (fun h => ?_)⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem stepC0 : demo.take (c0, none) (inputsC 0) = some ((c1, none), .silent) := by
  refine engine_step (fun o' t' h => ?_) (.move _ _ _ rfl (.clientRequest c0 getReq .none false canSend_get)) ?_
  · obtain ⟨ho, _, hm⟩ := transition_move h (by decide) (by decide)
    exact ⟨ho, move_request hm⟩
  · intro outs hn
    rw [newWrites_unique hn (newWrites_of_append (outs := [.writeRequest getReq .none]) rfl)]
    exact .request rfl rfl reqCtx_ok (refEnc_request (by decide +kernel)) (.nil _)

theorem persists_ok2 : Persists ok2.version ok2.headers true := by
  unfold Persists; rw [ite_eq_right (by decide), ite_eq_left (by decide)]

theorem stepC1 : demo.take (c1, none) (inputsC 1) = some ((c2, none), .silent) := by
  have hmv : ∀ t, Move demoCfg demoFacts c1 (inputsC 1) t → t = c2 := by
    intro t hm
    obtain ⟨e, rest, p, hp, hpers, rfl⟩ := move_responseHead hm (by decide) (by decide) (by decide)
    rw [c1_pending] at hp
    cases hp
    rw [persists_unique hpers persists_ok2 (.inl (by decide))]
    rfl
  refine engine_step (fun o' t' h => ?_) (.move _ _ _ rfl
    (.clientFinal c1 eC [] ok2 (.length 2) true rfl rfl c1_pending (by decide) (by decide)
      (by decide) rfl rfl rfl persists_ok2)) ?_
  · obtain ⟨ho, _, hm⟩ := transition_move h (by decide) (by decide)
    exact ⟨ho, hmv t' hm⟩
  · intro outs hn
    rw [newWrites_unique hn (newWrites_of_append (outs := []) rfl)]
    exact .nil _

theorem stepC2 : demo.take (c2, none) (inputsC 2) = some ((c3, none), .silent) := by
  have hmv : ∀ t, Move demoCfg demoFacts c2 (inputsC 2) t → t = c3 := by
    intro t hm
    rcases move_content hm with ⟨rd, hr, rfl⟩ | ⟨hr, _⟩
    · rw [c2_read] at hr; cases hr; rfl
    · rw [c2_read] at hr; cases hr
  refine engine_step (fun o' t' h => ?_) (.move _ _ _ rfl
    (.receiveData c2 rdC (bytes "ok") c2_read (canTake_length 2 0 _ (by decide) (by decide)))) ?_
  · obtain ⟨ho, _, hm⟩ := transition_move h (by decide) (by decide)
    exact ⟨ho, hmv t' hm⟩
  · intro outs hn
    rw [newWrites_unique hn (newWrites_of_append (outs := []) rfl)]
    exact .nil _

theorem stepC3 : demo.take (c3, none) (inputsC 3) = some ((c4, none), .silent) := by
  have hmv : ∀ t, Move demoCfg demoFacts c3 (inputsC 3) t → t = c4 := by
    intro t hm
    obtain ⟨rd, kept, hr, hk, rfl⟩ := move_endBody hm
    rw [c3_read] at hr; cases hr
    rw [List.sublist_nil.mp hk]
    rfl
  refine engine_step (fun o' t' h => ?_) (.move _ _ _ rfl
    (.receiveEnd c3 rdC3 [] c3_read (show (2 = 2 ∧ ([] : List Field) = []) from ⟨rfl, rfl⟩))) ?_
  · obtain ⟨ho, _, hm⟩ := transition_move h (by decide) (by decide)
    exact ⟨ho, hmv t' hm⟩
  · intro outs hn
    rw [newWrites_unique hn (newWrites_of_append (outs := []) rfl)]
    exact .nil _

theorem stepC4 : demo.take (c4, none) (inputsC 4) = some ((c5, none), .silent) := by
  refine engine_step (fun o' t' h => ?_) (.move _ _ _ rfl (.applicationClose c4 (.inl rfl))) ?_
  · obtain ⟨ho, _, hm⟩ := transition_move h (by decide) (by decide)
    exact ⟨ho, move_appClose hm⟩
  · intro outs hn
    rw [newWrites_unique hn (newWrites_of_append (outs := [.halfClose]) rfl)]
    exact .halfClose (.nil _)

theorem c5_facts : c5.write = .ended ∧ c5.live = true ∧
    c5.transport = [.writeRequest getReq .none, .halfClose] := ⟨rfl, rfl, rfl⟩

/-- A close cancels unsent request writes; the close itself is the only new write. -/
theorem newWrites_close {s t : State} {k : List TransportOut} (ht : t.transport = k ++ [.close])
    (hk : k.Sublist s.transport) (hc : TransportOut.close ∉ s.transport) : NewWrites s t [.close] := by
  refine ⟨k, ht, hk, fun kept' outs' h hs => ?_⟩
  rw [ht] at h
  have hlen' : kept'.length ≤ k.length + 1 := by
    have := congrArg List.length h; simp at this; omega
  rcases Nat.lt_or_ge k.length kept'.length with hlt | hge
  · exfalso
    have hpre : kept' = k ++ [.close] :=
      List.IsPrefix.eq_of_length ⟨outs', h.symm⟩ (by simp; omega)
    exact hc (hs.subset (by rw [hpre]; simp))
  · exact hge

theorem stepC5 : demo.take (c5, none) (inputsC 5) = some ((c6, none), .silent) := by
  have hmv : ∀ t, Move demoCfg demoFacts c5 (inputsC 5) t → t = c6 := by
    intro t hm
    obtain ⟨_, rfl⟩ := move_deliveredAll hm
    rfl
  refine engine_step (fun o' t' h => ?_) (.move _ _ _ c5_facts.2.1 (.finishTransport c5 c5_facts.1)) ?_
  · obtain ⟨ho, _, hm⟩ := transition_move h (by decide) (by decide)
    exact ⟨ho, hmv t' hm⟩
  · intro outs hn
    have hnw : NewWrites c5 c6 [.close] :=
      newWrites_close (k := [.halfClose]) rfl (by rw [c5_facts.2.2]; simp) (by rw [c5_facts.2.2]; simp)
    rw [newWrites_unique hn hnw]
    exact .close (.nil _)

def stC : Nat → State × Option EncState
  | 0 => (c0, none)
  | 1 => (c1, none)
  | 2 => (c2, none)
  | 3 => (c3, none)
  | 4 => (c4, none)
  | 5 => (c5, none)
  | n + 6 => ({ c6 with user := c6.user.drop n }, none)

theorem engRunC : ∀ n, engRun inputsC (c0, none) n = stC n
  | 0 => rfl
  | 1 => (engRun_succ (by rw [engRunC 0]; exact stepC0)).1
  | 2 => (engRun_succ (by rw [engRunC 1]; exact stepC1)).1
  | 3 => (engRun_succ (by rw [engRunC 2]; exact stepC2)).1
  | 4 => (engRun_succ (by rw [engRunC 3]; exact stepC3)).1
  | 5 => (engRun_succ (by rw [engRunC 4]; exact stepC4)).1
  | 6 => (engRun_succ (by rw [engRunC 5]; exact stepC5)).1
  | n + 7 => by
    rw [(engRun_succ (n := n + 6) (by rw [engRunC (n + 6)]; exact drain_step _ (CapacityExamples.drop_user_fits demoCfg c6 n (by unfold QueueFits; decide)))).1]
    simp [stC, List.drop_drop]

theorem stepC_some (n : Nat) : (demo.take (engRun inputsC (c0, none) n) (inputsC n)).isSome = true := by
  rw [engRunC n]
  match n with
  | 0 => show (demo.take (c0, none) _).isSome = true; rw [stepC0]; rfl
  | 1 => show (demo.take (c1, none) _).isSome = true; rw [stepC1]; rfl
  | 2 => show (demo.take (c2, none) _).isSome = true; rw [stepC2]; rfl
  | 3 => show (demo.take (c3, none) _).isSome = true; rw [stepC3]; rfl
  | 4 => show (demo.take (c4, none) _).isSome = true; rw [stepC4]; rfl
  | 5 => show (demo.take (c5, none) _).isSome = true; rw [stepC5]; rfl
  | n + 6 => rw [show inputsC (n + 6) = .drainUser by rfl, drain_step _ (CapacityExamples.drop_user_fits demoCfg c6 n (by unfold QueueFits; decide))]; rfl

noncomputable def runC : Run demoCfg demoFacts :=
  engineRun inputsC (c0, none) ⟨false, none, rfl⟩ stepC_some

theorem runC_state (n : Nat) : runC.state n = (stC n).1 := by
  show (engRun inputsC (c0, none) n).1 = _
  rw [engRunC]

theorem runC_live : Live runC := by
  refine live_of_dead runC 6 (fun n hn => ?_)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  rw [runC_state]
  rfl

/-- The response reaches the application: head with its status, content and end,
in order, and the request was written. -/
theorem runC_delivered :
    (runC.state 1).transport = [.writeRequest getReq .none] ∧
    (runC.state 4).user = [.responseHead 0 ok2 200, .content 0 (bytes "ok"), .endMessage 0 []] ∧
    (runC.state 4).live = true ∧ (runC.state 4).pending = [] := by
  rw [runC_state 1, runC_state 4]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! RFC 9112 9.5: a local caller keeps ownership of the second request when
the sole pending slot is occupied. This is an actual busy submission after
an accepted, encoded first request. -/

private def oneConfig : Config :=
  { demoCfg with queues := ⟨1, 6, 4, 64, 64, by decide, by decide, by decide, by decide, by decide⟩ }

private def localClient : State := beginRequest oneConfig c0 getReq .none false false

private noncomputable abbrev localEngine := satEngine oneConfig demoFacts demoSf refEnc

private theorem local_first :
    localEngine.take (localEngine.start false none) (.app (.request getReq .none false)) =
      some ((localClient, none), .silent) := by
  refine engine_step (fun o' t' ht => ?_) (.move _ _ _ rfl (.clientRequest _ _ _ _ ?_)) ?_
  · obtain ⟨ho, _, hm⟩ := transition_move ht (by decide) (by decide)
    exact ⟨ho, move_request hm⟩
  · exact canSend_get
  · intro outs hn
    rw [newWrites_unique hn
      (newWrites_of_append (outs := [.writeRequest getReq .none]) rfl)]
    exact .request rfl rfl reqCtx_ok (refEnc_request (by decide +kernel)) (.nil _)

private theorem local_can_send : CanSendRequest oneConfig demoFacts localClient getReq .none false := by
  have hi : idempotent getReq.method = true := by decide
  have hte : present getReq.headers "transfer-encoding" = false := by decide
  have hc : option getReq.headers "close" = false := by decide
  have hf : faultyReuse getReq.version getReq.headers true = false := by decide
  simp [CanSendRequest, CanPipeline, localClient, beginRequest, c0, initial, exchange,
    emit, active, emptyBody, closeDelimited, IdempotentRequest, hi, hte, hc, hf,
    show getReq.content = [] by rfl, show getReq.trailers = [] by rfl]
  decide

private theorem local_busy :
    localEngine.step (localClient, none) (.app (.request getReq .none false)) =
      .busy (.app (.request getReq .none false)) := by
  classical
  have hnstep : ¬ ∃ p : Observation × State × Option EncState,
      StepOk oneConfig demoFacts demoSf refEnc (localClient, none)
        (.app (.request getReq .none false)) p.1 p.2.1 p.2.2 ∧ QueueFits oneConfig p.2.1 := by
    rintro ⟨⟨o, t, w⟩, ⟨ht, _⟩, hf⟩
    obtain ⟨_, _, hm⟩ := transition_move ht (by decide) (by decide)
    rw [move_request hm] at hf
    have hp := hf.1
    simp [beginRequest, localClient, c0, initial, exchange, emit, active, oneConfig] at hp
  have hv : Viable oneConfig demoFacts demoSf refEnc none localClient
      (.app (.request getReq .none false)) := by
    refine ⟨.silent, beginRequest oneConfig localClient getReq .none false false,
      .move _ _ _ rfl (.clientRequest _ _ _ _ local_can_send), ?_⟩
    intro outs hn
    rw [newWrites_unique hn
      (newWrites_of_append (outs := [.writeRequest getReq .none]) rfl)]
    exact ⟨none, .request rfl rfl reqCtx_ok (refEnc_request (by decide +kernel)) (.nil _)⟩
  unfold localEngine satEngine
  dsimp only
  rw [dite_eq_right hnstep, ite_eq_left hv]
  rfl

theorem local_busy_nonvacuous :
    localEngine.take (localEngine.start false none) (.app (.request getReq .none false)) =
      some ((localClient, none), .silent) ∧
    localEngine.step (localClient, none) (.app (.request getReq .none false)) =
      .busy (.app (.request getReq .none false)) :=
  ⟨local_first, local_busy⟩

#print axioms local_busy_nonvacuous

end HttpSpec.Interface
