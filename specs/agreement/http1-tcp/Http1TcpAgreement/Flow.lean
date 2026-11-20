import Http1TcpAgreement.Convert

/-!
# How one handler moves a connection's event history

Every function a TCP step reaches (`stepCore`, `finalize` and what they
call) is followed once, in the shape of `ReceiveReach.Keeps` and
`Promises.Good`, for one relation: `Flow t w u`, where `t` is the TCB
before, `w` the byte-stream events among the handler's results and `u` the
TCB after.

`Flow` says three things.

* `wf`: the handler keeps `Wf`, the receive-side facts every reachable TCB
  has. Before the connection can read (`pre`) it holds no text, no FIN and
  has reported no end; after the peer's FIN it reads no more; the end is
  reported only after the FIN with no text left.
* `moves`: from the phase the TCB is in (`phaseOf`: the end reported or
  not), `w` is a legal continuation (`Phase.run`). If `w` holds the last
  event the TCB after is `Dormant`: CLOSED with nothing left that could
  speak again. Otherwise the TCB after is in the phase `w` leads to.
* `closes`: a handler that leaves the TCB CLOSED found it CLOSED or gave
  the last event. No connection ends without `.reset` or `.closed`.
-/

namespace Http1Tcp

open TcpSpec

set_option pp.structureInstances false

/-! ## The receive-side facts -/

/-- States in which no text has been accepted from the peer: RFC 9293
section 3.10.7.4 accepts text in ESTABLISHED, FIN-WAIT-1 and FIN-WAIT-2
only, and these come before them. -/
def pre : State → Bool
  | .closed | .pending | .listen | .synSent | .synReceived => true
  | _ => false

/-- Nothing of the peer's stream is held and nothing of it was reported. -/
def Clean (t : Tcb) : Prop := t.ready = [] ∧ t.peerFin = false ∧ t.endSent = false

/-- What every reachable TCB keeps about the peer's stream. -/
def Wf (t : Tcb) : Prop :=
  (pre t.state = true → Clean t) ∧ (t.peerFin = true → readable t.state = false) ∧
    (t.endSent = true → t.peerFin = true ∧ t.ready = [])

/-- A connection that is gone and stays gone: CLOSED, nothing of the
peer's stream left, no user timeout armed and nothing to retransmit. Only
a command that `revives` changes that (`step_still`). -/
def Dormant (t : Tcb) : Prop :=
  t.state = .closed ∧ Clean t ∧ t.applicationDeadline = none ∧ t.outstanding = []

/-- The phase a TCB that has not given its last event is in. -/
def phaseOf (t : Tcb) : Phase := if t.endSent then .ended else .open

/-- The events `w` continue the history from `t`'s phase to `u`'s. -/
def Moves (t : Tcb) (w : List Ev) (u : Tcb) : Prop :=
  ∃ q, (phaseOf t).run w = some q ∧ (q = .over → Dormant u) ∧ (q ≠ .over → q = phaseOf u)

/-- One of `w` is a connection's last event. -/
def Last (w : List Ev) : Prop := ∃ e ∈ w, last e = true

structure Flow (t : Tcb) (w : List Ev) (u : Tcb) : Prop where
  wf : Wf t → Wf u
  moves : Wf t → Moves t w u
  closes : u.state = .closed → t.state = .closed ∨ Last w

/-- The fields `Wf`, `Dormant` and `phaseOf` read. -/
def Same (t u : Tcb) : Prop :=
  u.state = t.state ∧ u.ready = t.ready ∧ u.peerFin = t.peerFin ∧ u.endSent = t.endSent ∧
    u.applicationDeadline = t.applicationDeadline ∧ u.outstanding = t.outstanding

theorem Same.refl (t : Tcb) : Same t t := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Same.trans {t u v : Tcb} (a : Same t u) (b : Same u v) : Same t v :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.1.trans a.2.2.2.1,
    b.2.2.2.2.1.trans a.2.2.2.2.1, b.2.2.2.2.2.trans a.2.2.2.2.2⟩

theorem Same.wf {t u : Tcb} (s : Same t u) (h : Wf t) : Wf u := by
  obtain ⟨st, rd, pf, es, -, -⟩ := s
  unfold Wf Clean at h ⊢
  rw [st, rd, pf, es]
  exact h

theorem Same.dormant {t u : Tcb} (s : Same t u) (h : Dormant t) : Dormant u := by
  obtain ⟨st, rd, pf, es, ap, out⟩ := s
  unfold Dormant Clean at h ⊢
  rw [st, rd, pf, es, ap, out]
  exact h

theorem Same.phase {t u : Tcb} (s : Same t u) : phaseOf u = phaseOf t := by
  unfold phaseOf
  rw [s.2.2.2.1]

theorem Dormant.wf {t : Tcb} (h : Dormant t) : Wf t := by
  obtain ⟨closed, ⟨ready, fin, ended⟩, -, -⟩ := h
  refine ⟨fun _ => ⟨ready, fin, ended⟩, fun f => ?_, fun e => ?_⟩
  · rw [fin] at f; cases f
  · rw [ended] at e; cases e

theorem Dormant.phase {t : Tcb} (h : Dormant t) : phaseOf t = .open := by
  unfold phaseOf
  rw [h.2.1.2.2]
  rfl

/-! ## Combining handlers -/

theorem phaseOf_live (t : Tcb) : phaseOf t ≠ .over := by
  unfold phaseOf
  split <;> intro o <;> cases o

theorem Flow.refl (t : Tcb) : Flow t [] t :=
  ⟨id, fun _ => ⟨phaseOf t, rfl, fun o => absurd o (phaseOf_live t), fun _ => rfl⟩,
    fun c => Or.inl c⟩

/-- A handler that gives no byte-stream event and keeps the state, the
text held, the FIN and the reported end. -/
theorem Flow.quiet {t u : Tcb} (state : u.state = t.state) (ready : u.ready = t.ready)
    (fin : u.peerFin = t.peerFin) (ended : u.endSent = t.endSent) : Flow t [] u := by
  refine ⟨fun h => ?_, fun _ => ⟨phaseOf t, rfl, fun o => ?_, fun _ => ?_⟩, fun c => ?_⟩
  · unfold Wf Clean at h ⊢
    rw [state, ready, fin, ended]
    exact h
  · exact absurd o (phaseOf_live t)
  · unfold phaseOf
    rw [ended]
  · rw [state] at c
    exact Or.inl c

theorem Same.flow {t u : Tcb} (s : Same t u) : Flow t [] u :=
  Flow.quiet s.1 s.2.1 s.2.2.1 s.2.2.2.1

/-- The same events and the same fields before. -/
theorem Flow.before {t u v : Tcb} {w : List Ev} (s : Same t u) (h : Flow u w v) : Flow t w v := by
  refine ⟨fun wf => h.wf (s.wf wf), fun wf => ?_, fun c => ?_⟩
  · obtain ⟨q, run, over, live⟩ := h.moves (s.wf wf)
    exact ⟨q, by rw [← s.phase]; exact run, over, live⟩
  · rcases h.closes c with c | l
    · rw [s.1] at c
      exact Or.inl c
    · exact Or.inr l

/-- The same events and the same fields after. -/
theorem Flow.after {t u v : Tcb} {w : List Ev} (h : Flow t w u) (s : Same u v) : Flow t w v := by
  refine ⟨fun wf => s.wf (h.wf wf), fun wf => ?_, fun c => ?_⟩
  · obtain ⟨q, run, over, live⟩ := h.moves wf
    exact ⟨q, run, fun o => s.dormant (over o), fun l => by rw [s.phase]; exact live l⟩
  · rw [s.1] at c
    exact h.closes c

/-- One handler after another. The second gives nothing and changes
nothing that matters on a connection the first has ended. -/
theorem Flow.trans {t u v : Tcb} {w x : List Ev} (h₁ : Flow t w u) (h₂ : Flow u x v)
    (still : Dormant u → x = [] ∧ Dormant v) : Flow t (w ++ x) v := by
  refine ⟨fun wf => h₂.wf (h₁.wf wf), fun wf => ?_, fun c => ?_⟩
  · obtain ⟨q, run, over, live⟩ := h₁.moves wf
    by_cases o : q = .over
    · obtain ⟨rfl, d⟩ := still (over o)
      exact ⟨q, by rw [List.append_nil]; exact run, fun _ => d, fun l => absurd o l⟩
    · obtain ⟨r, run₂, over₂, live₂⟩ := h₂.moves (h₁.wf wf)
      refine ⟨r, ?_, over₂, live₂⟩
      rw [Phase.run_append, run, Option.bind_some, live o]
      exact run₂
  · rcases h₂.closes c with c | ⟨e, m, l⟩
    · rcases h₁.closes c with c | ⟨e, m, l⟩
      · exact Or.inl c
      · exact Or.inr ⟨e, List.mem_append_left _ m, l⟩
    · exact Or.inr ⟨e, List.mem_append_right _ m, l⟩

/-- A handler that gives no event, then another. -/
theorem Flow.first {t u v : Tcb} {x : List Ev} (h₁ : Flow t [] u) (h₂ : Flow u x v)
    (still : Dormant u → x = [] ∧ Dormant v) : Flow t x v := by
  simpa using h₁.trans h₂ still

/-- A handler, then one that gives no event. -/
theorem Flow.then {t u v : Tcb} {w : List Ev} (h₁ : Flow t w u) (h₂ : Flow u [] v)
    (still : Dormant u → Dormant v) : Flow t w v := by
  simpa using h₁.trans h₂ (fun d => ⟨rfl, still d⟩)

/-- The last event, from any TCB that has kept the facts, to a dormant one. -/
theorem Flow.over {t u : Tcb} {e : Ev} (l : last e = true) (d : Dormant u) : Flow t [e] u := by
  refine ⟨fun _ => d.wf, fun _ => ⟨.over, ?_, fun _ => d, fun n => absurd rfl n⟩,
    fun _ => Or.inr ⟨e, List.mem_singleton.mpr rfl, l⟩⟩
  unfold phaseOf
  cases e <;> first | (split <;> rfl) | cases l

/-- Termination leaves a dormant TCB (RFC 9293 sections 3.5.3, 3.10.5 and
3.10.8: all queues are flushed and the TCB deleted). -/
theorem flush_dormant (t : Tcb) : Dormant (flush t) :=
  ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩

theorem flush_wf (t : Tcb) (state : State) : Wf (flush t state) := by
  refine ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun f => ?_, fun e => ?_⟩
  · cases f
  · cases e

/-- A termination that says so. -/
theorem Flow.flushed (t : Tcb) {e : Ev} (l : last e = true) : Flow t [e] (flush t) :=
  Flow.over l (flush_dormant t)

/-! ## Handlers that give no event and keep the receive side -/

/-- Close a `Same` goal for a record update of other fields. -/
macro "same_leaf" : tactic => `(tactic| first
  | with_reducible exact Same.refl _
  | exact (⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : Same _ _)
  | assumption)

/-- Every branch of a handler whose branches update other fields. -/
macro "same_all" : tactic => `(tactic| ((try dsimp only); repeat' (first | same_leaf | split)))

theorem negotiate_same (t : Tcb) (c : Choice) (p : Segment) : Same t (negotiate t c p) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem updateRecent_same (t : Tcb) (p : Segment) : Same t (updateRecent t p) := by
  unfold updateRecent
  same_all

theorem updatePath_same (t : Tcb) (mtu : Nat) : Same t (updatePath t mtu) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem takeSample_same (t : Tcb) (ack : Int) : Same t (takeSample t ack) := by
  unfold takeSample
  same_all

theorem takeTimestampSample_same (t : Tcb) (p : Segment) (ack : Int) :
    Same t (takeTimestampSample t p ack) := by
  have sampled := takeSample_same t ack
  unfold takeTimestampSample
  same_all

theorem finishHandshake_same (t : Tcb) (c : Choice) : Same t (finishHandshake t c) := by
  unfold finishHandshake
  same_all

theorem ackWindow_same (t : Tcb) (p : Segment) (ack : Int) (u : Tcb) :
    Same u (ackWindow t p ack u) := by
  unfold ackWindow
  same_all

theorem reactEcn_same (before after : Tcb) (p : Segment) :
    Same after (reactEcn before after p) := by
  unfold reactEcn
  same_all

theorem acknowledge_same (t : Tcb) (c : Choice) (need : AckNeed) :
    Same t (acknowledge t c need).1 := by
  unfold acknowledge
  same_all

theorem challenge_same (t : Tcb) : Same t (challenge t).1 := by
  unfold challenge
  same_all

theorem receiveUrgent_same (t : Tcb) (p : Segment) : Same t (receiveUrgent t p).1 := by
  unfold receiveUrgent
  same_all

theorem holdAcks_same (more : Bool) (r : Tcb × List Effect × Bool) :
    Same r.1 (holdAcks more r).1 := by
  unfold holdAcks
  same_all

/-- The fields `Wf` and `phaseOf` read, for a handler that changes the
retransmission queue. -/
def Keeps (t u : Tcb) : Prop :=
  u.state = t.state ∧ u.ready = t.ready ∧ u.peerFin = t.peerFin ∧ u.endSent = t.endSent ∧
    u.applicationDeadline = t.applicationDeadline

theorem Keeps.refl (t : Tcb) : Keeps t t := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Keeps.trans {t u v : Tcb} (a : Keeps t u) (b : Keeps u v) : Keeps t v :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.1.trans a.2.2.2.1,
    b.2.2.2.2.trans a.2.2.2.2⟩

theorem Same.keeps {t u : Tcb} (s : Same t u) : Keeps t u := ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1⟩

theorem Keeps.flow {t u : Tcb} (k : Keeps t u) : Flow t [] u :=
  Flow.quiet k.1 k.2.1 k.2.2.1 k.2.2.2.1

macro "keeps_leaf" : tactic => `(tactic| first
  | with_reducible exact Keeps.refl _
  | exact (⟨rfl, rfl, rfl, rfl, rfl⟩ : Keeps _ _)
  | assumption)

macro "keeps_all" : tactic => `(tactic| ((try dsimp only); repeat' (first | keeps_leaf | split)))

theorem ackAdvance_keeps (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    Keeps t (ackAdvance t c p ack) := by
  have sampled := (takeTimestampSample_same t p ack).keeps
  unfold ackAdvance
  dsimp only
  split
  · exact ⟨sampled.1, sampled.2.1, sampled.2.2.1, sampled.2.2.2.1, sampled.2.2.2.2⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem retransmitHead_keeps (t : Tcb) : Keeps t (retransmitHead t).1 := by
  unfold retransmitHead
  keeps_all

theorem zeroWindowProbe_keeps (t : Tcb) : Keeps t (zeroWindowProbe t).1 := by
  unfold zeroWindowProbe
  keeps_all


/-- A TCB with the same five fields as one that keeps them keeps them. -/
theorem Keeps.post {t u v : Tcb} (k : Keeps t u) (state : v.state = u.state)
    (ready : v.ready = u.ready) (fin : v.peerFin = u.peerFin) (ended : v.endSent = u.endSent)
    (application : v.applicationDeadline = u.applicationDeadline) : Keeps t v :=
  k.trans ⟨state, ready, fin, ended, application⟩

theorem Keeps.wf {t u : Tcb} (k : Keeps t u) (h : Wf t) : Wf u := by
  obtain ⟨st, rd, pf, es, -⟩ := k
  unfold Wf Clean at h ⊢
  rw [st, rd, pf, es]
  exact h

theorem Keeps.phase {t u : Tcb} (k : Keeps t u) : phaseOf u = phaseOf t := by
  unfold phaseOf
  rw [k.2.2.2.1]

/-- A handler after a change that keeps the five fields. -/
theorem Flow.past {t u v : Tcb} {w : List Ev} (k : Keeps t u) (h : Flow u w v) : Flow t w v := by
  refine ⟨fun wf => h.wf (k.wf wf), fun wf => ?_, fun c => ?_⟩
  · obtain ⟨q, run, over, live⟩ := h.moves (k.wf wf)
    exact ⟨q, by rw [← k.phase]; exact run, over, live⟩
  · rcases h.closes c with c | l
    · rw [k.1] at c
      exact Or.inl c
    · exact Or.inr l

/-- A handler that keeps the five fields and gives no byte-stream event. -/
theorem Keeps.silent {t u : Tcb} {es : List Effect} (k : Keeps t u) (s : stream es = []) :
    Flow t (stream es) u := s ▸ k.flow

theorem Same.silent {t u : Tcb} {es : List Effect} (k : Same t u) (s : stream es = []) :
    Flow t (stream es) u := s ▸ k.flow

/-! ## Results that hold no byte-stream event -/

/-- The byte-stream events of each branch of a handler that gives none. -/
macro "silent_all" : tactic =>
  `(tactic| ((try dsimp only); (repeat' split)) <;>
      first | rfl | simp [stream, eventOf, acknowledgment])

theorem resetReply_silent (p : Segment) : stream (resetReply p) = [] := by
  unfold resetReply
  silent_all

theorem acknowledge_silent (t : Tcb) (c : Choice) (need : AckNeed) :
    stream (acknowledge t c need).2 = [] := by
  unfold acknowledge
  silent_all

theorem challenge_silent (t : Tcb) : stream (challenge t).2 = [] := by
  unfold challenge
  silent_all

theorem receiveUrgent_silent (t : Tcb) (p : Segment) : stream (receiveUrgent t p).2 = [] := by
  unfold receiveUrgent
  silent_all

theorem retransmitHead_silent (t : Tcb) : stream (retransmitHead t).2 = [] := by
  unfold retransmitHead
  silent_all

theorem zeroWindowProbe_silent (t : Tcb) : stream (zeroWindowProbe t).2 = [] := by
  unfold zeroWindowProbe
  silent_all

theorem sendFin_silent (t : Tcb) : stream (sendFin t).2 = [] := by
  unfold sendFin
  silent_all

theorem dispatch_silent (t : Tcb) (c : Choice) (count : Nat) : stream (dispatch t c count).2 = [] := by
  unfold dispatch
  dsimp only
  split
  · rw [stream_cons, sendFin_silent]
    rfl
  · exact sendFin_silent _

theorem startSyn_silent (t : Tcb) (iss : Int) (passive : Bool) :
    stream (startSyn t iss passive).2 = [] := rfl

/-! ## Handlers that change the state and give no event -/

theorem readable_not_pre {s : State} (h : readable s = true) : pre s = false := by
  cases s <;> first | rfl | cases h

/-- A handler that gives no event and keeps the text held, the FIN and the
reported end, while it moves the state: the new state must hold no stale
stream (`Clean` before the connection can read), must not read after the
FIN, and must not be CLOSED unless the old one was. -/
theorem Flow.shift {t u : Tcb} (ready : u.ready = t.ready) (fin : u.peerFin = t.peerFin)
    (ended : u.endSent = t.endSent) (clean : Wf t → pre u.state = true → Clean t)
    (reads : Wf t → t.peerFin = true → readable u.state = false)
    (closes : u.state = .closed → t.state = .closed) : Flow t [] u := by
  refine ⟨fun h => ?_, fun _ => ⟨phaseOf t, rfl, fun o => absurd o (phaseOf_live t), fun _ => ?_⟩,
    fun c => Or.inl (closes c)⟩
  · have c := clean h
    have r := reads h
    unfold Wf Clean at h ⊢
    unfold Clean at c
    rw [ready, fin, ended]
    exact ⟨c, r, h.2.2⟩
  · unfold phaseOf
    rw [ended]

theorem enterTimeWait_flow (t : Tcb) : Flow t [] (enterTimeWait t) :=
  Flow.shift rfl rfl rfl (fun _ p => by simp [enterTimeWait, pre] at p)
    (fun _ _ => rfl) (fun c => by simp [enterTimeWait] at c)

/-- RFC 9293 section 3.10.7.4: a passive SYN-RECEIVED returns to LISTEN.
It holds nothing of the peer's stream. -/
theorem returnToListen_flow (t : Tcb) (early : pre t.state = true) :
    Flow t [] (returnToListen t) :=
  Flow.shift rfl rfl rfl (fun wf _ => wf.1 early) (fun _ _ => rfl)
    (fun c => by simp [returnToListen] at c)

theorem startSyn_flow (t : Tcb) (iss : Int) (passive : Bool) (early : pre t.state = true) :
    Flow t [] (startSyn t iss passive).1 :=
  Flow.shift rfl rfl rfl (fun wf _ => wf.1 early)
    (fun _ _ => by cases passive <;> rfl)
    (fun c => by cases passive <;> simp [startSyn] at c)

theorem sendFin_flow (t : Tcb) : Flow t [] (sendFin t).1 := by
  unfold sendFin
  split
  · rename_i ready
    refine Flow.shift rfl rfl rfl (fun wf p => ?_) (fun wf f => ?_) (fun c => ?_)
    all_goals
      dsimp only at *
      cases hs : t.state <;> simp_all [finReady, pre, readable, Wf, Clean]
  · exact Flow.refl t

theorem dispatch_flow (t : Tcb) (c : Choice) (count : Nat) : Flow t [] (dispatch t c count).1 := by
  unfold dispatch
  dsimp only
  split
  · refine Flow.past ?_ (sendFin_flow _)
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · refine Flow.past ?_ (sendFin_flow _)
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Http1Tcp
