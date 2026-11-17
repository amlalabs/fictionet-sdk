import DnsMemory

/-!
No deadlock for the DNS engine spec.

* `reachable_accepts`: from every reachable state, every input the layers
  below can supply has a step.
* `reachable_drain_then_tick`: from every reachable state the driver can
  drain the whole output queue and then run a complete tick, for any
  elapsed time.
* `recovers`: from every state, drains and two ticks reach a state with
  nothing retained, where `ServerRoom` and `CreditRoom` hold again. So
  admission (`InputBelow`) can never stay shut: a full budget is released
  by draining and by time alone, with no help from a peer.
-/

namespace DnsEngine.Interface

theorem run_append {cfg : Config} {s m t : State} {is is' : List Input}
    {os os' : List (Option Output)} (h : Run cfg s is os m) (h' : Run cfg m is' os' t) :
    Run cfg s (is ++ is') (os ++ os') t := by
  induction h with
  | nil => exact h'
  | cons s mid final i o is os step _ ih => exact Run.cons _ _ _ _ _ _ _ step (ih h')

/-- Draining gives the queued outputs in order and empties the queue. -/
theorem drain_all (cfg : Config) : ∀ (out : List Output) (s : State), s.output = out →
    Run cfg s (List.replicate out.length .drain) (out.map some) { s with output := [] }
  | [], s, h => by
    have hs : ({ s with output := [] } : State) = s := by
      cases s
      simp only at h
      subst h
      rfl
    rw [hs]
    exact Run.nil s
  | o :: rest, s, h =>
    Run.cons _ _ _ _ _ _ _ (Transition.drain s o rest h)
      (drain_all cfg rest { s with output := rest } rfl)

theorem reachable_askedConnected {cfg : Config} {s : State} (h : Reachable cfg s) :
    AskedConnected s := by
  induction h with
  | start => exact fun _ ha => by cases ha
  | step _ _ ht ih => exact transition_askedConnected ht ih

/-- From every reachable state, every input the layers below can supply
has a step: the engine never refuses an input that fits. -/
theorem reachable_accepts {cfg : Config} (hc : Admitted cfg) {s : State}
    (hs : Reachable cfg s) {i : Input} (hi : InputBelow cfg s i) :
    ∃ o t, Transition cfg s i o t :=
  transition_total hc (reachable_askedConnected hs) hi

/-- From every reachable state the driver can drain every queued output and
then run the whole next tick, whatever time has passed. No hypothesis
assumes the tick's sends, answers or closes fit. -/
theorem reachable_drain_then_tick {cfg : Config} {s : State} (hs : Reachable cfg s)
    (elapsed : Nat) :
    ∃ t, Run cfg s (List.replicate s.output.length .drain ++ [.tick elapsed])
      (s.output.map some ++ [none]) t := by
  have hd := drain_all cfg s.output s rfl
  have hc : AskedConnected ({ s with output := [] } : State) :=
    (sameHeld_of (s := s) rfl rfl rfl).askedConnected (reachable_askedConnected hs)
  obtain ⟨t, ht⟩ := tick_total cfg _ hc elapsed
  exact ⟨t, run_append hd (Run.cons _ _ _ _ _ _ _ ht (Run.nil t))⟩

/-! ## Recovery: room always comes back -/

/-- Nothing retained: no queued output, held question, lookup, pending
open or connection. -/
def Quiet (s : State) : Prop :=
  s.output = [] ∧ s.asked = [] ∧ s.lookups = [] ∧ s.opening = [] ∧ s.connections = []

/-- A quiet state has room for a server message and for a connection. -/
theorem Quiet.room {cfg : Config} {s : State} (h : Quiet s) :
    ServerRoom cfg s ∧ CreditRoom cfg s := by
  obtain ⟨ho, ha, hl, hop, hc⟩ := h
  have hr : retainedCredits s = 0 := by
    simp [retainedCredits, clientCredits, ho, ha, hl, hop, hc]
  have hsr : serverRetained s = 0 := by simp [serverRetained, ho, ha]
  have h1 := cfg.maxQueuedPositive
  have h2 := cfg.maxRetainedPositive
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hsr]; exact h1
  · unfold CreditRoom; rw [hr]; exact h2
  · unfold CreditRoom; rw [hr]; exact h2

private theorem service_nil (cfg : Config) (a : State) (h : a.lookups = []) :
    Service cfg a.lookups a a := by
  rw [h]
  exact Service.nil a

private theorem le_sum_map {α : Type} (f : α → Nat) : ∀ (l : List α) (x : α), x ∈ l →
    f x ≤ (l.map f).sum
  | [], _, h => by cases h
  | y :: ys, x, h => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (le_sum_map f ys x h) (Nat.le_add_left _ _)

private theorem finish_fold (res : State → Pending → Result) : ∀ (ps : List Pending) (b : State),
    (ps.foldl (fun acc p => finish acc p (res acc p)) b).lookups =
        b.lookups.filter (fun x => ps.all fun p => x.request.handle != p.request.handle) ∧
      (ps.foldl (fun acc p => finish acc p (res acc p)) b).now = b.now ∧
      (ps.foldl (fun acc p => finish acc p (res acc p)) b).asked = b.asked ∧
      (ps.foldl (fun acc p => finish acc p (res acc p)) b).opening = b.opening ∧
      (ps.foldl (fun acc p => finish acc p (res acc p)) b).connections = b.connections ∧
      (ps.foldl (fun acc p => finish acc p (res acc p)) b).serverIdleOverride =
        b.serverIdleOverride
  | [], b => ⟨(List.filter_eq_self.mpr (fun _ _ => rfl)).symm, rfl, rfl, rfl, rfl, rfl⟩
  | p :: ps, b => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := finish_fold res ps (finish b p (res b p))
    refine ⟨?_, h2, h3, h4, h5, h6⟩
    simp only [List.foldl_cons]
    rw [h1]
    simp only [finish, enqueue, clearQueries, List.filter_filter, List.all_cons]
    congr 1
    funext x
    exact Bool.and_comm _ _

/-- A tick late enough passes every lookup deadline, held-question deadline
and open deadline: `advance` releases all three. -/
theorem advance_late (cfg : Config) (s : State) (e : Nat)
    (hl : ∀ p ∈ s.lookups, p.request.deadline ≤ s.now + e)
    (ha : ∀ a ∈ s.asked, a.deadline ≤ s.now + e)
    (ho : ∀ x ∈ s.opening, x.2.2 ≤ s.now + e) :
    (advance cfg s e).lookups = [] ∧ (advance cfg s e).asked = [] ∧
      (advance cfg s e).opening = [] := by
  obtain ⟨h1, h2, h3, h4, _, _⟩ := finish_fold
    (fun acc p => .failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted))
    ({ s with now := s.now + e }.lookups.filter fun p =>
      p.request.deadline ≤ s.now + e || p.remaining == 0)
    { s with now := s.now + e }
  refine ⟨?_, ?_, ?_⟩
  · simp only [advance, expireAsked]
    rw [h1]
    apply List.filter_eq_nil_iff.mpr
    intro x hx hall
    have hmem : x ∈ ({ s with now := s.now + e } : State).lookups.filter fun p =>
        p.request.deadline ≤ s.now + e || p.remaining == 0 := by
      apply List.mem_filter.mpr
      exact ⟨hx, by simp [hl x hx]⟩
    have := List.all_eq_true.mp hall x hmem
    simp at this
  · simp only [advance, expireAsked]
    apply List.filter_eq_nil_iff.mpr
    intro a ham hlt
    rw [h3] at ham
    rw [h2] at hlt
    have := ha a ham
    have hlt' : s.now + e < a.deadline := of_decide_eq_true hlt
    omega
  · simp only [advance, expireAsked]
    rw [h4]
    apply List.filter_eq_nil_iff.mpr
    intro x hx hlt
    rw [h2] at hlt
    have := ho x hx
    obtain ⟨l, r, d⟩ := x
    have hlt' : s.now + e < d := of_decide_eq_true hlt
    simp only at this
    omega

private theorem close_fold : ∀ (cs : List Connection) (b : State),
    (b.lookups = [] → (cs.foldl (fun acc (c : Connection) =>
      enqueue (loseConnection acc c.key) (.close c.key)) b).lookups = []) ∧
    (b.asked = [] → (cs.foldl (fun acc (c : Connection) =>
      enqueue (loseConnection acc c.key) (.close c.key)) b).asked = []) ∧
    (cs.foldl (fun acc (c : Connection) =>
      enqueue (loseConnection acc c.key) (.close c.key)) b).opening = b.opening ∧
    (cs.foldl (fun acc (c : Connection) =>
      enqueue (loseConnection acc c.key) (.close c.key)) b).connections =
        b.connections.filter (fun x => cs.all fun c => x.key != c.key)
  | [], b => ⟨fun h => h, fun h => h, rfl, (List.filter_eq_self.mpr (fun _ _ => rfl)).symm⟩
  | c :: cs, b => by
    obtain ⟨h1, h2, h3, h4⟩ := close_fold cs (enqueue (loseConnection b c.key) (.close c.key))
    refine ⟨?_, ?_, h3, ?_⟩
    · intro hb
      exact h1 (by simp [enqueue, loseConnection, hb])
    · intro hb
      exact h2 (by simp [enqueue, loseConnection, hb])
    · simp only [List.foldl_cons]
      rw [h4]
      simp only [enqueue, loseConnection, List.filter_filter, List.all_cons]
      congr 1
      funext x
      exact Bool.and_comm _ _

/-- With no lookup, held question or pending open, idle closing keeps it so. -/
theorem closeIdle_keeps (cfg : Config) (s : State) (hl : s.lookups = []) (ha : s.asked = [])
    (ho : s.opening = []) :
    (closeIdle cfg s).lookups = [] ∧ (closeIdle cfg s).asked = [] ∧
      (closeIdle cfg s).opening = [] := by
  obtain ⟨h1, h2, h3, _⟩ := close_fold (s.connections.filter (idleDue cfg s)) s
  exact ⟨h1 hl, h2 ha, h3.trans ho⟩

/-- The idle time a connection is allowed (RFC 7766 section 6.2.3). -/
def idleAllowance (cfg : Config) (s : State) (c : Connection) : Nat :=
  c.activity + (if c.client then c.negotiatedIdle.getD 0
    else s.serverIdleOverride.getD cfg.serverIdle)

/-- With nothing outstanding and every idle allowance passed, idle closing
closes every connection. -/
theorem closeIdle_all (cfg : Config) (s : State) (hout : s.output = []) (hl : s.lookups = [])
    (ha : s.asked = []) (hd : ∀ c ∈ s.connections, idleAllowance cfg s c ≤ s.now) :
    (closeIdle cfg s).connections = [] := by
  obtain ⟨_, _, _, h4⟩ := close_fold (s.connections.filter (idleDue cfg s)) s
  simp only [closeIdle]
  rw [h4]
  apply List.filter_eq_nil_iff.mpr
  intro x hx hall
  have hdue : idleDue cfg s x = true := by
    have := hd x hx
    simp only [idleAllowance] at this
    simp [idleDue, outstanding, hout, hl, ha, this]
  have := List.all_eq_true.mp hall x (List.mem_filter.mpr ⟨hx, hdue⟩)
  simp at this

/-- A tick with nothing to expire only moves the clock. -/
theorem advance_idle (cfg : Config) (s : State) (e : Nat) (hout : s.output = [])
    (hl : s.lookups = []) (ha : s.asked = []) (ho : s.opening = []) :
    advance cfg s e = { s with now := s.now + e } := by
  cases s
  simp only at hout hl ha ho
  subst hout hl ha ho
  simp [advance, expireAsked]

/-- No deadlock: from every state, draining the outputs, a tick late enough
for every deadline, draining again, a tick late enough for every idle
allowance and a last drain reach a state with nothing retained. There the
engine has room for every message and connection (`Quiet.room`), so a
budget filled by a peer cannot stay full. -/
theorem recovers (cfg : Config) (s : State) :
    ∃ (is : List Input) (os : List (Option Output)) (t : State),
      (∀ i ∈ is, i = .drain ∨ ∃ e, i = .tick e) ∧ Run cfg s is os t ∧ Quiet t := by
  -- drain
  let s1 : State := { s with output := [] }
  have r1 := drain_all cfg s.output s rfl
  -- a tick past every deadline
  let e1 := (s.lookups.map (·.request.deadline)).sum + (s.asked.map (·.deadline)).sum +
    (s.opening.map (·.2.2)).sum
  obtain ⟨al, aa, ao⟩ := advance_late cfg s1 e1
    (fun p hp => by
      have := le_sum_map (·.request.deadline) s.lookups p hp
      show p.request.deadline ≤ s.now + e1
      omega)
    (fun a ha => by
      have := le_sum_map (·.deadline) s.asked a ha
      show a.deadline ≤ s.now + e1
      omega)
    (fun x hx => by
      have := le_sum_map (·.2.2) s.opening x hx
      show x.2.2 ≤ s.now + e1
      omega)
  let a1 := advance cfg s1 e1
  have t1 : Transition cfg s1 (.tick e1) none (closeIdle cfg a1) :=
    Transition.tick s1 a1 a1 e1 (service_nil cfg a1 al) (AnswerAll.done a1 aa)
  obtain ⟨cl, ca, co⟩ := closeIdle_keeps cfg a1 al aa ao
  let s2 := closeIdle cfg a1
  -- drain
  let s3 : State := { s2 with output := [] }
  have r3 := drain_all cfg s2.output s2 rfl
  -- a tick past every idle allowance
  let e2 := (s3.connections.map (idleAllowance cfg s3)).sum
  have ha2 : advance cfg s3 e2 = { s3 with now := s3.now + e2 } := advance_idle cfg s3 e2 rfl cl ca co
  let a2 : State := { s3 with now := s3.now + e2 }
  have t2 : Transition cfg s3 (.tick e2) none (closeIdle cfg a2) := by
    have h := Transition.tick s3 (advance cfg s3 e2) (advance cfg s3 e2) e2
      (service_nil cfg _ (by rw [ha2]; exact cl)) (AnswerAll.done _ (by rw [ha2]; exact ca))
    rw [ha2] at h
    exact h
  obtain ⟨dl, da, dop⟩ := closeIdle_keeps cfg a2 cl ca co
  have dc : (closeIdle cfg a2).connections = [] := closeIdle_all cfg a2 rfl cl ca (by
    intro c hc
    have := le_sum_map (idleAllowance cfg s3) s3.connections c hc
    show idleAllowance cfg s3 c ≤ s3.now + e2
    omega)
  let s4 := closeIdle cfg a2
  -- drain
  have r5 := drain_all cfg s4.output s4 rfl
  refine ⟨_, _, { s4 with output := [] },
    ?_, run_append r1 (Run.cons _ _ _ _ _ _ _ t1 (run_append r3
      (Run.cons _ _ _ _ _ _ _ t2 r5))), rfl, da, dl, dop, dc⟩
  intro i hi
  simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hi
  rcases hi with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

/-- No deadlock, from every reachable state: after the recovery run the
engine accepts every input the layers below can supply, and it has room
for a server message and for a connection. -/
theorem reachable_recovers {cfg : Config} (hc : Admitted cfg) {s : State}
    (hs : Reachable cfg s) :
    ∃ (is : List Input) (os : List (Option Output)) (t : State),
      (∀ i ∈ is, i = .drain ∨ ∃ e, i = .tick e) ∧ Run cfg s is os t ∧
      ServerRoom cfg t ∧ CreditRoom cfg t ∧
      ∀ i, InputBelow cfg t i → ∃ o u, Transition cfg t i o u := by
  obtain ⟨is, os, t, hin, hr, hq⟩ := recovers cfg s
  refine ⟨is, os, t, hin, hr, hq.room.1, hq.room.2, ?_⟩
  intro i hi
  exact transition_total hc (hr.askedConnected (reachable_askedConnected hs)) hi

#print axioms reachable_accepts
#print axioms reachable_drain_then_tick
#print axioms recovers
#print axioms reachable_recovers

end DnsEngine.Interface
