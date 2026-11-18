import DnsMemory

/-!
# Connection keys and idle closing, spec side

Two facts the Rust `close_idle` proof needs, stated over the spec alone (no
translation is imported):

* `reachable_keysNodup`: in a reachable state no two connections share a
  key. `Establishment` admits only a key no connection holds (RFC 7766 6:
  "The driver uses fresh monotonically increasing keys"), and every other
  transition keeps the keys or drops some.
* `idleDue_close`: closing connection `k` (`loseConnection`, then the
  `.close k` output) leaves `idleDue` of every connection with another key
  unchanged. So the spec's `closeIdle`, which computes the due set once, is
  the same as testing each connection in the current state, which is what
  the Rust does.
-/

set_option linter.unusedSimpArgs false

namespace DnsEngine.Interface

/-- No two connections share a key. -/
def KeysNodup (s : State) : Prop := (s.connections.map (·.key)).Nodup

/-- The keys after an operation are a sublist of the keys before it. -/
def KeysSub (s t : State) : Prop :=
  (t.connections.map (·.key)).Sublist (s.connections.map (·.key))

theorem KeysSub.refl (s : State) : KeysSub s s := List.Sublist.refl _

theorem KeysSub.trans {s t u : State} (h1 : KeysSub s t) (h2 : KeysSub t u) : KeysSub s u :=
  List.Sublist.trans h2 h1

theorem KeysSub.nodup {s t : State} (h : KeysSub s t) (hs : KeysNodup s) : KeysNodup t :=
  hs.sublist h

theorem keysSub_touch (s : State) (r : Route) : KeysSub s (touch s r) := by
  cases r with
  | udp => exact KeysSub.refl s
  | tcp key =>
    unfold KeysSub touch
    rw [List.map_map]
    have : ((·.key) ∘ fun x : Connection => if x.key = key then { x with activity := s.now } else x)
        = (·.key) := by
      funext x
      simp only [Function.comp]
      split <;> rfl
    rw [this]
    exact List.Sublist.refl _

theorem keysSub_lose (s : State) (key : Nat) : KeysSub s (loseConnection s key) := by
  unfold KeysSub loseConnection
  exact (List.filter_sublist).map _

theorem keysSub_enqueue (s : State) (o : Output) : KeysSub s (enqueue s o) := KeysSub.refl s

theorem keysSub_recordRtt (s : State) (p : Pending) (r : Route) : KeysSub s (recordRtt s p r) := by
  unfold recordRtt
  split <;> try exact KeysSub.refl s
  split <;> exact KeysSub.refl s

theorem keysSub_serviceOne {cfg : Config} {p : Pending} {s t : State}
    (h : ServiceOne cfg p s t) : KeysSub s t := by
  cases h with
  | send e a d =>
    unfold sentState
    exact keysSub_touch _ _
  | _ => exact KeysSub.refl s

theorem keysSub_service {cfg : Config} {ps : List Pending} {s t : State}
    (h : Service cfg ps s t) : KeysSub s t := by
  induction h with
  | nil => exact KeysSub.refl _
  | cons _ _ _ _ _ h _ ih => exact (keysSub_serviceOne h).trans ih

theorem keysSub_receive {cfg : Config} {r : Route} {m : Dns.Message}
    {size : Nat} {s t : State} (h : Receive cfg r m size s t) : KeysSub s t := by
  cases h with
  | finish p | canonical p | truncated p | ednsFallback p | ednsFail p =>
    exact keysSub_recordRtt s p r
  | serverFault p e =>
    by_cases he : ((liveServers p).filter (· != e)).isEmpty = true <;>
      simp only [removeServer, he] <;> exact keysSub_recordRtt s p r
  | _ => exact KeysSub.refl s

theorem keysSub_closeIdle (cfg : Config) (s : State) : KeysSub s (closeIdle cfg s) :=
  foldl_inv (KeysSub s)
    (fun acc (c : Connection) => enqueue (loseConnection acc c.key) (.close c.key))
    (fun _ _ h => h.trans (keysSub_lose _ _)) _ _ (KeysSub.refl s)

theorem keysSub_advance (cfg : Config) (s : State) (elapsed : Nat) :
    KeysSub s (advance cfg s elapsed) :=
  foldl_inv (KeysSub s)
    (fun acc p => finish acc p
      (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted)))
    (fun _ _ h => h) _ _ (KeysSub.refl s)

theorem keysSub_answer {cfg : Config} {s t : State} (h : AnswerAll cfg s t) : KeysSub s t := by
  induction h with
  | done => exact KeysSub.refl _
  | answer s _ a _ _ _ _ ih =>
    exact (show KeysSub s (touch (answerQuestion cfg s a) a.route) from
      keysSub_touch (answerQuestion cfg s a) a.route).trans ih

theorem transition_keysNodup {cfg : Config} {s t : State} {i : Input} {o : Option Output}
    (h : Transition cfg s i o t) (hs : KeysNodup s) : KeysNodup t := by
  cases h with
  | receive _ r _ _ _ hr => exact ((keysSub_touch s r).trans (keysSub_receive hr)).nodup hs
  | malformed r => exact (keysSub_touch s r).nodup hs
  | closed key => exact (keysSub_lose s key).nodup hs
  | abortConnection key =>
    split
    · exact (keysSub_lose s key).nodup hs
    · exact hs
  | answer a =>
    exact (show KeysSub s (touch (answerQuestion cfg s a) a.route) from
      keysSub_touch (answerQuestion cfg s a) a.route).nodup hs
  | established c hc =>
    unfold KeysNodup established
    rw [List.map_append, List.nodup_append]
    refine ⟨hs, by simp, ?_⟩
    intro a ha b hb
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    obtain ⟨old, ho, rfl⟩ := List.mem_map.mp ha
    rw [hb]
    exact hc.1 old ho
  | tick mid final elapsed hservice hanswer =>
    exact (((keysSub_advance cfg s elapsed).trans (keysSub_service hservice)).trans
      ((keysSub_answer hanswer).trans (keysSub_closeIdle cfg final))).nodup hs
  | _ => exact hs

/-- In a reachable state no two connections share a key. -/
theorem reachable_keysNodup {cfg : Config} {s : State} (h : Reachable cfg s) : KeysNodup s := by
  induction h with
  | start => exact List.nodup_nil
  | step _ _ ht ih => exact transition_keysNodup ht ih

/-! ## Idle closing -/

/-- Filtering out only rows `g` rejects leaves `any g` unchanged. -/
theorem any_filter_of {α : Type} {l : List α} {f g : α → Bool}
    (h : ∀ x ∈ l, g x = true → f x = true) : (l.filter f).any g = l.any g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases hf : f x = true
    · simp [hf, ih']
    · have hg : g x = false := by
        cases hg : g x
        · rfl
        · exact absurd (h x List.mem_cons_self hg) hf
      simp [hf, hg, ih']

theorem route_ne_of {r : Route} {k k' : Nat} (hk : k' ≠ k) (h : (r == .tcp k') = true) :
    (r != .tcp k) = true := by
  have h' : r = .tcp k' := by simpa using h
  subst h'
  simp only [bne_iff_ne, ne_eq, Route.tcp.injEq]
  exact hk

theorem uses_ne_of {o : Output} {k k' : Nat} (hk : k' ≠ k) (h : o.uses k' = true) :
    (!o.uses k) = true := by
  cases o with
  | query r m =>
    cases r with
    | udp => simp [Output.uses] at h
    | tcp c =>
      simp only [Output.uses, beq_iff_eq] at h ⊢
      subst h
      simpa using hk
  | respond r _ _ _ _ =>
    cases r with
    | udp => simp [Output.uses] at h
    | tcp c =>
      simp only [Output.uses, beq_iff_eq] at h ⊢
      subst h
      simpa using hk
  | _ => simp [Output.uses] at h

theorem outstanding_close (acc : State) (k : Nat) (c : Connection) (hk : c.key ≠ k) :
    outstanding (enqueue (loseConnection acc k) (.close k)) c = outstanding acc c := by
  have h1 : (acc.asked.filter (fun a => a.route != .tcp k)).any
      (fun a => a.route == .tcp c.key) = acc.asked.any (fun a => a.route == .tcp c.key) :=
    any_filter_of (fun a _ hg => route_ne_of hk hg)
  have h2 : (acc.lookups.map fun p =>
      if p.attempts.any (fun a => a.route == .tcp k) then
        { p with attempts := p.attempts.filter (fun a => a.route != .tcp k), next := acc.now }
      else p).any (fun p => p.attempts.any fun a => a.route == .tcp c.key) =
      acc.lookups.any (fun p => p.attempts.any fun a => a.route == .tcp c.key) := by
    rw [List.any_map]
    apply List.any_congr rfl
    intro p
    simp only [Function.comp]
    split
    · exact any_filter_of (fun a _ hg => route_ne_of hk hg)
    · rfl
  have h3 : (acc.output.filter (fun o : Output => !o.uses k) ++ [Output.close k]).any (Output.uses c.key) =
      acc.output.any (Output.uses c.key) := by
    rw [List.any_append]
    simp only [List.any_cons, List.any_nil, Output.uses, Bool.or_false]
    exact any_filter_of (fun o _ hg => uses_ne_of hk hg)
  unfold outstanding enqueue loseConnection
  dsimp only
  rw [h1, h2, h3]

/-- Closing connection `k` leaves `idleDue` of every connection with another
key unchanged: its work, its queued outputs, its activity and the clock are
the same. -/
theorem idleDue_close (cfg : Config) (acc : State) (k : Nat) (c : Connection) (hk : c.key ≠ k) :
    idleDue cfg (enqueue (loseConnection acc k) (.close k)) c = idleDue cfg acc c := by
  unfold idleDue
  rw [outstanding_close acc k c hk]
  rfl

/-- Closing the connection with key `k` and queueing its `.close`. -/
def closeOne (s : State) (k : Nat) : State := enqueue (loseConnection s k) (.close k)

/-- `closeIdle` over the connections `l`, with the due set computed in `s`. -/
def closeIdleList (cfg : Config) (s : State) (l : List Connection) : State :=
  (l.filter (idleDue cfg s)).foldl (fun acc c => closeOne acc c.key) s

theorem closeIdle_eq (cfg : Config) (s : State) :
    closeIdle cfg s = closeIdleList cfg s s.connections := rfl

theorem closeIdleList_nil (cfg : Config) (s : State) : closeIdleList cfg s [] = s := rfl

/-- A connection that is not due is skipped. -/
theorem closeIdleList_cons_keep (cfg : Config) (s : State) (c : Connection) (l : List Connection)
    (hc : idleDue cfg s c = false) : closeIdleList cfg s (c :: l) = closeIdleList cfg s l := by
  simp [closeIdleList, List.filter_cons, hc]

/-- A due connection is closed first; the rest are then tested in the state
after the close, which gives the same due set when no other connection has
its key. -/
theorem closeIdleList_cons_close (cfg : Config) (s : State) (c : Connection) (l : List Connection)
    (hc : idleDue cfg s c = true) (hkey : ∀ x ∈ l, x.key ≠ c.key) :
    closeIdleList cfg s (c :: l) = closeIdleList cfg (closeOne s c.key) l := by
  have hf : l.filter (idleDue cfg (closeOne s c.key)) = l.filter (idleDue cfg s) :=
    List.filter_congr (fun x hx => idleDue_close cfg s c.key x (hkey x hx))
  simp only [closeIdleList, List.filter_cons, hc, ite_true, List.foldl_cons, hf]

/-- With no outstanding work on `c`, losing `c` changes only the connection
list. -/
theorem loseConnection_quiet (s : State) (c : Connection) (hc : outstanding s c = false) :
    loseConnection s c.key = { s with connections := s.connections.filter (fun x => x.key != c.key) } := by
  simp only [outstanding, Bool.or_eq_false_iff] at hc
  obtain ⟨⟨ha, hl⟩, ho⟩ := hc
  have hasked : s.asked.filter (fun a => a.route != .tcp c.key) = s.asked := by
    apply List.filter_eq_self.mpr
    intro a hm
    have := List.any_eq_false.mp ha a hm
    simpa using this
  have hlook : (s.lookups.map fun p =>
      if p.attempts.any (fun a => a.route == .tcp c.key) then
        { p with attempts := p.attempts.filter (fun a => a.route != .tcp c.key), next := s.now }
      else p) = s.lookups := by
    conv => rhs; rw [← List.map_id s.lookups]
    apply List.map_congr_left
    intro p hm
    have := List.any_eq_false.mp hl p hm
    simp only [id]
    have hf : (p.attempts.any fun a => a.route == .tcp c.key) = false := by simpa using this
    simp [hf]
  have hout : s.output.filter (fun o => !o.uses c.key) = s.output := by
    apply List.filter_eq_self.mpr
    intro o hm
    have := List.any_eq_false.mp ho o hm
    simpa using this
  unfold loseConnection
  rw [hasked, hlook, hout]

/-- Dropping the one row with key `k` from a list with distinct keys. -/
theorem length_filter_key {l : List Connection} {c : Connection} (hc : c ∈ l)
    (hn : (l.map (·.key)).Nodup) : (l.filter (fun x => x.key != c.key)).length + 1 = l.length := by
  induction l with
  | nil => cases hc
  | cons y ys ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.mp hc with rfl | hm
    · have : ys.filter (fun x => x.key != c.key) = ys := by
        apply List.filter_eq_self.mpr
        intro x hx
        have : x.key ≠ c.key := fun e => hn.1 ⟨x, hx, e⟩
        simpa using this
      simp [List.filter_cons, this]
    · have hne : y.key ≠ c.key := fun e => hn.1 ⟨c, hm, e.symm⟩
      have := ih hm hn.2
      simp [List.filter_cons, hne, this]

/-- Closing an idle connection keeps the retained credit: one connection
less, one output more. -/
theorem retainedCredits_closeOne (s : State) (c : Connection) (hm : c ∈ s.connections)
    (hn : KeysNodup s) (hc : outstanding s c = false) :
    retainedCredits (closeOne s c.key) = retainedCredits s := by
  unfold closeOne retainedCredits enqueue
  rw [loseConnection_quiet s c hc]
  have := length_filter_key hm hn
  simp only [List.length_append, List.length_singleton]
  omega

end DnsEngine.Interface
