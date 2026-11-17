import DnsEngineSpec

namespace DnsEngine.Interface

open Dns (Message Bytes)

@[simp] theorem touch_output (s : State) (r : Route) : (touch s r).output = s.output := by
  cases r <;> rfl

@[simp] theorem recordRtt_output (s : State) (p : Pending) (r : Route) :
    (recordRtt s p r).output = s.output := by
  cases r with
  | tcp _ => rfl
  | udp _ _ => simp only [recordRtt]; split <;> rfl

theorem finish_output (s : State) (p : Pending) (r : Result) :
    (finish s p r).output.length ≤ s.output.length + 1 := by
  simp only [finish, enqueue, clearQueries, List.length_append, List.length_singleton]
  exact Nat.add_le_add_right (List.length_filter_le _ _) 1

theorem loseConnection_output (s : State) (k : Nat) :
    (loseConnection s k).output.length ≤ s.output.length := List.length_filter_le _ _

theorem receive_output {cfg : Config} {r : Route} {m : Message} {n : Nat} {s t : State}
    (h : Receive cfg r m n s t) : t.output.length ≤ s.output.length + 1 := by
  cases h with
  | finish p result _ _ => simpa using finish_output (recordRtt s p r) p result
  | ednsFail p _ _ => simpa using finish_output (recordRtt s p r) p (.failed .ednsUnavailable)
  | canonical p _ _ _ _ _ =>
    change ((recordRtt s p r).output.filter _).length ≤ _
    apply Nat.le_trans (List.length_filter_le _ _)
    simp
  | truncated p _ _ _ _ =>
    change ((recordRtt s p r).output.filter _).length ≤ _
    apply Nat.le_trans (List.length_filter_le _ _)
    simp
  | ednsFallback p _ _ _ =>
    change ((recordRtt s p r).output.filter _).length ≤ _
    apply Nat.le_trans (List.length_filter_le _ _)
    simp
  | serverFault p e immediate _ _ _ =>
    simp only [removeServer]
    split
    · simpa using finish_output (recordRtt s p r) p (.failed .noServers)
    · simp
  | _ => simp [enqueue, keepQuestion]

private theorem fold_output {α : Type} (f : State → α → State)
    (hf : ∀ s x, (f s x).output.length ≤ s.output.length + 1) :
    ∀ (xs : List α) (s : State), (xs.foldl f s).output.length ≤ s.output.length + xs.length
  | [], _ => Nat.le_refl _
  | x :: xs, s => by
    have h := fold_output f hf xs (f s x)
    have h' := hf s x
    simp only [List.foldl_cons, List.length_cons]
    omega

theorem serviceOne_output {cfg : Config} {p : Pending} {s t : State}
    (h : ServiceOne cfg p s t) : t.output.length ≤ s.output.length + 1 := by
  cases h with
  | exhaustedServers => exact finish_output _ _ _
  | resourceFailure => exact finish_output _ _ _
  | busyConnection => exact finish_output _ _ _
  | send => simp [sentState, enqueue]
  | «open» => simp [startOpen, enqueue]
  | _ => simp

theorem service_output {cfg : Config} {ps : List Pending} {s t : State}
    (h : Service cfg ps s t) : t.output.length ≤ s.output.length + ps.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons _ _ _ _ _ one _ ih =>
    have h := serviceOne_output one
    simp only [List.length_cons]
    omega

theorem answerAll_output {cfg : Config} {s t : State} (h : AnswerAll cfg s t) :
    t.output.length ≤ s.output.length + s.asked.length := by
  induction h with
  | done => omega
  | answer s _ a ha _ _ _ ih =>
    have hlt : (s.asked.filter fun x => x.handle != a.handle).length < s.asked.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨a, ha, by simp⟩
    simp only [touch_output, touch_asked, answerQuestion, enqueue, List.length_append,
      List.length_singleton] at ih
    omega

theorem closeIdle_output (cfg : Config) (s : State) :
    (closeIdle cfg s).output.length ≤ s.output.length + s.connections.length := by
  have hf := fold_output (fun acc c => enqueue (loseConnection acc c.key) (.close c.key))
    (fun acc c => by
      simpa [enqueue] using Nat.add_le_add_right (loseConnection_output acc c.key) 1)
    (s.connections.filter (idleDue cfg s)) s
  exact Nat.le_trans hf (Nat.add_le_add_left (List.length_filter_le _ _) _)

theorem advance_output (cfg : Config) (s : State) (elapsed : Nat) :
    (advance cfg s elapsed).output.length ≤
      s.output.length + s.lookups.length + s.asked.length := by
  let timed : State := { s with now := s.now + elapsed }
  let expired := timed.lookups.filter fun p =>
    p.request.deadline ≤ timed.now || p.remaining == 0
  let done := expired.foldl (fun acc p => finish acc p
    (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted))) timed
  have ho : done.output.length ≤ s.output.length + s.lookups.length :=
    Nat.le_trans (fold_output (fun acc p => finish acc p
      (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted)))
      (fun _ _ => finish_output _ _ _) expired timed)
      (Nat.add_le_add_left (List.length_filter_le _ _) _)
  have ha : done.asked = s.asked := foldl_inv (fun t : State => t.asked = s.asked)
    (fun acc p => finish acc p
      (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted)))
    (fun _ _ h => h) expired timed rfl
  change (done.output ++ _).length ≤ _
  rw [List.length_append]
  have hmap := List.length_filterMap_le (l := done.asked.filter fun a => a.deadline ≤ done.now)
    (f := fun a => if connected done a.route then
      some (serverOutput cfg a.route a.query ⟨false, 2, [], []⟩ []) else none)
  have hfilter : (done.asked.filter fun a => a.deadline ≤ done.now).length ≤ s.asked.length :=
    Nat.le_trans (List.length_filter_le _ _) (by simpa only [ha] using Nat.le_refl s.asked.length)
  exact Nat.add_le_add ho (Nat.le_trans hmap hfilter)

theorem advance_lookups (cfg : Config) (s : State) (elapsed : Nat) :
    (advance cfg s elapsed).lookups.length ≤ s.lookups.length := by
  unfold advance expireAsked
  dsimp only
  exact foldl_inv (fun t : State => t.lookups.length ≤ s.lookups.length)
    (fun acc p => finish acc p
      (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted)))
    (fun t _ h => Nat.le_trans (List.length_filter_le _ _) h) _
    { s with now := s.now + elapsed } (Nat.le_refl _)

theorem advance_asked (cfg : Config) (s : State) (elapsed : Nat) :
    (advance cfg s elapsed).asked.length ≤ s.asked.length := by
  unfold advance expireAsked
  dsimp only
  apply Nat.le_trans (List.length_filter_le _ _)
  exact foldl_inv (fun t : State => t.asked.length ≤ s.asked.length)
    (fun acc p => finish acc p
      (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted)))
    (fun _ _ h => h) _ { s with now := s.now + elapsed } (Nat.le_refl _)

theorem service_held {cfg : Config} {ps : List Pending} {s t : State}
    (h : Service cfg ps s t) : t.asked = s.asked ∧ t.connections.length = s.connections.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ s mid _ one _ ih =>
    have h : mid.asked = s.asked ∧ mid.connections.length = s.connections.length := by
      cases one with
      | send _ a _ _ =>
        simp only [sentState, enqueue]
        cases a.route <;> simp [touch]
      | _ => exact ⟨rfl, rfl⟩
    exact ⟨ih.1.trans h.1, ih.2.trans h.2⟩

theorem answerAll_connections {cfg : Config} {s t : State} (h : AnswerAll cfg s t) :
    t.connections.length = s.connections.length := by
  induction h with
  | done => rfl
  | answer _ _ a _ _ _ _ ih =>
    rw [ih]
    cases a.route <;> simp [touch, answerQuestion, enqueue]

@[simp] theorem recordRtt_lookups (s : State) (p : Pending) (r : Route) :
    (recordRtt s p r).lookups = s.lookups := by
  cases r with
  | tcp _ => rfl
  | udp _ _ => simp only [recordRtt]; split <;> rfl

@[simp] theorem touch_lookups (s : State) (r : Route) : (touch s r).lookups = s.lookups := by
  cases r <;> rfl

@[simp] theorem touch_connections_length (s : State) (r : Route) :
    (touch s r).connections.length = s.connections.length := by
  cases r <;> simp [touch]

theorem service_lookups {cfg : Config} {ps : List Pending} {s t : State}
    (h : Service cfg ps s t) : t.lookups.length ≤ s.lookups.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons _ _ _ _ _ one _ ih =>
    apply Nat.le_trans ih
    cases one with
    | send => simp [sentState, enqueue]
    | «open» => simp [startOpen, enqueue]
    | exhaustedServers => exact List.length_filter_le _ _
    | resourceFailure => exact List.length_filter_le _ _
    | busyConnection => exact List.length_filter_le _ _
    | _ => exact Nat.le_refl _

theorem answerAll_lookups {cfg : Config} {s t : State} (h : AnswerAll cfg s t) :
    t.lookups = s.lookups := by
  induction h with
  | done => rfl
  | answer _ _ _ _ _ _ _ ih => simpa only [touch_lookups, answerQuestion, enqueue] using ih

/-- Counts of admitted work. Output space covers a full scheduling pass
after a drain; the transport backlog owns connections not yet admitted. -/
def TablesWithin (cfg : Config) (s : State) : Prop :=
  s.lookups.length ≤ cfg.maxPending ∧ s.asked.length ≤ cfg.maxPending ∧
    s.connections.length ≤ cfg.maxConnections

theorem recordRtt_tables {cfg : Config} {s : State} (p : Pending) (r : Route)
    (hs : TablesWithin cfg s) : TablesWithin cfg (recordRtt s p r) := by
  cases r with
  | tcp _ => exact hs
  | udp _ _ => simp only [recordRtt]; split <;> exact hs

theorem loseConnection_tables {cfg : Config} {s : State} (k : Nat)
    (hs : TablesWithin cfg s) : TablesWithin cfg (loseConnection s k) := by
  refine ⟨?_, Nat.le_trans (List.length_filter_le _ _) hs.2.1,
    Nat.le_trans (List.length_filter_le _ _) hs.2.2⟩
  simpa only [loseConnection, List.length_map] using hs.1

theorem receive_tables {cfg : Config} {r : Route} {m : Message} {n : Nat} {s t : State}
    (h : Receive cfg r m n s t) (hs : TablesWithin cfg s) : TablesWithin cfg t := by
  cases h with
  | question _ _ _ _ _ hroom _ =>
    exact ⟨hs.1, by simpa [keepQuestion] using Nat.succ_le_of_lt hroom, hs.2.2⟩
  | finish p _ _ _ | ednsFail p _ _ =>
    have hr := recordRtt_tables p r hs
    exact ⟨Nat.le_trans (List.length_filter_le _ _) hr.1, hr.2⟩
  | canonical p _ _ _ _ _ | truncated p _ _ _ _ | ednsFallback p _ _ _ =>
    have hr := recordRtt_tables p r hs
    simpa only [TablesWithin, canonicalState, retryTcp, retryClassic, clearQueries,
      List.length_map] using hr
  | serverFault p e immediate _ _ _ =>
    have hr := recordRtt_tables p r hs
    simp only [removeServer]
    split
    · exact ⟨Nat.le_trans (List.length_filter_le _ _) hr.1, hr.2⟩
    · simpa only [TablesWithin, List.length_map] using hr
  | _ => exact hs

theorem transition_tables {cfg : Config} {s t : State} {i : Input} {o : Option Output}
    (h : Transition cfg s i o t) (hi : InputBelow cfg s i) (hs : TablesWithin cfg s) :
    TablesWithin cfg t := by
  cases h with
  | lookup => exact ⟨by simpa [beginLookup] using Nat.succ_le_of_lt hi.1, hs.2⟩
  | receive _ r _ _ _ hr =>
    apply receive_tables hr
    simpa only [TablesWithin, touch_lookups, touch_asked, touch_connections_length] using hs
  | malformed r =>
    simpa only [TablesWithin, enqueue, touch_lookups, touch_asked, touch_connections_length] using hs
  | established c _ => exact ⟨hs.1, hs.2.1, by
      simpa [DnsEngine.established] using Nat.succ_le_of_lt hi.2⟩
  | closed key => exact loseConnection_tables key hs
  | abortConnection key =>
    split
    · exact loseConnection_tables key hs
    · exact hs
  | answer a _ _ _ =>
    refine ⟨?_, ?_, ?_⟩
    · simpa only [touch_lookups, answerQuestion, enqueue] using hs.1
    · rw [touch_asked]
      exact Nat.le_trans (List.length_filter_le _ _) hs.2.1
    · simpa only [touch_connections_length, answerQuestion, enqueue] using hs.2.2
  | reduceUdp => simpa only [TablesWithin, List.length_map] using hs
  | tick mid final elapsed hservice hanswer =>
    have hfinal : TablesWithin cfg final := by
      refine ⟨?_, ?_, ?_⟩
      · rw [answerAll_lookups hanswer]
        exact Nat.le_trans (service_lookups hservice) (Nat.le_trans (advance_lookups cfg s elapsed) hs.1)
      · rw [answerAll_done hanswer]; exact Nat.zero_le _
      · rw [answerAll_connections hanswer, (service_held hservice).2, (advance_held cfg s elapsed).1]
        exact hs.2.2
    exact foldl_inv (TablesWithin cfg)
      (fun acc (c : Connection) => enqueue (loseConnection acc c.key) (.close c.key))
      (fun _ c h => loseConnection_tables c.key h) _ final hfinal
  | _ => exact hs

theorem Obligations.tables_bound {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) : TablesWithin cfg (impl.view st) := by
  induction hr with
  | start => rw [(h.start cfg hc).2]; exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | step st i hr hi ih => exact transition_tables (h.refines cfg hc st i hr hi) hi ih

/-- Draining outputs always leaves enough room to run mandatory expiry and
scheduling. Capacity cannot indefinitely block the timer on admitted work. -/
theorem Obligations.drained_tick {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) (he : (impl.view st).output = []) (elapsed : Nat) :
    InputBelow cfg (impl.view st) (.tick elapsed) := by
  obtain ⟨hl, ha, hconn⟩ := h.tables_bound hc hr
  have hwork := cfg.outputCoversWork
  change (impl.view st).output.length + _ ≤ cfg.maxOutput
  rw [he]
  dsimp only [List.length_nil, OutputReserve]
  omega

/-- A concrete, conservative reservation bounds every transition's output
growth, including expiry, scheduling and out-of-order completion. -/
theorem transition_output {cfg : Config} {s t : State} {i : Input} {o : Option Output}
    (h : Transition cfg s i o t) : t.output.length ≤ s.output.length + OutputReserve s i := by
  cases h with
  | receive _ _ _ _ _ hr => simpa [OutputReserve] using receive_output hr
  | closed key => exact loseConnection_output _ key
  | abortConnection key =>
    split
    · simpa [enqueue, OutputReserve] using Nat.add_le_add_right (loseConnection_output s key) 1
    · simp [OutputReserve]
  | answer a _ _ _ => simp [touch_output, answerQuestion, enqueue, OutputReserve]
  | tick mid final elapsed hservice hanswer =>
    have h1 := advance_output cfg s elapsed
    have h2 := service_output hservice
    have h3 := answerAll_output hanswer
    have h4 := closeIdle_output cfg final
    have hl := advance_lookups cfg s elapsed
    have hh := service_held hservice
    have hc := answerAll_connections hanswer
    have ha : mid.asked.length ≤ s.asked.length := by
      rw [hh.1]
      exact advance_asked cfg s elapsed
    have hconn : final.connections.length = s.connections.length := by
      rw [hc, hh.2, (advance_held cfg s elapsed).1]
    simp only [OutputReserve]
    omega
  | drain _ rest he => simp [he, OutputReserve]
  | _ => simp [OutputReserve, beginLookup, enqueue, DnsEngine.established]

theorem InputBelow.outputRoom {cfg : Config} {s : State} {i : Input}
    (hi : InputBelow cfg s i) (hs : s.output.length ≤ cfg.maxOutput) : OutputRoom cfg s i := by
  cases i with
  | lookup _ => exact hi.2
  | message r _ _ => cases r with
    | udp _ _ => exact hi.2
    | tcp _ => exact hi
  | malformed r _ => cases r with
    | udp _ _ => exact hi.2
    | tcp _ => exact hi
  | established _ => exact hs
  | reduceUdp _ _ => exact hs
  | abortConnection _ => exact hi
  | answer _ => exact hi
  | tick _ => exact hi
  | _ => exact hs

/-- Every reachable state of every implementation meeting the interface
has a bounded output queue. This includes arbitrary admitted input
schedules, without a drain, answer, tick or close fairness assumption. -/
theorem Obligations.output_bound {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) : (impl.view st).output.length ≤ cfg.maxOutput := by
  induction hr with
  | start => rw [(h.start cfg hc).2]; exact Nat.zero_le _
  | step st i hr hi ih =>
    exact Nat.le_trans (transition_output (h.refines cfg hc st i hr hi)) (hi.outputRoom ih)

/-- A full output queue stops TCP consumption; complete frames and partial
prefixes remain with TCP until the driver drains outputs. -/
theorem Obligations.read_full {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} {s : State} (hs : s.output.length = cfg.maxOutput)
    (key : Nat) (b : Bytes) : host.readAvailable cfg s key b = ([], b) := by
  have hr := h.read key 0 b
  simp only [StreamDelivers, ↓reduceIte] at hr
  unfold Host.readAvailable
  rw [hs, Nat.sub_self]
  exact Prod.ext hr.1 hr.2

theorem Obligations.read_reserves {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} {s : State} (hs : s.output.length ≤ cfg.maxOutput)
    (key : Nat) (b : Bytes) {i : Input}
    (hi : i ∈ (host.readAvailable cfg s key b).1) : OutputRoom cfg s i := by
  have hr := h.read key (cfg.maxOutput - s.output.length) b
  unfold Host.readAvailable at hi
  unfold StreamDelivers at hr
  split at hr
  · rw [hr.1] at hi
    cases hi
  · rename_i hroom
    have hlt : s.output.length + 1 ≤ cfg.maxOutput := by omega
    split at hr
    · obtain ⟨⟨input, hd, heq⟩, _⟩ := hr
      rw [heq] at hi
      have he := List.mem_singleton.mp hi
      subst i
      cases input <;> simp only [Delivers] at hd
      all_goals exact hlt
    · rw [hr.1] at hi
      split at hi
      · cases hi
      · have he := List.mem_singleton.mp hi
        subst i
        exact hs

#print axioms transition_output
#print axioms Obligations.output_bound
#print axioms Obligations.tables_bound
#print axioms Obligations.drained_tick
#print axioms Obligations.read_full
#print axioms Obligations.read_reserves
#print axioms obligations_satisfiable
#print axioms transition_total_from_run
#print axioms Obligations.reply_route
#print axioms Dns.Interface.readFrame_deframe

end DnsEngine.Interface
