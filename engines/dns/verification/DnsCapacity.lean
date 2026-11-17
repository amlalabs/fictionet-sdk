import DnsEngineSpec

namespace DnsEngine.Interface

private theorem response_filter_le (xs : List Output) (p : Output → Bool) :
    ((xs.filter p).filter Output.isResponse).length ≤
      (xs.filter Output.isResponse).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> cases hr : x.isResponse <;>
      simp [hp, hr] at * <;> omega

@[simp] theorem serverRetained_touch (s : State) (r : Route) :
    serverRetained (touch s r) = serverRetained s := by
  cases r <;> rfl

@[simp] private theorem serverRetained_enqueue (s : State) (o : Output) :
    serverRetained (enqueue s o) = serverRetained s + if o.isResponse then 1 else 0 := by
  simp only [serverRetained, enqueue, List.filter_append, List.filter_cons,
    List.filter_nil, List.length_append]
  cases o.isResponse <;> simp <;> omega

private theorem serverRetained_finish (s : State) (p : Pending) (r : Result) :
    serverRetained (finish s p r) ≤ serverRetained s := by
  simp only [finish, clearQueries, enqueue, serverRetained, List.filter_append,
    List.filter_cons, Output.isResponse, List.filter_nil, Bool.false_eq_true,
    ↓reduceIte, List.append_nil]
  exact Nat.add_le_add_left (response_filter_le _ _) _

private theorem serverRetained_recordRtt (s : State) (p : Pending) (r : Route) :
    serverRetained (recordRtt s p r) = serverRetained s := by
  unfold recordRtt
  split <;> try rfl
  split <;> rfl

private theorem serverRetained_serviceOne {cfg : Config} {p : Pending} {s t : State}
    (h : ServiceOne cfg p s t) : serverRetained t ≤ serverRetained s := by
  cases h <;> try exact Nat.le_refl _
  · simp only [sentState, serverRetained_enqueue, Output.isResponse, serverRetained_touch]
    exact Nat.le_refl _
  · simp only [startOpen, serverRetained_enqueue, Output.isResponse]
    exact Nat.le_refl _
  · exact serverRetained_finish _ _ _
  · exact serverRetained_finish _ _ _
  · exact serverRetained_finish _ _ _

private theorem serverRetained_service {cfg : Config} {ps : List Pending} {s t : State}
    (h : Service cfg ps s t) : serverRetained t ≤ serverRetained s := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons _ _ _ _ _ h _ ih => exact Nat.le_trans ih (serverRetained_serviceOne h)

private theorem serverRetained_answer {cfg : Config} {s : State} {a : Asked}
    (ha : a ∈ s.asked) : serverRetained (answerQuestion cfg s a) ≤ serverRetained s := by
  have hf : (s.asked.filter fun x => x.handle != a.handle).length < s.asked.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨a, ha, by simp⟩
  simp only [answerQuestion, enqueue, serverRetained, List.filter_append,
    List.filter_cons, serverOutput, Output.isResponse, ↓reduceIte,
    List.filter_nil, List.length_append, List.length_cons, List.length_nil]
  omega

private theorem serverRetained_answerAll {cfg : Config} {s t : State}
    (h : AnswerAll cfg s t) : serverRetained t ≤ serverRetained s := by
  induction h with
  | done => exact Nat.le_refl _
  | answer _ _ _ ha _ _ _ ih =>
    rw [serverRetained_touch] at ih
    exact Nat.le_trans ih (serverRetained_answer ha)

private theorem serverRetained_lose (s : State) (key : Nat) :
    serverRetained (loseConnection s key) ≤ serverRetained s := by
  exact Nat.add_le_add (List.length_filter_le _ _) (response_filter_le _ _)

private theorem serverRetained_closeIdle (cfg : Config) (s : State) :
    serverRetained (closeIdle cfg s) ≤ serverRetained s := by
  unfold closeIdle
  generalize s.connections.filter (idleDue cfg s) = cs
  suffices ∀ (cs : List Connection) (s : State),
      serverRetained (cs.foldl (fun acc c => enqueue (loseConnection acc c.key) (.close c.key)) s)
        ≤ serverRetained s from this cs s
  intro cs
  induction cs with
  | nil => intro s; exact Nat.le_refl _
  | cons c cs ih =>
    intro s
    have hi := ih (enqueue (loseConnection s c.key) (.close c.key))
    have he : serverRetained (enqueue (loseConnection s c.key) (.close c.key)) =
        serverRetained (loseConnection s c.key) := by
      simp [serverRetained, enqueue, Output.isResponse]
    exact Nat.le_trans hi (he ▸ serverRetained_lose s c.key)

private theorem serverRetained_expire (cfg : Config) (s : State) :
    serverRetained (expireAsked cfg s) ≤ serverRetained s := by
  have hf := List.length_filterMap_le (fun a : Asked =>
    if connected s a.route then some (serverOutput cfg a.route a.query ⟨false, 2, [], []⟩ [])
    else none) (s.asked.filter fun a => a.deadline ≤ s.now)
  have hp : (s.asked.filter fun a => s.now < a.deadline).length +
      (s.asked.filter fun a => a.deadline ≤ s.now).length = s.asked.length := by
    induction s.asked with
    | nil => simp
    | cons a as ih =>
      by_cases h : s.now < a.deadline
      · simp [h, Nat.not_le.mpr h] at *; omega
      · simp [h, Nat.le_of_not_gt h] at *; omega
  unfold expireAsked serverRetained
  simp only [List.filter_append, List.length_append]
  have hg := List.length_filter_le Output.isResponse
    ((s.asked.filter fun a => a.deadline ≤ s.now).filterMap fun a =>
      if connected s a.route then some (serverOutput cfg a.route a.query ⟨false, 2, [], []⟩ [])
      else none)
  omega

private theorem serverRetained_advance (cfg : Config) (s : State) (elapsed : Nat) :
    serverRetained (advance cfg s elapsed) ≤ serverRetained s := by
  unfold advance
  generalize htimed : { s with now := s.now + elapsed } = timed
  generalize timed.lookups.filter
    (fun p => p.request.deadline ≤ timed.now || p.remaining == 0) = ps
  have hf : ∀ (ps : List Pending) (s : State), serverRetained
      (ps.foldl (fun acc p => finish acc p
        (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted))) s)
        ≤ serverRetained s := by
    intro ps
    induction ps with
    | nil => intro s; exact Nat.le_refl _
    | cons p ps ih =>
      intro s
      exact Nat.le_trans (ih _) (serverRetained_finish s p _)
  apply Nat.le_trans (serverRetained_expire cfg _)
  exact (by simpa only [serverRetained, ← htimed] using hf _ timed)

private theorem serverRetained_clear (s : State) (p : Pending) :
    serverRetained (clearQueries s p) ≤ serverRetained s :=
  Nat.add_le_add_left (response_filter_le _ _) _

private theorem serverRetained_receive {cfg : Config} {r : Route} {m : Dns.Message}
    {size : Nat} {s t : State} (h : Receive cfg r m size s t) :
    serverRetained t ≤ serverRetained s + 1 := by
  cases h with
  | unrelated | notForServer | serverOversize | busyUdpDrop => omega
  | finish p result =>
    exact Nat.le_trans (serverRetained_finish _ _ _)
      (by rw [serverRetained_recordRtt]; omega)
  | ednsFail p =>
    exact Nat.le_trans (serverRetained_finish _ _ _)
      (by rw [serverRetained_recordRtt]; omega)
  | canonical p n seen rs =>
    change serverRetained (clearQueries (recordRtt s p r) p) ≤ _
    exact Nat.le_trans (serverRetained_clear _ _)
      (by rw [serverRetained_recordRtt]; omega)
  | truncated p e =>
    change serverRetained (clearQueries (recordRtt s p r) p) ≤ _
    exact Nat.le_trans (serverRetained_clear _ _)
      (by rw [serverRetained_recordRtt]; omega)
  | ednsFallback p =>
    change serverRetained (clearQueries (recordRtt s p r) p) ≤ _
    exact Nat.le_trans (serverRetained_clear _ _)
      (by rw [serverRetained_recordRtt]; omega)
  | serverFault p e immediate =>
    change serverRetained (removeServer (recordRtt s p r) p e immediate) ≤ _
    by_cases hempty : ((liveServers p).filter (· != e)).isEmpty = true
    · simp only [removeServer, hempty]
      exact Nat.le_trans (serverRetained_finish _ _ _)
        (by rw [serverRetained_recordRtt]; omega)
    · simp only [removeServer, hempty]
      change serverRetained (recordRtt s p r) ≤ _
      rw [serverRetained_recordRtt]; omega
  | error | busy =>
    simp only [serverRetained_enqueue, serverOutput, Output.isResponse, ↓reduceIte]
    exact Nat.le_refl _
  | question => simp [keepQuestion, serverRetained]; omega

/-- Polling the provider reserves a response slot before a message is
consumed. Servicing, timing out, or closing held work cannot grow this
budget: every held question already owns its future response slot. -/
theorem transition_serverRetained {cfg : Config} {s t : State} {i : Input}
    {o : Option Output} (h : Transition cfg s i o t) (hi : InputBelow cfg s i)
    (hs : serverRetained s ≤ cfg.maxQueued) : serverRetained t ≤ cfg.maxQueued := by
  cases h with
  | receive _ r _ _ _ hr =>
    have room : ServerRoom cfg s := by
      cases r with
      | udp => exact hi.2.1
      | tcp => exact hi.1
    have bound := serverRetained_receive hr
    rw [serverRetained_touch] at bound
    have room := room.1
    omega
  | malformed r =>
    have room : ServerRoom cfg s := by
      cases r with
      | udp => exact hi.2.1
      | tcp => exact hi.1
    change serverRetained (enqueue (touch s r) (.respond _ _ _ _ _)) ≤ _
    simp only [serverRetained, enqueue, List.filter_append, List.filter_cons,
      Output.isResponse, ↓reduceIte, List.filter_nil, List.length_append,
      List.length_cons, List.length_nil]
    change serverRetained (touch s r) + 1 ≤ _
    rw [serverRetained_touch]
    exact Nat.succ_le_of_lt room.1
  | closed key => exact Nat.le_trans (serverRetained_lose _ key) hs
  | abortConnection key =>
    split
    · simpa [serverRetained, enqueue, Output.isResponse] using
        Nat.le_trans (serverRetained_lose s key) hs
    · exact hs
  | answer a ha =>
    rw [serverRetained_touch]
    exact Nat.le_trans (serverRetained_answer ha) hs
  | tick mid final elapsed hservice hanswer =>
    exact Nat.le_trans (serverRetained_closeIdle cfg final)
      (Nat.le_trans (serverRetained_answerAll hanswer)
        (Nat.le_trans (serverRetained_service hservice)
          (Nat.le_trans (serverRetained_advance cfg s elapsed) hs)))
  | drain o rest hout =>
    have hf : (rest.filter Output.isResponse).length ≤
        (s.output.filter Output.isResponse).length := by
      rw [hout]
      cases ho : o.isResponse <;> simp [ho]
    exact Nat.le_trans (Nat.add_le_add_left hf _) hs
  | expiredLookup | badLookup =>
    simpa [serverRetained, enqueue, Output.isResponse] using hs
  | _ => exact hs

/-- Every state reachable by an obligated engine has a bounded number of
held server questions plus queued server replies, for every admitted
configuration and every provider-admitted input sequence. -/
theorem Obligations.serverRetained_bound {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) : serverRetained (impl.view st) ≤ cfg.maxQueued := by
  induction hr with
  | start =>
    rw [(h.start cfg hc).2]
    exact Nat.zero_le _
  | step st i hr hi ih => exact transition_serverRetained (h.refines cfg hc st i hr hi) hi ih

/-- The old no-drain TCP flood is rejected before another message can be
consumed. The provider still owns that message and its unread bytes. -/
theorem tcp_flood_rejected {cfg : Config} {s : State} (hs : cfg.maxQueued ≤ serverRetained s)
    (key : Nat) (m : Dns.Message) (size : Nat) :
    ¬ InputBelow cfg s (.message (.tcp key) m size) := by
  intro h
  exact Nat.not_lt_of_ge hs h.1.1

/-- A malformed TCP message uses the same reserved response space; bad
input cannot bypass the bound by selecting the error path. -/
theorem malformed_flood_rejected {cfg : Config} {s : State}
    (hs : cfg.maxQueued ≤ serverRetained s) (key : Nat) (f : DecodeFailure) :
    ¬ InputBelow cfg s (.malformed (.tcp key) f) := by
  intro h
  exact Nat.not_lt_of_ge hs h.1.1

/-- A reserved poll cannot create an adapter queue of decoded pipelined
messages. Every further frame stays in the exact provider-owned suffix. -/
theorem Obligations.read_bounded {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) (key slots : Nat) (b : Dns.Bytes) :
    (host.read key slots b).1.length ≤ 1 ∧
    (host.read key slots b).2 = if slots = 0 then b else streamRest b := by
  have hr := h.read key slots b
  by_cases hz : slots = 0
  · simp only [StreamDelivers, hz, ↓reduceIte] at hr
    exact ⟨by rw [hz, hr.1]; decide, by simpa only [hz, ↓reduceIte] using hr.2⟩
  · simp only [StreamDelivers, hz, ↓reduceIte] at hr
    cases hframe : Dns.Interface.readFrame b with
    | some p =>
      rw [hframe] at hr
      obtain ⟨⟨i, _, hin⟩, hrest⟩ := hr
      exact ⟨by rw [hin]; exact Nat.le_refl 1,
        by simpa only [hz, ↓reduceIte, streamRest, hframe] using hrest⟩
    | none =>
      rw [hframe] at hr
      refine ⟨?_, by simpa only [hz, ↓reduceIte, streamRest, hframe] using hr.2⟩
      rw [hr.1]
      split <;> simp

/-- A full server reservation or runtime budget stops consumption before
TCP supplies another message, without moving bytes into a DNS backlog. -/
theorem Obligations.read_full {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} {s : State} (hs : ¬ ServerRoom cfg s)
    (key : Nat) (b : Dns.Bytes) : host.readAvailable cfg s key b = ([], b) := by
  have hz : readSlots cfg s = 0 := by
    by_cases hz : readSlots cfg s = 0
    · exact hz
    · exact False.elim (hs ((readSlots_positive cfg s).mp (Nat.pos_of_ne_zero hz)))
  have hr := h.read key 0 b
  simp only [StreamDelivers, ↓reduceIte] at hr
  unfold Host.readAvailable
  rw [hz]
  exact Prod.ext hr.1 hr.2

/-- Every input obtained by the guarded reader has its server and runtime
reservations. The byte decoder separately supplies its message evidence. -/
theorem Obligations.read_reserves {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} {s : State} (key : Nat) (b : Dns.Bytes)
    {i : Input} (hi : i ∈ (host.readAvailable cfg s key b).1) : ServerRoom cfg s := by
  have hz : readSlots cfg s ≠ 0 := by
    intro hz
    have hr := h.read key 0 b
    simp only [StreamDelivers, ↓reduceIte] at hr
    unfold Host.readAvailable at hi
    rw [hz, hr.1] at hi
    cases hi
  exact (readSlots_positive cfg s).mp (Nat.pos_of_ne_zero hz)

#print axioms transition_serverRetained
#print axioms Obligations.serverRetained_bound
#print axioms tcp_flood_rejected
#print axioms malformed_flood_rejected
#print axioms Obligations.read_bounded
#print axioms Obligations.read_full
#print axioms Obligations.read_reserves

end DnsEngine.Interface
