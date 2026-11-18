import DnsEngineSpec

/-!
Runtime bounds for every reachable obligated engine state. Attempts and
the sent-server history spend the finite work budget; server rounds never
grow beyond that history. The admission contract reserves output and work
credits before accepting caller requests or polling providers. Mandatory
scheduling transfers those reservations into outputs and cannot grow the
budget. The entropy slot and optional RTT history also have fixed bounds.
-/

namespace DnsEngine.Interface

def UniqueHandles (ps : List Pending) : Prop :=
  ∀ p ∈ ps, ∀ q ∈ ps, p.request.handle = q.request.handle → p = q

private theorem uniqueHandles_filter {ps : List Pending} (h : UniqueHandles ps)
    (f : Pending → Bool) : UniqueHandles (ps.filter f) := by
  intro p hp q hq hk
  exact h p (List.mem_filter.mp hp).1 q (List.mem_filter.mp hq).1 hk

private theorem uniqueHandles_map {ps : List Pending} (h : UniqueHandles ps)
    (f : Pending → Pending) (hf : ∀ p, (f p).request.handle = p.request.handle) :
    UniqueHandles (ps.map f) := by
  intro p hp q hq hk
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
  rw [hf, hf] at hk
  rw [h a ha b hb hk]

private theorem uniqueHandles_append {ps : List Pending} (h : UniqueHandles ps)
    (p : Pending) (hf : ∀ q ∈ ps, q.request.handle ≠ p.request.handle) :
    UniqueHandles (ps ++ [p]) := by
  intro a ha b hb hk
  simp only [List.mem_append, List.mem_singleton] at ha hb
  rcases ha with ha | rfl
  · rcases hb with hb | rfl
    · exact h a ha b hb hk
    · exact (hf a ha hk).elim
  · rcases hb with hb | rfl
    · exact (hf b hb hk.symm).elim
    · rfl

private theorem clientCredits_map_le (ps : List Pending) (f : Pending → Pending)
    (h : ∀ p ∈ ps, pendingCredits (f p) ≤ pendingCredits p) :
    clientCredits (ps.map f) ≤ clientCredits ps := by
  unfold clientCredits
  rw [Admission.charge_map]
  exact Admission.charge_le_charge _ h

private theorem clientCredits_filter_le (ps : List Pending) (f : Pending → Bool) :
    clientCredits (ps.filter f) ≤ clientCredits ps :=
  Admission.charge_filter_le _ f ps

private theorem clientCredits_replace (ps : List Pending) (p p' : Pending) (cost : Nat)
    (hu : UniqueHandles ps) (hp : p ∈ ps)
    (hw : pendingCredits p' + cost ≤ pendingCredits p) :
    clientCredits (ps.map fun x => if x.request.handle = p.request.handle then p' else x) + cost
      ≤ clientCredits ps := by
  induction ps with
  | nil => cases hp
  | cons x xs ih =>
    by_cases hx : x.request.handle = p.request.handle
    · have heq : x = p := hu x List.mem_cons_self p hp hx
      have htail := clientCredits_map_le xs
        (fun y => if y.request.handle = p.request.handle then p' else y) (by
          intro y hy
          split
          · rename_i hk
            have hyEq := hu y (List.mem_cons_of_mem x hy) p hp hk
            rw [hyEq]
            omega
          · exact Nat.le_refl _)
      simp only [clientCredits, List.map_cons, hx, ↓reduceIte, Admission.charge_cons]
      change pendingCredits p' + clientCredits
        (xs.map fun x => if x.request.handle = p.request.handle then p' else x) + cost ≤ _
      change pendingCredits x + clientCredits xs ≥ _
      rw [heq]
      omega
    · have hpmem : p ∈ xs := by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact (hx rfl).elim
        · exact hp
      have hb := ih
        (fun a ha b hb hk => hu a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) hk)
        hpmem
      simpa only [clientCredits, List.map_cons, hx, ↓reduceIte, Admission.charge_cons, Nat.add_assoc] using
        Nat.add_le_add_left hb (pendingCredits x)

private theorem uniqueHandles_clear {s : State} (hu : UniqueHandles s.lookups) (p : Pending) :
    UniqueHandles (clearQueries s p).lookups := hu

private theorem uniqueHandles_finish {s : State} (hu : UniqueHandles s.lookups)
    (p : Pending) (r : Result) : UniqueHandles (finish s p r).lookups :=
  uniqueHandles_filter hu _

private theorem uniqueHandles_recordRtt {s : State} (hu : UniqueHandles s.lookups)
    (p : Pending) (r : Route) : UniqueHandles (recordRtt s p r).lookups := by
  unfold recordRtt
  split <;> try exact hu
  split <;> exact hu

private theorem uniqueHandles_sent {cfg : Config} {s : State} (hu : UniqueHandles s.lookups)
    (p : Pending) (a : Attempt) (e : Dns.Endpoint) (d : Nat) :
    UniqueHandles (sentState cfg s p a e d).lookups := by
  have h := uniqueHandles_map hu
    (fun x => if x.request.handle = p.request.handle then
      { p with
        attempts := p.attempts ++ [a]
        remaining := p.remaining - 1
        round := nextRound cfg p e
        sentTo := p.sentTo ++ [(e, p.tcp)]
        next := s.now + d
        preferred := none
        middleSizeTried := p.middleSizeTried ||
          (!p.tcp && p.edns && 1280 ≤ p.udpSize.val && p.udpSize.val ≤ 1410) }
      else x) (by intro x; split <;> simp_all)
  cases hroute : a.route <;> simpa only [sentState, enqueue, touch, hroute] using h

private theorem uniqueHandles_open {cfg : Config} {s : State} (hu : UniqueHandles s.lookups)
    (p : Pending) (l e : Dns.Endpoint) : UniqueHandles (startOpen cfg s p l e).lookups :=
  uniqueHandles_map hu _ (by intro x; split <;> rfl)

private theorem uniqueHandles_canonical {s : State} (hu : UniqueHandles s.lookups)
    (p : Pending) (n : Dns.Name) (seen : List Dns.Name) (rs : List Dns.RR) :
    UniqueHandles (canonicalState s p n seen rs).lookups :=
  uniqueHandles_map hu _ (by intro x; split <;> simp_all)

private theorem uniqueHandles_retryTcp {s : State} (hu : UniqueHandles s.lookups)
    (p : Pending) (e : Dns.Endpoint) : UniqueHandles (retryTcp s p e).lookups :=
  uniqueHandles_map hu _ (by intro x; split <;> simp_all)

private theorem uniqueHandles_retryClassic {s : State} (hu : UniqueHandles s.lookups)
    (p : Pending) : UniqueHandles (retryClassic s p).lookups :=
  uniqueHandles_map hu _ (by intro x; split <;> simp_all)

private theorem uniqueHandles_removeServer {s : State} (hu : UniqueHandles s.lookups)
    (p : Pending) (e : Dns.Endpoint) (immediate : Bool) :
    UniqueHandles (removeServer s p e immediate).lookups := by
  by_cases he : ((liveServers p).filter (· != e)).isEmpty = true
  · simp only [removeServer, he]
    exact uniqueHandles_finish hu _ _
  · simp only [removeServer, he]
    exact uniqueHandles_map hu _ (by intro x; split <;> simp_all)

private theorem uniqueHandles_serviceOne {cfg : Config} {p : Pending} {s t : State}
    (h : ServiceOne cfg p s t) (hu : UniqueHandles s.lookups) : UniqueHandles t.lookups := by
  cases h <;> try exact hu
  · exact uniqueHandles_sent hu _ _ _ _
  · exact uniqueHandles_open hu _ _ _
  · exact uniqueHandles_finish hu _ _
  · exact uniqueHandles_finish hu _ _
  · exact uniqueHandles_finish hu _ _

private theorem uniqueHandles_service {cfg : Config} {ps : List Pending} {s t : State}
    (h : Service cfg ps s t) (hu : UniqueHandles s.lookups) : UniqueHandles t.lookups := by
  induction h with
  | nil => exact hu
  | cons _ _ _ _ _ h _ ih => exact ih (uniqueHandles_serviceOne h hu)

private theorem uniqueHandles_advance (cfg : Config) (s : State) (elapsed : Nat)
    (hu : UniqueHandles s.lookups) : UniqueHandles (advance cfg s elapsed).lookups := by
  unfold advance
  exact foldl_inv (fun s : State => UniqueHandles s.lookups)
    (fun acc p => finish acc p
      (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted)))
    (fun _ _ h => uniqueHandles_finish h _ _) _ _ hu

private theorem uniqueHandles_lose {s : State} (hu : UniqueHandles s.lookups)
    (key : Nat) : UniqueHandles (loseConnection s key).lookups :=
  uniqueHandles_map hu _ (by intro x; split <;> rfl)

private theorem uniqueHandles_answer {cfg : Config} {s t : State}
    (h : AnswerAll cfg s t) (hu : UniqueHandles s.lookups) : UniqueHandles t.lookups := by
  induction h with
  | done => exact hu
  | answer _ _ a _ _ _ _ ih =>
    apply ih
    cases a.route <;> exact hu

private theorem uniqueHandles_closeIdle (cfg : Config) (s : State)
    (hu : UniqueHandles s.lookups) : UniqueHandles (closeIdle cfg s).lookups := by
  exact foldl_inv (fun s : State => UniqueHandles s.lookups)
    (fun acc (c : Connection) => enqueue (loseConnection acc c.key) (.close c.key))
    (fun _ _ h => uniqueHandles_lose h _) _ _ hu

private theorem uniqueHandles_receive {cfg : Config} {r : Route} {m : Dns.Message}
    {size : Nat} {s t : State} (h : Receive cfg r m size s t)
    (hu : UniqueHandles s.lookups) : UniqueHandles t.lookups := by
  cases h <;> try exact hu
  · exact uniqueHandles_finish (uniqueHandles_recordRtt hu _ _) _ _
  · exact uniqueHandles_canonical (uniqueHandles_recordRtt hu _ _) _ _ _ _
  · exact uniqueHandles_retryTcp (uniqueHandles_recordRtt hu _ _) _ _
  · exact uniqueHandles_map (uniqueHandles_removeServer (uniqueHandles_recordRtt hu _ _) _ _ _) _
      (by intro x; split <;> rfl)
  · exact uniqueHandles_retryClassic (uniqueHandles_recordRtt hu _ _) _
  · exact uniqueHandles_finish (uniqueHandles_recordRtt hu _ _) _ _

theorem transition_uniqueHandles {cfg : Config} {s t : State} {i : Input}
    {o : Option Output} (h : Transition cfg s i o t) (hu : UniqueHandles s.lookups) :
    UniqueHandles t.lookups := by
  cases h with
  | lookup l hv _ => exact uniqueHandles_append hu _ hv.2.2.2.2.2.2
  | receive _ r _ _ _ hr =>
    apply uniqueHandles_receive hr
    cases r <;> exact hu
  | malformed r => cases r <;> exact hu
  | closed key => exact uniqueHandles_lose hu key
  | abortConnection key =>
    split
    · exact uniqueHandles_lose hu key
    · exact hu
  | answer a => cases a.route <;> exact hu
  | reduceUdp => exact uniqueHandles_map hu _ (by intro x; split <;> simp_all)
  | tick mid final elapsed hservice hanswer =>
    exact uniqueHandles_closeIdle cfg final
      (uniqueHandles_answer hanswer
        (uniqueHandles_service hservice (uniqueHandles_advance cfg s elapsed hu)))
  | _ => exact hu

/-! RFC 1035 section 7.1 and RFC 5452 section 9.2: `beginLookup` is the only
change that adds a lookup, and it runs only under `LookupRoom`. Every other
change maps the list in place or filters it, so the count of outstanding
lookups never passes `maxLookups`. -/

private theorem fewer_finish (s : State) (p : Pending) (r : Result) :
    (finish s p r).lookups.length ≤ s.lookups.length := by
  simpa only [finish, enqueue, clearQueries] using List.length_filter_le _ _

private theorem same_recordRtt (s : State) (p : Pending) (r : Route) :
    (recordRtt s p r).lookups.length = s.lookups.length := by
  unfold recordRtt
  split
  · rfl
  · split <;> rfl

private theorem same_touch (s : State) (r : Route) :
    (touch s r).lookups.length = s.lookups.length := by
  cases r <;> rfl

private theorem same_sent {cfg : Config} (s : State) (p : Pending) (a : Attempt)
    (e : Dns.Endpoint) (d : Nat) :
    (sentState cfg s p a e d).lookups.length = s.lookups.length := by
  cases hroute : a.route <;> simp only [sentState, enqueue, touch, hroute, List.length_map]

private theorem same_open (cfg : Config) (s : State) (p : Pending) (l e : Dns.Endpoint) :
    (startOpen cfg s p l e).lookups.length = s.lookups.length := by
  simp only [startOpen, enqueue, List.length_map]

private theorem fewer_removeServer (s : State) (p : Pending) (e : Dns.Endpoint)
    (immediate : Bool) : (removeServer s p e immediate).lookups.length ≤ s.lookups.length := by
  by_cases he : ((liveServers p).filter (· != e)).isEmpty = true
  · simp only [removeServer, he]
    exact fewer_finish _ _ _
  · simp only [removeServer, he, Bool.false_eq_true, ↓reduceIte, List.length_map,
      Nat.le_refl]

private theorem fewer_serviceOne {cfg : Config} {p : Pending} {s t : State}
    (h : ServiceOne cfg p s t) : t.lookups.length ≤ s.lookups.length := by
  cases h <;> first
    | exact Nat.le_refl _
    | exact Nat.le_of_eq (same_sent _ _ _ _ _)
    | exact Nat.le_of_eq (same_open _ _ _ _ _)
    | exact fewer_finish _ _ _

private theorem fewer_service {cfg : Config} {ps : List Pending} {s t : State}
    (h : Service cfg ps s t) : t.lookups.length ≤ s.lookups.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons _ _ _ _ _ h _ ih => exact Nat.le_trans ih (fewer_serviceOne h)

private theorem fewer_advance (cfg : Config) (s : State) (elapsed : Nat) :
    (advance cfg s elapsed).lookups.length ≤ s.lookups.length := by
  unfold advance
  exact foldl_inv (fun t : State => t.lookups.length ≤ s.lookups.length)
    (fun acc p => finish acc p
      (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted)))
    (fun _ _ h => Nat.le_trans (fewer_finish _ _ _) h) _ _ (Nat.le_refl _)

private theorem same_lose (s : State) (key : Nat) :
    (loseConnection s key).lookups.length = s.lookups.length := by
  simp only [loseConnection, List.length_map]

private theorem same_answer {cfg : Config} {s t : State} (h : AnswerAll cfg s t) :
    t.lookups.length = s.lookups.length := by
  induction h with
  | done => rfl
  | answer _ _ a _ _ _ _ ih =>
    rw [ih]
    cases a.route <;> rfl

private theorem same_closeIdle (cfg : Config) (s : State) :
    (closeIdle cfg s).lookups.length = s.lookups.length :=
  foldl_inv (fun t : State => t.lookups.length = s.lookups.length)
    (fun acc (c : Connection) => enqueue (loseConnection acc c.key) (.close c.key))
    (fun _ _ h => (same_lose _ _).trans h) _ _ rfl

private theorem fewer_receive {cfg : Config} {r : Route} {m : Dns.Message} {size : Nat}
    {s t : State} (h : Receive cfg r m size s t) : t.lookups.length ≤ s.lookups.length := by
  cases h with
  | finish p => exact Nat.le_trans (fewer_finish _ _ _) (Nat.le_of_eq (same_recordRtt _ _ _))
  | ednsFail p => exact Nat.le_trans (fewer_finish _ _ _) (Nat.le_of_eq (same_recordRtt _ _ _))
  | canonical p =>
    simp only [canonicalState, clearQueries, List.length_map]
    exact Nat.le_of_eq (same_recordRtt _ _ _)
  | truncated p =>
    simp only [retryTcp, List.length_map]
    exact Nat.le_of_eq (same_recordRtt _ _ _)
  | ednsFallback p =>
    simp only [retryClassic, List.length_map]
    exact Nat.le_of_eq (same_recordRtt _ _ _)
  | serverFault p e imm =>
    simp only [consumeAttempt, List.length_map]
    exact Nat.le_trans (fewer_removeServer _ _ _ _) (Nat.le_of_eq (same_recordRtt _ _ _))
  | error => exact Nat.le_refl _
  | busy => exact Nat.le_refl _
  | question => exact Nat.le_refl _
  | _ => exact Nat.le_refl _

/-- Every transition keeps the outstanding lookups within `maxLookups`. -/
theorem transition_lookupsBounded {cfg : Config} {s t : State} {i : Input}
    {o : Option Output} (h : Transition cfg s i o t) (hb : s.lookups.length ≤ cfg.maxLookups) :
    t.lookups.length ≤ cfg.maxLookups := by
  cases h with
  | lookup l _ _ hroom =>
    simp only [beginLookup, List.length_append, List.length_cons, List.length_nil]
    exact hroom.1
  | receive _ r _ _ _ hr => exact Nat.le_trans (fewer_receive hr) (by rw [same_touch]; exact hb)
  | malformed r => simpa only [enqueue, same_touch] using hb
  | closed key => rwa [same_lose]
  | abortConnection key =>
    split
    · simpa only [enqueue, same_lose] using hb
    · exact hb
  | answer a => simpa only [same_touch, answerQuestion, enqueue] using hb
  | reduceUdp => simpa only [List.length_map] using hb
  | tick mid final elapsed hservice hanswer =>
    rw [same_closeIdle, same_answer hanswer]
    exact Nat.le_trans (fewer_service hservice) (Nat.le_trans (fewer_advance cfg s elapsed) hb)
  | _ => exact hb

theorem Obligations.uniqueHandles {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) : UniqueHandles (impl.view st).lookups := by
  induction hr with
  | start =>
    rw [(h.start cfg hc).2]
    intro p hp
    cases hp
  | step st i hr hi ih => exact transition_uniqueHandles (h.refines cfg hc st i hr hi) ih

private theorem clientCredits_ge_length (ps : List Pending) : ps.length ≤ clientCredits ps :=
  Admission.length_le_charge _ (fun p _ => by unfold pendingCredits; omega)

private theorem clientCredits_partition (ps : List Pending) (f : Pending → Bool) :
    clientCredits (ps.filter f) + clientCredits (ps.filter fun p => !f p) = clientCredits ps :=
  Admission.charge_filter_add_filter_not _ f ps

private theorem clientCredits_filter_mono (ps : List Pending) (f g : Pending → Bool)
    (h : ∀ p ∈ ps, f p = true → g p = true) :
    clientCredits (ps.filter f) ≤ clientCredits (ps.filter g) := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    have ht := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    cases hf : f p with
    | false =>
      cases hg : g p with
      | false => simpa only [List.filter_cons, hf, hg, Bool.false_eq_true, ↓reduceIte] using ht
      | true =>
        simp only [List.filter_cons, hf, hg, Bool.false_eq_true, ↓reduceIte]
        change clientCredits (ps.filter f) ≤ pendingCredits p + clientCredits (ps.filter g)
        omega
    | true =>
      have hg := h p List.mem_cons_self hf
      simpa only [List.filter_cons, hf, hg, ↓reduceIte, clientCredits, Admission.charge_cons]
        using Nat.add_le_add_left ht (pendingCredits p)

private def finishExpired (s : State) (p : Pending) : State :=
  finish s p (.failed (if p.request.deadline ≤ s.now then .timeout else .exhausted))

private theorem finishExpired_output (s : State) (p : Pending) :
    (finishExpired s p).output.length ≤ s.output.length + 1 := by
  change (s.output.filter _ ++ [_]).length ≤ _
  simp only [List.length_append, List.length_cons, List.length_nil]
  exact Nat.add_le_add_right (List.length_filter_le _ _) 1

private theorem finishExpired_fold_output (ps : List Pending) (s : State) :
    (ps.foldl finishExpired s).output.length ≤ s.output.length + ps.length := by
  induction ps generalizing s with
  | nil => simp
  | cons p ps ih =>
    have ht := ih (finishExpired s p)
    have hh := finishExpired_output s p
    change (ps.foldl finishExpired (finishExpired s p)).output.length ≤ _
    simp only [List.length_cons]
    omega

private theorem finishExpired_fold_lookups (ps : List Pending) (s : State) :
    (ps.foldl finishExpired s).lookups =
      s.lookups.filter (fun p => !(ps.any fun q => p.request.handle == q.request.handle)) := by
  induction ps generalizing s with
  | nil => exact (List.filter_eq_self.mpr (by intro x hx; rfl)).symm
  | cons p ps ih =>
    rw [List.foldl_cons, ih]
    change ((s.lookups.filter fun x => x.request.handle != p.request.handle).filter _) = _
    rw [List.filter_filter]
    apply List.filter_congr
    intro x
    simp [List.any_cons, Bool.not_or, bne, Bool.and_comm]

private theorem finishExpired_fold_same (ps : List Pending) (s : State) :
    (ps.foldl finishExpired s).asked = s.asked ∧
    (ps.foldl finishExpired s).connections = s.connections ∧
    (ps.foldl finishExpired s).opening = s.opening ∧
    (ps.foldl finishExpired s).draws = s.draws ∧
    (ps.foldl finishExpired s).rtts = s.rtts := by
  induction ps generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons p ps ih => exact ih (finishExpired s p)

private theorem finishExpired_fold_credits (s : State) (f : Pending → Bool) :
    retainedCredits ((s.lookups.filter f).foldl finishExpired s) ≤ retainedCredits s := by
  let todo := s.lookups.filter f
  have hout := finishExpired_fold_output todo s
  have hlook := finishExpired_fold_lookups todo s
  have hsame := finishExpired_fold_same todo s
  have hmono := clientCredits_filter_mono s.lookups
    (fun p => !(todo.any fun q => p.request.handle == q.request.handle)) (fun p => !f p) (by
      intro p hp hkeep
      cases hf : f p
      · rfl
      · have hin : p ∈ todo := List.mem_filter.mpr ⟨hp, hf⟩
        have hany : (todo.any fun q => p.request.handle == q.request.handle) = true :=
          List.any_eq_true.mpr ⟨p, hin, by simp⟩
        simp [hany] at hkeep)
  have hpart := clientCredits_partition s.lookups f
  have hlen := clientCredits_ge_length todo
  unfold retainedCredits
  rw [hsame.1, hsame.2.1, hsame.2.2.1, hlook]
  dsimp only [todo] at *
  omega

private theorem retainedCredits_enqueue (s : State) (o : Output) :
    retainedCredits (enqueue s o) = retainedCredits s + 1 := by
  simp only [retainedCredits, enqueue, List.length_append, List.length_cons, List.length_nil]
  omega

private theorem retainedCredits_touch (s : State) (r : Route) :
    retainedCredits (touch s r) = retainedCredits s := by
  cases r <;> simp only [retainedCredits, touch, List.length_map]

private theorem clientCredits_map_eq (ps : List Pending) (f : Pending → Pending)
    (h : ∀ p ∈ ps, (f p).remaining = p.remaining) :
    clientCredits (ps.map f) = clientCredits ps := by
  unfold clientCredits
  rw [Admission.charge_map]
  exact Admission.charge_congr _ (fun p hp => by simp only [pendingCredits, h p hp])

private theorem retainedCredits_clear (s : State) (p : Pending) :
    retainedCredits (clearQueries s p) ≤ retainedCredits s := by
  have hlen : (clearQueries s p).output.length ≤ s.output.length := List.length_filter_le _ _
  dsimp only [clearQueries] at hlen
  dsimp only [retainedCredits, clearQueries]
  omega

private theorem clientCredits_remove (ps : List Pending) (p : Pending) (hp : p ∈ ps) :
    clientCredits (ps.filter fun x => x.request.handle != p.request.handle) + 1 ≤ clientCredits ps := by
  induction ps with
  | nil => cases hp
  | cons x xs ih =>
    by_cases hx : x.request.handle = p.request.handle
    · have ht := clientCredits_filter_le xs (fun x => x.request.handle != p.request.handle)
      simp only [List.filter_cons, bne_iff_ne, hx, ne_eq, not_true_eq_false, ↓reduceIte]
      change clientCredits (xs.filter fun x => x.request.handle != p.request.handle) + 1 ≤
        pendingCredits x + clientCredits xs
      unfold pendingCredits
      omega
    · have hpmem : p ∈ xs := by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact (hx rfl).elim
        · exact hp
      have ht := ih hpmem
      simp only [List.filter_cons, bne_iff_ne, hx, ne_eq, not_false_eq_true, ↓reduceIte]
      change pendingCredits x + clientCredits (xs.filter fun x => x.request.handle != p.request.handle)
        + 1 ≤ pendingCredits x + clientCredits xs
      omega

private theorem retainedCredits_finish (s : State) (p : Pending) (r : Result)
    (hp : p ∈ s.lookups) : retainedCredits (finish s p r) ≤ retainedCredits s := by
  have hrem := clientCredits_remove s.lookups p hp
  have hclear := retainedCredits_clear s p
  rw [show finish s p r = enqueue
      { clearQueries s p with lookups := s.lookups.filter fun x => x.request.handle != p.request.handle }
      (.result p.request.handle r) from rfl, retainedCredits_enqueue]
  dsimp only [retainedCredits, clearQueries] at hclear ⊢
  omega

private theorem retainedCredits_recordRtt (s : State) (p : Pending) (r : Route) :
    retainedCredits (recordRtt s p r) ≤ retainedCredits s + 1 := by
  unfold recordRtt
  split <;> try exact Nat.le_add_right _ _
  split <;> exact Nat.le_add_right _ _

private theorem retainedCredits_lose (s : State) (key : Nat) :
    retainedCredits (loseConnection s key) ≤ retainedCredits s := by
  have hc := List.length_filter_le (fun c : Connection => c.key != key) s.connections
  have ha := List.length_filter_le (fun a : Asked => a.route != .tcp key) s.asked
  have ho := List.length_filter_le (fun o : Output => !o.uses key) s.output
  have hl : clientCredits (loseConnection s key).lookups = clientCredits s.lookups :=
    clientCredits_map_eq _ _ (by intro p hp; split <;> rfl)
  dsimp only [retainedCredits, loseConnection]
  dsimp only [loseConnection] at hl
  rw [hl]
  omega

private theorem retainedCredits_sent {cfg : Config} {s : State} {p : Pending} {a : Attempt}
    {e : Dns.Endpoint} {d : Nat} (hu : UniqueHandles s.lookups)
    (ha : SendAllowed cfg s p e a d) :
    retainedCredits (sentState cfg s p a e d) ≤ retainedCredits s := by
  let p' : Pending := { p with
    attempts := p.attempts ++ [a]
    remaining := p.remaining - 1
    round := nextRound cfg p e
    sentTo := p.sentTo ++ [(e, p.tcp)]
    next := s.now + d
    preferred := none
    middleSizeTried := p.middleSizeTried ||
      (!p.tcp && p.edns && 1280 ≤ p.udpSize.val && p.udpSize.val ≤ 1410) }
  have hpos := ha.1.2.2.2.1
  have hc := clientCredits_replace s.lookups p p' 1 hu ha.1.1 (by
    dsimp only [pendingCredits, p']
    omega)
  dsimp only [sentState]
  rw [retainedCredits_enqueue, retainedCredits_touch]
  change retainedCredits { s with
    draws := s.draws.tail
    lookups := s.lookups.map fun x => if x.request.handle = p.request.handle then p' else x } + 1
      ≤ retainedCredits s
  dsimp only [retainedCredits]
  omega

private theorem retainedCredits_open {cfg : Config} {s : State} {p : Pending}
    {l e : Dns.Endpoint} (hu : UniqueHandles s.lookups) (hp : p ∈ s.lookups)
    (hpos : 0 < p.remaining) : retainedCredits (startOpen cfg s p l e) ≤ retainedCredits s := by
  have hweight := clientCredits_replace s.lookups p { p with remaining := p.remaining - 1 } 2 hu hp (by
    dsimp only [pendingCredits]
    omega)
  have hmap : s.lookups.map (fun x => if x.request.handle = p.request.handle then
      { x with remaining := x.remaining - 1 } else x) =
      s.lookups.map (fun x => if x.request.handle = p.request.handle then
      { p with remaining := p.remaining - 1 } else x) := by
    apply List.map_congr_left
    intro x hx
    split
    · rename_i hk
      rw [hu x hx p hp hk]
    · rename_i hk
      simp
  dsimp only [startOpen]
  rw [retainedCredits_enqueue]
  dsimp only [retainedCredits]
  rw [hmap]
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

private theorem retainedCredits_serviceOne {cfg : Config} {p : Pending} {s t : State}
    (h : ServiceOne cfg p s t) (hu : UniqueHandles s.lookups) (hp : 0 < p.remaining) :
    retainedCredits t ≤ retainedCredits s := by
  cases h with
  | send _ _ _ ha => exact retainedCredits_sent hu ha
  | «open» _ _ hmem => exact retainedCredits_open hu hmem hp
  | exhaustedServers hmem => exact retainedCredits_finish _ _ _ hmem
  | resourceFailure hmem => exact retainedCredits_finish _ _ _ hmem
  | busyConnection _ hmem => exact retainedCredits_finish _ _ _ hmem
  | discardDraw d rest hd =>
    dsimp only [retainedCredits]
    have hlen : rest.length ≤ s.draws.length := by rw [hd]; simp
    omega
  | _ => exact Nat.le_refl _

private theorem retainedCredits_service {cfg : Config} {ps : List Pending} {s t : State}
    (h : Service cfg ps s t) (hu : UniqueHandles s.lookups)
    (hp : ∀ p ∈ ps, 0 < p.remaining) : retainedCredits t ≤ retainedCredits s := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons p ps s mid final hservice _ ih =>
    exact Nat.le_trans (ih (uniqueHandles_serviceOne hservice hu)
      (fun q hq => hp q (List.mem_cons_of_mem p hq)))
      (retainedCredits_serviceOne hservice hu (hp p List.mem_cons_self))

private theorem retainedCredits_expireAsked (cfg : Config) (s : State) :
    retainedCredits (expireAsked cfg s) ≤ retainedCredits s := by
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
  dsimp only [retainedCredits, expireAsked]
  simp only [List.length_append]
  omega

private theorem retainedCredits_filterOpening (s : State) (f : Dns.Endpoint × Dns.Endpoint × Nat → Bool) :
    retainedCredits { s with opening := s.opening.filter f } ≤ retainedCredits s := by
  have hf := List.length_filter_le f s.opening
  dsimp only [retainedCredits]
  omega

private theorem retainedCredits_advance (cfg : Config) (s : State) (elapsed : Nat) :
    retainedCredits (advance cfg s elapsed) ≤ retainedCredits s := by
  let timed : State := { s with now := s.now + elapsed }
  let f : Pending → Bool := fun p => p.request.deadline ≤ timed.now || p.remaining == 0
  have hfold := finishExpired_fold_credits timed f
  apply Nat.le_trans (retainedCredits_expireAsked cfg _)
  apply Nat.le_trans (retainedCredits_filterOpening _ _)
  exact hfold

private theorem advance_positive (cfg : Config) (s : State) (elapsed : Nat) :
    ∀ p ∈ (advance cfg s elapsed).lookups, 0 < p.remaining := by
  let timed : State := { s with now := s.now + elapsed }
  let f : Pending → Bool := fun p => p.request.deadline ≤ timed.now || p.remaining == 0
  intro p hp
  change p ∈ ((timed.lookups.filter f).foldl finishExpired timed).lookups at hp
  rw [finishExpired_fold_lookups] at hp
  obtain ⟨hp, hkeep⟩ := List.mem_filter.mp hp
  by_cases hpos : 0 < p.remaining
  · exact hpos
  have hzero : p.remaining = 0 := by omega
  have hex : p ∈ timed.lookups.filter f := List.mem_filter.mpr ⟨hp, by simp [f, hzero]⟩
  have hany : ((timed.lookups.filter f).any fun q => p.request.handle == q.request.handle) = true :=
    List.any_eq_true.mpr ⟨p, hex, by simp⟩
  simp [hany] at hkeep

private def closeOne (s : State) (c : Connection) : State := enqueue (loseConnection s c.key) (.close c.key)

private theorem closeFold_output (cs : List Connection) (s : State) :
    (cs.foldl closeOne s).output.length ≤ s.output.length + cs.length := by
  induction cs generalizing s with
  | nil => simp
  | cons c cs ih =>
    have ht := ih (closeOne s c)
    have hh : (closeOne s c).output.length ≤ s.output.length + 1 := by
      change ((s.output.filter fun o : Output => !o.uses c.key) ++ [_]).length ≤ _
      simp only [List.length_append, List.length_cons, List.length_nil]
      exact Nat.add_le_add_right (List.length_filter_le _ _) 1
    change (cs.foldl closeOne (closeOne s c)).output.length ≤ _
    simp only [List.length_cons]
    omega

private theorem closeFold_connections (cs : List Connection) (s : State) :
    (cs.foldl closeOne s).connections =
      s.connections.filter (fun c => !(cs.any fun d => c.key == d.key)) := by
  induction cs generalizing s with
  | nil => exact (List.filter_eq_self.mpr (by intro x hx; rfl)).symm
  | cons c cs ih =>
    rw [List.foldl_cons, ih]
    change ((s.connections.filter fun x => x.key != c.key).filter _) = _
    rw [List.filter_filter]
    apply List.filter_congr
    intro x
    simp [List.any_cons, Bool.not_or, bne, Bool.and_comm]

private theorem closeFold_same (cs : List Connection) (s : State) :
    (cs.foldl closeOne s).asked.length ≤ s.asked.length ∧
    (cs.foldl closeOne s).opening = s.opening ∧
    (cs.foldl closeOne s).draws = s.draws ∧
    (cs.foldl closeOne s).rtts = s.rtts ∧
    clientCredits (cs.foldl closeOne s).lookups = clientCredits s.lookups := by
  induction cs generalizing s with
  | nil => exact ⟨Nat.le_refl _, rfl, rfl, rfl, rfl⟩
  | cons c cs ih =>
    have ht := ih (closeOne s c)
    have ha : (closeOne s c).asked.length ≤ s.asked.length := List.length_filter_le _ _
    have hl : clientCredits (closeOne s c).lookups = clientCredits s.lookups :=
      clientCredits_map_eq _ _ (by intro p hp; split <;> rfl)
    exact ⟨Nat.le_trans ht.1 ha, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.trans hl⟩

private theorem length_filter_partition {α : Type} (xs : List α) (f : α → Bool) :
    (xs.filter f).length + (xs.filter fun x => !f x).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h] at * <;> omega

private theorem length_filter_mono {α : Type} (xs : List α) (f g : α → Bool)
    (h : ∀ x ∈ xs, f x = true → g x = true) :
    (xs.filter f).length ≤ (xs.filter g).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases hf : f x with
    | false => cases hg : g x <;> simp [hf, hg] <;> omega
    | true =>
      have hg := h x List.mem_cons_self hf
      simpa [hf, hg] using Nat.add_le_add_right ht 1

private theorem retainedCredits_closeIdle (cfg : Config) (s : State) :
    retainedCredits (closeIdle cfg s) ≤ retainedCredits s := by
  let due := s.connections.filter (idleDue cfg s)
  have hout := closeFold_output due s
  have hcon := closeFold_connections due s
  have hsame := closeFold_same due s
  have hmono := length_filter_mono s.connections
    (fun c => !(due.any fun d => c.key == d.key)) (fun c => !idleDue cfg s c) (by
      intro c hc hkeep
      cases hd : idleDue cfg s c
      · rfl
      · have hin : c ∈ due := List.mem_filter.mpr ⟨hc, hd⟩
        have hany : (due.any fun d => c.key == d.key) = true :=
          List.any_eq_true.mpr ⟨c, hin, by simp⟩
        simp [hany] at hkeep)
  have hpart := length_filter_partition s.connections (idleDue cfg s)
  change retainedCredits (due.foldl closeOne s) ≤ retainedCredits s
  dsimp only [retainedCredits]
  rw [hcon, hsame.2.1, hsame.2.2.2.2]
  dsimp only [due] at *
  omega

private theorem retainedCredits_answer {cfg : Config} {s : State} {a : Asked}
    (ha : a ∈ s.asked) : retainedCredits (answerQuestion cfg s a) ≤ retainedCredits s := by
  have hf : (s.asked.filter fun x => x.handle != a.handle).length < s.asked.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨a, ha, by simp⟩
  dsimp only [answerQuestion]
  rw [retainedCredits_enqueue]
  dsimp only [retainedCredits]
  omega

private theorem retainedCredits_answerAll {cfg : Config} {s t : State}
    (h : AnswerAll cfg s t) : retainedCredits t ≤ retainedCredits s := by
  induction h with
  | done => exact Nat.le_refl _
  | answer _ _ _ ha _ _ _ ih =>
    rw [retainedCredits_touch] at ih
    exact Nat.le_trans ih (retainedCredits_answer ha)

theorem tick_retainedCredits {cfg : Config} {s t : State} {elapsed : Nat} {o : Option Output}
    (h : Transition cfg s (.tick elapsed) o t) (hu : UniqueHandles s.lookups) :
    retainedCredits t ≤ retainedCredits s := by
  cases h with
  | tick mid final _ hs ha =>
    exact Nat.le_trans (retainedCredits_closeIdle cfg final)
      (Nat.le_trans (retainedCredits_answerAll ha)
        (Nat.le_trans
          (retainedCredits_service hs (uniqueHandles_advance cfg s elapsed hu)
            (advance_positive cfg s elapsed)) (retainedCredits_advance cfg s elapsed)))

private theorem retainedCredits_map (s : State) (f : Pending → Pending)
    (hf : ∀ p ∈ s.lookups, (f p).remaining ≤ p.remaining) :
    retainedCredits { s with lookups := s.lookups.map f } ≤ retainedCredits s := by
  have hc := clientCredits_map_le s.lookups f (by intro p hp; unfold pendingCredits; have h := hf p hp; omega)
  dsimp only [retainedCredits]
  omega

private theorem retainedCredits_canonical {s : State} {p : Pending}
    (hu : UniqueHandles s.lookups) (hp : p ∈ s.lookups)
    (n : Dns.Name) (seen : List Dns.Name) (rs : List Dns.RR) :
    retainedCredits (canonicalState s p n seen rs) ≤ retainedCredits s := by
  apply Nat.le_trans (retainedCredits_map (clearQueries s p) _ ?_) (retainedCredits_clear s p)
  intro x hx
  split
  · rename_i hk
    have heq := hu x hx p hp hk
    rw [heq]
    exact Nat.sub_le _ _
  · exact Nat.le_refl _

private theorem retainedCredits_retryTcp {s : State} {p : Pending}
    (hu : UniqueHandles s.lookups) (hp : p ∈ s.lookups) (e : Dns.Endpoint) :
    retainedCredits (retryTcp s p e) ≤ retainedCredits s := by
  apply Nat.le_trans (retainedCredits_map (clearQueries s p) _ ?_) (retainedCredits_clear s p)
  intro x hx
  split
  · rename_i hk
    rw [hu x hx p hp hk]
    exact Nat.sub_le _ _
  · exact Nat.le_refl _

private theorem retainedCredits_retryClassic {s : State} {p : Pending}
    (hu : UniqueHandles s.lookups) (hp : p ∈ s.lookups) :
    retainedCredits (retryClassic s p) ≤ retainedCredits s := by
  apply Nat.le_trans (retainedCredits_map (clearQueries s p) _ ?_) (retainedCredits_clear s p)
  intro x hx
  split
  · rename_i hk
    rw [hu x hx p hp hk]
    exact Nat.sub_le _ _
  · exact Nat.le_refl _

private theorem retainedCredits_removeServer {s : State} {p : Pending}
    (hu : UniqueHandles s.lookups) (hp : p ∈ s.lookups) (e : Dns.Endpoint) (immediate : Bool) :
    retainedCredits (removeServer s p e immediate) ≤ retainedCredits s := by
  by_cases he : ((liveServers p).filter (· != e)).isEmpty = true
  · simp only [removeServer, he]
    exact retainedCredits_finish s p _ hp
  · simp only [removeServer, he]
    apply retainedCredits_map
    intro x hx
    split
    · rename_i hk
      rw [hu x hx p hp hk]
      exact Nat.sub_le _ _
    · exact Nat.le_refl _

private theorem recordRtt_lookups (s : State) (p : Pending) (r : Route) :
    (recordRtt s p r).lookups = s.lookups := by
  unfold recordRtt
  split <;> try rfl
  split <;> rfl

theorem receive_retainedCredits {cfg : Config} {r : Route} {m : Dns.Message} {size : Nat}
    {s t : State} (h : Receive cfg r m size s t) (hu : UniqueHandles s.lookups) :
    retainedCredits t ≤ retainedCredits s + 1 := by
  cases h with
  | finish p result hp =>
    exact Nat.le_trans (retainedCredits_finish _ p result (by rw [recordRtt_lookups]; exact hp.1))
      (retainedCredits_recordRtt s p r)
  | canonical p n seen rs hp =>
    exact Nat.le_trans (retainedCredits_canonical (uniqueHandles_recordRtt hu p r)
      (by rw [recordRtt_lookups]; exact hp.1) n seen rs) (retainedCredits_recordRtt s p r)
  | truncated p e hp =>
    exact Nat.le_trans (retainedCredits_retryTcp (uniqueHandles_recordRtt hu p r)
      (by rw [recordRtt_lookups]; exact hp.1) e) (retainedCredits_recordRtt s p r)
  | serverFault p e immediate hp =>
    exact Nat.le_trans (retainedCredits_map _ _ (by intro x _; split <;> exact Nat.le_refl _))
      (Nat.le_trans (retainedCredits_removeServer (uniqueHandles_recordRtt hu p r)
        (by rw [recordRtt_lookups]; exact hp.1) e immediate) (retainedCredits_recordRtt s p r))
  | ednsFallback p hp =>
    exact Nat.le_trans (retainedCredits_retryClassic (uniqueHandles_recordRtt hu p r)
      (by rw [recordRtt_lookups]; exact hp.1)) (retainedCredits_recordRtt s p r)
  | ednsFail p hp =>
    exact Nat.le_trans (retainedCredits_finish _ p _ (by rw [recordRtt_lookups]; exact hp.1))
      (retainedCredits_recordRtt s p r)
  | error | busy => rw [retainedCredits_enqueue]; exact Nat.le_refl _
  | question =>
    dsimp only [retainedCredits, keepQuestion]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  | _ => exact Nat.le_add_right _ _

def TraceBound (cfg : Config) (p : Pending) : Prop :=
  p.attempts.length + p.remaining ≤ cfg.workLimit ∧
  p.sentTo.length + p.remaining ≤ cfg.workLimit ∧ p.round.length ≤ p.sentTo.length

def TracesBounded (cfg : Config) (s : State) : Prop := ∀ p ∈ s.lookups, TraceBound cfg p

private theorem nextRound_length (cfg : Config) (p : Pending) (e : Dns.Endpoint) :
    (nextRound cfg p e).length ≤ p.round.length + 1 := by
  let live := eligibleServers cfg p
  let old := if live.all (fun r => r ∈ p.round) then [] else p.round
  have hold : old.length ≤ p.round.length := by
    unfold old
    split <;> simp
  have herase : (old.erase e).length ≤ old.length := List.length_erase_le
  change (if live.all (fun r => r ∈ e :: old.erase e) then [] else e :: old.erase e).length ≤ _
  split <;> simp only [List.length_nil, List.length_cons] <;> omega

private theorem traceBound_remaining {cfg : Config} {p : Pending} (hp : TraceBound cfg p)
    (n : Nat) : TraceBound cfg { p with remaining := p.remaining - n } := by
  dsimp only [TraceBound] at hp ⊢
  omega

private theorem traceBound_sent {cfg : Config} {p : Pending} (hp : TraceBound cfg p)
    (hpos : 0 < p.remaining) (a : Attempt) (e : Dns.Endpoint) :
    TraceBound cfg { p with
      attempts := p.attempts ++ [a]
      sentTo := p.sentTo ++ [(e, p.tcp)]
      round := nextRound cfg p e
      remaining := p.remaining - 1 } := by
  have hr := nextRound_length cfg p e
  dsimp only [TraceBound] at hp ⊢
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

private theorem tracesBounded_map {cfg : Config} {s : State} (f : Pending → Pending)
    (hf : ∀ p ∈ s.lookups, TraceBound cfg (f p)) :
    TracesBounded cfg { s with lookups := s.lookups.map f } := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact hf q hq

private theorem tracesBounded_filter {cfg : Config} {s : State} (hs : TracesBounded cfg s)
    (f : Pending → Bool) : TracesBounded cfg { s with lookups := s.lookups.filter f } := by
  intro p hp
  exact hs p (List.mem_filter.mp hp).1

private theorem tracesBounded_touch {cfg : Config} {s : State} (hs : TracesBounded cfg s) (r : Route) :
    TracesBounded cfg (touch s r) := by cases r <;> exact hs

private theorem tracesBounded_finish {cfg : Config} {s : State} (hs : TracesBounded cfg s)
    (p : Pending) (r : Result) : TracesBounded cfg (finish s p r) := tracesBounded_filter hs _

private theorem tracesBounded_recordRtt {cfg : Config} {s : State} (hs : TracesBounded cfg s)
    (p : Pending) (r : Route) : TracesBounded cfg (recordRtt s p r) := by
  unfold recordRtt
  split <;> try exact hs
  split <;> exact hs

private theorem tracesBounded_serviceOne {cfg : Config} {p : Pending} {s t : State}
    (h : ServiceOne cfg p s t) (hs : TracesBounded cfg s) : TracesBounded cfg t := by
  cases h with
  | send e a d ha =>
    unfold sentState
    apply tracesBounded_touch
    apply tracesBounded_map
    intro x hx
    split
    · exact traceBound_sent (hs p ha.1.1) ha.1.2.2.2.1 a e
    · exact hs x hx
  | «open» l e hp =>
    apply tracesBounded_map
    intro x hx
    split
    · exact traceBound_remaining (hs x hx) 1
    · exact hs x hx
  | exhaustedServers hp => exact tracesBounded_finish hs p _
  | resourceFailure hp => exact tracesBounded_finish hs p _
  | busyConnection e hp => exact tracesBounded_finish hs p _
  | _ => exact hs

private theorem tracesBounded_service {cfg : Config} {ps : List Pending} {s t : State}
    (h : Service cfg ps s t) (hs : TracesBounded cfg s) : TracesBounded cfg t := by
  induction h with
  | nil => exact hs
  | cons _ _ _ _ _ h _ ih => exact ih (tracesBounded_serviceOne h hs)

private theorem tracesBounded_removeServer {cfg : Config} {s : State} {p : Pending}
    (hs : TracesBounded cfg s) (hp : p ∈ s.lookups) (e : Dns.Endpoint) (immediate : Bool) :
    TracesBounded cfg (removeServer s p e immediate) := by
  by_cases he : ((liveServers p).filter (· != e)).isEmpty = true
  · simp only [removeServer, he]
    exact tracesBounded_finish hs p _
  · simp only [removeServer, he]
    apply tracesBounded_map
    intro x hx
    split
    · have hold := hs p hp
      dsimp only [TraceBound] at hold ⊢
      have hround : (if ((liveServers p).filter (· != e)).all
          (fun r => r ∈ p.round.filter (· != e)) then [] else p.round.filter (· != e)).length ≤
          p.round.length := by
        split
        · exact Nat.zero_le _
        · exact List.length_filter_le _ _
      omega
    · exact hs x hx

private theorem tracesBounded_receive {cfg : Config} {r : Route} {m : Dns.Message}
    {size : Nat} {s t : State} (h : Receive cfg r m size s t) (hs : TracesBounded cfg s) :
    TracesBounded cfg t := by
  cases h with
  | finish p result => exact tracesBounded_finish (tracesBounded_recordRtt hs p r) p result
  | canonical p n seen rs hp =>
    apply tracesBounded_map
    intro x hx
    split
    · have hold := hs p hp.1
      dsimp only [TraceBound] at hold ⊢
      simp only [List.length_nil]
      omega
    · exact tracesBounded_recordRtt hs p r x hx
  | truncated p e hp =>
    apply tracesBounded_map
    intro x hx
    split
    · have hold := hs p hp.1
      dsimp only [TraceBound] at hold ⊢
      simp only [List.length_nil]
      omega
    · exact tracesBounded_recordRtt hs p r x hx
  | ednsFallback p hp =>
    apply tracesBounded_map
    intro x hx
    split
    · have hold := hs p hp.1
      dsimp only [TraceBound] at hold ⊢
      simp only [List.length_nil]
      omega
    · exact tracesBounded_recordRtt hs p r x hx
  | serverFault p e immediate hp =>
    have hrem := tracesBounded_removeServer (tracesBounded_recordRtt hs p r)
      (by rw [recordRtt_lookups]; exact hp.1) e immediate
    apply tracesBounded_map
    intro x hx
    have hb := hrem x hx
    split
    · have hf := List.length_filter_le (fun a : Attempt => !(a.route == r && a.id == m.header.id))
        x.attempts
      dsimp only [TraceBound] at hb ⊢
      omega
    · exact hb
  | ednsFail p => exact tracesBounded_finish (tracesBounded_recordRtt hs p r) p _
  | _ => exact hs

private theorem tracesBounded_lose {cfg : Config} {s : State} (hs : TracesBounded cfg s)
    (key : Nat) : TracesBounded cfg (loseConnection s key) := by
  apply tracesBounded_map
  intro x hx
  split
  · have hold := hs x hx
    dsimp only [TraceBound] at hold ⊢
    have hf := List.length_filter_le (fun a : Attempt => a.route != .tcp key) x.attempts
    omega
  · exact hs x hx

private theorem tracesBounded_closeIdle (cfg : Config) (s : State) (hs : TracesBounded cfg s) :
    TracesBounded cfg (closeIdle cfg s) :=
  foldl_inv (TracesBounded cfg)
    (fun acc (c : Connection) => enqueue (loseConnection acc c.key) (.close c.key))
    (fun _ _ h => tracesBounded_lose h _) _ _ hs

private theorem tracesBounded_advance (cfg : Config) (s : State) (elapsed : Nat)
    (hs : TracesBounded cfg s) : TracesBounded cfg (advance cfg s elapsed) :=
  foldl_inv (TracesBounded cfg)
    (fun acc p => finish acc p
      (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted)))
    (fun _ _ h => tracesBounded_finish h _ _) _ _ hs

private theorem tracesBounded_answer {cfg : Config} {s t : State} (h : AnswerAll cfg s t)
    (hs : TracesBounded cfg s) : TracesBounded cfg t := by
  induction h with
  | done => exact hs
  | answer _ _ a _ _ _ _ ih =>
    apply ih
    apply tracesBounded_touch
    exact hs

theorem transition_tracesBounded {cfg : Config} {s t : State} {i : Input}
    {o : Option Output} (h : Transition cfg s i o t) (hs : TracesBounded cfg s) : TracesBounded cfg t := by
  cases h with
  | lookup l =>
    intro p hp
    simp only [beginLookup, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact hs p hp
    · simp [TraceBound]
  | receive _ r _ _ _ hr => exact tracesBounded_receive hr (tracesBounded_touch hs r)
  | malformed r => exact tracesBounded_touch hs r
  | closed key => exact tracesBounded_lose hs key
  | abortConnection key =>
    split
    · exact tracesBounded_lose hs key
    · exact hs
  | answer a => exact tracesBounded_touch (show TracesBounded cfg (answerQuestion cfg s a) from hs) a.route
  | reduceUdp p size hp =>
    apply tracesBounded_map
    intro x hx
    split
    · exact traceBound_remaining (hs p hp) 1
    · exact hs x hx
  | tick mid final elapsed hservice hanswer =>
    exact tracesBounded_closeIdle cfg final
      (tracesBounded_answer hanswer
        (tracesBounded_service hservice (tracesBounded_advance cfg s elapsed hs)))
  | _ => exact hs

theorem Obligations.traces_bound {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) : TracesBounded cfg (impl.view st) := by
  induction hr with
  | start =>
    rw [(h.start cfg hc).2]
    intro p hp
    cases hp
  | step st i hr hi ih => exact transition_tracesBounded (h.refines cfg hc st i hr hi) ih

private theorem retainedCredits_begin (cfg : Config) (s : State) (l : Lookup) :
    retainedCredits (beginLookup cfg s l) = retainedCredits s + (2 * cfg.workLimit + 1) := by
  simp only [beginLookup, retainedCredits, clientCredits, Admission.charge_append,
    Admission.charge_singleton, pendingCredits]
  omega

private theorem retainedCredits_established (s : State) (c : Connection) :
    retainedCredits (established s c) ≤ retainedCredits s + 1 := by
  have hf := List.length_filter_le
    (fun (l, r, _) => l != c.localEndpoint || r != c.remote) s.opening
  dsimp only [retainedCredits, established]
  simp only [List.length_append, List.length_cons, List.length_nil]
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.zero_add, Nat.add_zero] using
    Nat.add_le_add_left hf (s.output.length + s.asked.length + s.connections.length +
      clientCredits s.lookups + 1)

private theorem retainedCredits_lose_strict (s : State) (key : Nat)
    (hk : s.connections.any (fun c => c.key == key) = true) :
    retainedCredits (loseConnection s key) + 1 ≤ retainedCredits s := by
  obtain ⟨c, hc, hkey⟩ := List.any_eq_true.mp hk
  have hcon : (s.connections.filter fun c => c.key != key).length < s.connections.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨c, hc, by simpa using hkey⟩
  have ha := List.length_filter_le (fun a : Asked => a.route != .tcp key) s.asked
  have ho := List.length_filter_le (fun o : Output => !o.uses key) s.output
  have hl : clientCredits (loseConnection s key).lookups = clientCredits s.lookups :=
    clientCredits_map_eq _ _ (by intro p hp; split <;> rfl)
  dsimp only [retainedCredits, loseConnection]
  dsimp only [loseConnection] at hl
  rw [hl]
  omega

theorem transition_retainedCredits {cfg : Config} {s t : State} {i : Input} {o : Option Output}
    (h : Transition cfg s i o t) (hi : InputBelow cfg s i) (hu : UniqueHandles s.lookups)
    (hs : retainedCredits s ≤ cfg.maxRetained) : retainedCredits t ≤ cfg.maxRetained := by
  cases h with
  | lookup l _ _ hr =>
    rw [retainedCredits_begin]
    unfold LookupRoom at hr
    omega
  | expiredLookup l _ _ hr | badLookup l _ _ hr =>
    rw [retainedCredits_enqueue]
    unfold LookupRoom at hr
    omega
  | receive _ r _ _ _ hrecv =>
    have room : CreditRoom cfg s := by
      cases r with
      | udp => exact hi.2.1.2
      | tcp => exact hi.1.2
    have ht := receive_retainedCredits hrecv (by cases r <;> exact hu)
    rw [retainedCredits_touch] at ht
    unfold CreditRoom at room
    omega
  | malformed r =>
    have room : CreditRoom cfg s := by
      cases r with
      | udp => exact hi.2.1.2
      | tcp => exact hi.1.2
    rw [retainedCredits_enqueue, retainedCredits_touch]
    exact Nat.succ_le_of_lt room
  | established c =>
    have hb := retainedCredits_established s c
    have room := hi.2
    unfold CreditRoom at room
    omega
  | closed key => exact Nat.le_trans (retainedCredits_lose s key) hs
  | connectFailed l r => exact Nat.le_trans (retainedCredits_filterOpening _ _) hs
  | abortConnection key =>
    split
    · rename_i hkey
      rw [retainedCredits_enqueue]
      exact Nat.le_trans (retainedCredits_lose_strict s key hkey) hs
    · exact hs
  | answer a ha =>
    rw [retainedCredits_touch]
    exact Nat.le_trans (retainedCredits_answer ha) hs
  | reduceUdp p size hp =>
    apply Nat.le_trans (retainedCredits_map s _ ?_) hs
    intro x hx
    split
    · rename_i hk
      rw [hu x hx p hp hk]
      exact Nat.sub_le _ _
    · exact Nat.le_refl _
  | tick mid final elapsed hservice hanswer =>
    exact Nat.le_trans (tick_retainedCredits (.tick s mid final elapsed hservice hanswer) hu) hs
  | drain out rest hout =>
    dsimp only [retainedCredits]
    dsimp only [retainedCredits] at hs
    rw [hout] at hs
    simp only [List.length_cons] at hs
    omega
  | _ => exact hs

/-- Every work queue and connection table is covered by the allocation
budget. The entropy slot and RTT cache have independent fixed bounds,
so cached predictions cannot prevent foreground work from being accepted.
Per-lookup trace and alias bounds account for nested retained lists. -/
theorem Obligations.retained_bound {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) : retainedCredits (impl.view st) ≤ cfg.maxRetained := by
  induction hr with
  | start =>
    rw [(h.start cfg hc).2]
    exact Nat.zero_le _
  | step st i hr hi ih =>
    exact transition_retainedCredits (h.refines cfg hc st i hr hi) hi (h.uniqueHandles hc hr) ih

theorem retained_lists_bound {cfg : Config} {s : State}
    (hs : retainedCredits s ≤ cfg.maxRetained) :
    s.output.length ≤ cfg.maxRetained ∧ s.asked.length ≤ cfg.maxRetained ∧
    s.connections.length ≤ cfg.maxRetained ∧ s.opening.length ≤ cfg.maxRetained ∧
    s.lookups.length ≤ cfg.maxRetained := by
  have hp := clientCredits_ge_length s.lookups
  unfold retainedCredits at hs
  omega

def HistoriesBounded (s : State) : Prop := s.draws.length ≤ 1 ∧ s.rtts.length ≤ 1024

private theorem histories_recordRtt {s : State} (hs : HistoriesBounded s) (p : Pending) (r : Route) :
    HistoriesBounded (recordRtt s p r) := by
  cases r with
  | tcp => exact hs
  | udp l r =>
    dsimp only [recordRtt]
    split
    · refine ⟨hs.1, ?_⟩
      have ht := List.length_take_le 1023
        (Admission.eraseKey rttKey (l.addr, r) s.rtts)
      exact Nat.add_le_add_right ht 1
    · exact hs

private theorem histories_serviceOne {cfg : Config} {p : Pending} {s t : State}
    (h : ServiceOne cfg p s t) (hs : HistoriesBounded s) : HistoriesBounded t := by
  cases h with
  | send e a d =>
    cases hr : a.route <;>
      simp only [HistoriesBounded, sentState, enqueue, touch, hr] <;>
      rw [List.length_tail] <;> exact ⟨by have h := hs.1; omega, hs.2⟩
  | discardDraw d rest hd =>
    refine ⟨?_, hs.2⟩
    have hh := hs.1
    rw [hd] at hh
    simp only [List.length_cons] at hh
    change rest.length ≤ 1
    omega
  | _ => exact hs

private theorem histories_service {cfg : Config} {ps : List Pending} {s t : State}
    (h : Service cfg ps s t) (hs : HistoriesBounded s) : HistoriesBounded t := by
  induction h with
  | nil => exact hs
  | cons _ _ _ _ _ h _ ih => exact ih (histories_serviceOne h hs)

private theorem histories_receive {cfg : Config} {r : Route} {m : Dns.Message}
    {size : Nat} {s t : State} (h : Receive cfg r m size s t) (hs : HistoriesBounded s) :
    HistoriesBounded t := by
  cases h with
  | finish p | canonical p | truncated p | ednsFallback p | ednsFail p => exact histories_recordRtt hs p r
  | serverFault p e =>
    by_cases he : ((liveServers p).filter (· != e)).isEmpty = true <;>
      simp only [removeServer, he] <;> exact histories_recordRtt hs p r
  | _ => exact hs

private theorem histories_touch {s : State} (hs : HistoriesBounded s) (r : Route) :
    HistoriesBounded (touch s r) := by cases r <;> exact hs

private theorem histories_advance (cfg : Config) (s : State) (elapsed : Nat) (hs : HistoriesBounded s) :
    HistoriesBounded (advance cfg s elapsed) :=
  foldl_inv HistoriesBounded
    (fun acc p => finish acc p
      (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted)))
    (fun _ _ h => h) _ _ hs

private theorem histories_closeIdle (cfg : Config) (s : State) (hs : HistoriesBounded s) :
    HistoriesBounded (closeIdle cfg s) :=
  foldl_inv HistoriesBounded
    (fun acc (c : Connection) => enqueue (loseConnection acc c.key) (.close c.key))
    (fun _ _ h => h) _ _ hs

private theorem histories_answer {cfg : Config} {s t : State} (h : AnswerAll cfg s t)
    (hs : HistoriesBounded s) : HistoriesBounded t := by
  induction h with
  | done => exact hs
  | answer s _ a _ _ _ _ ih =>
    exact ih (histories_touch (show HistoriesBounded (answerQuestion cfg s a) from hs) a.route)

theorem transition_historiesBounded {cfg : Config} {s t : State} {i : Input}
    {o : Option Output} (h : Transition cfg s i o t) (hi : InputBelow cfg s i)
    (hs : HistoriesBounded s) : HistoriesBounded t := by
  cases h with
  | receive _ r _ _ _ hr => exact histories_receive hr (histories_touch hs r)
  | malformed r => exact histories_touch hs r
  | answer a => exact histories_touch (show HistoriesBounded (answerQuestion cfg s a) from hs) a.route
  | abortConnection key => split <;> exact hs
  | entropy id port =>
    refine ⟨?_, hs.2⟩
    change (s.draws ++ [(id, port)]).length ≤ 1
    rw [hi]
    exact Nat.le_refl _
  | tick mid final elapsed hservice hanswer =>
    exact histories_closeIdle cfg final
      (histories_answer hanswer (histories_service hservice (histories_advance cfg s elapsed hs)))
  | _ => exact hs

theorem Obligations.histories_bound {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) : HistoriesBounded (impl.view st) := by
  induction hr with
  | start =>
    rw [(h.start cfg hc).2]
    exact ⟨by decide, by decide⟩
  | step st i hr hi ih => exact transition_historiesBounded (h.refines cfg hc st i hr hi) hi ih

/-- Count actual top-level runtime list cells, including the independently
allocated entropy slot and bounded optional prediction cache. -/
def runtimeSlots (s : State) : Nat :=
  s.output.length + s.asked.length + s.connections.length + s.opening.length +
    s.lookups.length + s.draws.length + s.rtts.length

theorem retained_collections_bound {cfg : Config} {s : State}
    (hs : retainedCredits s ≤ cfg.maxRetained) (hh : HistoriesBounded s) :
    runtimeSlots s ≤ cfg.maxRetained + 1025 := by
  have hp := clientCredits_ge_length s.lookups
  unfold retainedCredits at hs
  unfold HistoriesBounded at hh
  unfold runtimeSlots
  omega

theorem Obligations.runtime_slots_bound {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) : runtimeSlots (impl.view st) ≤ cfg.maxRetained + 1025 :=
  retained_collections_bound (h.retained_bound hc hr) (h.histories_bound hc hr)

#print axioms transition_uniqueHandles
#print axioms Obligations.uniqueHandles
#print axioms tick_retainedCredits
#print axioms receive_retainedCredits
#print axioms transition_tracesBounded
#print axioms Obligations.traces_bound
#print axioms transition_retainedCredits
#print axioms Obligations.retained_bound
#print axioms retained_lists_bound
#print axioms transition_historiesBounded
#print axioms Obligations.histories_bound
#print axioms retained_collections_bound
#print axioms Obligations.runtime_slots_bound

end DnsEngine.Interface
