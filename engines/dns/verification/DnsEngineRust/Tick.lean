import DnsEngineRust.Held

/-! # Tick, part 1: finishing a lookup

`finish_spec`: `tick::Dns::finish` on list position `at` is the spec's
`finish` of the lookup there with a failure. The engine drops the queued
queries whose route and ID match one of the lookup's transmissions, as
the spec's `clearQueries` does (`keep_iff`); a queued query holds its own
question, so the queries a reply has orphaned (`consumeAttempt`) stay. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace DnsEngineRust

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

/-! ## Lists -/

/-- With distinct keys, dropping the entries with the key of entry `i`
drops entry `i` alone. -/
theorem filter_key_eraseIdx {α : Type} (f : α → Nat) :
    ∀ (l : List α) (i : Nat) (hi : i < l.length), (l.map f).Nodup →
      l.filter (fun x => f x != f l[i]) = l.eraseIdx i
  | [], i, hi, _ => by simp at hi
  | x :: xs, 0, _, hn => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.getElem_cons_zero, List.eraseIdx_cons_zero, List.filter_cons, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte]
    apply List.filter_eq_self.mpr
    intro y hy
    simp only [bne_iff_ne, ne_eq]
    intro e
    exact hn.1 (List.mem_map.mpr ⟨y, hy, e⟩)
  | x :: xs, i + 1, hi, hn => by
    simp only [List.map_cons, List.nodup_cons] at hn
    have hi' : i < xs.length := by simpa using hi
    have hx : (f x != f xs[i]) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro e
      exact hn.1 (List.mem_map.mpr ⟨xs[i], List.getElem_mem hi', e.symm⟩)
    simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ, List.filter_cons, hx, ↓reduceIte]
    rw [filter_key_eraseIdx f xs i hi' hn.2]

theorem charge_eraseIdx {α : Type} (w : α → Nat) :
    ∀ (l : List α) (i : Nat) (hi : i < l.length),
      Admission.charge w (l.eraseIdx i) + w l[i] = Admission.charge w l
  | [], i, hi => by simp at hi
  | x :: xs, 0, _ => by simp only [List.eraseIdx_cons_zero, List.getElem_cons_zero,
      Admission.charge_cons]; omega
  | x :: xs, i + 1, hi => by
    have hi' : i < xs.length := by simpa using hi
    have := charge_eraseIdx w xs i hi'
    simp only [List.eraseIdx_cons_succ, List.getElem_cons_succ, Admission.charge_cons]
    omega

/-- With all keys of a flattened list distinct, two different entries share
no key. -/
theorem flatMap_disjoint {α β : Type} (g : α → List β) :
    ∀ (l : List α) (i j : Nat) (hi : i < l.length) (hj : j < l.length), i ≠ j →
      (l.flatMap g).Nodup → ∀ b ∈ g l[i], b ∉ g l[j]
  | [], i, _, hi, _, _, _ => by simp at hi
  | x :: xs, 0, 0, _, _, hne, _ => absurd rfl hne
  | x :: xs, 0, j + 1, _, hj, _, hn => by
    intro b hb hb'
    simp only [List.flatMap_cons] at hn
    have hj' : j < xs.length := by simpa using hj
    exact (List.nodup_append.mp hn).2.2 b hb b
      (List.mem_flatMap.mpr ⟨xs[j], List.getElem_mem hj', by simpa using hb'⟩) rfl
  | x :: xs, i + 1, 0, hi, _, _, hn => by
    intro b hb hb'
    simp only [List.flatMap_cons] at hn
    have hi' : i < xs.length := by simpa using hi
    exact (List.nodup_append.mp hn).2.2 b hb' b
      (List.mem_flatMap.mpr ⟨xs[i], List.getElem_mem hi', by simpa using hb⟩) rfl
  | x :: xs, i + 1, j + 1, hi, hj, hne, hn => by
    simp only [List.flatMap_cons] at hn
    have := flatMap_disjoint g xs i j (by simpa using hi) (by simpa using hj) (by omega)
      (List.nodup_append.mp hn).2.1
    simpa using this

theorem getElem?_filterMap_of_some {α β : Type} (f : α → Option β) :
    ∀ (l : List α), (∀ x ∈ l, (f x).isSome) → ∀ j : Nat, (l.filterMap f)[j]? = l[j]?.bind f
  | [], _, j => by simp
  | x :: xs, hs, j => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hs x List.mem_cons_self)
    rw [List.filterMap_cons_some hy]
    cases j with
    | zero => simp [hy]
    | succ j =>
      simp only [List.getElem?_cons_succ]
      exact getElem?_filterMap_of_some f xs (fun z hz => hs z (List.mem_cons_of_mem _ hz)) j

/-- The live row at list position `j` is the row of the slot there. -/
theorem live_getElem? {T : Type} {N : Usize} {sl : slots.Slots T N} (h : SlotsOk sl) (j : Nat) :
    (live sl)[j]? = (liveSlots sl)[j]?.bind fun i => sl.rows.val[i.val]? :=
  getElem?_filterMap_of_some _ _ h.some_row j

theorem attemptKeys_filter (q : DnsEngine.Pending → Bool) (ps : List DnsEngine.Pending) :
    (attemptKeys (ps.filter q)).Sublist (attemptKeys ps) := by
  induction ps with
  | nil => exact List.Sublist.refl _
  | cons p ps ih =>
    simp only [attemptKeys, List.filter_cons, List.flatMap_cons] at ih ⊢
    split
    · simp only [List.flatMap_cons]; exact List.Sublist.append (List.Sublist.refl _) ih
    · exact ih.trans (List.sublist_append_right _ _)

/-! ## Row tests -/

theorem route_same_spec (x y : Route) :
    Route.same x y = ok (decide (routeView x = routeView y)) := by
  cases x with
  | Udp l r =>
    cases y with
    | Udp l' r' =>
      simp only [Route.same, same_spec, bind_ok, routeView, DnsEngine.Route.udp.injEq]
      by_cases h : epView l = epView l' <;> simp [h]
    | Tcp k => simp [Route.same, routeView]
  | Tcp k =>
    cases y with
    | Udp l' r' => simp [Route.same, Route.is_tcp, routeView]
    | Tcp k' =>
      simp only [Route.same, Route.is_tcp, routeView, DnsEngine.Route.tcp.injEq]
      congr 1
      exact decide_eq_decide.mpr ⟨fun e => by rw [e], fun e => (UScalar.eq_of_val_eq e).symm⟩

theorem transmission_test (r : Route) (id : U16) (a : Attempt) :
    table.Transmission.Insts.Fictionet_engine_dnsTableTestAttempt.test { route := r, id } a =
      ok (decide (fin16 a.id = fin16 id ∧ routeView a.route = routeView r)) := by
  unfold table.Transmission.Insts.Fictionet_engine_dnsTableTestAttempt.test
  by_cases h : a.id = id
  · have : fin16 a.id = fin16 id := by rw [h]
    simp [h, this, route_same_spec]
  · have : ¬ fin16 a.id = fin16 id := fun e => h (fin16_inj.mp e)
    simp [h, this]

/-- `table::any` for any count: past the table's end there is nothing. -/
theorem any_loop_all {T K : Type} {N : Usize} (inst : table.Test K T) (test : K)
    (p : T → Bool) (hp : ∀ x, inst.test test x = ok (p x)) (rows : Array T N) (count : Usize) :
    ∀ (n : Nat) (at' : Usize), count.val - at'.val = n → at'.val ≤ count.val →
      table.any_loop inst rows count test at' =
        ok (((rows.val.take count.val).drop at'.val).any p) := by
  intro n
  induction n with
  | zero =>
    intro at' hn hle
    have hnot : ¬ at' < count := by scalar_tac
    rw [table.any_loop]
    simp only [hnot, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    rfl
  | succ n ih =>
    intro at' hn hle
    have hlt : at' < count := by scalar_tac
    obtain ⟨at1, hadd, hv⟩ := add_one_ok at' (by scalar_tac)
    have hrest := ih at1 (by omega) (by omega)
    rw [table.any_loop]
    by_cases hN : at'.val < N.val
    · have hN' : at' < N := by scalar_tac
      have hlen : at'.val < (rows.val.take count.val).length := by
        simp [array_length]; omega
      rw [List.drop_eq_getElem_cons hlen, List.any_cons]
      simp only [hlt, hN', ↓reduceIte, index_ok rows at' hN, bind_ok, hp]
      have hget : (rows.val.take count.val)[at'.val]'hlen = rows.val[at'.val]'(by
          rw [array_length]; exact hN) := by simp
      rw [hget]
      cases hx : p (rows.val[at'.val]'(by rw [array_length]; exact hN))
      · simp only [Bool.false_eq_true, ↓reduceIte, hadd, bind_ok, hrest, hv, Bool.false_or]
      · simp
    · have hN' : ¬ at' < N := by scalar_tac
      simp only [hlt, hN', ↓reduceIte, hadd, bind_ok, hrest]
      rw [List.drop_eq_nil_of_le (by simp [array_length]; omega),
        List.drop_eq_nil_of_le (by simp [array_length]; omega)]

theorem any_all {T K : Type} {N : Usize} (inst : table.Test K T) (test : K)
    (p : T → Bool) (hp : ∀ x, inst.test test x = ok (p x)) (rows : Array T N) (count : Usize) :
    table.any inst rows count test = ok ((rows.val.take count.val).any p) := by
  have := any_loop_all inst test p hp rows count (count.val - 0) 0#usize (by simp) (by simp)
  simpa [table.any] using this

/-- The transmissions of a row, as the engine holds them. -/
def rowAttempts (q : Pending S A) : List Attempt := q.attempts.val.take q.attempt_count.val

theorem pendView_attempts (q : Pending S A) :
    (pendView q).attempts = (rowAttempts q).map (attemptView (currentView q)) := rfl

/-- A lookup with a transmission on `r` with ID `id`. -/
def holdsKey (r : Route) (id : U16) (q : Pending S A) : Bool :=
  (rowAttempts q).any fun a => decide (fin16 a.id = fin16 id ∧ routeView a.route = routeView r)

theorem transmission_pending_test (r : Route) (id : U16) (q : Pending S A) :
    table.Transmission.Insts.Fictionet_engine_dnsTableTestPending.test { route := r, id } q =
      ok (holdsKey r id q) := by
  unfold table.Transmission.Insts.Fictionet_engine_dnsTableTestPending.test
  exact any_all _ _ _ (transmission_test r id) _ _

/-! ## The finished lookup's queries -/

/-- What `clearQueries` keeps. -/
def keepQuery (p : DnsEngine.Pending) : DnsEngine.Output → Bool
  | .query route m => !p.attempts.any (fun a => a.route == route && a.id == m.header.id)
  | _ => true

theorem keepQuery_query (p : DnsEngine.Pending) (r : DnsEngine.Route) (id : Fin (2^16))
    (q : DnsEngine.Attempt) (hq : q.route = r ∧ q.id = id) :
    keepQuery p (.query r (DnsEngine.queryMessage q)) =
      !decide ((r, id) ∈ p.attempts.map attemptKey) := by
  obtain ⟨rfl, rfl⟩ := hq
  simp only [keepQuery, DnsEngine.queryMessage]
  congr 1
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff, List.mem_map]
  constructor
  · rintro ⟨a, ha, he⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    exact ⟨a, ha, by simp [attemptKey, he.1, he.2]⟩
  · rintro ⟨a, ha, he⟩
    simp only [attemptKey, Prod.mk.injEq] at he
    exact ⟨a, ha, by simp [he.1, he.2]⟩

/-- The engine's test for a queued query of one of a lookup's
transmissions (`Test<Queued>` for `Pending`): the same route and ID. -/
def queryOf (p : Pending S A) : Queued B → Bool
  | .Query r id _ _ => holdsKey r id p
  | _ => false

theorem queryOf_test (p : Pending S A) (o : Queued B) :
    (Pending.Insts.Fictionet_engine_dnsTableTestQueued B S A).test p o = ok (queryOf p o) := by
  cases o with
  | Query r id q opt =>
    show Pending.Insts.Fictionet_engine_dnsTableTestQueued.test (B := B) p (.Query r id q opt) = _
    unfold Pending.Insts.Fictionet_engine_dnsTableTestQueued.test
    exact any_all _ _ _ (transmission_test r id) _ _
  | Connect l r => rfl
  | Close k => rfl
  | Failed hd w => rfl
  | Respond r o => rfl

/-- A row with no transmission names no queued query. -/
theorem queryOf_none (p : Pending S A) (hz : p.attempt_count.val = 0) (o : Queued B) :
    queryOf p o = false := by
  cases o with
  | Query r id q opt => simp [queryOf, holdsKey, rowAttempts, hz]
  | _ => rfl

/-- `tick::Dns::clear_queries` on slot `slot`, holding row `p`: the queued
queries of its transmissions leave the queue, the rest keep their order.
With no transmission the queue is not walked, and the filter keeps all. -/
theorem clear_queries_spec (st : Dns B L S A C Q P X) (slot : Usize) (hslotL : slot.val < L.val)
    {p : Pending S A} (hpe : st.lookups.rows.val[slot.val]'(by rw [array_length]; exact hslotL) = p)
    (xs : List (Queued B)) (hx : QueueProofs.Holds st.output xs) :
    ∃ q', tick.Dns.clear_queries st slot = ok { st with output := q' } ∧
      QueueProofs.Holds q' (xs.filter fun y => !queryOf p y) := by
  by_cases hz : p.attempt_count.val = 0
  · refine ⟨st.output, ?_, ?_⟩
    · have hc : ¬ (p.attempt_count != 0#usize) = true := by
        simp only [bne_iff_ne, ne_eq, not_not]
        exact UScalar.eq_of_val_eq (by simpa using hz)
      simp only [tick.Dns.clear_queries, index_ok _ _ hslotL, hpe, bind_ok]
      simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
    · have hf : xs.filter (fun y => !queryOf p y) = xs :=
        List.filter_eq_self.mpr fun y _ => by simp [queryOf_none p hz y]
      rw [hf]
      exact hx
  · obtain ⟨q', hdrop, hq'⟩ := drop_where_spec (Pending.Insts.Fictionet_engine_dnsTableTestQueued B S A)
      p st.output (queryOf p) (queryOf_test p) xs hx
    have hc : (p.attempt_count != 0#usize) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro he
      exact hz (by rw [he]; rfl)
    refine ⟨q', ?_, hq'⟩
    simp only [tick.Dns.clear_queries, index_ok _ _ hslotL, hpe, bind_ok, hc, ↓reduceIte, hdrop]

/-- The engine's test and `clearQueries` agree on every queued output, for
every lookup: no invariant links a queued query to a lookup. -/
theorem keep_iff (p : Pending S A) (o : Queued B) :
    keepQuery (pendView p) (outView cfg o) = !queryOf p o := by
  cases o with
  | Query r id q opt =>
    simp only [outView]
    rw [keepQuery_query _ (routeView r) (fin16 id) _ ⟨rfl, rfl⟩]
    simp only [queryOf]
    congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_iff, pendView_attempts]
    unfold holdsKey
    rw [List.any_eq_true, List.mem_map]
    constructor
    · rintro ⟨x, hx, he⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      simp only [attemptKey, attemptView, Prod.mk.injEq] at he
      exact ⟨a, ha, by simp [he.1, he.2]⟩
    · rintro ⟨a, ha, he⟩
      simp only [decide_eq_true_eq] at he
      exact ⟨attemptView (currentView p) a, List.mem_map_of_mem ha,
        by simp [attemptKey, attemptView, he.1, he.2]⟩
  | Connect l r => rfl
  | Close k => rfl
  | Failed hd w => rfl
  | Respond r o => cases o <;> rfl

/-! ## `finish` -/

theorem map_eraseIdx {α β : Type} (f : α → β) :
    ∀ (l : List α) (i : Nat), (l.eraseIdx i).map f = (l.map f).eraseIdx i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | x :: xs, i + 1 => by
    simp only [List.eraseIdx_cons_succ, List.map_cons]
    rw [map_eraseIdx f xs i]

theorem double_one_spec (w : U32) :
    ∃ m r : U64, 2#u64 * UScalar.cast .U64 w = ok m ∧ m + 1#u64 = ok r ∧ r.val = 2 * w.val + 1 := by
  have hw : w.val < 2 ^ 32 := by scalar_tac
  obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec
    (U64.mul_spec (x := 2#u64) (y := UScalar.cast .U64 w) (by rw [cast_u32]; scalar_tac))
  obtain ⟨r, hr, hrv⟩ := u64_add m 1#u64 (by rw [hmv, cast_u32]; scalar_tac)
  refine ⟨m, r, hm, hr, ?_⟩
  rw [hrv, hmv, cast_u32]
  rfl

/-- The spec state `finish` reaches before it queues the result: the
lookup's queries and the lookup itself are gone. -/
def released (s : DnsEngine.State) (p : DnsEngine.Pending) : DnsEngine.State :=
  { s with output := s.output.filter (keepQuery p),
           lookups := s.lookups.filter fun x => x.request.handle != p.request.handle }

theorem retained_enqueue (s : DnsEngine.State) (o : DnsEngine.Output) :
    DnsEngine.retainedCredits (DnsEngine.enqueue s o) = DnsEngine.retainedCredits s + 1 := by
  unfold DnsEngine.retainedCredits DnsEngine.enqueue
  simp only [List.length_append, List.length_singleton]
  omega

theorem finish_eq (s : DnsEngine.State) (p : DnsEngine.Pending) (r : DnsEngine.Result) :
    DnsEngine.finish s p r = DnsEngine.enqueue (released s p) (.result p.request.handle r) := rfl

/-- `tick::Dns::finish`: the lookup at list position `at` ends with
`why`. Its queued queries leave the queue, its row and credits are
released, and its result is queued, as the spec's `finish` says. -/
theorem finish_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (bound : DnsEngine.retainedCredits s ≤ cfg.maxRetained)
    (at' : Usize) (hat : at'.val < st.lookups.count.val) (why : Failure) :
    ∃ p st', (live st.lookups)[at'.val]? = some p ∧ tick.Dns.finish st at' why = ok st' ∧
      Rel cfg st' (DnsEngine.finish s (pendView p) (.failed (failureView why))) ∧
      live st'.lookups = (live st.lookups).eraseIdx at'.val ∧
      DnsEngine.retainedCredits (DnsEngine.finish s (pendView p) (.failed (failureView why))) ≤
        DnsEngine.retainedCredits s := by
  have hl := h.lookupsOk
  obtain ⟨xs, hx, hs⟩ := h.output
  obtain ⟨i, hslot, hiv⟩ := slot_spec (Pending.Insts.CoreMarkerCopy S A) st.lookups hl at' hat
  have hatN : at'.val < st.lookups.order.val.length := by
    rw [array_length]; have := hl.count; omega
  have hiL : i.val < L.val := by rw [hiv]; exact hl.bound _ (List.getElem_mem _)
  have hiL' : i < L := by scalar_tac
  have hiR : i.val < st.lookups.rows.val.length := by rw [array_length]; exact hiL
  let o : U16 := st.lookups.order.val[at'.val]'hatN
  have hov : o.val = i.val := hiv.symm
  have hls : (liveSlots st.lookups)[at'.val]? = some o := by
    simp only [liveSlots, List.getElem?_take, hat, ↓reduceIte, List.getElem?_eq_getElem hatN]
    rfl
  let p := st.lookups.rows.val[i.val]'hiR
  have hp : st.lookups.rows.val[o.val]? = some p := by
    rw [hov, List.getElem?_eq_getElem hiR]
  have hpl : (live st.lookups)[at'.val]? = some p := by
    rw [live_getElem? hl, hls]; simp [hp]
  -- the spec's lookup at `at`
  have hsl : s.lookups.length = st.lookups.count.val := by
    rw [h.lookups, List.length_map, hl.live_length]
  have hat_s : at'.val < s.lookups.length := by rw [hsl]; exact hat
  have hPat : s.lookups[at'.val]'hat_s = pendView p := by
    have : s.lookups[at'.val]? = some (pendView p) := by rw [h.lookups, List.getElem?_map, hpl]; rfl
    rw [List.getElem?_eq_getElem hat_s] at this
    exact Option.some.inj this
  -- credits
  obtain ⟨m, c, hm, hc, hcv⟩ := double_one_spec p.remaining
  have hce := charge_eraseIdx DnsEngine.pendingCredits s.lookups at'.val hat_s
  rw [hPat] at hce
  have hpc : DnsEngine.pendingCredits (pendView p) = c.val := by
    rw [hcv]; rfl
  have hcc := h.credits
  unfold DnsEngine.clientCredits at hcc
  have hsub_ok : c.val ≤ st.client_credits.val := by omega
  obtain ⟨c', hsub, hc'v⟩ := TableProofs.ok_of_spec
    (U64.sub_spec (x := st.client_credits) (y := c) (by scalar_tac))
  obtain ⟨q', hdrop, hq'⟩ := clear_queries_spec st i hiL rfl xs hx
  obtain ⟨sl', hrem, hok', hrows', _, hls', hlive'⟩ :=
    remove_at_spec (Pending.Insts.CoreMarkerCopy S A) st.lookups hl at' hat
  let st1 : Dns B L S A C Q P X := { st with client_credits := c', output := q', lookups := sl' }
  let s1 := released s (pendView p)
  have hkeep : ∀ y ∈ xs, keepQuery (pendView p) (outView cfg y) = !queryOf p y :=
    fun y _ => keep_iff p y
  have hfl : s1.lookups = (live sl').map pendView := by
    show s.lookups.filter _ = _
    have := filter_key_eraseIdx (fun x : DnsEngine.Pending => x.request.handle) s.lookups at'.val
      hat_s h.handles
    rw [hPat] at this
    rw [this, hlive', map_eraseIdx, ← h.lookups]
  have h1 : Rel cfg st1 s1 := by
    refine { h with
      lookupsOk := hok'
      lookups := hfl
      lookupCount := by
        show (s.lookups.filter _).length ≤ _
        exact Nat.le_trans (List.length_filter_le _ _) h.lookupCount
      rows := ?_
      handles := ?_
      credits := ?_
      output := ⟨xs.filter (fun y => !queryOf p y), hq', ?_⟩
      keys := ?_ }
    · intro q hq
      rw [hlive'] at hq
      exact h.rows q (List.mem_of_mem_eraseIdx hq)
    · exact h.handles.sublist ((List.filter_sublist).map _)
    · show c'.val = Admission.charge DnsEngine.pendingCredits (s.lookups.filter _)
      have := filter_key_eraseIdx (fun x : DnsEngine.Pending => x.request.handle) s.lookups at'.val
        hat_s h.handles
      rw [hPat] at this
      rw [this]
      omega
    · show s.output.filter (keepQuery (pendView p)) = _
      rw [hs, filter_outView]
      congr 1
      exact List.filter_congr fun y hy => hkeep y hy
    · exact h.keys.sublist (attemptKeys_filter _ _)
  have hret1 : DnsEngine.retainedCredits s1 + 1 ≤ DnsEngine.retainedCredits s := by
    have hf := List.length_filter_le (keepQuery (pendView p)) s.output
    have hcr : DnsEngine.clientCredits s1.lookups + c.val = DnsEngine.clientCredits s.lookups := by
      show Admission.charge _ (s.lookups.filter _) + _ = Admission.charge _ _
      have := filter_key_eraseIdx (fun x : DnsEngine.Pending => x.request.handle) s.lookups at'.val
        hat_s h.handles
      rw [hPat] at this
      rw [this]
      omega
    unfold DnsEngine.retainedCredits at bound ⊢
    show (s.output.filter _).length + s.asked.length + s.connections.length + s.opening.length +
      DnsEngine.clientCredits s1.lookups + 1 ≤ _
    have : 0 < c.val := by rw [hcv]; omega
    omega
  have hroom : DnsEngine.retainedCredits s1 < cfg.maxRetained := by omega
  obtain ⟨q'', henq, hrel⟩ := enqueue_spec h1 (.Failed p.request.handle why)
    (output_room h1 hroom)
  refine ⟨p, { st1 with output := q'' }, hpl, ?_, ?_, hlive', ?_⟩
  · simp only [tick.Dns.finish, hslot, bind_ok, hiL', ↓reduceIte, index_ok _ _ hiL, lift, hm, hc,
      hdrop, hrem, hsub]
    simp only [show (st.lookups.rows.val[i.val]'hiR) = p from rfl, hm, hc, hsub, hdrop, bind_ok]
    exact henq
  · rw [finish_eq]
    exact hrel
  · rw [finish_eq, retained_enqueue]
    omega

/-! ## `advance`: expiry -/

/-- `advance`'s test: the deadline has passed or the work is used up. -/
def expired (now : Nat) (p : DnsEngine.Pending) : Bool :=
  decide (p.request.deadline ≤ now) || p.remaining == 0

/-- `advance`'s step for one expired lookup. -/
def finishOne (acc : DnsEngine.State) (p : DnsEngine.Pending) : DnsEngine.State :=
  DnsEngine.finish acc p (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted))

theorem finish_now (s : DnsEngine.State) (p : DnsEngine.Pending) (r : DnsEngine.Result) :
    (DnsEngine.finish s p r).now = s.now := rfl

theorem finishOne_now (s : DnsEngine.State) (p : DnsEngine.Pending) :
    (finishOne s p).now = s.now := rfl

/-- `tick::Dns::expire` at list position `at`: an expired lookup is
finished (`finishOne`), any other is left alone. -/
theorem expire_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (bound : DnsEngine.retainedCredits s ≤ cfg.maxRetained)
    (at' : Usize) (hat : at'.val < st.lookups.count.val) :
    ∃ p, (live st.lookups)[at'.val]? = some p ∧
      (expired s.now (pendView p) = true → ∃ st', tick.Dns.expire st at' = ok (true, st') ∧
        Rel cfg st' (finishOne s (pendView p)) ∧
        live st'.lookups = (live st.lookups).eraseIdx at'.val ∧
        DnsEngine.retainedCredits (finishOne s (pendView p)) ≤ DnsEngine.retainedCredits s) ∧
      (expired s.now (pendView p) = false → tick.Dns.expire st at' = ok (false, st)) := by
  have hl := h.lookupsOk
  obtain ⟨i, hslot, hiv⟩ := slot_spec (Pending.Insts.CoreMarkerCopy S A) st.lookups hl at' hat
  have hatN : at'.val < st.lookups.order.val.length := by
    rw [array_length]; have := hl.count; omega
  have hiL : i.val < L.val := by rw [hiv]; exact hl.bound _ (List.getElem_mem _)
  have hiL' : ¬ i >= L := by scalar_tac
  have hiR : i.val < st.lookups.rows.val.length := by rw [array_length]; exact hiL
  let p := st.lookups.rows.val[i.val]'hiR
  have hpl : (live st.lookups)[at'.val]? = some p := by
    have hls : (liveSlots st.lookups)[at'.val]? = some (st.lookups.order.val[at'.val]'hatN) := by
      simp only [liveSlots, List.getElem?_take, hat, ↓reduceIte, List.getElem?_eq_getElem hatN]
    rw [live_getElem? hl, hls]
    simp [← hiv, List.getElem?_eq_getElem hiR, p]
  have hrun : tick.Dns.expire st at' = (if p.request.deadline <= st.now then do
        let self1 ← tick.Dns.finish st at' Failure.Timeout
        ok (true, self1)
      else if p.remaining = 0#u32 then do
        let self1 ← tick.Dns.finish st at' Failure.Exhausted
        ok (true, self1)
      else ok (false, st)) := by
    simp only [tick.Dns.expire, hslot, bind_ok, hiL', ↓reduceIte, index_ok _ _ hiL]
    rfl
  have hnow := h.now
  refine ⟨p, hpl, ?_, ?_⟩
  · intro he
    by_cases hd : p.request.deadline.val ≤ st.now.val
    · obtain ⟨p', st', hp', run, hrel, hlv, hret⟩ := finish_spec h bound at' hat .Timeout
      rw [hpl] at hp'
      cases hp'
      have hf : finishOne s (pendView p) = DnsEngine.finish s (pendView p) (.failed .timeout) := by
        unfold finishOne
        rw [ite_t (by show p.request.deadline.val ≤ s.now; omega)]
      refine ⟨st', ?_, by rw [hf]; exact hrel, hlv, by rw [hf]; exact hret⟩
      rw [hrun, ite_t (by scalar_tac), run]
      simp only [bind_ok]
    · have hr0 : p.remaining.val = 0 := by
        simp only [expired, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at he
        rcases he with he | he
        · exact absurd (by rw [← hnow]; exact he) hd
        · exact he
      obtain ⟨p', st', hp', run, hrel, hlv, hret⟩ := finish_spec h bound at' hat .Exhausted
      rw [hpl] at hp'
      cases hp'
      have hf : finishOne s (pendView p) = DnsEngine.finish s (pendView p) (.failed .exhausted) := by
        unfold finishOne
        rw [ite_f (by show ¬ p.request.deadline.val ≤ s.now; omega)]
      refine ⟨st', ?_, by rw [hf]; exact hrel, hlv, by rw [hf]; exact hret⟩
      rw [hrun, ite_f (by scalar_tac), ite_t (by scalar_tac), run]
      simp only [bind_ok]
  · intro he
    simp only [expired, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at he
    rw [hrun, ite_f (by
      intro c
      have : p.request.deadline.val ≤ st.now.val := by scalar_tac
      exact he.1 (by show p.request.deadline.val ≤ s.now; omega)), ite_f (by
      intro c
      exact he.2 (by show p.remaining.val = 0; rw [c]; rfl))]

/-- Every field of the engine, as `advance`'s loop returns them. -/
def parts (st : Dns B L S A C Q P X) :=
  (st.now, st.connection_count, st.opening_count, st.client_credits, st.draw, st.server_idle,
    st.output, st.asked, st.next_handle, st.config, st.lookups.rows, st.lookups.order,
    st.lookups.count, st.rtts,
    st.connections, st.opening)

theorem take_eraseIdx_self {α : Type} (l : List α) (i : Nat) (hi : i < l.length) :
    (l.eraseIdx i).take i = l.take i := by
  rw [List.eraseIdx_eq_take_drop_succ, List.take_left' (by simp; omega)]

theorem drop_eraseIdx_self {α : Type} (l : List α) (i : Nat) (hi : i < l.length) :
    (l.eraseIdx i).drop i = l.drop (i + 1) := by
  rw [List.eraseIdx_eq_take_drop_succ, List.drop_left' (by simp; omega)]

/-- `advance`'s loop from list position `at`: the lookups before `at` are
not expired; each later expired lookup is finished in list order
(`finishOne`), and the others stay. -/
theorem advance_loop_spec : ∀ (n : Nat) (st : Dns B L S A C Q P X) (s : DnsEngine.State) (at' : Usize),
    st.lookups.count.val - at'.val = n → at'.val ≤ st.lookups.count.val → Rel cfg st s →
    DnsEngine.retainedCredits s ≤ cfg.maxRetained →
    (∀ q ∈ (live st.lookups).take at'.val, expired s.now (pendView q) = false) →
    ∃ st' : Dns B L S A C Q P X, tick.Dns.advance_loop st at' = ok (parts st') ∧
      Rel cfg st' ((((live st.lookups).drop at'.val).map pendView).filter (expired s.now) |>.foldl
        finishOne s) ∧
      DnsEngine.retainedCredits ((((live st.lookups).drop at'.val).map pendView).filter
        (expired s.now) |>.foldl finishOne s) ≤ cfg.maxRetained := by
  intro n
  induction n with
  | zero =>
    intro st s at' hn hle h bound _
    have hnot : ¬ at' < st.lookups.count := by scalar_tac
    have hd : (live st.lookups).drop at'.val = [] := by
      apply List.drop_eq_nil_of_le; rw [h.lookupsOk.live_length]; omega
    refine ⟨st, ?_, by rw [hd]; exact h, by rw [hd]; exact bound⟩
    rw [tick.Dns.advance_loop]
    simp [hnot, parts]
  | succ n ih =>
    intro st s at' hn hle h bound hpre
    have hl := h.lookupsOk
    have hlt : at' < st.lookups.count := by scalar_tac
    have hat : at'.val < st.lookups.count.val := by omega
    have hlen : (live st.lookups).length = st.lookups.count.val := hl.live_length
    have hatl : at'.val < (live st.lookups).length := by omega
    obtain ⟨p, hpl, hT, hF⟩ := expire_spec h bound at' hat
    have hpget : (live st.lookups)[at'.val]'hatl = p := by
      rw [List.getElem?_eq_getElem hatl] at hpl; exact Option.some.inj hpl
    have hdrop : (live st.lookups).drop at'.val = p :: (live st.lookups).drop (at'.val + 1) := by
      rw [List.drop_eq_getElem_cons hatl, hpget]
    cases he : expired s.now (pendView p) with
    | true =>
      obtain ⟨st1, run1, h1, hlv1, hret1⟩ := hT he
      have hc1 : st1.lookups.count.val + 1 = st.lookups.count.val := by
        have := h1.lookupsOk.live_length
        rw [hlv1, List.length_eraseIdx_of_lt hatl] at this
        omega
      obtain ⟨st', run', h', hret'⟩ := ih st1 (finishOne s (pendView p)) at' (by omega) (by omega) h1
        (by omega) (by
          rw [finishOne_now, hlv1, take_eraseIdx_self _ _ hatl]
          exact hpre)
      rw [hlv1, drop_eraseIdx_self _ _ hatl, finishOne_now] at h' hret'
      refine ⟨st', ?_, ?_, ?_⟩
      · rw [tick.Dns.advance_loop]
        simp only [hlt, decide_true, ↓reduceIte, run1, bind_ok]
        exact run'
      · rw [hdrop, List.map_cons, List.filter_cons, he]
        exact h'
      · rw [hdrop, List.map_cons, List.filter_cons, he]
        exact hret'
    | false =>
      have hrun := hF he
      obtain ⟨at1, hadd, hv⟩ := add_one_ok at' (by scalar_tac)
      obtain ⟨st', run', h', hret'⟩ := ih st s at1 (by omega) (by omega) h bound (by
        intro q hq
        rw [hv, List.take_add_one, List.getElem?_eq_getElem hatl, hpget] at hq
        rcases List.mem_append.mp hq with hq | hq
        · exact hpre q hq
        · simp only [Option.toList_some, List.mem_singleton] at hq
          rw [hq]; exact he)
      rw [hv] at h' hret'
      refine ⟨st', ?_, ?_, ?_⟩
      · rw [tick.Dns.advance_loop]
        simp only [hlt, decide_true, ↓reduceIte, hrun, bind_ok, Bool.false_eq_true, hadd]
        exact run'
      · rw [hdrop, List.map_cons, List.filter_cons, he]
        exact h'
      · rw [hdrop, List.map_cons, List.filter_cons, he]
        exact hret'

theorem foldl_finishOne_now (ps : List DnsEngine.Pending) (s : DnsEngine.State) :
    (ps.foldl finishOne s).now = s.now := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => rw [List.foldl_cons, ih, finishOne_now]

/-- Dropping opens keeps the retained credit within what it was. -/
theorem retained_opening_filter (x : DnsEngine.State) (q : Dns.Endpoint × Dns.Endpoint × Nat → Bool) :
    DnsEngine.retainedCredits { x with opening := x.opening.filter q } ≤ DnsEngine.retainedCredits x := by
  unfold DnsEngine.retainedCredits
  have := List.length_filter_le q x.opening
  simp only
  omega

theorem expired_test (now : U64) (row : Open) :
    table.Expired.Insts.Fictionet_engine_dnsTableTestOpen.test now row =
      ok (decide (row.deadline.val ≤ now.val)) := by
  simp only [table.Expired.Insts.Fictionet_engine_dnsTableTestOpen.test]
  congr 1

/-- `tick::Dns::advance`: the clock moves on by `elapsed`, every expired
lookup finishes in list order, the opens past their deadline go, and the
held questions past theirs expire (`expire_asked_spec`), as
the spec's `advance` says. The clock stays below `CLOCK_LIMIT`
(`hclock`): it is the driver's, a trusted input. -/
theorem advance_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (bound : DnsEngine.retainedCredits s ≤ cfg.maxRetained) (elapsed : U64)
    (hclock : st.now.val + elapsed.val < clockLimit) :
    ∃ st', tick.Dns.advance st elapsed = ok st' ∧
      Rel cfg st' (DnsEngine.advance cfg s elapsed.val) ∧
      DnsEngine.retainedCredits (DnsEngine.advance cfg s elapsed.val) ≤ cfg.maxRetained := by
  obtain ⟨i, hi, hiv⟩ := u64_add st.now elapsed (by unfold clockLimit at hclock; scalar_tac)
  let timed : DnsEngine.State := { s with now := s.now + elapsed.val }
  have h0 : Rel cfg { st with now := i } timed :=
    { h with
      clock := by rw [hiv]; exact hclock
      now := by show s.now + elapsed.val = i.val; rw [hiv, h.now] }
  have bound0 : DnsEngine.retainedCredits timed ≤ cfg.maxRetained := bound
  obtain ⟨st', run, h', hret'⟩ := advance_loop_spec _ { st with now := i } timed 0#usize rfl
    (by simp) h0 bound0 (by simp)
  -- `F` is the state after the expired lookups finish.
  let F := (((live st.lookups).map pendView).filter (expired timed.now)).foldl finishOne timed
  replace h' : Rel cfg st' F := h'
  replace hret' : DnsEngine.retainedCredits F ≤ cfg.maxRetained := hret'
  have hmap : (live st.lookups).map pendView = timed.lookups := by
    rw [h.lookups]
  have hFnow : F.now = s.now + elapsed.val := foldl_finishOne_now _ _
  have hst'now : st'.now.val = s.now + elapsed.val := by rw [← h'.now, hFnow]
  obtain ⟨k, rows', runr, hk, hkt⟩ := remove_spec Open.Insts.CoreMarkerCopy
    table.Expired.Insts.Fictionet_engine_dnsTableTestOpen st'.now
    (fun row => decide (row.deadline.val ≤ st'.now.val)) (expired_test st'.now) st'.opening
    st'.opening_count h'.openingCount
  -- `O` is the state after the opens past their deadline go.
  let O : DnsEngine.State := { F with opening := F.opening.filter fun (_, _, deadline) => F.now < deadline }
  have hadv : DnsEngine.advance cfg s elapsed.val = DnsEngine.expireAsked cfg O := by
    unfold DnsEngine.advance
    have hG : F = (timed.lookups.filter fun p => decide (p.request.deadline ≤ timed.now) ||
        p.remaining == 0).foldl (fun acc p => DnsEngine.finish acc p (.failed
          (if p.request.deadline ≤ acc.now then .timeout else .exhausted))) timed := by
      show (((live st.lookups).map pendView).filter _).foldl _ _ = _
      rw [hmap]
      rfl
    dsimp only
    rw [← hG]
  have hO : Rel cfg { st' with opening_count := k, opening := rows' } O := by
    refine { h' with
      openingCount := hk.trans h'.openingCount
      opening := ?_ }
    show F.opening.filter _ = (rows'.val.take k.val).map openView
    rw [hkt, h'.opening, List.filter_map]
    congr 1
    apply List.filter_congr
    intro row _
    simp only [Function.comp, openView, hFnow, ← hst'now]
    by_cases e : row.deadline.val ≤ st'.now.val
    · simp [e]
    · simp [e]; omega
  obtain ⟨st'', rune, he, hrete⟩ := expire_asked_spec hO ((retained_opening_filter _ _).trans hret')
  refine ⟨st'', ?_, by rw [hadv]; exact he, by rw [hadv]; exact hrete⟩
  simp only [tick.Dns.advance, hi, bind_ok, run, parts]
  simp [runr]
  exact rune

end DnsEngineRust

#print axioms DnsEngineRust.finish_spec
#print axioms DnsEngineRust.expire_spec
#print axioms DnsEngineRust.advance_spec
