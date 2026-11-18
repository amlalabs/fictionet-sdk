import DnsEngineRust.Refines

/-! # Tick, part 1: finishing a lookup

`finish_spec`: `tick::Dns::finish` on list position `at` is the spec's
`finish` of the lookup there with a failure. The engine drops the queued
queries naming the lookup's slot; the spec drops the queued queries whose
route and ID match one of the lookup's transmissions (`clearQueries`).
They are the same queries: a queued query names a transmission of the
lookup in its slot (`QueryLive`), and no two transmissions share a route
and ID (`Rel.keys`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false

namespace DnsEngineRust

variable {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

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

/-! ## The finished lookup's queries -/

/-- The engine's test for a lookup's queued query (`QueryFor`). -/
def queryFor (slot : U16) : Output → Bool
  | .Query _ _ x _ => decide (x = slot)
  | _ => false

theorem queryFor_test (slot : U16) (o : Output) :
    table.QueryFor.Insts.Fictionet_engine_dnsTableTestOutput.test slot o = ok (queryFor slot o) := by
  cases o <;> rfl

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

/-- On the queued outputs, the engine's test and `clearQueries` agree for
the lookup at list position `at`. -/
theorem keep_iff {st : Dns L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (at' : Nat) (hat : at' < st.lookups.count.val) {slot : U16}
    (hslot : (liveSlots st.lookups)[at']? = some slot) {p : Pending S A}
    (hp : st.lookups.rows.val[slot.val]? = some p) (o : Output) (ho : QueryLive st.lookups o) :
    keepQuery (pendView p) (outView st.lookups.rows o) = !queryFor slot o := by
  cases o with
  | Query r id x opt =>
    obtain ⟨hx, p', hp', hk⟩ := ho
    simp only [outView]
    rw [keepQuery_query _ (routeView r) (fin16 id) _ ⟨rfl, rfl⟩]
    simp only [queryFor]
    by_cases hxs : x = slot
    · subst hxs
      rw [hp] at hp'
      cases hp'
      simp [hk]
    · simp only [hxs, decide_false, Bool.not_false, Bool.not_eq_eq_eq_not, Bool.not_true,
        decide_eq_false_iff_not]
      intro hin
      -- `x` is at some other list position `j`; its lookup and the one at
      -- `at'` are different entries of `s.lookups`.
      have hl := h.lookupsOk
      obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx
      have hjat : j ≠ at' := by
        intro e; subst e
        rw [List.getElem?_eq_getElem hj, hjx] at hslot
        exact hxs (Option.some.inj hslot)
      have hlen : (live st.lookups).length = (liveSlots st.lookups).length := by
        rw [hl.live_length, hl.liveSlots_length]
      have hj' : j < (live st.lookups).length := by rw [hlen]; exact hj
      have hat' : at' < (live st.lookups).length := by rw [hl.live_length]; exact hat
      have hlj : (live st.lookups)[j] = p' := by
        have := live_getElem? hl j
        rw [List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hj, hjx] at this
        simpa [hp'] using this
      have hlat : (live st.lookups)[at'] = p := by
        have := live_getElem? hl at'
        rw [List.getElem?_eq_getElem hat', hslot] at this
        simpa [hp] using this
      have hkeys := h.keys
      rw [h.lookups, attemptKeys, List.flatMap_map] at hkeys
      have hdis := flatMap_disjoint (fun q => (pendView q).attempts.map attemptKey) (live st.lookups)
        j at' hj' hat' hjat hkeys
      rw [hlj, hlat] at hdis
      exact hdis _ hk hin
  | Connect l r => rfl
  | Close k => rfl
  | Failed hd w => rfl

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

theorem finish_eq (s : DnsEngine.State) (p : DnsEngine.Pending) (r : DnsEngine.Result) :
    DnsEngine.finish s p r = DnsEngine.enqueue (released s p) (.result p.request.handle r) := rfl

/-- `tick::Dns::finish`: the lookup at list position `at` ends with
`why`. Its queued queries leave the queue, its row and credits are
released, and its result is queued, as the spec's `finish` says. -/
theorem finish_spec {st : Dns L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (bound : DnsEngine.retainedCredits s ≤ cfg.maxRetained)
    (at' : Usize) (hat : at'.val < st.lookups.count.val) (why : Failure) :
    ∃ p st', (live st.lookups)[at'.val]? = some p ∧ tick.Dns.finish st at' why = ok st' ∧
      Rel cfg st' (DnsEngine.finish s (pendView p) (.failed (failureView why))) ∧
      live st'.lookups = (live st.lookups).eraseIdx at'.val := by
  have hl := h.lookupsOk
  obtain ⟨xs, hx, hs, hlive⟩ := h.output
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
  -- the slot as the query tag
  have hcast : UScalar.cast .U16 i = o := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, ← hov]
    apply Nat.mod_eq_of_lt
    have : o.val < 2 ^ 16 := by scalar_tac
    simpa using this
  obtain ⟨q', hdrop, hq'⟩ := drop_outputs_spec table.QueryFor.Insts.Fictionet_engine_dnsTableTestOutput
    o st.output (queryFor o) (queryFor_test o) xs hx
  obtain ⟨sl', hrem, hok', hrows', _, hls', hlive'⟩ :=
    remove_at_spec (Pending.Insts.CoreMarkerCopy S A) st.lookups hl at' hat
  let st1 : Dns L S A C Q P X := { st with client_credits := c', output := q', lookups := sl' }
  let s1 := released s (pendView p)
  have hkeep : ∀ y ∈ xs, keepQuery (pendView p) (outView st.lookups.rows y) = !queryFor o y :=
    fun y hy => keep_iff h at'.val hat hls hp y (hlive y hy)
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
      rows := ?_
      handles := ?_
      credits := ?_
      output := ⟨xs.filter (fun y => !queryFor o y), hq', ?_, ?_⟩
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
      rw [hs, filter_outView, hrows']
      congr 1
      exact List.filter_congr fun y hy => hkeep y hy
    · intro y hy
      have hyl := hlive y (List.mem_of_mem_filter hy)
      have hyq := (List.mem_filter.mp hy).2
      cases y with
      | Query r id x opt =>
        obtain ⟨hx', p', hp', hk⟩ := hyl
        have hxo : x ≠ o := by
          intro e; simp [queryFor, e] at hyq
        refine ⟨?_, p', by rw [hrows']; exact hp', hk⟩
        rw [hls', List.mem_eraseIdx_iff_getElem?]
        obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx'
        refine ⟨j, ?_, by rw [List.getElem?_eq_getElem hj, hjx]⟩
        intro e
        subst e
        rw [List.getElem?_eq_getElem hj, hjx] at hls
        exact hxo (Option.some.inj hls)
      | _ => trivial
    · exact h.keys.sublist (attemptKeys_filter _ _)
  have hroom : DnsEngine.retainedCredits s1 < cfg.maxRetained := by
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
      DnsEngine.clientCredits s1.lookups < cfg.maxRetained
    have : 0 < c.val := by rw [hcv]; omega
    omega
  obtain ⟨q'', henq, hrel⟩ := enqueue_spec h1 (.Failed p.request.handle why) trivial
    (output_room h1 hroom)
  refine ⟨p, { st1 with output := q'' }, hpl, ?_, ?_, hlive'⟩
  · simp only [tick.Dns.finish, hslot, bind_ok, hiL', ↓reduceIte, index_ok _ _ hiL, lift, hm, hc,
      hcast, hdrop, hrem, hsub]
    simp only [show (st.lookups.rows.val[i.val]'hiR) = p from rfl, hm, hc, hsub, bind_ok]
    exact henq
  · rw [finish_eq]
    exact hrel

end DnsEngineRust

#print axioms DnsEngineRust.finish_spec
