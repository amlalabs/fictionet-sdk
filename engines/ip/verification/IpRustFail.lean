import IpRustAdvise

/-! # The writes of a gateway failure

`gateway_failed` (`src/engine.rs`) first counts the routes through the
failed gateway and their change notices (`routes_through`), then takes the
gateway's old marks out of the failed table (`unfail`), adds one, and moves
every route through it to the replacement (`reroute`, `move_route`), which
queues a `RouteChanged` notice per moved route and voids the pending probes
of its paths (`clear_probes`). Under `Rel` these are the spec's
`Machine.failedOver` pieces (`IpReroute.lean`): the moved entries are those
`moves` selects, each notice costs what `rerouted_cost` charges, the failed
list becomes `failed.filter (· != (v, g)) ++ [(v, g)]`, and the Path MTU
table is `voided`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

set_option linter.unusedSimpArgs false

namespace IpRust

/-! ## Rows: push and remove -/

/-- Pushing onto a table with room appends. -/
theorem rows_push_spec {T : Type} {N : Usize} {r : types.Rows T N} {xs : List T}
    (h : RowsHolds r xs) (room : xs.length < N.val) (x : T) :
    ∃ r', types.Rows.push r x = ok (.Ok (), r') ∧ RowsHolds r' (xs ++ [x]) := by
  obtain ⟨hl, hn, hk⟩ := h
  have lenN : r.len.val < N.val := by omega
  have notFull : ¬ r.len ≥ N := fun e => by have := (UScalar.le_equiv _ _).mp e; omega
  have lt : r.len < N := (UScalar.lt_equiv _ _).mpr lenN
  obtain ⟨o, ho, -⟩ := index_mut_ok r.rows r.len lenN
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := r.len) (y := 1#usize) (by scalar_tac))
  unfold types.Rows.push
  simp only [notFull, lt, decide_false, decide_true, Bool.false_or, massert, ↓reduceIte, ho,
    bind_ok, update_ok _ _ _ lenN, hi]
  refine ⟨_, rfl, by simp at hiv ⊢; omega, by simp; omega, fun k hk' => ?_⟩
  simp only [Aeneas.Std.Array.set_val_eq, List.getElem?_set]
  by_cases e : r.len.val = k
  · subst e
    simp [hl, hk', room]
  · have := hk k hk'
    simp only [e, ↓reduceIte, List.length_set, this]
    by_cases lt' : k < xs.length
    · simp [List.getElem?_append_left lt']
    · have : xs.length + 1 ≤ k := by omega
      simp [List.getElem?_eq_none (by simp; omega : (xs ++ [x]).length ≤ k),
        List.getElem?_eq_none (by omega : xs.length ≤ k)]

/-- The rows the shift of `remove` holds before row `j`, at `j` and after. -/
def shifted {T : Type} (xs : List T) (at_ j k : Nat) : Option T :=
  if k < j then (xs.eraseIdx at_)[k]? else if k = j then none else xs[k]?

theorem remove_loop_spec {T : Type} {N : Usize} (xs : List T) (len : Usize)
    (hlen : len.val = xs.length) (hN : xs.length ≤ N.val) (at_ : Nat) :
    ∀ n (j : Usize) (a : Array (Option T) N), xs.length - j.val = n → at_ ≤ j.val →
      j.val < xs.length → (∀ k, k < N.val → a.val[k]? = some (shifted xs at_ j.val k)) →
      ∃ a', types.Rows.remove_loop a len j = ok a' ∧
        ∀ k, k < N.val → a'.val[k]? = some ((xs.eraseIdx at_)[k]?)
  | n, j, a, hn, hat, hj, ha => by
    rw [types.Rows.remove_loop]
    obtain ⟨j1, hj1, hj1v⟩ := ok_of_spec (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
    simp at hj1v
    simp only [hj1, bind_ok]
    by_cases more : j1 < len
    · have more' : j.val + 1 < xs.length := by have := (UScalar.lt_equiv _ _).mp more; omega
      have j1N : j1.val < N.val := by omega
      have jN : j.val < N.val := by omega
      obtain ⟨x, hx, hxv⟩ := index_mut_ok a j1 j1N
      have xv : x = xs[j.val + 1]? := by
        have := ha j1.val j1N
        rw [hxv] at this
        simp only [Option.some.injEq] at this
        rw [this, shifted, hj1v]
        simp
      have jlt : j < N := (UScalar.lt_equiv _ _).mpr jN
      obtain ⟨y, hy, -⟩ := index_mut_ok (Aeneas.Std.Array.set a j1 none) j
        (by simpa using jN)
      have next : ∀ k, k < N.val →
          (Aeneas.Std.Array.set (Aeneas.Std.Array.set (Aeneas.Std.Array.set a j1 none) j y) j
            x).val[k]? = some (shifted xs at_ j1.val k) := by
        intro k hk
        simp only [Aeneas.Std.Array.set_val_eq, List.getElem?_set, List.length_set]
        have hk' : k < a.val.length := by simpa using hk
        by_cases e1 : j.val = k
        · subst e1
          simp only [hk', and_self, ↓reduceIte, shifted, hj1v]
          rw [List.getElem?_eraseIdx]
          simp [xv, Nat.not_lt.mpr hat]
        · by_cases e2 : j1.val = k
          · subst e2
            simp [hk, hk', e1, shifted]
          · have := ha k hk
            have e2' : ¬ j.val + 1 = k := by rw [← hj1v]; exact e2
            simp only [e1, e2, e2', false_and, ↓reduceIte, this, Option.some.injEq, shifted, hj1v]
            by_cases lt : k < j.val
            · simp [lt, show k < j.val + 1 by omega]
            · have ne : ¬ k = j.val := fun h => e1 h.symm
              have ne' : ¬ k < j.val + 1 := by omega
              have ne'' : ¬ k = j.val + 1 := fun h => e2 (by rw [hj1v]; exact h.symm)
              simp [lt, ne, ne', ne'']
      obtain ⟨a', run, ha'⟩ := remove_loop_spec xs len hlen hN at_ (n - 1) j1 _ (by omega)
        (by omega) (by rw [hj1v]; exact more') next
      refine ⟨a', ?_, ha'⟩
      simp [more, hx, core.option.Option.take, jlt, massert, hy, update_ok _ _ _ jN, run]
    · have last : xs.length ≤ j.val + 1 := by
        have : ¬ len.val > j1.val := fun e => more ((UScalar.lt_equiv _ _).mpr e)
        omega
      simp only [more, ↓reduceIte]
      refine ⟨a, rfl, fun k hk => ?_⟩
      rw [ha k hk, shifted]
      by_cases lt : k < j.val
      · simp [lt]
      · by_cases e : k = j.val
        · have past : (xs.eraseIdx at_).length ≤ k := by
            rw [List.length_eraseIdx_of_lt (by omega)]; omega
          rw [e] at past ⊢
          simp [List.getElem?_eq_none past]
        · have : xs.length ≤ k := by omega
          simp [lt, e, List.getElem?_eq_none this,
            List.getElem?_eq_none (by rw [List.length_eraseIdx_of_lt (by omega)]; omega :
              (xs.eraseIdx at_).length ≤ k)]
  termination_by n => n
  decreasing_by omega

/-- Removing a row inside the table takes it out and shifts the rest down. -/
theorem rows_remove_spec {T : Type} {N : Usize} {r : types.Rows T N} {xs : List T}
    (h : RowsHolds r xs) (i : Usize) (hi : i.val < xs.length) :
    ∃ r', types.Rows.remove r i = ok (some xs[i.val], r') ∧ RowsHolds r' (xs.eraseIdx i.val) := by
  obtain ⟨hl, hn, hk⟩ := h
  have iN : i.val < N.val := by omega
  have past : ¬ i ≥ r.len := fun e => by have := (UScalar.le_equiv _ _).mp e; omega
  have inN : ¬ r.len > N := fun e => by have := (UScalar.lt_equiv _ _).mp e; omega
  obtain ⟨x, hx, hxv⟩ := index_mut_ok r.rows i iN
  have xv : x = some xs[i.val] := by
    have := hk i.val iN
    rw [hxv, List.getElem?_eq_getElem hi] at this
    simpa using this
  have start : ∀ k, k < N.val →
      (Aeneas.Std.Array.set r.rows i none).val[k]? = some (shifted xs i.val i.val k) := by
    intro k hk'
    simp only [Aeneas.Std.Array.set_val_eq, List.getElem?_set, shifted]
    have hk'' : k < r.rows.val.length := by simpa using hk'
    by_cases e : i.val = k
    · subst e; simp [hk', hk'']
    · rw [hk k hk']
      by_cases lt : k < i.val
      · simp [e, lt, List.getElem?_eraseIdx]
      · have : ¬ k = i.val := fun h => e h.symm
        simp [e, lt, this]
  obtain ⟨a', run, ha'⟩ := remove_loop_spec xs r.len hl hn i.val _ i _ rfl (le_refl _) hi start
  obtain ⟨l1, hl1, hl1v⟩ := ok_of_spec (Usize.sub_spec (x := r.len) (y := 1#usize) (by
    have : (1#usize).val = 1 := by simp
    rw [this]; omega))
  unfold types.Rows.remove
  refine ⟨{ rows := a', len := l1 }, ?_, ?_, ?_, ha'⟩
  · simp [past, inN, hx, core.option.Option.take, xv, run, hl1]
  · simp at hl1v ⊢
    rw [List.length_eraseIdx_of_lt hi]
    omega
  · rw [List.length_eraseIdx_of_lt hi]; omega

section Fail

variable {B : Type} (bytes : B → List U8)

/-- `route_at` reads a row of the route cache. -/
theorem route_at_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (self : engine.Ip B Q S F H) {ys : List engine.Route} (h : RowsHolds self.routes ys)
    (j : Usize) (hj : j.val < ys.length) : engine.Ip.route_at inst self j = ok (true, ys[j.val]) := by
  unfold engine.Ip.route_at
  rw [rows_get_spec h j, List.getElem?_eq_getElem hj]
  simp [engine.copy_route]

/-! ## The routes through a gateway -/

/-- An engine route whose gateway is `g` (by `same`). -/
def through (g : fictionet_core.net.header.Address) (r : engine.Route) : Bool := sameAs g r.gateway

/-- What a moved route's change notice charges: one row, the destination
and the gateway. -/
def noticeCharge (r : engine.Route) : Nat := 1 + (addr r.destination).length + (addr r.gateway).length

theorem routes_through_loop_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) {xs : List engine.Route} (h : RowsHolds s.routes xs)
    (g : fictionet_core.net.header.Address) :
    ∀ k (moved octets : U64) (i : Usize), xs.length - i.val = k → i.val ≤ xs.length →
      moved.val + ((xs.drop i.val).filter (through g)).length < 2 ^ 64 →
      octets.val + (((xs.drop i.val).filter (through g)).map noticeCharge).sum < 2 ^ 64 →
      ∃ a b, engine.Ip.routes_through_loop inst s g moved octets i = ok (a, b) ∧
        a.val = moved.val + ((xs.drop i.val).filter (through g)).length ∧
        b.val = octets.val + (((xs.drop i.val).filter (through g)).map noticeCharge).sum
  | k, moved, octets, i, hk, hi, hb1, hb2 => by
    rw [engine.Ip.routes_through_loop]
    have hl := h.1
    by_cases lt : i < s.routes.len
    · have lt' : i.val < xs.length := by have := (UScalar.lt_equiv _ _).mp lt; omega
      have drop : xs.drop i.val = xs[i.val] :: xs.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons lt']
      rw [drop] at hb1 hb2 ⊢
      obtain ⟨i2, hi2, hv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      simp at hv
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte, route_at_spec inst s h i lt',
        same_spec]
      by_cases hit : through g xs[i.val] = true
      · have hit' : (isV6 xs[i.val].gateway == isV6 g && addr xs[i.val].gateway == addr g) =
            true := hit
        simp only [List.filter_cons, hit, ↓reduceIte, List.length_cons, List.map_cons,
          List.sum_cons] at hb1 hb2 ⊢
        obtain ⟨d, hd, hdv⟩ := octets_addr xs[i.val].destination
        obtain ⟨w, hw, hwv⟩ := octets_addr xs[i.val].gateway
        have dl := length_addr xs[i.val].destination
        have wl := length_addr xs[i.val].gateway
        have d33 : d.val ≤ 16 := by rw [hdv, dl]; split <;> simp
        have w33 : w.val ≤ 16 := by rw [hwv, wl]; split <;> simp
        obtain ⟨m1, hm1, hm1v⟩ := ok_of_spec (UScalar.add_spec (x := moved) (y := 1#u64)
          (by scalar_tac))
        obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (UScalar.add_spec (x := 1#u64) (y := d)
          (by scalar_tac))
        obtain ⟨c2, hc2, hc2v⟩ := ok_of_spec (UScalar.add_spec (x := c1) (y := w)
          (by simp at hc1v; scalar_tac))
        have charge : c2.val = noticeCharge xs[i.val] := by
          simp at hc1v hc2v; simp only [noticeCharge, ← hdv, ← hwv]; omega
        obtain ⟨o1, ho1, ho1v⟩ := ok_of_spec (UScalar.add_spec (x := octets) (y := c2)
          (by rw [charge]; scalar_tac))
        simp at hm1v ho1v
        obtain ⟨a, b, run, ha, hb⟩ := routes_through_loop_spec inst s h g (k - 1) m1 o1 i2
          (by omega) (by omega) (by rw [hv, hm1v]; omega) (by rw [hv, ho1v, charge]; omega)
        refine ⟨a, b, ?_, by rw [ha, hm1v, hv]; omega, by rw [hb, ho1v, hv, charge]; omega⟩
        have hp : isV6 xs[i.val].gateway = isV6 g ∧ addr xs[i.val].gateway = addr g := by
          simpa using hit'
        simp [hp, hm1, hd, hc1, hw, hc2, ho1, hi2, run]
      · have hit' : (isV6 xs[i.val].gateway == isV6 g && addr xs[i.val].gateway == addr g) =
            false := by simpa [through, sameAs] using hit
        simp only [List.filter_cons, hit, Bool.false_eq_true, ↓reduceIte] at hb1 hb2 ⊢
        obtain ⟨a, b, run, ha, hb⟩ := routes_through_loop_spec inst s h g (k - 1) moved octets
          i2 (by omega) (by omega) (by rw [hv]; omega) (by rw [hv]; omega)
        refine ⟨a, b, ?_, by rw [ha, hv], by rw [hb, hv]⟩
        have hp : ¬ (isV6 xs[i.val].gateway = isV6 g ∧ addr xs[i.val].gateway = addr g) := by
          simpa using hit'
        simp [hp, hi2, run]
    · have ge : xs.length ≤ i.val := by
        have : ¬ s.routes.len.val > i.val := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        omega
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte, List.drop_eq_nil_of_le ge,
        List.filter_nil, List.length_nil, Nat.add_zero, List.map_nil, List.sum_nil]
      exact ⟨moved, octets, rfl, rfl, rfl⟩
  termination_by k => k
  decreasing_by all_goals omega

/-- A route of the cache is through `g` by `same` exactly when, as the
spec's entry, it is of `g`'s family and its gateway is `g`'s octets
(`Rel.routeFamily`). -/
theorem through_route {Q S F H : Usize} {s : engine.Ip B Q S F H} {m : IpSpec.Machine}
    (rel : Rel bytes s m) {xs : List engine.Route} (hm : m.routes = xs.map route)
    (g : fictionet_core.net.header.Address) (r : engine.Route) (mem : r ∈ xs) :
    through g r = ((route r).ipv6 == isV6 g && (route r).gateway == addr g) := by
  have fam := rel.routeFamily (route r) (by rw [hm]; exact List.mem_map_of_mem mem)
  have gl := length_addr r.gateway
  simp only [route] at fam ⊢
  have v : isV6 r.gateway = isV6 r.destination := by
    rw [gl] at fam
    cases h1 : isV6 r.gateway <;> cases h2 : isV6 r.destination <;> simp_all
  simp [through, sameAs, v]

/-- Under `Rel`, `routes_through` counts the entries of `g`'s family whose
gateway is `g`, and the storage of the change notices they would queue if
they moved to a default as long as `g`. -/
theorem routes_through_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (g : fictionet_core.net.header.Address) :
    ∃ a b, engine.Ip.routes_through inst s g = ok (a, b) ∧
      a.val = (m.routes.filter (fun r => r.ipv6 == isV6 g && r.gateway == addr g)).length ∧
      b.val = IpSpec.storageList (fun r => r.destination.length + (addr g).length)
        (m.routes.filter (fun r => r.ipv6 == isV6 g && r.gateway == addr g)) := by
  obtain ⟨xs, h, hm⟩ := rel.routes
  have z : (0#usize).val = 0 := by simp
  have z64 : (0#u64).val = 0 := by simp
  -- The filter, on the engine's rows and on the spec's entries.
  have flt : (xs.filter (through g)).map route =
      m.routes.filter (fun r => r.ipv6 == isV6 g && r.gateway == addr g) := by
    rw [hm, List.filter_map]
    congr 1
    apply List.filter_congr
    intro r mem
    simp only [Function.comp_apply]
    exact through_route bytes rel hm g r mem
  -- Every moved entry's gateway is `g`'s octets.
  have charges : ((xs.filter (through g)).map noticeCharge).sum =
      IpSpec.storageList (fun r => r.destination.length + (addr g).length)
        (m.routes.filter (fun r => r.ipv6 == isV6 g && r.gateway == addr g)) := by
    rw [← flt]
    simp only [IpSpec.storageList, Admission.charge, List.map_map]
    congr 1
    apply List.map_congr_left
    intro r mem
    have hit := (List.mem_filter.mp mem).2
    have := (sameAs_iff g r.gateway).mp hit
    simp [noticeCharge, route, this, Nat.add_assoc]
  -- The bound: the notices cost no more than the moved entries are charged.
  have le : ((xs.filter (through g)).map noticeCharge).sum ≤ m.storage := by
    have sub : ((xs.filter (through g)).map noticeCharge).sum ≤ (xs.map noticeCharge).sum := by
      have := List.Sublist.map noticeCharge (List.filter_sublist (p := through g) (l := xs))
      exact this.sum_le_sum (fun _ _ => Nat.zero_le _)
    have all : (xs.map noticeCharge).sum =
        IpSpec.storageList (fun r => r.destination.length + r.gateway.length) m.routes := by
      rw [hm]
      simp only [IpSpec.storageList, Admission.charge, List.map_map]
      congr 1
      apply List.map_congr_left
      intro r _
      simp [noticeCharge, route, Nat.add_assoc]
    have part : IpSpec.storageList (fun r => r.destination.length + r.gateway.length) m.routes ≤
        m.storage := by
      unfold IpSpec.Machine.storage; omega
    omega
  have cnt : (xs.filter (through g)).length ≤ ((xs.filter (through g)).map noticeCharge).sum := by
    have : ∀ ys : List engine.Route, ys.length ≤ (ys.map noticeCharge).sum := by
      intro ys
      induction ys with
      | nil => simp
      | cons y ys ih => simp only [List.length_cons, List.map_cons, List.sum_cons, noticeCharge]; omega
    exact this _
  have st := rel.storage
  have below : s.storage.val < 2 ^ 64 := s.storage.hBounds
  obtain ⟨a, b, run, ha, hb⟩ := routes_through_loop_spec inst s h g _ 0#u64 0#u64 0#usize rfl
    (by simp) (by rw [z, z64, List.drop_zero]; omega) (by rw [z, z64, List.drop_zero]; omega)
  refine ⟨a, b, run, ?_, ?_⟩
  · rw [ha, z, z64, List.drop_zero, Nat.zero_add, ← flt, List.length_map]
  · rw [hb, z, z64, List.drop_zero, Nat.zero_add, charges]

/-! ## Taking a gateway's marks out (`unfail`) -/

/-- The fields of a state in declaration order: what the loops that take the
whole state return. -/
def fieldsOf {Q S F H : Usize} (s : engine.Ip B Q S F H) :
    U64 × U64 × U8 × U8 × fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20 ×
      U64 × U64 × fictionet_core.queue.Queue engine.Pending Q ×
      fictionet_core.queue.Queue (engine.Output B) Q ×
      fictionet_core.queue.Queue (engine.Frame B) Q × fictionet_core.deque.Deque (engine.IcmpOutgoing B) Q ×
      types.Links (engine.Delivery B) Q × types.Chain × Array U64 Q × Array U64 Q × U64 × U64 ×
      Array (Option (engine.Delivery B)) Q ×
      types.Links (engine.Reassembly B) S × types.Chain × types.Links (engine.Fragment B) F ×
      fictionet_core.deque.Deque engine.Recent H × engine.IdStamps H × fictionet_core.deque.Deque (engine.Sent B) H × types.Rows engine.PathMtu H ×
      types.Rows engine.Route H × types.Rows fictionet_core.net.header.Address H × config.Config :=
  (s.now, s.storage, s.ttl, s.hop_limit, s.ids, s.error_credit, s.error_send_credit,
    s.received, s.outputs, s.transmitted, s.icmp, s.delivered, s.delivered_chain, s.serials,
    s.charges, s.next_serial, s.handed, s.parked, s.slots, s.slot_chain, s.fragments, s.recent, s.id_stamps,
    s.sent, s.paths, s.routes, s.failed, s.config)

theorem failed_at_is_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) {xs : List fictionet_core.net.header.Address} (h : RowsHolds s.failed xs)
    (i : Usize) (hi : i.val < xs.length) (g : fictionet_core.net.header.Address) :
    engine.Ip.failed_at_is inst s i g = ok (sameAs g xs[i.val]) := by
  unfold engine.Ip.failed_at_is
  rw [rows_get_spec h i, List.getElem?_eq_getElem hi]
  simp only [same_spec, bind_ok]
  rfl

set_option maxHeartbeats 1000000 in
theorem unfail_loop_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (g : fictionet_core.net.header.Address) :
    ∀ n (self : engine.Ip B Q S F H) (i : Usize) (pre rest : List fictionet_core.net.header.Address),
      rest.length = n → RowsHolds self.failed (pre ++ rest) → pre.length = i.val →
      (1 + (addr g).length) * (rest.filter (sameAs g)).length ≤ self.storage.val →
      ∃ r' st, engine.Ip.unfail_loop inst self g i =
          ok (fieldsOf { self with failed := r', storage := st }) ∧
        RowsHolds r' (pre ++ rest.filter (fun a => !sameAs g a)) ∧
        st.val = self.storage.val - (1 + (addr g).length) * (rest.filter (sameAs g)).length
  | n, self, i, pre, rest, hn, h, hp, hs => by
    rw [engine.Ip.unfail_loop]
    have hl := h.1
    simp only [List.length_append] at hl
    by_cases lt : i < self.failed.len
    · have lt' : i.val < (pre ++ rest).length := by
        have := (UScalar.lt_equiv _ _).mp lt; simp; omega
      obtain ⟨x, rest', rfl⟩ : ∃ x rest', rest = x :: rest' := by
        cases rest with
        | nil => simp at lt'; omega
        | cons x rest' => exact ⟨x, rest', rfl⟩
      have at_ : (pre ++ x :: rest')[i.val]'lt' = x := by
        rw [List.getElem_append_right (by omega)]; simp [hp]
      have fa := failed_at_is_spec inst self h i lt' g
      rw [at_] at fa
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte, fa]
      by_cases hit : sameAs g x = true
      · obtain ⟨r1, hr1, h1⟩ := rows_remove_spec h i lt'
        have erase : (pre ++ x :: rest').eraseIdx i.val = pre ++ rest' := by
          rw [← hp, List.eraseIdx_append_of_length_le (le_refl _)]; simp
        rw [erase] at h1
        obtain ⟨o, ho, hov⟩ := octets_addr g
        obtain ⟨c, hc, hcv⟩ := ok_of_spec (UScalar.add_spec (x := 1#u64) (y := o) (by
          have := length_addr g; rw [hov, this]; split <;> scalar_tac))
        simp at hcv
        have cnt : (( x :: rest').filter (sameAs g)).length = (rest'.filter (sameAs g)).length + 1 := by
          simp [List.filter_cons, hit]
        rw [cnt] at hs
        have dist : (1 + (addr g).length) * ((List.filter (sameAs g) rest').length + 1) =
            (1 + (addr g).length) * (List.filter (sameAs g) rest').length +
              (1 + (addr g).length) := by ring
        obtain ⟨v, hv, hvv⟩ := release_spec inst { self with failed := r1 } c (by
          show c.val ≤ self.storage.val
          rw [hcv, hov]; omega)
        have hvv' : v.val = self.storage.val - c.val := hvv
        obtain ⟨r', st, run, holds, stv⟩ := unfail_loop_spec inst g rest'.length
          { { self with failed := r1 } with storage := v } i pre rest' rfl h1 hp (by
            show _ ≤ v.val
            rw [hvv', hcv, hov]
            omega)
        have collapse : ({ { { self with failed := r1 } with storage := v } with
            failed := r', storage := st } : engine.Ip B Q S F H) =
            { self with failed := r', storage := st } := rfl
        rw [collapse] at run
        refine ⟨r', st, ?_, ?_, ?_⟩
        · simp [hit, hr1, ho, hc, hv, run]
        · simpa [List.filter_cons, hit] using holds
        · rw [stv, cnt]
          dsimp only
          rw [hvv', hcv, hov]
          omega
      · have hf : sameAs g x = false := by simpa using hit
        obtain ⟨i2, hi2, hv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        simp at hv
        have cnt : (( x :: rest').filter (sameAs g)).length = (rest'.filter (sameAs g)).length := by
          simp [List.filter_cons, hf]
        obtain ⟨r', st, run, holds, stv⟩ := unfail_loop_spec inst g rest'.length self i2
          (pre ++ [x]) rest' rfl (by simpa using h) (by simp [hp, hv]) (by rw [← cnt]; exact hs)
        refine ⟨r', st, ?_, ?_, by rw [stv, cnt]⟩
        · simp [hf, hi2, run]
        · simpa [List.filter_cons, hf] using holds
    · have none_ : rest = [] := by
        have : ¬ self.failed.len.val > i.val := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        apply List.eq_nil_of_length_eq_zero
        omega
      subst none_
      refine ⟨self.failed, self.storage, ?_, by simpa using h, by simp⟩
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte]
      rfl
  termination_by n => n
  decreasing_by all_goals (simp_all; try omega)

/-- `unfail` takes every mark on `g` out of the failed table and releases
their storage. -/
theorem unfail_rows {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) {xs : List fictionet_core.net.header.Address} (h : RowsHolds s.failed xs)
    (g : fictionet_core.net.header.Address) (room : (1 + (addr g).length) * (xs.filter (sameAs g)).length ≤
      s.storage.val) :
    ∃ r' st, engine.Ip.unfail inst s g = ok { s with failed := r', storage := st } ∧
      RowsHolds r' (xs.filter (fun a => !sameAs g a)) ∧
      st.val = s.storage.val - (1 + (addr g).length) * (xs.filter (sameAs g)).length := by
  obtain ⟨r', st, run, holds, stv⟩ := unfail_loop_spec inst g xs.length s 0#usize [] xs rfl
    (by simpa using h) (by simp) room
  refine ⟨r', st, ?_, by simpa using holds, stv⟩
  unfold engine.Ip.unfail
  rw [run]
  simp [fieldsOf]

/-- Under `Rel` a gateway's failed mark is the pair of its family and its
octets, so the engine's `same` test is the spec's pair test. -/
theorem sameAs_pair (g a : fictionet_core.net.header.Address) :
    sameAs g a = ((isV6 a, addr a) == (isV6 g, addr g)) := by
  rw [Bool.eq_iff_iff]
  simp [sameAs]

/-- The storage of the failed list splits into the marks of one pair and the
rest. -/
theorem storage_failed_split (p : Bool × List UInt8) (fs : List (Bool × List UInt8)) :
    IpSpec.storageList (fun e => e.2.length) fs =
      IpSpec.storageList (fun e => e.2.length) (fs.filter (· != p)) +
        IpSpec.storageList (fun e => e.2.length) (fs.filter (· == p)) := by
  induction fs with
  | nil => simp [IpSpec.storageList_nil]
  | cons x xs ih =>
    by_cases e : x = p
    · subst e
      simp only [List.filter_cons, bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true,
        ↓reduceIte, IpSpec.storageList_cons, ih]
      omega
    · have ne : (x != p) = true := by simpa using e
      have ne' : (x == p) = false := by simpa using e
      simp only [List.filter_cons, ne, ne', Bool.false_eq_true, ↓reduceIte,
        IpSpec.storageList_cons, ih]
      omega

/-- Under `Rel`, `unfail` is the spec's filter of `g`'s pair out of the
failed list, with the storage of the marks released. -/
theorem unfail_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (g : fictionet_core.net.header.Address) :
    ∃ r' st, engine.Ip.unfail inst s g = ok { s with failed := r', storage := st } ∧
      (∃ ys, RowsHolds r' ys ∧
        m.failed.filter (· != (isV6 g, addr g)) = ys.map (fun a => (isV6 a, addr a))) ∧
      st.val + IpSpec.storageList (fun e => e.2.length)
        (m.failed.filter (· == (isV6 g, addr g))) = s.storage.val := by
  obtain ⟨xs, h, hm⟩ := rel.failed
  -- The marks of `g`, on both sides.
  have marks : IpSpec.storageList (fun e => e.2.length) (m.failed.filter (· == (isV6 g, addr g))) =
      (1 + (addr g).length) * (xs.filter (sameAs g)).length := by
    rw [hm, List.filter_map]
    have : ((fun e => e == (isV6 g, addr g)) ∘ fun a : fictionet_core.net.header.Address => (isV6 a, addr a)) =
        sameAs g := by
      funext a; simp [sameAs_pair]
    rw [this]
    have each : ∀ ys : List fictionet_core.net.header.Address, (∀ a ∈ ys, sameAs g a = true) →
        IpSpec.storageList (fun e => e.2.length) (ys.map (fun a => (isV6 a, addr a))) =
          (1 + (addr g).length) * ys.length := by
      intro ys all
      induction ys with
      | nil => simp [IpSpec.storageList_nil]
      | cons y ys ih =>
        have hy := (sameAs_iff g y).mp (all y (by simp))
        rw [List.map_cons, IpSpec.storageList_cons, ih (fun a ha => all a (by simp [ha])), hy]
        simp only [List.length_cons]
        ring
    exact each _ (fun a ha => (List.mem_filter.mp ha).2)
  have total := storage_failed_split (isV6 g, addr g) m.failed
  have le : IpSpec.storageList (fun e => e.2.length) m.failed ≤ m.storage := by
    unfold IpSpec.Machine.storage; omega
  have st := rel.storage
  obtain ⟨r', v, run, holds, vv⟩ := unfail_rows inst s h g (by omega)
  refine ⟨r', v, run, ⟨_, holds, ?_⟩, by omega⟩
  rw [hm, List.filter_map]
  congr 1

/-- Under `Rel`, `unfail` is `Transition.advisePositive`'s change: the spec
drops `g`'s pair from the failed list, and the states stay related. -/
theorem unfail_rel {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (g : fictionet_core.net.header.Address) :
    ∃ r' st, engine.Ip.unfail inst s g = ok { s with failed := r', storage := st } ∧
      Rel bytes { s with failed := r', storage := st }
        { m with failed := m.failed.filter (· != (isV6 g, addr g)) } := by
  obtain ⟨r', st, run, ⟨ys, holds, hys⟩, stv⟩ := unfail_spec bytes inst s m rel g
  refine ⟨r', st, run, ?_⟩
  have split := storage_failed_split (isV6 g, addr g) m.failed
  have storage : ({ m with failed := m.failed.filter (· != (isV6 g, addr g)) } :
      IpSpec.Machine).storage + IpSpec.storageList (fun e => e.2.length)
        (m.failed.filter (· == (isV6 g, addr g))) = m.storage := by
    simp only [IpSpec.Machine.storage]
    omega
  have st0 := rel.storage
  have fits := rel.fits
  have len : (m.failed.filter (· != (isV6 g, addr g))).length ≤ m.failed.length :=
    List.length_filter_le _ _
  exact
    { now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit
      errorCredit := rel.errorCredit, errorSendCredit := rel.errorSendCredit
      sizes := rel.sizes, received := rel.received, transmitted := rel.transmitted
      icmp := rel.icmp, delivered := rel.delivered, slots := rel.slots, recent := rel.recent
      sent := rel.sent, paths := rel.paths, routes := rel.routes
      failed := ⟨ys, holds, hys⟩, controls := rel.controls, errors := rel.errors
      storage := by show _ = st.val; omega
      fits := ⟨le_trans (by omega) fits.1,
        fits.2.1, fits.2.2.1, fits.2.2.2.1, fits.2.2.2.2.1, fits.2.2.2.2.2.1,
        fits.2.2.2.2.2.2.1, fits.2.2.2.2.2.2.2.1, fits.2.2.2.2.2.2.2.2.1,
        le_trans len fits.2.2.2.2.2.2.2.2.2⟩
      distinct := rel.distinct, oneRoute := rel.oneRoute, onePath := rel.onePath
      pathFamily := rel.pathFamily
      routeFamily := rel.routeFamily, oneFailed := rel.oneFailed.filter _
      freshSlots := rel.freshSlots, zeroHeaders := rel.zeroHeaders, valid := rel.valid, ids := rel.ids, issued := rel.issued }

/-! ## Refusing a gateway failure -/

/-- The defaults of `g`'s family are as long as `g`: the hypothesis of the
cost lemmas (`failedOver_cost`). -/
theorem gateways_length {Q S F H : Usize} (c : config.Config) (g : fictionet_core.net.header.Address) :
    ∀ g' ∈ IpSpec.gateways (conf c Q S F H) (isV6 g), g'.length = (addr g).length := by
  intro g' mem
  rw [← gatewayList_addr c Q S F H] at mem
  obtain ⟨a, am, rfl⟩ := List.mem_map.mp mem
  rw [length_addr, length_addr, gatewayList_family c (isV6 g) a am]

/-- Which entries move when `g` fails: none when no other default is known,
else every entry of `g`'s family through `g`. -/
theorem moves_filter (cfg : IpSpec.Config) (rs : List IpSpec.Route) (v : Bool) (a : List UInt8) :
    rs.filter (IpSpec.moves cfg v a) =
      if (IpSpec.gateways cfg v).any (· != a) then rs.filter (fun r => r.ipv6 == v && r.gateway == a)
      else [] := by
  split
  · rename_i h
    apply List.filter_congr
    intro r _
    simp [IpSpec.moves, h]
  · rename_i h
    rw [List.filter_eq_nil_iff]
    intro r _
    simp [IpSpec.moves, show (IpSpec.gateways cfg v).any (· != a) = false by simpa using h]

/-- When no route choice for the failure of `g` fits, `gateway_failed`
refuses and leaves the engine as it was. Each of its three checks is a part
of `Machine.Fits` of the state the failure leaves, whatever the choice
(`failedOver_cost`): the moved routes' notices against the upper queue, the
new mark against the failed table, the mark and the notices against the
budget. -/
theorem gateway_failed_refused {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (g : fictionet_core.net.header.Address)
    (routes : List IpSpec.Route)
    (moved : IpSpec.Moved (conf s.config Q S F H) m (isV6 g) (addr g) routes)
    (full : ¬ (m.failedOver (isV6 g) (addr g) routes).Fits (conf s.config Q S F H)) :
    engine.Ip.gateway_failed inst s g = ok (false, s) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, -, -, -, c13⟩ :=
    IpSpec.failedOver_cost _ m (isV6 g) (addr g) (gateways_length s.config g) routes moved
  have mf := rel.fits
  -- Fits of the state the failure leaves, as the three quantities the
  -- engine checks.
  have voidedLen : (IpSpec.voided (conf s.config Q S F H) (isV6 g) (addr g) m.routes
      m.pathMtu).length = m.pathMtu.length := by simp [IpSpec.voided]
  have pass : (m.failedOver (isV6 g) (addr g) routes).storage ≤ s.config.state_budget.val →
      m.received.length +
          (m.routes.filter (IpSpec.moves (conf s.config Q S F H) (isV6 g) (addr g))).length ≤
        Q.val →
      (m.failed.filter (· != (isV6 g, addr g))).length + 1 ≤ H.val →
      (m.failedOver (isV6 g) (addr g) routes).Fits (conf s.config Q S F H) := by
    intro st rv fl
    obtain ⟨_, _, t, i, d, sl, rc, p, r, _⟩ := mf
    refine ⟨st, by rw [c1]; exact rv, by rw [c5]; exact t, by rw [c6]; exact i,
      by rw [c7]; exact d, by rw [c8]; exact sl, by rw [c9]; exact rc,
      by rw [c3, voidedLen]; exact p, by rw [c2]; exact r, by rw [c4, List.length_append, List.length_singleton]; exact fl⟩
  obtain ⟨xs, held, hm, -, -⟩ := rel.received
  obtain ⟨n, hn, hnv⟩ := Upper.len_spec bytes s xs held
  have rows : m.received.length ≤ Q.val := mf.2.1
  have nv : n.val = m.received.length := by rw [hnv, hm, List.length_map]
  obtain ⟨c, hc, cv, cle⟩ := marks_spec bytes inst s m rel g
  obtain ⟨fs, fheld, fm⟩ := rel.failed
  have fsLen : fs.length = m.failed.length := by rw [fm, List.length_map]
  -- The marks of `g`: 0 or 1, and their storage.
  have markStorage : IpSpec.storageList (fun e => e.2.length)
      (m.failed.filter (· == (isV6 g, addr g))) = c.val * (1 + (addr g).length) := by
    have all : ∀ e ∈ m.failed.filter (· == (isV6 g, addr g)), e = (isV6 g, addr g) := by
      intro e he; simpa using (List.mem_filter.mp he).2
    rw [cv]
    generalize m.failed.filter (· == (isV6 g, addr g)) = ys at all
    induction ys with
    | nil => simp [IpSpec.storageList_nil]
    | cons y ys ih =>
      rw [IpSpec.storageList_cons, ih (fun e he => all e (by simp [he])), all y (by simp)]
      simp only [List.length_cons]
      ring
  have markRows : (m.failed.filter (· != (isV6 g, addr g))).length + c.val = m.failed.length := by
    rw [cv]
    clear * -
    induction m.failed with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : x = (isV6 g, addr g)
      · subst h; simp [List.filter_cons, ih]; omega
      · simp [List.filter_cons, h]; omega
  have st := rel.storage
  have budget : s.storage.val ≤ s.config.state_budget.val := by
    have := mf.1; rw [st] at this; exact this
  have storageEq := c13
  rw [markStorage, st] at storageEq
  obtain ⟨o, ho, oiff, -⟩ := replacement_spec bytes inst s m rel g
  rw [moves_filter] at pass storageEq
  unfold engine.Ip.gateway_failed
  cases o with
  | none =>
    have av : (0#u64).val = 0 := by simp
    have bv : (0#u64).val = 0 := by simp
    have noOther : (IpSpec.gateways (conf s.config Q S F H) (isV6 g)).any (· != addr g) =
        false := by
      by_contra c
      obtain ⟨g', mem, ne⟩ : ∃ x ∈ IpSpec.gateways (conf s.config Q S F H) (isV6 g), ¬ x = addr g := by
        simpa using c
      exact absurd (oiff.mpr ⟨g', mem, by simpa using ne⟩) (by simp)
    simp only [noOther, Bool.false_eq_true, ↓reduceIte, List.length_nil,
      IpSpec.storageList_nil, Nat.add_zero] at pass storageEq
    have aH : (0#u64).val ≤ H.val := by simp
    have iv : (UScalar.cast .Usize (0#u64)).val = (0#u64).val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by have := H.hBounds; simp)
    obtain ⟨q2, hq2, hq2v⟩ := ok_of_spec (Usize.sub_spec (x := Q) (y := n) (by omega))
    simp only [is_v6_spec, ho, hn, hc, hq2, bind_ok, lift]
    by_cases r1 : q2.val < (UScalar.cast .Usize (0#u64)).val
    · simp at r1
    have recv : m.received.length + (0#u64).val ≤ Q.val := by omega
    have fH : m.failed.length ≤ H.val := mf.2.2.2.2.2.2.2.2.2
    have fl := fheld.1
    have notOver : ¬ s.storage > s.config.state_budget := fun e => by
      have := (UScalar.lt_equiv _ _).mp e; omega
    obtain ⟨room, hroom, hroomv⟩ := ok_of_spec (UScalar.sub_spec
      (x := s.config.state_budget) (y := s.storage) (by omega))
    by_cases c0 : c = 0#usize
    · have c0v : c.val = 0 := by rw [c0]; rfl
      obtain ⟨o8, ho8, ho8v⟩ := octets_addr g
      have o16 : o8.val ≤ 16 := by have := length_addr g; rw [ho8v, this]; split <;> omega
      obtain ⟨mk, hmk, hmkv⟩ := ok_of_spec (UScalar.add_spec (x := 1#u64) (y := o8)
        (by have h1 := o16; clear * - h1; scalar_tac))
      have mkv : mk.val = 1 + (addr g).length := by
        have one : (1#u64).val = 1 := by simp
        omega
      by_cases r2 : H.val ≤ fs.length
      · have hfull : s.failed.len ≥ H := (UScalar.le_equiv _ _).mpr (by omega)
        simp [r1, c0, ho8, hmk, types.Rows.is_full, hfull, mkv]
      have nfull : ¬ s.failed.len ≥ H := fun e => by have := (UScalar.le_equiv _ _).mp e; omega
      by_cases r3 : (0#u64).val ≤ room.val
      · obtain ⟨room2, hroom2, hroom2v⟩ := ok_of_spec (UScalar.sub_spec (x := room) (y := 0#u64)
          (by omega))
        by_cases r4 : room2.val < mk.val
        · simp [r1, c0, ho8, hmk, types.Rows.is_full, nfull, engine.Ip.fits, notOver, hroom,
            r3, hroom2, r4]
        · exfalso
          rw [c0v, Nat.zero_mul, Nat.add_zero] at storageEq
          apply full
          apply pass
          · omega
          · omega
          · omega
      · simp at r3
    · have c1v : c.val = 1 := by
        have : c.val ≠ 0 := fun e => c0 (by scalar_tac)
        omega
      by_cases r3 : (0#u64).val ≤ room.val
      · obtain ⟨room2, hroom2, hroom2v⟩ := ok_of_spec (UScalar.sub_spec (x := room) (y := 0#u64)
          (by omega))
        exfalso
        rw [c1v, Nat.one_mul] at storageEq
        apply full
        apply pass
        · omega
        · omega
        · omega
      · simp at r3
  | some x =>
    obtain ⟨a, b, hab, av, bv⟩ := routes_through_spec bytes inst s m rel g
    have other : (IpSpec.gateways (conf s.config Q S F H) (isV6 g)).any (· != addr g) = true := by
      obtain ⟨g', mem, ne⟩ := oiff.mp rfl
      exact List.any_eq_true.mpr ⟨g', mem, by simpa using ne⟩
    simp only [other, ↓reduceIte] at pass storageEq
    have aH : a.val ≤ H.val := by
      rw [av]; exact (List.length_filter_le _ _).trans mf.2.2.2.2.2.2.2.2.1
    have iv : (UScalar.cast .Usize a).val = a.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by have := H.hBounds; omega)
    have am : a.val % 2 ^ System.Platform.numBits = a.val := by
      have h := iv
      rw [UScalar.cast_val_eq] at h
      exact h
    obtain ⟨q2, hq2, hq2v⟩ := ok_of_spec (Usize.sub_spec (x := Q) (y := n) (by omega))
    simp only [is_v6_spec, ho, hn, hc, hab, hq2, bind_ok, lift, iv]
    by_cases r1 : q2.val < a.val
    · simp [r1, am]
    have recv : m.received.length + a.val ≤ Q.val := by omega
    have fH : m.failed.length ≤ H.val := mf.2.2.2.2.2.2.2.2.2
    have fl := fheld.1
    have notOver : ¬ s.storage > s.config.state_budget := fun e => by
      have := (UScalar.lt_equiv _ _).mp e; omega
    obtain ⟨room, hroom, hroomv⟩ := ok_of_spec (UScalar.sub_spec
      (x := s.config.state_budget) (y := s.storage) (by omega))
    by_cases c0 : c = 0#usize
    · have c0v : c.val = 0 := by rw [c0]; rfl
      obtain ⟨o8, ho8, ho8v⟩ := octets_addr g
      have o16 : o8.val ≤ 16 := by have := length_addr g; rw [ho8v, this]; split <;> omega
      obtain ⟨mk, hmk, hmkv⟩ := ok_of_spec (UScalar.add_spec (x := 1#u64) (y := o8)
        (by have h1 := o16; clear * - h1; scalar_tac))
      have mkv : mk.val = 1 + (addr g).length := by
        have one : (1#u64).val = 1 := by simp
        omega
      by_cases r2 : H.val ≤ fs.length
      · have hfull : s.failed.len ≥ H := (UScalar.le_equiv _ _).mpr (by omega)
        simp [r1, am, c0, ho8, hmk, types.Rows.is_full, hfull, mkv]
      have nfull : ¬ s.failed.len ≥ H := fun e => by have := (UScalar.le_equiv _ _).mp e; omega
      by_cases r3 : b.val ≤ room.val
      · obtain ⟨room2, hroom2, hroom2v⟩ := ok_of_spec (UScalar.sub_spec (x := room) (y := b)
          (by omega))
        by_cases r4 : room2.val < mk.val
        · simp [r1, am, c0, ho8, hmk, types.Rows.is_full, nfull, engine.Ip.fits, notOver, hroom,
            r3, hroom2, r4]
        · exfalso
          rw [c0v, Nat.zero_mul, Nat.add_zero] at storageEq
          apply full
          apply pass
          · omega
          · omega
          · omega
      · simp [r1, am, c0, ho8, hmk, types.Rows.is_full, nfull, engine.Ip.fits, notOver, hroom, r3]
    · have c1v : c.val = 1 := by
        have : c.val ≠ 0 := fun e => c0 (by scalar_tac)
        omega
      by_cases r3 : b.val ≤ room.val
      · obtain ⟨room2, hroom2, hroom2v⟩ := ok_of_spec (UScalar.sub_spec (x := room) (y := b)
          (by omega))
        exfalso
        rw [c1v, Nat.one_mul] at storageEq
        apply full
        apply pass
        · omega
        · omega
        · omega
      · simp [r1, am, c0, types.Rows.is_full, engine.Ip.fits, notOver, hroom, r3]
end Fail

end IpRust

#print axioms IpRust.rows_push_spec
#print axioms IpRust.rows_remove_spec
#print axioms IpRust.routes_through_spec
#print axioms IpRust.unfail_spec
#print axioms IpRust.gateway_failed_refused
#print axioms IpRust.unfail_rel
