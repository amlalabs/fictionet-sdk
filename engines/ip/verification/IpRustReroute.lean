import IpRustFail

/-! # Moving the routes through a failed gateway

The taken half of `gateway_failed` (`src/engine.rs`). After the checks,
the engine takes `g`'s old marks out (`unfail`), adds one, and, when a
replacement `n` exists, moves every route through `g` to `n` (`reroute`):
each move sets the row (`move_route`), queues a `RouteChanged` notice and
charges it, and voids the pending probes of the paths the route is for
(`clear_probes`). Under `Rel` this is the spec's `Machine.failedOver` for
the choice that sends every moving entry to `n`: `gateway_failed_taken`.
With `gateway_failed_refused` (`IpRustFail.lean`) it gives the two-sided
step theorems of negative advice (`advise_refines`) and of a link failure
(`link_failure_refines`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

set_option linter.unusedSimpArgs false

namespace IpRust

section Reroute

variable {B : Type} (bytes : B → List U8)

/-! ## Voiding the pending probes of a route's paths (`clear_probes`) -/

/-- A Path MTU row after the gateway of route `rt` changed: when the route
is for its path (`Route.on`, the spec's test), the pending probe is void. -/
def clearedBy (rt : engine.Route) (e : engine.PathMtu) : engine.PathMtu :=
  if (route rt).on (isV6 e.destination) (addr e.destination) e.tos.val then
    { e with probe_mtu := none } else e

theorem clear_probes_loop_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (rt : engine.Route) {xs : List engine.PathMtu} :
    ∀ n (self : engine.Ip B Q S F H) (j : Usize),
      RowsHolds self.paths ((xs.take j.val).map (clearedBy rt) ++ xs.drop j.val) →
      xs.length - j.val = n → j.val ≤ xs.length →
      ∃ p', engine.Ip.clear_probes_loop inst self rt j = ok (fieldsOf { self with paths := p' }) ∧
        RowsHolds p' (xs.map (clearedBy rt))
  | n, self, j, h, hn, hj => by
    rw [engine.Ip.clear_probes_loop]
    have hl := h.1
    simp only [List.length_append, List.length_map, List.length_take, List.length_drop] at hl
    by_cases lt : j < self.paths.len
    · have lt' : j.val < xs.length := by have := (UScalar.lt_equiv _ _).mp lt; omega
      obtain ⟨now', next⟩ := take_drop_cons (clearedBy rt) xs j.val lt'
      have h0 := h
      rw [now'] at h0
      have len : ((xs.take j.val).map (clearedBy rt)).length = j.val := by simp; omega
      have at_ : ((xs.take j.val).map (clearedBy rt) ++
          xs[j.val] :: xs.drop (j.val + 1))[j.val]'(by simp; omega) = xs[j.val] := by
        rw [List.getElem_append_right (by omega)]
        simp [Nat.min_eq_left lt'.le]
      have pa := path_at_spec inst { self with paths := self.paths } h0 j (by simp; omega)
      rw [at_] at pa
      obtain ⟨j2, hj2, hv⟩ := ok_of_spec (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
      simp at hv
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte]
      rw [show engine.Ip.path_at inst self j = ok (true, xs[j.val]) from pa, bind_ok]
      by_cases on : (route rt).on (isV6 xs[j.val].destination) (addr xs[j.val].destination)
          xs[j.val].tos.val = true
      · obtain ⟨r4, hr4, h4⟩ := rows_set_spec h0 j (by simp; omega)
          { xs[j.val] with probe_mtu := none }
        have hclear : clearedBy rt xs[j.val] = { xs[j.val] with probe_mtu := none } := by
          simp [clearedBy, on]
        have sm := set_middle ((xs.take j.val).map (clearedBy rt)) (xs.drop (j.val + 1))
          xs[j.val] { xs[j.val] with probe_mtu := none }
        rw [len] at sm
        rw [sm, ← hclear, ← next] at h4
        obtain ⟨p', run, holds⟩ := clear_probes_loop_spec inst rt (n - 1)
          { self with paths := r4 } j2 (by rw [hv]; exact h4) (by omega) (by omega)
        refine ⟨p', ?_, holds⟩
        simp [route_on_spec, on, hr4, hj2, run]
      · have hclear : clearedBy rt xs[j.val] = xs[j.val] := by simp [clearedBy, on]
        have h5 := h0
        rw [← hclear, ← next] at h5
        obtain ⟨p', run, holds⟩ := clear_probes_loop_spec inst rt (n - 1)
          { self with paths := self.paths } j2 (by rw [hv]; exact h5) (by omega) (by omega)
        refine ⟨p', ?_, holds⟩
        have on' : (route rt).on (isV6 xs[j.val].destination) (addr xs[j.val].destination)
            xs[j.val].tos.val = false := by simpa using on
        simp [route_on_spec, on', hj2, run]
    · have ge : xs.length ≤ j.val := by
        have : ¬ self.paths.len.val > j.val := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        omega
      refine ⟨self.paths, by simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte]; rfl, ?_⟩
      rw [List.take_of_length_le ge, List.drop_eq_nil_of_le ge, List.append_nil] at h
      exact h
  termination_by n => n
  decreasing_by all_goals omega

/-- `clear_probes` voids the pending probe of every path row route `rt` is
for and changes nothing else. -/
theorem clear_probes_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (self : engine.Ip B Q S F H) {xs : List engine.PathMtu} (h : RowsHolds self.paths xs)
    (rt : engine.Route) :
    ∃ p', engine.Ip.clear_probes inst self rt = ok { self with paths := p' } ∧
      RowsHolds p' (xs.map (clearedBy rt)) := by
  obtain ⟨p', run, holds⟩ := clear_probes_loop_spec inst rt _ self 0#usize (by simpa using h) rfl
    (by simp)
  refine ⟨p', ?_, holds⟩
  unfold engine.Ip.clear_probes
  rw [run]
  simp [fieldsOf]

/-! ## One move (`move_route`) -/

/-- What a moved route's change notice charges: one row, the destination
and the new gateway (`output_storage` of `RouteChanged`, the spec's
`Output.storage` of `routeChanged`). -/
def moveCharge (n : fictionet_core.net.header.Address) (r : engine.Route) : Nat :=
  1 + (addr r.destination).length + (addr n).length

/-- `move_route` sets the row, queues the change notice and charges it, and
voids the pending probes of the route's paths. -/
theorem move_route_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (self : engine.Ip B Q S F H) {rs : List engine.Route} (hr : RowsHolds self.routes rs)
    {ys : List (engine.Output B)} (hq : Upper bytes self ys)
    (room : ys.length < Q.val) {ps : List engine.PathMtu} (hp : RowsHolds self.paths ps)
    (at_ : Usize) (hat : at_.val < rs.length) (r : engine.Route) (gw : fictionet_core.net.header.Address)
    (small : self.storage.val + moveCharge gw r < 2 ^ 64) :
    ∃ r' q' o' p' st, engine.Ip.move_route inst self at_ r gw =
        ok { self with routes := r', received := q', outputs := o', paths := p', storage := st } ∧
      RowsHolds r' (rs.set at_.val { r with gateway := gw }) ∧
      Upper bytes { self with received := q', outputs := o' } (ys ++ [.RouteChanged r.destination r.tos gw]) ∧
      RowsHolds p' (ps.map (clearedBy r)) ∧
      st.val = self.storage.val + moveCharge gw r := by
  obtain ⟨r1, hr1, h1⟩ := rows_set_spec hr at_ hat { r with gateway := gw }
  have dl := length_addr r.destination
  have gl := length_addr gw
  obtain ⟨c, hc, hcv⟩ := address_pair r.destination gw (by
    rw [dl, gl]; split <;> split <;> simp)
  have charge : engine.output_storage inst.coreconvertAsRefSelfSliceU8Inst
      (.RouteChanged r.destination r.tos gw) = ok c := by
    simp only [engine.output_storage]; exact hc
  obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (UScalar.add_spec (x := 1#u64) (y := c) (by
    rw [hcv, dl, gl]; split <;> split <;> scalar_tac))
  obtain ⟨res, t, hu, cases⟩ := hand_up_spec bytes inst { self with routes := r1 } ys hq
    (.RouteChanged r.destination r.tos gw)
  rcases cases with ⟨_, rfl, ⟨q, q', rfl⟩, hq'⟩ | ⟨long, -, -⟩
  · have c1v : c1.val = moveCharge gw r := by
      simp at hc1v; simp only [moveCharge]; omega
    obtain ⟨st, hst, hstv⟩ := ok_of_spec (UScalar.add_spec (x := self.storage) (y := c1) (by
      rw [c1v]; scalar_tac))
    obtain ⟨p', hp', holds⟩ := clear_probes_spec inst
      { self with routes := r1, received := q, outputs := q', storage := st } hp r
    refine ⟨r1, q, q', p', st, ?_, h1, hq', holds, by rw [hstv, c1v]⟩
    unfold engine.Ip.move_route
    simp [hr1, charge, hc1, hu, hst, hp']
  · omega

/-! ## Every move (`reroute`) -/

/-- A route after `g` failed and the engine chose `n`: a route through `g`
goes through `n`, any other stays. -/
def moveTo (g n : fictionet_core.net.header.Address) (r : engine.Route) : engine.Route :=
  if through g r then { r with gateway := n } else r

/-- The change notices of the moved routes, in row order. -/
def notices (n : fictionet_core.net.header.Address) (L : List engine.Route) : List (engine.Output B) :=
  L.map (fun r => .RouteChanged r.destination r.tos n)

/-- A Path MTU row after the routes `L` changed gateway: when one of them is
for its path, the pending probe is void. -/
def clearAll (L : List engine.Route) (e : engine.PathMtu) : engine.PathMtu :=
  if L.any (fun r => (route r).on (isV6 e.destination) (addr e.destination) e.tos.val) then
    { e with probe_mtu := none } else e

theorem clearedBy_clearAll (L : List engine.Route) (r : engine.Route) (e : engine.PathMtu) :
    clearedBy r (clearAll L e) = clearAll (L ++ [r]) e := by
  unfold clearedBy clearAll
  by_cases a : L.any (fun r => (route r).on (isV6 e.destination) (addr e.destination)
      e.tos.val) = true
  · by_cases b : (route r).on (isV6 e.destination) (addr e.destination) e.tos.val = true
    · simp [a, b]
    · simp [a, b]
  · by_cases b : (route r).on (isV6 e.destination) (addr e.destination) e.tos.val = true
    · simp [a, b]
    · simp [a, b]

theorem take_filter_succ {T : Type} (p : T → Bool) (xs : List T) (j : Nat) (hj : j < xs.length) :
    (xs.take (j + 1)).filter p = (xs.take j).filter p ++ (if p xs[j] then [xs[j]] else []) := by
  rw [List.take_succ_eq_append_getElem hj, List.filter_append]
  by_cases h : p xs[j] = true <;> simp [h]

theorem take_filter_le {T : Type} (p : T → Bool) (f : T → Nat) (xs : List T) (j : Nat) :
    ((xs.take j).filter p).length ≤ (xs.filter p).length ∧
      (((xs.take j).filter p).map f).sum ≤ ((xs.filter p).map f).sum := by
  have sub : ((xs.take j).filter p).Sublist (xs.filter p) :=
    (List.take_sublist j xs).filter p
  exact ⟨sub.length_le, (sub.map f).sum_le_sum (fun _ _ => Nat.zero_le _)⟩

set_option maxHeartbeats 1000000 in
/-- The moving scan from row `j`, with the rows before `j` moved, their
notices queued and charged, and their paths' probes voided. -/
theorem reroute_loop_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (g n : fictionet_core.net.header.Address) (ne : addr n ≠ addr g) {xs : List engine.Route}
    {ys : List (engine.Output B)} {ps : List engine.PathMtu} (st0 : Nat)
    (room : ys.length + (xs.filter (through g)).length ≤ Q.val)
    (small : st0 + ((xs.filter (through g)).map (moveCharge n)).sum < 2 ^ 64) :
    ∀ k (self : engine.Ip B Q S F H) (j : Usize),
      RowsHolds self.routes ((xs.take j.val).map (moveTo g n) ++ xs.drop j.val) →
      Upper bytes self (ys ++ notices n ((xs.take j.val).filter (through g))) →
      RowsHolds self.paths (ps.map (clearAll ((xs.take j.val).filter (through g)))) →
      self.storage.val = st0 + (((xs.take j.val).filter (through g)).map (moveCharge n)).sum →
      xs.length - j.val = k → j.val ≤ xs.length →
      ∃ r' q' o' p' st, engine.Ip.reroute_loop inst self g n j =
          ok (fieldsOf { self with routes := r', received := q', outputs := o', paths := p', storage := st }) ∧
        RowsHolds r' (xs.map (moveTo g n)) ∧
        Upper bytes { self with received := q', outputs := o' } (ys ++ notices n (xs.filter (through g))) ∧
        RowsHolds p' (ps.map (clearAll (xs.filter (through g)))) ∧
        st.val = st0 + ((xs.filter (through g)).map (moveCharge n)).sum
  | k, self, j, hr, hq, hp, hs, hk, hj => by
    rw [engine.Ip.reroute_loop]
    have hl := hr.1
    simp only [List.length_append, List.length_map, List.length_take, List.length_drop] at hl
    by_cases lt : j < self.routes.len
    · have lt' : j.val < xs.length := by have := (UScalar.lt_equiv _ _).mp lt; omega
      obtain ⟨now', next⟩ := take_drop_cons (moveTo g n) xs j.val lt'
      have h0 := hr
      rw [now'] at h0
      have len : ((xs.take j.val).map (moveTo g n)).length = j.val := by simp; omega
      have at_ : ((xs.take j.val).map (moveTo g n) ++
          xs[j.val] :: xs.drop (j.val + 1))[j.val]'(by simp; omega) = xs[j.val] := by
        rw [List.getElem_append_right (by omega)]
        simp [Nat.min_eq_left lt'.le]
      have ra := route_at_spec inst { self with routes := self.routes } h0 j (by simp; omega)
      rw [at_] at ra
      obtain ⟨j2, hj2, hv⟩ := ok_of_spec (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
      simp at hv
      have bounds := take_filter_le (through g) (moveCharge n) xs (j.val + 1)
      rw [take_filter_succ (through g) xs j.val lt'] at bounds
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte]
      rw [show engine.Ip.route_at inst self j = ok (true, xs[j.val]) from ra, bind_ok]
      by_cases hit : through g xs[j.val] = true
      · have gw : xs[j.val].gateway = g := (sameAs_iff g _).mp hit
        have not_n : (isV6 xs[j.val].gateway == isV6 n && addr xs[j.val].gateway == addr n) =
            false := by
          rw [gw]; simp [Ne.symm ne]
        simp only [hit, ↓reduceIte, List.length_append, List.length_singleton, List.map_append,
          List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil] at bounds
        have hql := Upper.len bytes hq
        simp only [notices, List.length_append, List.length_map] at hql
        obtain ⟨r4, q4, o4, p4, st4, mv, h4, hq4, hp4, hs4⟩ := move_route_spec bytes inst self h0 hq
          (by simp only [notices, List.length_append, List.length_map]; omega) hp j
          (by simp; omega) xs[j.val] n (by rw [hs]; omega)
        have hmove : moveTo g n xs[j.val] = { xs[j.val] with gateway := n } := by
          simp [moveTo, hit]
        have sm := set_middle ((xs.take j.val).map (moveTo g n)) (xs.drop (j.val + 1))
          xs[j.val] { xs[j.val] with gateway := n }
        rw [len] at sm
        rw [sm, ← hmove, ← next] at h4
        have tf := take_filter_succ (through g) xs j.val lt'
        simp only [hit, ↓reduceIte] at tf
        obtain ⟨r', q', o', p', st, run, hr', hq', hp', hst⟩ := reroute_loop_spec inst g n ne st0
          room
          small (k - 1)
          { self with routes := r4, received := q4, outputs := o4, paths := p4, storage := st4 } j2
          (by rw [hv]; exact h4)
          (by
            rw [hv, tf]
            simpa [notices] using Upper.of_fields bytes
              { self with routes := r4, received := q4, outputs := o4, paths := p4, storage := st4 }
              hq4 rfl rfl rfl rfl rfl rfl rfl rfl rfl)
          (by
            rw [hv, tf]
            rw [List.map_map] at hp4
            have : clearedBy xs[j.val] ∘ clearAll ((xs.take j.val).filter (through g)) =
                clearAll ((xs.take j.val).filter (through g) ++ [xs[j.val]]) := by
              funext e; exact clearedBy_clearAll _ _ e
            rw [this] at hp4
            exact hp4)
          (by
            rw [hv, tf, hs4, hs]
            simp [List.sum_append, moveCharge]
            omega)
          (by omega) (by omega)
        refine ⟨r', q', o', p', st, ?_, hr', hq', hp', hst⟩
        have ne' : addr g ≠ addr n := Ne.symm ne
        simp [same_spec, gw, ne', mv, hj2, run]
      · have hf : through g xs[j.val] = false := by simpa using hit
        have hmove : moveTo g n xs[j.val] = xs[j.val] := by simp [moveTo, hf]
        have h5 := h0
        rw [← hmove, ← next] at h5
        have tf := take_filter_succ (through g) xs j.val lt'
        simp only [hf, Bool.false_eq_true, ↓reduceIte, List.append_nil] at tf
        obtain ⟨r', q', o', p', st, run, hr', hq', hp', hst⟩ := reroute_loop_spec inst g n ne st0
          room
          small (k - 1) { self with routes := self.routes } j2
          (by rw [hv]; exact h5) (by rw [hv, tf]; exact hq) (by rw [hv, tf]; exact hp)
          (by rw [hv, tf]; exact hs) (by omega) (by omega)
        refine ⟨r', q', o', p', st, ?_, hr', hq', hp', hst⟩
        have hf' : (isV6 xs[j.val].gateway == isV6 g && addr xs[j.val].gateway == addr g) =
            false := hf
        have hn' : ¬ (isV6 xs[j.val].gateway = isV6 g ∧ addr xs[j.val].gateway = addr g) := by
          simpa using hf'
        simp [same_spec, hj2]
        rw [ite_no (fun h => hn' ⟨h.1, h.2.1⟩), bind_ok]
        exact run
    · have ge : xs.length ≤ j.val := by
        have : ¬ self.routes.len.val > j.val := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        omega
      rw [List.take_of_length_le ge] at hr hq hp hs
      rw [List.drop_eq_nil_of_le ge, List.append_nil] at hr
      refine ⟨self.routes, self.received, self.outputs, self.paths, self.storage, ?_, hr, hq, hp, hs⟩
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte]
      rfl
  termination_by k => k
  decreasing_by all_goals omega

/-- `reroute` moves every route through `g` to `n`, queues and charges one
notice per moved route in row order, and voids the probes of their paths. -/
theorem reroute_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (self : engine.Ip B Q S F H) (g n : fictionet_core.net.header.Address) (ne : addr n ≠ addr g)
    {xs : List engine.Route} (hr : RowsHolds self.routes xs)
    {ys : List (engine.Output B)} (hq : Upper bytes self ys)
    {ps : List engine.PathMtu} (hp : RowsHolds self.paths ps)
    (room : ys.length + (xs.filter (through g)).length ≤ Q.val)
    (small : self.storage.val + ((xs.filter (through g)).map (moveCharge n)).sum < 2 ^ 64) :
    ∃ r' q' o' p' st, engine.Ip.reroute inst self g n =
        ok { self with routes := r', received := q', outputs := o', paths := p', storage := st } ∧
      RowsHolds r' (xs.map (moveTo g n)) ∧
      Upper bytes { self with received := q', outputs := o' } (ys ++ notices n (xs.filter (through g))) ∧
      RowsHolds p' (ps.map (clearAll (xs.filter (through g)))) ∧
      st.val = self.storage.val + ((xs.filter (through g)).map (moveCharge n)).sum := by
  have none_ : (xs.take 0).filter (through g) = [] := by simp
  obtain ⟨r', q', o', p', st, run, hr', hq', hp', hst⟩ := reroute_loop_spec bytes inst g n ne
    self.storage.val room small _ self 0#usize (by simpa using hr)
    (by simpa [notices] using hq)
    (by
      have : ps.map (clearAll ((xs.take (0#usize).val).filter (through g))) = ps := by
        simp only [show (0#usize).val = 0 by simp, none_]
        conv => rhs; rw [← List.map_id ps]
        apply List.map_congr_left
        intro e _
        simp [clearAll]
      rw [this]; exact hp)
    (by simp) rfl (by simp)
  refine ⟨r', q', o', p', st, ?_, hr', hq', hp', hst⟩
  unfold engine.Ip.reroute
  rw [run]
  simp [fieldsOf]

/-! ## The mark -/

/-- The writes of `gateway_failed` before the reroute: `unfail`, the push of
the new mark and its charge. Under `Rel`, with room for the mark, they give
the spec's `Machine.markFailed`. -/
theorem mark_rel {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (g : fictionet_core.net.header.Address)
    (room : (m.failed.filter (· != (isV6 g, addr g))).length < H.val)
    (fit : (m.markFailed (isV6 g) (addr g)).Fits (conf s.config Q S F H)) :
    ∃ r' st r i6 i7 i8, engine.Ip.unfail inst s g = ok { s with failed := r', storage := st } ∧
      types.Rows.push r' g = ok (.Ok (), r) ∧ fictionet_core.endpoints.Address.octets g = ok i6 ∧
      1#u64 + i6 = ok i7 ∧ st + i7 = ok i8 ∧
      Rel bytes { s with failed := r, storage := i8 } (m.markFailed (isV6 g) (addr g)) := by
  obtain ⟨r', st, run, ⟨ys, holds, hys⟩, stv⟩ := unfail_spec bytes inst s m rel g
  have ylen : ys.length = (m.failed.filter (· != (isV6 g, addr g))).length := by
    rw [hys, List.length_map]
  obtain ⟨r, hr, holds2⟩ := rows_push_spec holds (by omega) g
  obtain ⟨i6, h6, h6v⟩ := octets_addr g
  have gl := length_addr g
  obtain ⟨i7, h7, h7v⟩ := ok_of_spec (UScalar.add_spec (x := 1#u64) (y := i6) (by
    rw [h6v, gl]; split <;> scalar_tac))
  have ms := IpSpec.markFailed_storage m (isV6 g) (addr g)
  have budget := fit.1
  have bv : (conf s.config Q S F H).stateBudget = s.config.state_budget.val := rfl
  have bb := s.config.state_budget.hBounds
  have st0 := rel.storage
  simp at h7v
  have below : st.val + i7.val < 2 ^ 64 := by
    rw [h7v, h6v]; rw [bv] at budget; simp at bb; omega
  obtain ⟨i8, h8, h8v⟩ := ok_of_spec (UScalar.add_spec (x := st) (y := i7) (by
    clear * - below; scalar_tac))
  refine ⟨r', st, r, i6, i7, i8, run, hr, h6, h7, h8, ?_⟩
  have fail_ok : (m.failed.filter (· != (isV6 g, addr g)) ++ [(isV6 g, addr g)]).Nodup := by
    refine List.nodup_append.mpr ⟨rel.oneFailed.filter _, List.nodup_singleton _, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    intro e
    subst e
    simp at ha
  exact
    { now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit
      errorCredit := rel.errorCredit, errorSendCredit := rel.errorSendCredit
      sizes := rel.sizes, received := rel.received, transmitted := rel.transmitted
      icmp := rel.icmp, delivered := rel.delivered, slots := rel.slots, recent := rel.recent
      sent := rel.sent, paths := rel.paths, routes := rel.routes
      failed := ⟨ys ++ [g], holds2, by
        simp only [IpSpec.Machine.markFailed, List.map_append, ← hys, List.map_cons,
          List.map_nil]⟩
      controls := rel.controls, errors := rel.errors
      storage := by
        show _ = i8.val
        rw [h8v, h7v, h6v]
        omega
      fits := fit
      distinct := rel.distinct, oneRoute := rel.oneRoute, onePath := rel.onePath
      pathFamily := rel.pathFamily
      routeFamily := rel.routeFamily, oneFailed := fail_ok
      freshSlots := rel.freshSlots, zeroHeaders := rel.zeroHeaders, valid := rel.valid, ids := rel.ids, issued := rel.issued }

/-! ## The moves, against the spec -/

/-- Under `Rel`, with another default known, the routes the engine moves are
the entries `moves` selects. -/
theorem filter_through {Q S F H : Usize} {s : engine.Ip B Q S F H} {m : IpSpec.Machine}
    (rel : Rel bytes s m) {xs : List engine.Route} (hm : m.routes = xs.map route)
    (g : fictionet_core.net.header.Address)
    (other : (IpSpec.gateways (conf s.config Q S F H) (isV6 g)).any (· != addr g) = true) :
    (∀ r ∈ xs, IpSpec.moves (conf s.config Q S F H) (isV6 g) (addr g) (route r) = through g r) ∧
      (xs.filter (through g)).map route =
        m.routes.filter (IpSpec.moves (conf s.config Q S F H) (isV6 g) (addr g)) := by
  have each : ∀ r ∈ xs,
      IpSpec.moves (conf s.config Q S F H) (isV6 g) (addr g) (route r) = through g r := by
    intro r mem
    rw [through_route bytes rel hm g r mem]
    simp [IpSpec.moves, other]
  refine ⟨each, ?_⟩
  rw [hm, List.filter_map]
  congr 1
  apply List.filter_congr
  intro r mem
  exact (each r mem).symm

theorem any_filter {T : Type} (p q : T → Bool) (xs : List T) :
    (xs.filter p).any q = xs.any (fun x => p x && q x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    split <;> simp_all

/-- `reroute` from a related state, with another default known and `n` one
of `g`'s family other than `g`: the spec's `Machine.movedTo`, with the
delivery table, its chain and the serials untouched. -/
theorem reroute_rel {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (g n : fictionet_core.net.header.Address)
    (other : (IpSpec.gateways (conf s.config Q S F H) (isV6 g)).any (· != addr g) = true)
    (ne : addr n ≠ addr g) (fam : isV6 n = isV6 g)
    (fit : (m.movedTo (conf s.config Q S F H) (isV6 g) (addr g) (addr n)).Fits
      (conf s.config Q S F H)) :
    ∃ s', engine.Ip.reroute inst s g n = ok s' ∧ s'.config = s.config ∧
      s'.delivered = s.delivered ∧ s'.delivered_chain = s.delivered_chain ∧
      s'.serials = s.serials ∧ s'.next_serial = s.next_serial ∧
      Rel bytes s' (m.movedTo (conf s.config Q S F H) (isV6 g) (addr g) (addr n)) := by
  obtain ⟨xs, hr, hm⟩ := rel.routes
  obtain ⟨ys, hq, hmq, hin, hfresh⟩ := rel.received
  obtain ⟨ps, hp, hmp⟩ := rel.paths
  obtain ⟨each, flt⟩ := filter_through bytes rel hm g other
  have alen : (addr n).length = (addr g).length := by rw [length_addr, length_addr, fam]
  -- What the spec charges for the moves, as the engine's charges.
  have charges : ((xs.filter (through g)).map (moveCharge n)).sum =
      IpSpec.storageList (fun r => r.destination.length + (addr n).length)
        (m.routes.filter (IpSpec.moves (conf s.config Q S F H) (isV6 g) (addr g))) := by
    rw [← flt]
    simp only [IpSpec.storageList, Admission.charge, List.map_map]
    congr 1
    apply List.map_congr_left
    intro r _
    simp [moveCharge, route, Nat.add_assoc]
  have stm := IpSpec.movedTo_storage m (conf s.config Q S F H) (isV6 g) (addr g) (addr n) alen
  have budget := fit.1
  have bv : (conf s.config Q S F H).stateBudget = s.config.state_budget.val := rfl
  have bb := s.config.state_budget.hBounds
  have st0 := rel.storage
  have rows := fit.2.1
  simp only [IpSpec.Machine.movedTo, List.length_append, List.length_map] at rows
  rw [← flt, List.length_map, hmq, List.length_map] at rows
  obtain ⟨r', q', o', p', st, run, hr', hq', hp', hst⟩ := reroute_spec bytes inst s g n ne hr hq hp
    (by simpa [conf] using rows)
    (by rw [charges]; rw [bv] at budget; simp at bb; omega)
  refine ⟨_, run, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have keys : ∀ r, (IpSpec.choice (conf s.config Q S F H) (isV6 g) (addr g) (addr n) r).ipv6 =
      r.ipv6 ∧ (IpSpec.choice (conf s.config Q S F H) (isV6 g) (addr g) (addr n) r).destination =
      r.destination ∧ (IpSpec.choice (conf s.config Q S F H) (isV6 g) (addr g) (addr n) r).tos =
      r.tos := by
    intro r; unfold IpSpec.choice; split <;> simp
  have pkeys : ∀ e ∈ IpSpec.voided (conf s.config Q S F H) (isV6 g) (addr g) m.routes m.pathMtu,
      ∃ e0 ∈ m.pathMtu, e.ipv6 = e0.ipv6 ∧ e.source = e0.source ∧ e.destination = e0.destination ∧
        e.tos = e0.tos ∧ e.lastError = e0.lastError ∧ e.lastIncrease = e0.lastIncrease ∧
        e.lastProbe = e0.lastProbe := by
    intro e he
    unfold IpSpec.voided at he
    obtain ⟨e0, h0, rfl⟩ := List.mem_map.mp he
    refine ⟨e0, h0, ?_⟩
    split <;> simp
  exact
    { now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit
      errorCredit := rel.errorCredit, errorSendCredit := rel.errorSendCredit
      sizes := rel.sizes
      received := ⟨ys ++ notices n (xs.filter (through g)), hq', by
          simp only [IpSpec.Machine.movedTo, hmq, List.map_append, notices, List.map_map, ← flt]
          congr 1, by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hin x hx
          · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx; trivial, by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hfresh x hx
          · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx; trivial⟩
      transmitted := rel.transmitted, icmp := rel.icmp, delivered := rel.delivered
      slots := rel.slots, recent := rel.recent, sent := rel.sent
      paths := ⟨_, hp', by
          simp only [IpSpec.Machine.movedTo, IpSpec.voided, hmp, List.map_map]
          apply List.map_congr_left
          intro e _
          have cond : (xs.filter (through g)).any (fun r => (route r).on (isV6 e.destination)
                (addr e.destination) e.tos.val) =
              (xs.map route).any (fun r => r.on (path e).ipv6 (path e).destination (path e).tos &&
                IpSpec.moves (conf s.config Q S F H) (isV6 g) (addr g) r) := by
            rw [any_filter, List.any_map]
            apply Bool.eq_iff_iff.mpr
            simp only [List.any_eq_true, Function.comp_apply]
            constructor
            · rintro ⟨r, mem, h⟩
              refine ⟨r, mem, ?_⟩
              rw [each r mem]
              simp only [Bool.and_eq_true] at h ⊢
              exact ⟨h.2, h.1⟩
            · rintro ⟨r, mem, h⟩
              refine ⟨r, mem, ?_⟩
              rw [each r mem] at h
              simp only [Bool.and_eq_true] at h ⊢
              exact ⟨h.2, h.1⟩
          simp only [Function.comp_apply, clearAll]
          rw [← hm] at cond
          rw [cond]
          split <;> rfl⟩
      routes := ⟨_, hr', by
          simp only [IpSpec.Machine.movedTo, hm, List.map_map]
          apply List.map_congr_left
          intro r mem
          simp only [Function.comp_apply, IpSpec.choice, each r mem, moveTo]
          split <;> rfl⟩
      failed := rel.failed, controls := rel.controls, errors := rel.errors
      storage := by
        show _ = st.val
        rw [stm, hst, charges, st0]
      fits := fit
      distinct := rel.distinct
      oneRoute := by
        simp only [IpSpec.Machine.movedTo, List.map_map]
        have : ((fun r : IpSpec.Route => (r.ipv6, r.destination, r.tos)) ∘
            IpSpec.choice (conf s.config Q S F H) (isV6 g) (addr g) (addr n)) =
            fun r => (r.ipv6, r.destination, r.tos) := by
          funext r
          obtain ⟨a, b, c⟩ := keys r
          simp [a, b, c]
        rw [this]
        exact rel.oneRoute
      onePath := by
        simp only [IpSpec.Machine.movedTo, IpSpec.voided, List.map_map]
        have : ∀ e : IpSpec.PathMtu,
            ((fun e : IpSpec.PathMtu => (e.ipv6, e.source, e.destination, e.tos)) ∘
              (fun e => if m.routes.any (fun r => r.on e.ipv6 e.destination e.tos &&
                  IpSpec.moves (conf s.config Q S F H) (isV6 g) (addr g) r) then
                { e with probeMtu := none } else e)) e = (e.ipv6, e.source, e.destination, e.tos) := by
          intro e; simp only [Function.comp_apply]; split <;> rfl
        rw [List.map_congr_left (fun e _ => this e)]
        exact rel.onePath
      pathFamily := fun e he => by
        obtain ⟨e0, h0, -, a, b, -⟩ := pkeys e he
        rw [a, b]
        exact rel.pathFamily e0 h0
      routeFamily := fun r hr0 => by
        simp only [IpSpec.Machine.movedTo] at hr0
        obtain ⟨r0, h0, rfl⟩ := List.mem_map.mp hr0
        unfold IpSpec.choice
        split
        · rename_i mv
          have v0 : r0.ipv6 = isV6 g :=
            ((IpSpec.moves_iff _ _ _ r0).mp mv).1
          simp only [v0, length_addr, fam]
        · exact rel.routeFamily r0 h0
      oneFailed := rel.oneFailed
      freshSlots := rel.freshSlots, zeroHeaders := rel.zeroHeaders, valid := rel.valid, ids := rel.ids, issued := rel.issued }

/-! ## Taking a gateway failure -/

/-- The failure of `g` from a related state leaves the mark in place of the
old ones: the marked state fits when the state any choice leaves fits. -/
theorem markFailed_fits {cfg : IpSpec.Config} {m : IpSpec.Machine} {v : Bool} {g : List UInt8}
    (hg : ∀ g' ∈ IpSpec.gateways cfg v, g'.length = g.length) {routes : List IpSpec.Route}
    (moved : IpSpec.Moved cfg m v g routes) (mf : m.Fits cfg)
    (fits : (m.failedOver v g routes).Fits cfg) : (m.markFailed v g).Fits cfg := by
  obtain ⟨c1, -, -, c4, -, -, -, -, -, -, -, -, c13⟩ :=
    IpSpec.failedOver_cost cfg m v g hg routes moved
  have ms := IpSpec.markFailed_storage m v g
  obtain ⟨_, r0, t, i, d, sl, rc, p, r, _⟩ := mf
  have st := fits.1
  have fl := fits.2.2.2.2.2.2.2.2.2
  rw [c4] at fl
  refine ⟨by omega, r0, t, i, d, sl, rc, p, r, ?_⟩
  simpa [IpSpec.Machine.markFailed] using fl

set_option maxHeartbeats 2000000 in
/-- The taken half of a gateway failure: when the state some route choice
leaves fits (`failedOver_fits_iff`: then every choice fits),
`gateway_failed` takes it. The engine marks `g`, moves every route through
it to its replacement (`replacement_spec`) and queues their notices; the
result is the spec's `Machine.failedOver` for the choice that sends every
moving entry to that replacement, a route choice (`Moved`) whose state
fits, related to the engine after the step. -/
theorem gateway_failed_taken {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (g : fictionet_core.net.header.Address)
    (routes : List IpSpec.Route)
    (moved : IpSpec.Moved (conf s.config Q S F H) m (isV6 g) (addr g) routes)
    (fits : (m.failedOver (isV6 g) (addr g) routes).Fits (conf s.config Q S F H)) :
    ∃ s' routes', engine.Ip.gateway_failed inst s g = ok (true, s') ∧
      IpSpec.Moved (conf s.config Q S F H) m (isV6 g) (addr g) routes' ∧
      (m.failedOver (isV6 g) (addr g) routes').Fits (conf s.config Q S F H) ∧
      Rel bytes s' (m.failedOver (isV6 g) (addr g) routes') ∧
      s'.config = s.config ∧ HandlesStep s s' := by
  have hg : ∀ g' ∈ IpSpec.gateways (conf s.config Q S F H) (isV6 g), g'.length = (addr g).length :=
    gateways_length s.config g
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, -, -, -, c13⟩ :=
    IpSpec.failedOver_cost _ m (isV6 g) (addr g) hg routes moved
  have st := rel.storage
  have bv : (conf s.config Q S F H).stateBudget = s.config.state_budget.val := rfl
  have budget := fits.1
  have qv : (conf s.config Q S F H).receivedRows = Q.val := rfl
  have hv : (conf s.config Q S F H).failedRows = H.val := rfl
  rw [bv] at budget
  have recvRows := fits.2.1
  rw [c1, qv] at recvRows
  have failRows := fits.2.2.2.2.2.2.2.2.2
  rw [c4, List.length_append, List.length_singleton, hv] at failRows
  have markFit := markFailed_fits hg moved rel.fits fits
  obtain ⟨xs, held, hm, -, -⟩ := rel.received
  obtain ⟨n, hn, hnv⟩ := Upper.len_spec bytes s xs held
  have rows : m.received.length ≤ Q.val := rel.fits.2.1
  have nv : n.val = m.received.length := by rw [hnv, hm, List.length_map]
  obtain ⟨c, hc, cv, cle⟩ := marks_spec bytes inst s m rel g
  obtain ⟨fs, fheld, fm⟩ := rel.failed
  have fsLen : fs.length = m.failed.length := by rw [fm, List.length_map]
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
  have storageEq := c13
  rw [markStorage, st] at storageEq
  have bb := s.config.state_budget.hBounds
  simp at bb
  obtain ⟨r', st', r, i6, i7, i8, hun, hpush, h6, h7, h8, rel1⟩ :=
    mark_rel bytes inst s m rel g (by omega) markFit
  have gl := length_addr g
  have i6v : i6.val = (addr g).length := by
    obtain ⟨o8, ho8, ho8v⟩ := octets_addr g
    rw [h6] at ho8; simp only [ok.injEq] at ho8; subst ho8; exact ho8v
  have i7v : i7.val = 1 + (addr g).length := by
    have := (ok_of_spec (UScalar.add_spec (x := 1#u64) (y := i6) (by
      rw [i6v, gl]; split <;> scalar_tac)))
    obtain ⟨z, hz, hzv⟩ := this
    rw [h7] at hz; simp only [ok.injEq] at hz; subst hz; simp at hzv; omega
  obtain ⟨o, ho, oiff, ofacts⟩ := replacement_spec bytes inst s m rel g
  rw [moves_filter] at recvRows storageEq
  have notOver : ¬ s.storage > s.config.state_budget := fun e => by
    have := (UScalar.lt_equiv _ _).mp e
    have := rel.room
    omega
  obtain ⟨room, hroom, hroomv⟩ := ok_of_spec (UScalar.sub_spec
    (x := s.config.state_budget) (y := s.storage) (by have := rel.room; omega))
  unfold engine.Ip.gateway_failed
  cases o with
  | none =>
    have noOther : (IpSpec.gateways (conf s.config Q S F H) (isV6 g)).any (· != addr g) =
        false := by
      by_contra cc
      obtain ⟨g', mem, ne⟩ : ∃ x ∈ IpSpec.gateways (conf s.config Q S F H) (isV6 g),
          ¬ x = addr g := by
        simpa using cc
      exact absurd (oiff.mpr ⟨g', mem, by simpa using ne⟩) (by simp)
    have noOther' : ¬ ∃ g' ∈ IpSpec.gateways (conf s.config Q S F H) (isV6 g), g' ≠ addr g := by
      rintro ⟨g', mem, ne⟩
      exact absurd (oiff.mpr ⟨g', mem, ne⟩) (by simp)
    simp only [noOther, Bool.false_eq_true, ↓reduceIte, List.length_nil,
      IpSpec.storageList_nil, Nat.add_zero] at recvRows storageEq
    have same := (IpSpec.moved_none _ m (isV6 g) (addr g) noOther' routes).mp moved
    subst same
    rw [IpSpec.failedOver_same] at fits
    have iv : (UScalar.cast .Usize (0#u64)).val = (0#u64).val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by have := H.hBounds; simp)
    obtain ⟨q2, hq2, hq2v⟩ := ok_of_spec (Usize.sub_spec (x := Q) (y := n) (by omega))
    have r1 : ¬ (UScalar.cast .Usize (0#u64)) > q2 := fun e => by
      have := (UScalar.lt_equiv _ _).mp e; rw [iv] at this; simp at this
    have r3 : (0#u64) ≤ room := (UScalar.le_equiv _ _).mpr (by simp)
    obtain ⟨room2, hroom2, hroom2v⟩ := ok_of_spec (UScalar.sub_spec (x := room) (y := 0#u64)
      (by simp))
    refine ⟨{ s with failed := r, storage := i8 }, m.routes, ?_,
      (IpSpec.moved_none _ m (isV6 g) (addr g) noOther' m.routes).mpr rfl,
      by rw [IpSpec.failedOver_same]; exact markFit,
      by rw [IpSpec.failedOver_same]; exact rel1, rfl, HandlesStep.of_same rfl rfl rfl rfl⟩
    by_cases c0 : c = 0#usize
    · have c0v : c.val = 0 := by rw [c0]; rfl
      have nfull : ¬ s.failed.len ≥ H := fun e => by
        have := (UScalar.le_equiv _ _).mp e
        have := fheld.1
        omega
      have r4v : i7.val ≤ room2.val := by
        rw [c0v, Nat.zero_mul, Nat.add_zero] at storageEq
        simp at hroom2v hroomv
        omega
      have r4 : ¬ i7 > room2 := fun e => by
        have := (UScalar.lt_equiv _ _).mp e
        omega
      simp [is_v6_spec, ho, hn, hc, hq2, lift, r1, c0, h6, h7, types.Rows.is_full, nfull,
        engine.Ip.fits, notOver, hroom, r3, hroom2, r4, r4v, hun, hpush, h8]
    · have c1v : c.val = 1 := by
        have : c.val ≠ 0 := fun e => c0 (by scalar_tac)
        omega
      simp [is_v6_spec, ho, hn, hc, hq2, lift, r1, c0, engine.Ip.fits, notOver, hroom, r3,
        hroom2, hun, hpush, h6, h7, h8, types.Rows.is_full]
  | some x =>
    obtain ⟨ne, use, fam⟩ := ofacts x rfl
    have other : (IpSpec.gateways (conf s.config Q S F H) (isV6 g)).any (· != addr g) = true := by
      obtain ⟨g', mem, ne'⟩ := oiff.mp rfl
      exact List.any_eq_true.mpr ⟨g', mem, by simpa using ne'⟩
    simp only [other, ↓reduceIte] at recvRows storageEq
    obtain ⟨a, b, hab, av, bv'⟩ := routes_through_spec bytes inst s m rel g
    have aH : a.val ≤ H.val := by
      rw [av]; exact (List.length_filter_le _ _).trans rel.fits.2.2.2.2.2.2.2.2.1
    have iv : (UScalar.cast .Usize a).val = a.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by have := H.hBounds; omega)
    obtain ⟨q2, hq2, hq2v⟩ := ok_of_spec (Usize.sub_spec (x := Q) (y := n) (by omega))
    have am : a.val % 2 ^ System.Platform.numBits = a.val := by
      have h := iv
      rw [UScalar.cast_val_eq] at h
      exact h
    have r1 : ¬ (UScalar.cast .Usize a) > q2 := fun e => by
      have := (UScalar.lt_equiv _ _).mp e; rw [iv] at this; omega
    have r1v : ¬ q2.val < a.val := by omega
    have r3 : b ≤ room := (UScalar.le_equiv _ _).mpr (by
      rw [bv']
      have := cle
      have : c.val * (1 + (addr g).length) ≤ 1 + (addr g).length := by
        have : c.val ≤ 1 := cle
        nlinarith
      omega)
    obtain ⟨room2, hroom2, hroom2v⟩ := ok_of_spec (UScalar.sub_spec (x := room) (y := b)
      (by have := (UScalar.le_equiv _ _).mp r3; omega))
    -- The marked state, then the moves.
    let s1 : engine.Ip B Q S F H := { s with failed := r, storage := i8 }
    have choiceFit := (IpSpec.failedOver_fits_iff _ m (isV6 g) (addr g) hg routes
      (m.routes.map (IpSpec.choice (conf s.config Q S F H) (isV6 g) (addr g) (addr x))) moved
      (IpSpec.choice_moved _ m (isV6 g) (addr g) (addr x) ne use)).mp fits
    rw [IpSpec.failedOver_choice _ m (isV6 g) (addr g) (addr x) ne use] at choiceFit
    obtain ⟨s2, hre, cf2, d2, ch2, se2, ns2, rel2⟩ :=
      reroute_rel bytes inst s1 _ rel1 g x other ne fam choiceFit
    refine ⟨s2, m.routes.map (IpSpec.choice (conf s.config Q S F H) (isV6 g) (addr g) (addr x)),
      ?_, IpSpec.choice_moved _ m (isV6 g) (addr g) (addr x) ne use,
      by rw [IpSpec.failedOver_choice _ m (isV6 g) (addr g) (addr x) ne use]; exact choiceFit,
      by rw [IpSpec.failedOver_choice _ m (isV6 g) (addr g) (addr x) ne use]; exact rel2,
      cf2, HandlesStep.of_same d2 ch2 se2 ns2⟩
    by_cases c0 : c = 0#usize
    · have c0v : c.val = 0 := by rw [c0]; rfl
      have nfull : ¬ s.failed.len ≥ H := fun e => by
        have := (UScalar.le_equiv _ _).mp e
        have := fheld.1
        omega
      have r4v : ¬ room2.val < i7.val := by
        rw [c0v, Nat.zero_mul, Nat.add_zero] at storageEq
        rw [bv'] at hroom2v
        omega
      have r4 : ¬ i7 > room2 := fun e => r4v ((UScalar.lt_equiv _ _).mp e)
      have r3v : b.val ≤ room.val := (UScalar.le_equiv _ _).mp r3
      simp [is_v6_spec, ho, hab, hn, hc, hq2, lift, r1, r1v, am, c0, h6, h7, types.Rows.is_full,
        nfull, engine.Ip.fits, notOver, hroom, r3, r3v, hroom2, r4, r4v, hun, hpush, h8]
      rw [show engine.Ip.reroute inst { s with failed := r, storage := i8 } g x = ok s2 from hre,
        bind_ok]
    · have c1v : c.val = 1 := by
        have : c.val ≠ 0 := fun e => c0 (by scalar_tac)
        omega
      have r3v : b.val ≤ room.val := (UScalar.le_equiv _ _).mp r3
      simp [is_v6_spec, ho, hab, hn, hc, hq2, lift, r1, r1v, am, c0, engine.Ip.fits, notOver,
        hroom, r3, r3v, hroom2, hun, hpush, h6, h7, h8, types.Rows.is_full]
      rw [show engine.Ip.reroute inst { s with failed := r, storage := i8 } g x = ok s2 from hre,
        bind_ok]

/-! ## Negative advice and link failures -/

/-- The gateway the route cache names for a destination of family `v` is an
address of family `v` (`Rel.routeFamily`). -/
theorem route_gateway_family {Q S F H : Usize} {s : engine.Ip B Q S F H} {m : IpSpec.Machine}
    (rel : Rel bytes s m) {v : Bool} {d : List UInt8} {t : Nat} {g : fictionet_core.net.header.Address}
    (found : m.route v d t = some (addr g)) : isV6 g = v := by
  unfold IpSpec.Machine.route at found
  obtain ⟨r, hr, hg⟩ := Option.map_eq_some_iff.mp found
  have mem := List.mem_of_find?_eq_some hr
  have on := List.find?_some hr
  have v' := IpSpec.route_on_ipv6 on
  have fam := rel.routeFamily r mem
  rw [hg, length_addr, v'] at fam
  cases h1 : isV6 g <;> cases v <;> simp_all

/-- The failure of `g` either way: when the state some choice leaves fits,
`gateway_failed` takes it; otherwise it refuses with the engine as it was
and no choice fits. -/
theorem gateway_failed_cases {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (g : fictionet_core.net.header.Address) :
    (∃ s' routes', engine.Ip.gateway_failed inst s g = ok (true, s') ∧
      IpSpec.Moved (conf s.config Q S F H) m (isV6 g) (addr g) routes' ∧
      (m.failedOver (isV6 g) (addr g) routes').Fits (conf s.config Q S F H) ∧
      Rel bytes s' (m.failedOver (isV6 g) (addr g) routes') ∧
      s'.config = s.config ∧ HandlesStep s s') ∨
    (engine.Ip.gateway_failed inst s g = ok (false, s) ∧
      ∀ routes, IpSpec.Moved (conf s.config Q S F H) m (isV6 g) (addr g) routes →
        ¬ (m.failedOver (isV6 g) (addr g) routes).Fits (conf s.config Q S F H)) := by
  obtain ⟨r0, moved0⟩ := IpSpec.moved_exists (conf s.config Q S F H) m (isV6 g) (addr g)
  by_cases fit : (m.failedOver (isV6 g) (addr g) r0).Fits (conf s.config Q S F H)
  · exact .inl (gateway_failed_taken bytes inst s m rel g r0 moved0 fit)
  · refine .inr ⟨gateway_failed_refused bytes inst s m rel g r0 moved0 fit, fun routes moved f => ?_⟩
    exact fit ((IpSpec.failedOver_fits_iff _ m (isV6 g) (addr g) (gateways_length s.config g)
      r0 routes moved0 moved).mpr f)

/-- RFC 1122 3.4 ADVISE_DELIVPROB, two-sided (`UpperStep`). With no route
cache entry for the destination nothing changes (`adviseDirect`).
Positive advice drops the gateway's failed mark (`advisePositive`).
Negative advice is the failure of the entry's gateway: taken exactly when
the state some route choice leaves fits (`adviseNegative`); otherwise the
engine is as it was and the spec admits no step. -/
theorem advise_refines {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (positive : Bool)
    (loc remote : fictionet_core.net.header.Address) (tos : U8) :
    ∃ r s', engine.Ip.advise inst s positive loc remote tos = ok (r, s') ∧
      UpperStep bytes s m (.advise (isV6 remote) positive (addr loc) (addr remote) tos.val) r s' := by
  obtain ⟨o, ho, hov⟩ := route_spec inst bytes s m rel remote tos
  unfold engine.Ip.advise
  rw [ho, bind_ok]
  cases o with
  | none =>
    have absent : m.route (isV6 remote) (addr remote) tos.val = none := by rw [← hov]; rfl
    refine ⟨true, s, rfl, rfl, HandlesStep.refl s, ?_⟩
    simp only [↓reduceIte]
    exact ⟨m, (IpSpec.advise_direct_admitted _ m _ _ _ _ _ absent rel.fits m).mpr rfl, rel⟩
  | some g =>
    have found : m.route (isV6 remote) (addr remote) tos.val = some (addr g) := by
      rw [← hov]; rfl
    have fam := route_gateway_family bytes rel found
    cases positive with
    | true =>
      obtain ⟨r', st, run, rel'⟩ := unfail_rel bytes inst s m rel g
      refine ⟨true, { s with failed := r', storage := st }, by simp [run], rfl,
        HandlesStep.of_same rfl rfl rfl rfl, ?_⟩
      simp only [↓reduceIte]
      rw [fam] at rel'
      exact ⟨_, .accept (.advisePositive m _ _ _ _ _ found) rel'.fits, rel'⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases gateway_failed_cases bytes inst s m rel g with
        ⟨s', routes', run, moved', fit', rel', cfg', hs'⟩ | ⟨run, none_⟩
      · refine ⟨true, s', run, cfg', hs', ?_⟩
        simp only [↓reduceIte]
        rw [fam] at moved' fit' rel'
        exact ⟨_, (IpSpec.adviseNegative_admitted _ m _ _ _ _ _ found _).mpr
          ⟨routes', moved', rfl, fit'⟩, rel'⟩
      · refine ⟨false, s, run, rfl, HandlesStep.refl s, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨by trivial, ?_⟩
        rintro ⟨m', adm⟩
        obtain ⟨routes, moved, rfl, fit⟩ :=
          (IpSpec.adviseNegative_admitted _ m _ _ _ _ _ found m').mp adm
        rw [← fam] at moved fit
        exact none_ routes moved fit

/-- `step` runs `advise` for its message. -/
theorem step_advise {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (positive : Bool) (loc remote : fictionet_core.net.header.Address) (tos : U8) :
    engine.Ip.step inst s (.Advise positive loc remote tos) =
      engine.Ip.advise inst s positive loc remote tos := rfl

/-- Advice the engine took is a call of a run. -/
theorem CallStep.of_advise {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    {s s' : engine.Ip B Q S F H} {m : IpSpec.Machine} (rel : Rel bytes s m) {positive : Bool}
    {loc remote : fictionet_core.net.header.Address} {tos : U8}
    (runs : engine.Ip.advise inst s positive loc remote tos = ok (true, s')) :
    ∃ m', CallStep bytes inst (.step (.Advise positive loc remote tos))
      (.advise (isV6 remote) positive (addr loc) (addr remote) tos.val) s m s' m' := by
  obtain ⟨r, s2, go, up⟩ := advise_refines bytes inst s m rel positive loc remote tos
  rw [runs] at go
  simp only [ok.injEq, Prod.mk.injEq] at go
  obtain ⟨hr, hs⟩ := go
  subst hr hs
  exact CallStep.of_upper bytes rel (Call.next_step (by rw [step_advise]; exact runs)) up

/-- The spec's view of a link failure report. -/
def linkFailure (f : engine.LinkFailure) : StackBoundary.LinkFailure :=
  ⟨isV6 f.destination, addr f.source, addr f.destination, f.tos.val, addr f.next_hop⟩

/-- A link transmission failure (RFC 1122 3.3.1.4, 3.3.1.5), a lower input
(`LowerStep`). When the failed hop is not the current next hop of the
destination nothing changes (`linkFailureStale`). When it is, the engine
fails the gateway: it takes the failure when the state some route choice
leaves fits (`linkFailureCurrent`), and otherwise refuses with the engine
as it was, which is the spec's congestion drop, then the only step the spec
admits. -/
theorem link_failure_refines {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (f : engine.LinkFailure) :
    ∃ r s', engine.Ip.link_failure inst s f = ok (r, s') ∧
      LowerStep bytes s m (.linkFailure (linkFailure f)) s' ∧
      (r = false → s' = s ∧
        ∀ m', IpSpec.Admitted (conf s.config Q S F H) m (.linkFailure (linkFailure f)) m' ↔
          m' = m) := by
  obtain ⟨o, ho, hov⟩ := route_spec inst bytes s m rel f.destination f.tos
  unfold engine.Ip.link_failure
  rw [ho, bind_ok]
  cases o with
  | none =>
    have stale : m.route (linkFailure f).ipv6 (linkFailure f).destination (linkFailure f).tos ≠
        some (linkFailure f).nextHop := by
      simp only [linkFailure, ← hov]; simp
    refine ⟨true, s, rfl, ⟨rfl, HandlesStep.refl s, m,
      (IpSpec.linkFailureStale_admitted _ m _ stale rel.fits m).mpr rfl, rel⟩, by simp⟩
  | some g =>
    have found : m.route (isV6 f.destination) (addr f.destination) f.tos.val = some (addr g) := by
      rw [← hov]; rfl
    have fam := route_gateway_family bytes rel found
    simp only [same_spec, bind_ok]
    by_cases hit : (isV6 g == isV6 f.next_hop && addr g == addr f.next_hop) = true
    · have pair : isV6 g = isV6 f.next_hop ∧ addr g = addr f.next_hop := by simpa using hit
      have current : m.route (linkFailure f).ipv6 (linkFailure f).destination (linkFailure f).tos =
          some (linkFailure f).nextHop := by
        simp only [linkFailure]; rw [found, pair.2]
      have v : (linkFailure f).ipv6 = isV6 g := fam.symm
      have a : (linkFailure f).nextHop = addr g := pair.2.symm
      simp only [hit, ↓reduceIte]
      rcases gateway_failed_cases bytes inst s m rel g with
        ⟨s', routes', run, moved', fit', rel', cfg', hs'⟩ | ⟨run, none_⟩
      · refine ⟨true, s', run, ⟨cfg', hs', _, ?_, rel'⟩, by simp⟩
        refine (IpSpec.linkFailureCurrent_admitted _ m _ current _).mpr (.inl ⟨routes', ?_, ?_, fit'⟩)
        · rw [v, a]; exact moved'
        · rw [v, a]
      · have none' : ∀ routes, IpSpec.Moved (conf s.config Q S F H) m (linkFailure f).ipv6
            (linkFailure f).nextHop routes →
            ¬ (m.failedOver (linkFailure f).ipv6 (linkFailure f).nextHop routes).Fits
              (conf s.config Q S F H) := by
          rw [v, a]; exact none_
        have onlyStep : ∀ m', IpSpec.Admitted (conf s.config Q S F H) m
            (.linkFailure (linkFailure f)) m' ↔ m' = m := by
          intro m'
          rw [IpSpec.linkFailureCurrent_admitted _ m _ current m']
          constructor
          · rintro (⟨routes, moved, rfl, fit⟩ | ⟨same, -⟩)
            · exact absurd fit (none' routes moved)
            · exact same
          · rintro rfl
            exact .inr ⟨rfl, none'⟩
        exact ⟨false, s, run, ⟨rfl, HandlesStep.refl s, m, (onlyStep m).mpr rfl, rel⟩,
          fun _ => ⟨rfl, onlyStep⟩⟩
    · have stale : m.route (linkFailure f).ipv6 (linkFailure f).destination (linkFailure f).tos ≠
          some (linkFailure f).nextHop := by
        simp only [linkFailure]
        rw [found]
        intro e
        simp only [Option.some.injEq] at e
        exact hit (by simp [isV6_of_addr e, e])
      have hf : (isV6 g == isV6 f.next_hop && addr g == addr f.next_hop) = false := by
        simpa using hit
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨true, s, rfl, ⟨rfl, HandlesStep.refl s, m,
        (IpSpec.linkFailureStale_admitted _ m _ stale rel.fits m).mpr rfl, rel⟩, by simp⟩

/-- `step` runs `link_failure` for its message. -/
theorem step_link_failure {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (f : engine.LinkFailure) :
    engine.Ip.step inst s (.LinkFailure f) = engine.Ip.link_failure inst s f := rfl

/-- A lower step is a call of a run. -/
theorem CallStep.of_lower {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    {s s' : engine.Ip B Q S F H} {m : IpSpec.Machine} {call : Call B} {message : IpSpec.Message}
    (rel : Rel bytes s m) (runs : call.next inst s = ok s')
    (low : LowerStep bytes s m message s') :
    ∃ m', CallStep bytes inst call message s m s' m' := by
  obtain ⟨cfg, hs, m', adm, rel'⟩ := low
  exact ⟨m', runs, cfg, rel, rel', adm, hs⟩

/-- A link failure is a call of a run, taken or refused. -/
theorem CallStep.of_link_failure {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    {s s' : engine.Ip B Q S F H} {m : IpSpec.Machine} (rel : Rel bytes s m) {f : engine.LinkFailure}
    {r : Bool} (runs : engine.Ip.link_failure inst s f = ok (r, s')) :
    ∃ m', CallStep bytes inst (.step (.LinkFailure f)) (.linkFailure (linkFailure f)) s m s' m' := by
  obtain ⟨r2, s2, go, low, -⟩ := link_failure_refines bytes inst s m rel f
  rw [runs] at go
  simp only [ok.injEq, Prod.mk.injEq] at go
  obtain ⟨-, hs⟩ := go
  subst hs
  exact CallStep.of_lower bytes rel (Call.next_step (by rw [step_link_failure]; exact runs)) low

end Reroute

end IpRust

#print axioms IpRust.clear_probes_spec
#print axioms IpRust.move_route_spec
#print axioms IpRust.reroute_spec
#print axioms IpRust.mark_rel
#print axioms IpRust.reroute_rel
#print axioms IpRust.gateway_failed_taken
#print axioms IpRust.gateway_failed_cases
#print axioms IpRust.advise_refines
#print axioms IpRust.CallStep.of_advise
#print axioms IpRust.link_failure_refines
#print axioms IpRust.CallStep.of_link_failure
