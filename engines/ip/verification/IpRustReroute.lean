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
def moveCharge (n : types.Address) (r : engine.Route) : Nat :=
  1 + (addr r.destination).length + (addr n).length

/-- `move_route` sets the row, queues the change notice and charges it, and
voids the pending probes of the route's paths. -/
theorem move_route_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (self : engine.Ip B Q S F H) {rs : List engine.Route} (hr : RowsHolds self.routes rs)
    {ys : List (engine.Output B)} (hq : QueueProofs.Holds self.received ys)
    (room : ys.length < Q.val) {ps : List engine.PathMtu} (hp : RowsHolds self.paths ps)
    (at_ : Usize) (hat : at_.val < rs.length) (r : engine.Route) (gw : types.Address)
    (small : self.storage.val + moveCharge gw r < 2 ^ 64) :
    ∃ r' q' p' st, engine.Ip.move_route inst self at_ r gw =
        ok { self with routes := r', received := q', paths := p', storage := st } ∧
      RowsHolds r' (rs.set at_.val { r with gateway := gw }) ∧
      QueueProofs.Holds q' (ys ++ [.RouteChanged r.destination r.tos gw]) ∧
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
  obtain ⟨res, q, push, cases⟩ := QueueProofs.push_spec self.received ys hq
    (.RouteChanged r.destination r.tos gw)
  rcases cases with ⟨_, rfl, hq'⟩ | ⟨long, -, -⟩
  · have c1v : c1.val = moveCharge gw r := by
      simp at hc1v; simp only [moveCharge]; omega
    obtain ⟨st, hst, hstv⟩ := ok_of_spec (UScalar.add_spec (x := self.storage) (y := c1) (by
      rw [c1v]; scalar_tac))
    obtain ⟨p', hp', holds⟩ := clear_probes_spec inst
      { self with storage := st, received := q, routes := r1 } hp r
    refine ⟨r1, q, p', st, ?_, h1, hq', holds, by rw [hstv, c1v]⟩
    unfold engine.Ip.move_route
    simp [hr1, charge, hc1, push, core.result.Result.is_ok, hst, hp']
  · omega

/-! ## Every move (`reroute`) -/

/-- A route after `g` failed and the engine chose `n`: a route through `g`
goes through `n`, any other stays. -/
def moveTo (g n : types.Address) (r : engine.Route) : engine.Route :=
  if through g r then { r with gateway := n } else r

/-- The change notices of the moved routes, in row order. -/
def notices (n : types.Address) (L : List engine.Route) : List (engine.Output B) :=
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
    (g n : types.Address) (ne : addr n ≠ addr g) {xs : List engine.Route}
    {ys : List (engine.Output B)} {ps : List engine.PathMtu} (st0 : Nat)
    (room : ys.length + (xs.filter (through g)).length ≤ Q.val)
    (small : st0 + ((xs.filter (through g)).map (moveCharge n)).sum < 2 ^ 64) :
    ∀ k (self : engine.Ip B Q S F H) (j : Usize),
      RowsHolds self.routes ((xs.take j.val).map (moveTo g n) ++ xs.drop j.val) →
      QueueProofs.Holds self.received (ys ++ notices n ((xs.take j.val).filter (through g))) →
      RowsHolds self.paths (ps.map (clearAll ((xs.take j.val).filter (through g)))) →
      self.storage.val = st0 + (((xs.take j.val).filter (through g)).map (moveCharge n)).sum →
      xs.length - j.val = k → j.val ≤ xs.length →
      ∃ r' q' p' st, engine.Ip.reroute_loop inst self g n j =
          ok (fieldsOf { self with routes := r', received := q', paths := p', storage := st }) ∧
        RowsHolds r' (xs.map (moveTo g n)) ∧
        QueueProofs.Holds q' (ys ++ notices n (xs.filter (through g))) ∧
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
        have hql := hq.1
        simp only [notices, List.length_append, List.length_map] at hql
        obtain ⟨r4, q4, p4, st4, mv, h4, hq4, hp4, hs4⟩ := move_route_spec inst self h0 hq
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
        obtain ⟨r', q', p', st, run, hr', hq', hp', hst⟩ := reroute_loop_spec inst g n ne st0 room
          small (k - 1) { self with routes := r4, received := q4, paths := p4, storage := st4 } j2
          (by rw [hv]; exact h4)
          (by rw [hv, tf]; simpa [notices] using hq4)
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
        refine ⟨r', q', p', st, ?_, hr', hq', hp', hst⟩
        have ne' : addr g ≠ addr n := Ne.symm ne
        simp [same_spec, gw, ne', mv, hj2, run]
      · have hf : through g xs[j.val] = false := by simpa using hit
        have hmove : moveTo g n xs[j.val] = xs[j.val] := by simp [moveTo, hf]
        have h5 := h0
        rw [← hmove, ← next] at h5
        have tf := take_filter_succ (through g) xs j.val lt'
        simp only [hf, Bool.false_eq_true, ↓reduceIte, List.append_nil] at tf
        obtain ⟨r', q', p', st, run, hr', hq', hp', hst⟩ := reroute_loop_spec inst g n ne st0 room
          small (k - 1) { self with routes := self.routes } j2
          (by rw [hv]; exact h5) (by rw [hv, tf]; exact hq) (by rw [hv, tf]; exact hp)
          (by rw [hv, tf]; exact hs) (by omega) (by omega)
        refine ⟨r', q', p', st, ?_, hr', hq', hp', hst⟩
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
      refine ⟨self.routes, self.received, self.paths, self.storage, ?_, hr, hq, hp, hs⟩
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte]
      rfl
  termination_by k => k
  decreasing_by all_goals omega

/-- `reroute` moves every route through `g` to `n`, queues and charges one
notice per moved route in row order, and voids the probes of their paths. -/
theorem reroute_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (self : engine.Ip B Q S F H) (g n : types.Address) (ne : addr n ≠ addr g)
    {xs : List engine.Route} (hr : RowsHolds self.routes xs)
    {ys : List (engine.Output B)} (hq : QueueProofs.Holds self.received ys)
    {ps : List engine.PathMtu} (hp : RowsHolds self.paths ps)
    (room : ys.length + (xs.filter (through g)).length ≤ Q.val)
    (small : self.storage.val + ((xs.filter (through g)).map (moveCharge n)).sum < 2 ^ 64) :
    ∃ r' q' p' st, engine.Ip.reroute inst self g n =
        ok { self with routes := r', received := q', paths := p', storage := st } ∧
      RowsHolds r' (xs.map (moveTo g n)) ∧
      QueueProofs.Holds q' (ys ++ notices n (xs.filter (through g))) ∧
      RowsHolds p' (ps.map (clearAll (xs.filter (through g)))) ∧
      st.val = self.storage.val + ((xs.filter (through g)).map (moveCharge n)).sum := by
  have none_ : (xs.take 0).filter (through g) = [] := by simp
  obtain ⟨r', q', p', st, run, hr', hq', hp', hst⟩ := reroute_loop_spec inst g n ne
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
  refine ⟨r', q', p', st, ?_, hr', hq', hp', hst⟩
  unfold engine.Ip.reroute
  rw [run]
  simp [fieldsOf]

end Reroute

end IpRust

#print axioms IpRust.clear_probes_spec
