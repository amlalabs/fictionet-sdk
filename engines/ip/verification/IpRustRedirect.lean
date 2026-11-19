import IpRustReroute
import IpRustSizes

/-! # The lookups of a Redirect

`redirect_freeing` (`src/send.rs`) discards a Redirect that is not
`IpSpec.RedirectValid`: one whose new gateway is of the other family, one
that names no route cache entry through its sender (`redirected`,
`redirected_routes`), or an IPv4 one whose new gateway is on no connected
network (`Config.on_local_net4`). These are the leaves of
`redirect_refines`: under the views they are the spec's tests. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

set_option linter.unusedSimpArgs false

namespace IpRust

/-- The scan of the host's IPv4 addresses from `i`: whether one of them is
on the new gateway's network (`IpSpec.sameNet4`, its mask). -/
theorem on_local_net4_loop_spec (c : config.Config) (Q S F H : Usize) (g : U32) (n : Usize)
    (hn : n.val ≤ 8) :
    ∀ k (i : Usize), n.val - i.val = k → i.val ≤ n.val →
      engine.Config.on_local_net4_loop c.local4 c.broadcast4 c.groups4 c.own6 c.anycast6
        c.groups6 c.on_link6 c.gateways4 c.gateways6 c.upper4 c.upper6 c.known_option6 c.mtu4
        c.mtu6 c.emtu4 c.emtu6 c.timeout4 c.slots c.mdl_beyond_minute c.default_ttl
        c.default_hop_limit c.error_rate c.error_burst c.probe_interval c.unreachable6
        c.discover4 c.discover6 c.pmtu_age c.state_budget c.id_seed g n i =
      ok (((c.local4.items.val.take n.val).drop i.val).any
        (fun x => IpSpec.sameNet4 (conf c Q S F H) (a4 x.address) (a4 g))) := by
  have length := items_length c.local4
  intro k
  induction k with
  | zero =>
    intro i hk hi
    unfold engine.Config.on_local_net4_loop
    have stop : ¬ i < n := fun h => by have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [stop, ↓reduceIte, drop_past _ n.val i.val (by omega)]
    simp
  | succ k ih =>
    intro i hk hi
    unfold engine.Config.on_local_net4_loop
    have go : i < n := (UScalar.lt_equiv _ _).mpr (by omega)
    have inside : i.val < c.local4.items.val.length := by omega
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Array.index_usize_spec c.local4.items i inside)
    simp only [go, ↓reduceIte, hx, bind_ok]
    rw [show engine.Config.same_net4 _ x.address g = _ from same_net4_spec c Q S F H x.address g,
      bind_ok]
    rw [split_at _ n.val i.val (by omega) (by omega)]
    by_cases near : IpSpec.sameNet4 (conf c Q S F H) (a4 x.address) (a4 g) = true
    · simp [near, ← hxv]
    · simp only [near, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨j, hj, hjv⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      simp only [hj, bind_ok]
      have hjv' : j.val = i.val + 1 := by simpa using hjv
      rw [ih j (by omega) (by omega), hjv']
      simp [← hxv, near]

/-- `on_local_net4` is the IPv4 clause of `RedirectValid`: the new gateway
is on the network of one of the host's addresses (RFC 1122 3.2.2.2). -/
theorem on_local_net4_spec (c : config.Config) (Q S F H : Usize) (g : U32) :
    ∃ b, engine.Config.on_local_net4 c g = ok b ∧
      (b = true ↔ ∃ a, (conf c Q S F H).local4 a = true ∧
        IpSpec.sameNet4 (conf c Q S F H) a (a4 g) = true) := by
  unfold engine.Config.on_local_net4
  obtain ⟨n, hn, hnv⟩ := count_spec config.Local4.Insts.CoreMarkerCopy c.local4
  rw [hn, bind_ok, on_local_net4_loop_spec c Q S F H g n (by omega) _ 0#usize rfl (by simp)]
  refine ⟨_, rfl, ?_⟩
  have z : (0#usize).val = 0 := by simp
  rw [z, List.drop_zero, hnv, ← listed_eq]
  simp only [List.any_eq_true, conf]
  constructor
  · rintro ⟨x, mem, near⟩
    exact ⟨a4 x.address, ⟨x, mem, by simp⟩, near⟩
  · rintro ⟨a, loc, near⟩
    obtain ⟨x, mem, e⟩ := loc
    have e' : a = a4 x.address := by simpa using e
    subst e'
    exact ⟨x, mem, near⟩

/-- A route cache row a Redirect names, as the spec's `Route.redirected` of
its view. -/
def redir (sender destination : types.Address) (tos : Option U8) (r : engine.Route) : Bool :=
  (route r).redirected (isV6 destination) (addr sender) (addr destination) (tos.map (·.val))

/-- `redirected` is the spec's `Route.redirected`: the row's gateway is the
sender, its destination the Redirect's, and, for a Redirect for the TOS and
Host, its TOS the Redirect's. -/
theorem redirected_spec (r : engine.Route) (sender destination : types.Address)
    (tos : Option U8) :
    send.redirected r sender destination tos = ok (redir sender destination tos r) := by
  unfold send.redirected redir
  rw [same_spec, bind_ok]
  by_cases hg : addr r.gateway = addr sender
  · have hv := isV6_of_addr hg
    cases tos with
    | none =>
      simp only [hg, hv, beq_self_eq_true, Bool.and_self, ↓reduceIte, same_spec]
      simp only [IpSpec.Route.redirected, route, Option.map_none, Bool.and_true]
      congr 1
      cases isV6 r.destination == isV6 destination <;> cases addr r.destination == addr destination <;>
        simp [hg]
    | some t =>
      simp only [hg, hv, beq_self_eq_true, Bool.and_self, ↓reduceIte, route_on_spec]
      simp only [IpSpec.Route.redirected, IpSpec.Route.on, route, Option.map_some]
      congr 1
      cases isV6 r.destination == isV6 destination <;> cases addr r.destination == addr destination <;>
        simp [hg]
  · have hf : (isV6 r.gateway == isV6 sender && addr r.gateway == addr sender) = false := by
      simp [hg]
    rw [hf]
    simp [IpSpec.Route.redirected, route, hg]

/-- A row the Redirect names whose gateway is not the new one: it changes
gateway and gets a notice. -/
def changes (sender destination : types.Address) (tos : Option U8) (gateway : types.Address)
    (r : engine.Route) : Bool :=
  redir sender destination tos r && !sameAs gateway r.gateway

theorem redirected_routes_loop_spec {B Draft : Type} {Q S F H : Usize}
    (inst : buffer.Buffer B Draft) (s : engine.Ip B Q S F H) {xs : List engine.Route}
    (h : RowsHolds s.routes xs) (sender destination : types.Address) (tos : Option U8)
    (gateway : types.Address) :
    ∀ k (named chg octets : U64) (i : Usize), xs.length - i.val = k → i.val ≤ xs.length →
      named.val + ((xs.drop i.val).filter (redir sender destination tos)).length < 2 ^ 64 →
      chg.val + ((xs.drop i.val).filter (changes sender destination tos gateway)).length <
        2 ^ 64 →
      octets.val + (((xs.drop i.val).filter (changes sender destination tos gateway)).map
        (moveCharge gateway)).sum < 2 ^ 64 →
      ∃ a b c, send.Ip.redirected_routes_loop inst s sender destination tos gateway named chg
          octets i = ok (a, b, c) ∧
        a.val = named.val + ((xs.drop i.val).filter (redir sender destination tos)).length ∧
        b.val = chg.val + ((xs.drop i.val).filter (changes sender destination tos gateway)).length ∧
        c.val = octets.val + (((xs.drop i.val).filter (changes sender destination tos gateway)).map
          (moveCharge gateway)).sum
  | k, named, chg, octets, i, hk, hi, hb1, hb2, hb3 => by
    rw [send.Ip.redirected_routes_loop]
    have hl := h.1
    by_cases lt : i < s.routes.len
    · have lt' : i.val < xs.length := by have := (UScalar.lt_equiv _ _).mp lt; omega
      have drop : xs.drop i.val = xs[i.val] :: xs.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons lt']
      rw [drop] at hb1 hb2 hb3 ⊢
      obtain ⟨i2, hi2, hv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      simp at hv
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte, route_at_spec inst s h i lt',
        redirected_spec]
      by_cases hit : redir sender destination tos xs[i.val] = true
      · obtain ⟨n1, hn1, hn1v⟩ := ok_of_spec (UScalar.add_spec (x := named) (y := 1#u64)
          (by simp only [List.filter_cons, hit, ↓reduceIte, List.length_cons] at hb1; scalar_tac))
        simp at hn1v
        by_cases same : sameAs gateway xs[i.val].gateway = true
        · have nc : changes sender destination tos gateway xs[i.val] = false := by
            simp [changes, same]
          simp only [List.filter_cons, hit, nc, ↓reduceIte, Bool.false_eq_true,
            List.length_cons] at hb1 hb2 hb3 ⊢
          obtain ⟨a, b, c, run, ha, hb, hc⟩ := redirected_routes_loop_spec inst s h sender
            destination tos gateway (k - 1) n1 chg octets i2 (by omega) (by omega)
            (by rw [hv, hn1v]; omega) (by rw [hv]; omega) (by rw [hv]; omega)
          refine ⟨a, b, c, ?_, by rw [ha, hn1v, hv]; omega, by rw [hb, hv], by rw [hc, hv]⟩
          have same' : isV6 xs[i.val].gateway = isV6 gateway ∧
              addr xs[i.val].gateway = addr gateway := by simpa [sameAs] using same
          simp [hit, hn1, same_spec, same', hi2, run]
        · have nc : changes sender destination tos gateway xs[i.val] = true := by
            simp [changes, hit, same]
          simp only [List.filter_cons, hit, nc, ↓reduceIte, List.length_cons, List.map_cons,
            List.sum_cons] at hb1 hb2 hb3 ⊢
          obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (UScalar.add_spec (x := chg) (y := 1#u64)
            (by scalar_tac))
          obtain ⟨d, hd, hdv⟩ := octets_addr xs[i.val].destination
          obtain ⟨w, hw, hwv⟩ := octets_addr gateway
          have dl := length_addr xs[i.val].destination
          have wl := length_addr gateway
          have d16 : d.val ≤ 16 := by rw [hdv, dl]; split <;> simp
          have w16 : w.val ≤ 16 := by rw [hwv, wl]; split <;> simp
          obtain ⟨e1, he1, he1v⟩ := ok_of_spec (UScalar.add_spec (x := 1#u64) (y := d)
            (by scalar_tac))
          obtain ⟨e2, he2, he2v⟩ := ok_of_spec (UScalar.add_spec (x := e1) (y := w)
            (by simp at he1v; scalar_tac))
          have charge : e2.val = moveCharge gateway xs[i.val] := by
            simp at he1v he2v; simp only [moveCharge, ← hdv, ← hwv]; omega
          obtain ⟨o1, ho1, ho1v⟩ := ok_of_spec (UScalar.add_spec (x := octets) (y := e2)
            (by rw [charge]; scalar_tac))
          simp at hc1v ho1v
          obtain ⟨a, b, c, run, ha, hb, hc⟩ := redirected_routes_loop_spec inst s h sender
            destination tos gateway (k - 1) n1 c1 o1 i2 (by omega) (by omega)
            (by rw [hv, hn1v]; omega) (by rw [hv, hc1v]; omega)
            (by rw [hv, ho1v, charge]; omega)
          refine ⟨a, b, c, ?_, by rw [ha, hn1v, hv]; omega, by rw [hb, hc1v, hv]; omega,
            by rw [hc, ho1v, hv, charge]; omega⟩
          have same' : ¬ (isV6 xs[i.val].gateway = isV6 gateway ∧
              addr xs[i.val].gateway = addr gateway) := by simpa [sameAs] using same
          simp [hit, hn1, same_spec, eq_false same', hc1, hd, he1, hw, he2, ho1, hi2, run]
      · have hf : redir sender destination tos xs[i.val] = false := by simpa using hit
        have nc : changes sender destination tos gateway xs[i.val] = false := by
          simp [changes, hf]
        simp only [List.filter_cons, hf, nc, Bool.false_eq_true, ↓reduceIte] at hb1 hb2 hb3 ⊢
        obtain ⟨a, b, c, run, ha, hb, hc⟩ := redirected_routes_loop_spec inst s h sender
          destination tos gateway (k - 1) named chg octets i2 (by omega) (by omega)
          (by rw [hv]; omega) (by rw [hv]; omega) (by rw [hv]; omega)
        refine ⟨a, b, c, ?_, by rw [ha, hv], by rw [hb, hv], by rw [hc, hv]⟩
        simp [hf, hi2, run]
    · have ge : xs.length ≤ i.val := by
        have : ¬ s.routes.len.val > i.val := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        omega
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte, List.drop_eq_nil_of_le ge,
        List.filter_nil, List.length_nil, Nat.add_zero, List.map_nil, List.sum_nil]
      exact ⟨named, chg, octets, rfl, rfl, rfl, rfl⟩
  termination_by k => k
  decreasing_by all_goals omega


/-! ## The moves of a Redirect -/

/-- A row after a Redirect to `gateway`: a row it names whose gateway is not
`gateway` takes it, any other stays (`IpSpec.Machine.redirect`'s map). -/
def redirTo (sender destination : types.Address) (tos : Option U8) (gateway : types.Address)
    (r : engine.Route) : engine.Route :=
  if changes sender destination tos gateway r then { r with gateway := gateway } else r

set_option maxHeartbeats 1000000 in
/-- The moving scan of a Redirect to an IPv4 gateway, from row `j`, with the
rows before `j` moved, their notices queued and charged, and their paths'
probes voided. -/
theorem redirect_loop0_spec {B Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (sender destination : types.Address) (tos : Option U8) (g : U32) {xs : List engine.Route}
    {ys : List (engine.Output B)} {ps : List engine.PathMtu} (st0 : Nat)
    (room : ys.length + (xs.filter (changes sender destination tos (.V4 g))).length ≤ Q.val)
    (small : st0 + ((xs.filter (changes sender destination tos (.V4 g))).map
      (moveCharge (.V4 g))).sum < 2 ^ 64) :
    ∀ k (self : engine.Ip B Q S F H) (j : Usize),
      RowsHolds self.routes ((xs.take j.val).map (redirTo sender destination tos (.V4 g)) ++
        xs.drop j.val) →
      QueueProofs.Holds self.received (ys ++ notices (.V4 g)
        ((xs.take j.val).filter (changes sender destination tos (.V4 g)))) →
      RowsHolds self.paths (ps.map (clearAll
        ((xs.take j.val).filter (changes sender destination tos (.V4 g))))) →
      self.storage.val = st0 + (((xs.take j.val).filter
        (changes sender destination tos (.V4 g))).map (moveCharge (.V4 g))).sum →
      xs.length - j.val = k → j.val ≤ xs.length →
      ∃ r' q' p' st, send.Ip.redirect_freeing_loop0 inst self sender destination tos g j =
          ok (fieldsOf { self with routes := r', received := q', paths := p', storage := st }) ∧
        RowsHolds r' (xs.map (redirTo sender destination tos (.V4 g))) ∧
        QueueProofs.Holds q' (ys ++ notices (.V4 g)
          (xs.filter (changes sender destination tos (.V4 g)))) ∧
        RowsHolds p' (ps.map (clearAll (xs.filter (changes sender destination tos (.V4 g))))) ∧
        st.val = st0 + ((xs.filter (changes sender destination tos (.V4 g))).map
          (moveCharge (.V4 g))).sum
  | k, self, j, hr, hq, hp, hs, hk, hj => by
    rw [send.Ip.redirect_freeing_loop0]
    have hl := hr.1
    simp only [List.length_append, List.length_map, List.length_take, List.length_drop] at hl
    by_cases lt : j < self.routes.len
    · have lt' : j.val < xs.length := by have := (UScalar.lt_equiv _ _).mp lt; omega
      obtain ⟨now', next⟩ := take_drop_cons (redirTo sender destination tos (.V4 g)) xs j.val lt'
      have h0 := hr
      rw [now'] at h0
      have len : ((xs.take j.val).map (redirTo sender destination tos (.V4 g))).length = j.val := by
        simp; omega
      have at_ : ((xs.take j.val).map (redirTo sender destination tos (.V4 g)) ++
          xs[j.val] :: xs.drop (j.val + 1))[j.val]'(by simp; omega) = xs[j.val] := by
        rw [List.getElem_append_right (by omega)]
        simp [Nat.min_eq_left lt'.le]
      have ra := route_at_spec inst { self with routes := self.routes } h0 j (by simp; omega)
      rw [at_] at ra
      obtain ⟨j2, hj2, hv⟩ := ok_of_spec (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
      simp at hv
      have bounds := take_filter_le (changes sender destination tos (.V4 g)) (moveCharge (.V4 g))
        xs (j.val + 1)
      rw [take_filter_succ (changes sender destination tos (.V4 g)) xs j.val lt'] at bounds
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte]
      rw [show engine.Ip.route_at inst self j = ok (true, xs[j.val]) from ra, bind_ok]
      have tf := take_filter_succ (changes sender destination tos (.V4 g)) xs j.val lt'
      by_cases hit : changes sender destination tos (.V4 g) xs[j.val] = true
      · simp only [hit, ↓reduceIte, List.length_append, List.length_singleton, List.map_append,
          List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil] at bounds
        have hql := hq.1
        simp only [notices, List.length_append, List.length_map] at hql
        obtain ⟨r4, q4, p4, st4, mv, h4, hq4, hp4, hs4⟩ := move_route_spec inst self h0 hq
          (by simp only [notices, List.length_append, List.length_map]; omega) hp j
          (by simp; omega) xs[j.val] (.V4 g) (by rw [hs]; omega)
        have hmove : redirTo sender destination tos (.V4 g) xs[j.val] =
            { xs[j.val] with gateway := .V4 g } := by
          simp [redirTo, hit]
        have sm := set_middle ((xs.take j.val).map (redirTo sender destination tos (.V4 g)))
          (xs.drop (j.val + 1)) xs[j.val] { xs[j.val] with gateway := .V4 g }
        rw [len] at sm
        rw [sm, ← hmove, ← next] at h4
        simp only [hit, ↓reduceIte] at tf
        obtain ⟨r', q', p', st, run, hr', hq', hp', hst⟩ := redirect_loop0_spec inst sender
          destination tos g st0 room small (k - 1)
          { self with routes := r4, received := q4, paths := p4, storage := st4 } j2
          (by rw [hv]; exact h4)
          (by rw [hv, tf]; simpa [notices] using hq4)
          (by
            rw [hv, tf]
            rw [List.map_map] at hp4
            have : clearedBy xs[j.val] ∘ clearAll ((xs.take j.val).filter
                (changes sender destination tos (.V4 g))) =
                clearAll ((xs.take j.val).filter (changes sender destination tos (.V4 g)) ++
                  [xs[j.val]]) := by
              funext e; exact clearedBy_clearAll _ _ e
            rw [this] at hp4
            exact hp4)
          (by
            rw [hv, tf, hs4, hs]
            simp [List.sum_append, moveCharge]
            omega)
          (by omega) (by omega)
        refine ⟨r', q', p', st, ?_, hr', hq', hp', hst⟩
        have hit' : redir sender destination tos xs[j.val] = true ∧
            ¬ (isV6 xs[j.val].gateway = isV6 (.V4 g : types.Address) ∧
              addr xs[j.val].gateway = addr (.V4 g)) := by
          simp only [changes, Bool.and_eq_true, Bool.not_eq_true'] at hit
          refine ⟨hit.1, ?_⟩
          have := hit.2
          simpa [sameAs] using this
        simp [redirected_spec, same_spec, hit'.1, hj2]
        split
        · rw [mv, bind_ok]; exact run
        · rename_i c; exact absurd (fun a b => hit'.2 ⟨a, b⟩) c
      · have hf : changes sender destination tos (.V4 g) xs[j.val] = false := by simpa using hit
        have hmove : redirTo sender destination tos (.V4 g) xs[j.val] = xs[j.val] := by
          simp [redirTo, hf]
        have h5 := h0
        rw [← hmove, ← next] at h5
        simp only [hf, Bool.false_eq_true, ↓reduceIte, List.append_nil] at tf
        obtain ⟨r', q', p', st, run, hr', hq', hp', hst⟩ := redirect_loop0_spec inst sender
          destination tos g st0 room small (k - 1) { self with routes := self.routes } j2
          (by rw [hv]; exact h5) (by rw [hv, tf]; exact hq) (by rw [hv, tf]; exact hp)
          (by rw [hv, tf]; exact hs) (by omega) (by omega)
        refine ⟨r', q', p', st, ?_, hr', hq', hp', hst⟩
        have hf' : ¬ (redir sender destination tos xs[j.val] = true ∧
            ¬ (isV6 xs[j.val].gateway = isV6 (.V4 g : types.Address) ∧
              addr xs[j.val].gateway = addr (.V4 g))) := by
          intro c
          apply hit
          simp only [changes, c.1, Bool.true_and, Bool.not_eq_true']
          by_contra d
          exact c.2 (by simpa [sameAs] using d)
        simp [redirected_spec, same_spec, hj2]
        split
        · rename_i c; exact absurd ⟨c.1, fun ⟨a, b⟩ => c.2 a b⟩ hf'
        · rw [bind_ok]; exact run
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

set_option maxHeartbeats 1000000 in
/-- The moving scan of a Redirect to an IPv6 gateway, from row `j`, with the
rows before `j` moved, their notices queued and charged, and their paths'
probes voided. -/
theorem redirect_loop1_spec {B Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (sender destination : types.Address) (tos : Option U8) (g : U128) {xs : List engine.Route}
    {ys : List (engine.Output B)} {ps : List engine.PathMtu} (st0 : Nat)
    (room : ys.length + (xs.filter (changes sender destination tos (.V6 g))).length ≤ Q.val)
    (small : st0 + ((xs.filter (changes sender destination tos (.V6 g))).map
      (moveCharge (.V6 g))).sum < 2 ^ 64) :
    ∀ k (self : engine.Ip B Q S F H) (j : Usize),
      RowsHolds self.routes ((xs.take j.val).map (redirTo sender destination tos (.V6 g)) ++
        xs.drop j.val) →
      QueueProofs.Holds self.received (ys ++ notices (.V6 g)
        ((xs.take j.val).filter (changes sender destination tos (.V6 g)))) →
      RowsHolds self.paths (ps.map (clearAll
        ((xs.take j.val).filter (changes sender destination tos (.V6 g))))) →
      self.storage.val = st0 + (((xs.take j.val).filter
        (changes sender destination tos (.V6 g))).map (moveCharge (.V6 g))).sum →
      xs.length - j.val = k → j.val ≤ xs.length →
      ∃ r' q' p' st, send.Ip.redirect_freeing_loop1 inst self sender destination tos g j =
          ok (fieldsOf { self with routes := r', received := q', paths := p', storage := st }) ∧
        RowsHolds r' (xs.map (redirTo sender destination tos (.V6 g))) ∧
        QueueProofs.Holds q' (ys ++ notices (.V6 g)
          (xs.filter (changes sender destination tos (.V6 g)))) ∧
        RowsHolds p' (ps.map (clearAll (xs.filter (changes sender destination tos (.V6 g))))) ∧
        st.val = st0 + ((xs.filter (changes sender destination tos (.V6 g))).map
          (moveCharge (.V6 g))).sum
  | k, self, j, hr, hq, hp, hs, hk, hj => by
    rw [send.Ip.redirect_freeing_loop1]
    have hl := hr.1
    simp only [List.length_append, List.length_map, List.length_take, List.length_drop] at hl
    by_cases lt : j < self.routes.len
    · have lt' : j.val < xs.length := by have := (UScalar.lt_equiv _ _).mp lt; omega
      obtain ⟨now', next⟩ := take_drop_cons (redirTo sender destination tos (.V6 g)) xs j.val lt'
      have h0 := hr
      rw [now'] at h0
      have len : ((xs.take j.val).map (redirTo sender destination tos (.V6 g))).length = j.val := by
        simp; omega
      have at_ : ((xs.take j.val).map (redirTo sender destination tos (.V6 g)) ++
          xs[j.val] :: xs.drop (j.val + 1))[j.val]'(by simp; omega) = xs[j.val] := by
        rw [List.getElem_append_right (by omega)]
        simp [Nat.min_eq_left lt'.le]
      have ra := route_at_spec inst { self with routes := self.routes } h0 j (by simp; omega)
      rw [at_] at ra
      obtain ⟨j2, hj2, hv⟩ := ok_of_spec (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
      simp at hv
      have bounds := take_filter_le (changes sender destination tos (.V6 g)) (moveCharge (.V6 g))
        xs (j.val + 1)
      rw [take_filter_succ (changes sender destination tos (.V6 g)) xs j.val lt'] at bounds
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte]
      rw [show engine.Ip.route_at inst self j = ok (true, xs[j.val]) from ra, bind_ok]
      have tf := take_filter_succ (changes sender destination tos (.V6 g)) xs j.val lt'
      by_cases hit : changes sender destination tos (.V6 g) xs[j.val] = true
      · simp only [hit, ↓reduceIte, List.length_append, List.length_singleton, List.map_append,
          List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil] at bounds
        have hql := hq.1
        simp only [notices, List.length_append, List.length_map] at hql
        obtain ⟨r4, q4, p4, st4, mv, h4, hq4, hp4, hs4⟩ := move_route_spec inst self h0 hq
          (by simp only [notices, List.length_append, List.length_map]; omega) hp j
          (by simp; omega) xs[j.val] (.V6 g) (by rw [hs]; omega)
        have hmove : redirTo sender destination tos (.V6 g) xs[j.val] =
            { xs[j.val] with gateway := .V6 g } := by
          simp [redirTo, hit]
        have sm := set_middle ((xs.take j.val).map (redirTo sender destination tos (.V6 g)))
          (xs.drop (j.val + 1)) xs[j.val] { xs[j.val] with gateway := .V6 g }
        rw [len] at sm
        rw [sm, ← hmove, ← next] at h4
        simp only [hit, ↓reduceIte] at tf
        obtain ⟨r', q', p', st, run, hr', hq', hp', hst⟩ := redirect_loop1_spec inst sender
          destination tos g st0 room small (k - 1)
          { self with routes := r4, received := q4, paths := p4, storage := st4 } j2
          (by rw [hv]; exact h4)
          (by rw [hv, tf]; simpa [notices] using hq4)
          (by
            rw [hv, tf]
            rw [List.map_map] at hp4
            have : clearedBy xs[j.val] ∘ clearAll ((xs.take j.val).filter
                (changes sender destination tos (.V6 g))) =
                clearAll ((xs.take j.val).filter (changes sender destination tos (.V6 g)) ++
                  [xs[j.val]]) := by
              funext e; exact clearedBy_clearAll _ _ e
            rw [this] at hp4
            exact hp4)
          (by
            rw [hv, tf, hs4, hs]
            simp [List.sum_append, moveCharge]
            omega)
          (by omega) (by omega)
        refine ⟨r', q', p', st, ?_, hr', hq', hp', hst⟩
        have hit' : redir sender destination tos xs[j.val] = true ∧
            ¬ (isV6 xs[j.val].gateway = isV6 (.V6 g : types.Address) ∧
              addr xs[j.val].gateway = addr (.V6 g)) := by
          simp only [changes, Bool.and_eq_true, Bool.not_eq_true'] at hit
          refine ⟨hit.1, ?_⟩
          have := hit.2
          simpa [sameAs] using this
        simp [redirected_spec, same_spec, hit'.1, hj2]
        split
        · rw [mv, bind_ok]; exact run
        · rename_i c; exact absurd (fun a b => hit'.2 ⟨a, b⟩) c
      · have hf : changes sender destination tos (.V6 g) xs[j.val] = false := by simpa using hit
        have hmove : redirTo sender destination tos (.V6 g) xs[j.val] = xs[j.val] := by
          simp [redirTo, hf]
        have h5 := h0
        rw [← hmove, ← next] at h5
        simp only [hf, Bool.false_eq_true, ↓reduceIte, List.append_nil] at tf
        obtain ⟨r', q', p', st, run, hr', hq', hp', hst⟩ := redirect_loop1_spec inst sender
          destination tos g st0 room small (k - 1) { self with routes := self.routes } j2
          (by rw [hv]; exact h5) (by rw [hv, tf]; exact hq) (by rw [hv, tf]; exact hp)
          (by rw [hv, tf]; exact hs) (by omega) (by omega)
        refine ⟨r', q', p', st, ?_, hr', hq', hp', hst⟩
        have hf' : ¬ (redir sender destination tos xs[j.val] = true ∧
            ¬ (isV6 xs[j.val].gateway = isV6 (.V6 g : types.Address) ∧
              addr xs[j.val].gateway = addr (.V6 g))) := by
          intro c
          apply hit
          simp only [changes, c.1, Bool.true_and, Bool.not_eq_true']
          by_contra d
          exact c.2 (by simpa [sameAs] using d)
        simp [redirected_spec, same_spec, hj2]
        split
        · rename_i c; exact absurd ⟨c.1, fun ⟨a, b⟩ => c.2 a b⟩ hf'
        · rw [bind_ok]; exact run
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
end IpRust

#print axioms IpRust.on_local_net4_spec
#print axioms IpRust.redirected_spec
#print axioms IpRust.redirected_routes_loop_spec
#print axioms IpRust.redirect_loop0_spec
#print axioms IpRust.redirect_loop1_spec
