import IpRustRedirect

/-! # A Redirect, two-sided

`send.Ip.redirect` (an upper message: a Redirect a trusted protocol service
validated, RFC 1122 3.2.2.2, RFC 4861 8.1 and 8.3) against the spec's
`Transition.redirect` and `Transition.redirectBad`: `redirect_refines`.

The engine discards a Redirect that is not `IpSpec.RedirectValid` (new
gateway of the other family, no route cache entry through the sender for
the destination, an IPv4 gateway on no connected network) with nothing
changed: the spec's `redirectBad`, which drops it. A valid one is taken
exactly when `Machine.redirect`'s state fits: then the engine drops the
sender's failed mark, moves the named entries, queues a notice for each
whose gateway changed and voids their paths' pending probes, and is related
to that state; otherwise it refuses with nothing changed, and the spec
admits no step (`redirect_admitted`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

set_option linter.unusedSimpArgs false

namespace IpRust

/-- `redirect_on_net` is the on-link clause of `RedirectValid`, for a
sender and a new gateway of one family (a sender that names a route has
the route's family, `sender_family`). -/
theorem redirect_on_net_spec (c : config.Config) (Q S F H : Usize)
    (sender gateway : fictionet_core.net.header.Address) (fam : isV6 sender = isV6 gateway) :
    ∃ b, engine.Config.redirect_on_net c sender gateway = ok b ∧
      (b = true ↔ (isV6 gateway = false → ∃ a, (conf c Q S F H).local4 a = true ∧
        IpSpec.sameNet4 (conf c Q S F H) a (addr sender) = true ∧
        IpSpec.sameNet4 (conf c Q S F H) a (addr gateway) = true)) := by
  cases gateway with
  | V4 g =>
    cases sender with
    | V4 x =>
      obtain ⟨b, hb, iff⟩ := shares_local_net4_spec c Q S F H x g
      exact ⟨b, by simp only [engine.Config.redirect_on_net, hb], by simp [isV6, addr, iff]⟩
    | V6 x => simp [isV6] at fam
  | V6 g => exact ⟨true, rfl, by simp [isV6]⟩

/-- A row's change test is the spec's: named by the Redirect, and its
gateway's octets are not the new gateway's. -/
theorem changes_route (sender destination gateway : fictionet_core.net.header.Address) (tos : Option U8)
    (r : engine.Route) :
    changes sender destination tos gateway r =
      ((route r).redirected (isV6 destination) (addr sender) (addr destination) (tos.map (·.val)) &&
        (route r).gateway != addr gateway) := by
  unfold changes redir sameAs
  by_cases h : addr r.gateway = addr gateway
  · have v := isV6_of_addr h
    simp [route, h, v]
  · have h' : (addr r.gateway == addr gateway) = false := beq_eq_false_iff_ne.mpr h
    simp [route, h']
    exact fun _ => h

/-- A row after the Redirect, as the spec's entry. -/
theorem redirTo_route (sender destination gateway : fictionet_core.net.header.Address) (tos : Option U8)
    (r : engine.Route) :
    route (redirTo sender destination tos gateway r) =
      IpSpec.redirectTo (isV6 destination) (addr sender) (addr destination) (tos.map (·.val))
        (addr gateway) (route r) := by
  have hr : redir sender destination tos r = (route r).redirected (isV6 destination)
      (addr sender) (addr destination) (tos.map (·.val)) := rfl
  unfold redirTo IpSpec.redirectTo
  by_cases c : changes sender destination tos gateway r = true
  · have rd : (route r).redirected (isV6 destination) (addr sender) (addr destination)
        (tos.map (·.val)) = true := by
      rw [← hr]; simp only [changes, Bool.and_eq_true] at c; exact c.1
    simp only [c, rd, ↓reduceIte]
    rfl
  · simp only [c, Bool.false_eq_true, ↓reduceIte]
    by_cases rd : (route r).redirected (isV6 destination) (addr sender) (addr destination)
        (tos.map (·.val)) = true
    · simp only [rd, ↓reduceIte]
      have same : sameAs gateway r.gateway = true := by
        simp only [changes, Bool.and_eq_true, Bool.not_eq_true'] at c
        by_contra d
        exact c ⟨by rw [hr]; exact rd, by simpa using d⟩
      have e : addr r.gateway = addr gateway := by
        simp only [sameAs, Bool.and_eq_true, beq_iff_eq] at same; exact same.2
      simp [route, e]
    · simp [rd]

section Redirect

variable {B : Type} (bytes : B → List U8)

/-- A named row's gateway is the sender, so the sender is of the
destination's family (`Rel.routeFamily`). -/
theorem sender_family {Q S F H : Usize} {s : engine.Ip B Q S F H} {m : IpSpec.Machine}
    (rel : Rel bytes s m) {xs : List engine.Route} (hm : m.routes = xs.map route)
    {sender destination : fictionet_core.net.header.Address} {tos : Option U8} {r : engine.Route} (mem : r ∈ xs)
    (hit : redir sender destination tos r = true) : isV6 sender = isV6 destination := by
  have fam := rel.routeFamily (route r) (by rw [hm]; exact List.mem_map_of_mem mem)
  simp only [redir, IpSpec.Route.redirected, route, Bool.and_eq_true, beq_iff_eq] at hit
  simp only [route] at fam
  rw [length_addr] at fam
  have v : isV6 r.gateway = isV6 r.destination := by
    clear * - fam
    cases h1 : isV6 r.gateway <;> cases h2 : isV6 r.destination <;> simp_all
  rw [← isV6_of_addr hit.1.2, v]
  exact hit.1.1.1

/-- Under `Rel`, with the new gateway of the destination's family,
`redirected_routes` counts the rows the Redirect names, the rows whose
gateway changes, and the storage of their notices. -/
theorem redirected_routes_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    {xs : List engine.Route} (hr : RowsHolds s.routes xs) (hm : m.routes = xs.map route)
    (sender destination gateway : fictionet_core.net.header.Address) (tos : Option U8)
    (fam : isV6 gateway = isV6 destination) :
    ∃ a b c, send.Ip.redirected_routes inst s sender destination tos gateway = ok (a, b, c) ∧
      a.val = (xs.filter (redir sender destination tos)).length ∧
      b.val = (xs.filter (changes sender destination tos gateway)).length ∧
      c.val = ((xs.filter (changes sender destination tos gateway)).map
        (moveCharge gateway)).sum := by
  have each : ∀ r ∈ xs, changes sender destination tos gateway r = true →
      moveCharge gateway r = noticeCharge r := by
    intro r mem hit
    have rd : redir sender destination tos r = true := by
      simp only [changes, Bool.and_eq_true] at hit; exact hit.1
    have v : isV6 r.destination = isV6 destination := by
      simp only [redir, IpSpec.Route.redirected, route, Bool.and_eq_true, beq_iff_eq] at rd
      exact rd.1.1.1
    have fam' := rel.routeFamily (route r) (by rw [hm]; exact List.mem_map_of_mem mem)
    simp only [route] at fam'
    simp only [moveCharge, noticeCharge, fam', length_addr gateway, fam, v]
  -- The cache's rows and notices cost no more than its storage.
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
  have le : ((xs.filter (changes sender destination tos gateway)).map (moveCharge gateway)).sum ≤
      m.storage := by
    have eq : ((xs.filter (changes sender destination tos gateway)).map (moveCharge gateway)).sum =
        ((xs.filter (changes sender destination tos gateway)).map noticeCharge).sum := by
      congr 1
      apply List.map_congr_left
      intro r hr0
      obtain ⟨mem, hit⟩ := List.mem_filter.mp hr0
      exact each r mem hit
    have sub : ((xs.filter (changes sender destination tos gateway)).map noticeCharge).sum ≤
        (xs.map noticeCharge).sum := by
      have := List.Sublist.map noticeCharge
        (List.filter_sublist (p := changes sender destination tos gateway) (l := xs))
      exact this.sum_le_sum (fun _ _ => Nat.zero_le _)
    omega
  have st := rel.storage
  have below : s.storage.val < 2 ^ 64 := s.storage.hBounds
  have hH : xs.length < 2 ^ 64 := by
    have cnt : ∀ ys : List engine.Route, ys.length ≤ (ys.map noticeCharge).sum := by
      intro ys
      induction ys with
      | nil => simp
      | cons y ys ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons, noticeCharge]; omega
    have := cnt xs
    omega
  have c1 : (xs.filter (redir sender destination tos)).length ≤ xs.length :=
    List.length_filter_le _ _
  have c2 : (xs.filter (changes sender destination tos gateway)).length ≤ xs.length :=
    List.length_filter_le _ _
  have z : (0#usize).val = 0 := by simp
  have z64 : (0#u64).val = 0 := by simp
  obtain ⟨a, b, c, run, ha, hb, hc⟩ := redirected_routes_loop_spec inst s hr sender destination
    tos gateway _ 0#u64 0#u64 0#u64 0#usize rfl (by simp)
    (by rw [z, z64, List.drop_zero]; omega) (by rw [z, z64, List.drop_zero]; omega)
    (by rw [z, z64, List.drop_zero]; omega)
  refine ⟨a, b, c, run, ?_, ?_, ?_⟩
  · rw [ha, z64, z, List.drop_zero, Nat.zero_add]
  · rw [hb, z64, z, List.drop_zero, Nat.zero_add]
  · rw [hc, z64, z, List.drop_zero, Nat.zero_add]

/-- `fits_after` with nothing freed: whether `added` more fits the budget. -/
theorem fits_after_none {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (added : U64) :
    reassembly.Ip.fits_after inst s added 0#u64 =
      ok (decide (s.storage.val + added.val ≤ s.config.state_budget.val)) := by
  have room := rel.room
  unfold reassembly.Ip.fits_after
  have nonneg : s.storage ≥ 0#u64 := (UScalar.le_equiv _ _).mpr (by simp)
  simp only [nonneg, ↓reduceIte]
  obtain ⟨after, ha, hav⟩ := ok_of_spec (UScalar.sub_spec (x := s.storage) (y := 0#u64) (by simp))
  simp only [ha, bind_ok]
  have hav' : after.val = s.storage.val := by simpa using hav
  have under : ¬ after > s.config.state_budget := by
    intro h
    have := (UScalar.lt_equiv _ _).mp h
    omega
  simp only [under, ↓reduceIte]
  obtain ⟨left, hl, hlv⟩ := ok_of_spec
    (UScalar.sub_spec (x := s.config.state_budget) (y := after) (by omega))
  simp only [hl, bind_ok]
  congr 1
  have hlv' : left.val = s.config.state_budget.val - after.val := by
    exact hlv.1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    have := (UScalar.le_equiv _ _).mp h
    omega
  · intro h
    exact (UScalar.le_equiv _ _).mpr (by omega)

/-- The moves of a valid Redirect from the state with the sender's mark
taken out: the engine after them is related to `Machine.redirect`'s state. -/
theorem redirect_moves_rel {Q S F H : Usize} (s1 : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (sender destination gateway : fictionet_core.net.header.Address) (tos : Option U8)
    (rel1 : Rel bytes s1
      { m with failed := m.failed.filter (· != (isV6 destination, addr sender)) })
    (fam : isV6 gateway = isV6 destination)
    (fit : (m.redirect (isV6 destination) (addr sender) (addr destination) (tos.map (·.val))
      (addr gateway)).Fits (conf s1.config Q S F H))
    {xs : List engine.Route} (hm : m.routes = xs.map route)
    {ys : List (engine.Output B)} (hmq : m.received = ys.map (output bytes))
    (hin : ∀ x ∈ ys, OutputIn bytes x) (hfresh : ∀ x ∈ ys, HandleFresh bytes s1 x)
    {ps : List engine.PathMtu} (hmp : m.pathMtu = ps.map path)
    (r' : types.Rows engine.Route H) (q' : fictionet_core.queue.Queue engine.Pending Q)
    (o' : fictionet_core.queue.Queue (engine.Output B) Q)
    (p' : types.Rows engine.PathMtu H) (st : U64)
    (hr' : RowsHolds r' (xs.map (redirTo sender destination tos gateway)))
    (hq' : Upper bytes { s1 with received := q', outputs := o' } (ys ++ notices gateway
      (xs.filter (changes sender destination tos gateway))))
    (hp' : RowsHolds p' (ps.map (clearAll (xs.filter (changes sender destination tos gateway)))))
    (hst : st.val = s1.storage.val + ((xs.filter (changes sender destination tos gateway)).map
      (moveCharge gateway)).sum) :
    Rel bytes { s1 with routes := r', received := q', outputs := o', paths := p', storage := st }
      (m.redirect (isV6 destination) (addr sender) (addr destination) (tos.map (·.val))
        (addr gateway)) := by
  have one : (m.routes.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup := rel1.oneRoute
  have flt : (xs.filter (changes sender destination tos gateway)).map route =
      m.routes.filter (fun r => r.redirected (isV6 destination) (addr sender) (addr destination)
        (tos.map (·.val)) && r.gateway != addr gateway) := by
    rw [hm, List.filter_map]
    congr 1
    apply List.filter_congr
    intro r _
    simp only [Function.comp_apply]
    exact changes_route sender destination gateway tos r
  -- every named entry's gateway is as long as the new one
  have glen : ∀ r ∈ m.routes, r.redirected (isV6 destination) (addr sender) (addr destination)
      (tos.map (·.val)) = true → r.gateway.length = (addr gateway).length := by
    intro r mem hit
    have fam' := rel1.routeFamily r mem
    simp only [IpSpec.Route.redirected, Bool.and_eq_true, beq_iff_eq] at hit
    rw [fam', length_addr, fam, hit.1.1.1]
  have stm := IpSpec.redirect_storage m (isV6 destination) (addr sender) (addr destination)
    (tos.map (·.val)) (addr gateway) one glen
  have split := storage_failed_split (isV6 destination, addr sender) m.failed
  have st1 := rel1.storage
  have charges : ((xs.filter (changes sender destination tos gateway)).map
      (moveCharge gateway)).sum =
      IpSpec.storageList (fun r => r.destination.length + (addr gateway).length)
        (m.routes.filter (fun r => r.redirected (isV6 destination) (addr sender)
          (addr destination) (tos.map (·.val)) && r.gateway != addr gateway)) := by
    rw [← flt]
    simp only [IpSpec.storageList, Admission.charge, List.map_map]
    congr 1
    apply List.map_congr_left
    intro r _
    simp [moveCharge, route, Nat.add_assoc]
  have storage : (m.redirect (isV6 destination) (addr sender) (addr destination)
      (tos.map (·.val)) (addr gateway)).storage = st.val := by
    have m1 : ({ m with failed := m.failed.filter (· != (isV6 destination, addr sender)) } :
        IpSpec.Machine).storage + IpSpec.storageList (fun e => e.2.length)
          (m.failed.filter (· == (isV6 destination, addr sender))) = m.storage := by
      simp only [IpSpec.Machine.storage]
      omega
    rw [hst, ← st1, charges]
    omega
  rw [IpSpec.redirect_eq m _ _ _ _ _ one] at fit storage ⊢
  have keys : ∀ r, (IpSpec.redirectTo (isV6 destination) (addr sender) (addr destination)
      (tos.map (·.val)) (addr gateway) r).ipv6 = r.ipv6 ∧
      (IpSpec.redirectTo (isV6 destination) (addr sender) (addr destination)
        (tos.map (·.val)) (addr gateway) r).destination = r.destination ∧
      (IpSpec.redirectTo (isV6 destination) (addr sender) (addr destination)
        (tos.map (·.val)) (addr gateway) r).tos = r.tos := by
    intro r; unfold IpSpec.redirectTo; split <;> simp
  have pkeys : ∀ e ∈ IpSpec.clearedPaths m.routes (IpSpec.redirectTo (isV6 destination)
      (addr sender) (addr destination) (tos.map (·.val)) (addr gateway)) m.pathMtu,
      ∃ e0 ∈ m.pathMtu, e.ipv6 = e0.ipv6 ∧ e.source = e0.source ∧
        e.destination = e0.destination ∧ e.tos = e0.tos ∧ e.lastError = e0.lastError ∧
        e.lastIncrease = e0.lastIncrease ∧ e.lastProbe = e0.lastProbe := by
    intro e he
    unfold IpSpec.clearedPaths at he
    obtain ⟨e0, h0, rfl⟩ := List.mem_map.mp he
    refine ⟨e0, h0, ?_⟩
    split <;> simp
  exact
    { now := rel1.now, ttl := rel1.ttl, hopLimit := rel1.hopLimit
      errorCredit := rel1.errorCredit, errorSendCredit := rel1.errorSendCredit
      sizes := rel1.sizes
      received := ⟨ys ++ notices gateway (xs.filter (changes sender destination tos gateway)), hq',
        by
          simp only [hmq, List.map_append, notices, List.map_map, ← flt]
          congr 1
          apply List.map_congr_left
          intro r hr0
          have hit := (List.mem_filter.mp hr0).2
          rw [changes_route] at hit
          simp only [IpSpec.Route.redirected, Bool.and_eq_true, beq_iff_eq] at hit
          simp [output, route]
          exact hit.1.1.1.1.symm, by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hin x hx
          · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx; trivial, by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hfresh x hx
          · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx; trivial⟩
      transmitted := rel1.transmitted, icmp := rel1.icmp, delivered := rel1.delivered
      slots := rel1.slots, recent := rel1.recent, sent := rel1.sent
      paths := ⟨_, hp', by
          simp only [IpSpec.clearedPaths, hmp, List.map_map]
          apply List.map_congr_left
          intro e _
          have cond : (xs.filter (changes sender destination tos gateway)).any (fun r =>
                (route r).on (isV6 e.destination) (addr e.destination) e.tos.val) =
              (xs.map route).any (fun r => r.on (path e).ipv6 (path e).destination (path e).tos &&
                (IpSpec.redirectTo (isV6 destination) (addr sender) (addr destination)
                  (tos.map (·.val)) (addr gateway) r).gateway != r.gateway) := by
            rw [any_filter, List.any_map]
            apply Bool.eq_iff_iff.mpr
            simp only [List.any_eq_true, Function.comp_apply]
            have pe : ∀ r, ((route r).on (path e).ipv6 (path e).destination (path e).tos &&
                (IpSpec.redirectTo (isV6 destination) (addr sender) (addr destination)
                  (tos.map (·.val)) (addr gateway) (route r)).gateway != (route r).gateway) =
                (changes sender destination tos gateway r &&
                  (route r).on (isV6 e.destination) (addr e.destination) e.tos.val) := by
              intro r
              rw [IpSpec.redirectTo_changes, changes_route, Bool.and_comm]
              rfl
            constructor
            · rintro ⟨r, mem, h⟩
              exact ⟨r, mem, by rw [pe]; exact h⟩
            · rintro ⟨r, mem, h⟩
              exact ⟨r, mem, by rw [← pe]; exact h⟩
          simp only [Function.comp_apply, clearAll]
          rw [← hm] at cond
          rw [cond]
          split <;> rfl⟩
      routes := ⟨_, hr', by
          simp only [hm, List.map_map]
          apply List.map_congr_left
          intro r _
          simp only [Function.comp_apply]
          exact (redirTo_route sender destination gateway tos r).symm⟩
      failed := rel1.failed, controls := rel1.controls, errors := rel1.errors
      storage := storage
      fits := fit
      distinct := rel1.distinct
      oneRoute := by
        simp only [List.map_map]
        have : ((fun r : IpSpec.Route => (r.ipv6, r.destination, r.tos)) ∘
            IpSpec.redirectTo (isV6 destination) (addr sender) (addr destination)
              (tos.map (·.val)) (addr gateway)) = fun r => (r.ipv6, r.destination, r.tos) := by
          funext r
          obtain ⟨a, b, c⟩ := keys r
          simp [a, b, c]
        rw [this]
        exact one
      onePath := by
        simp only [IpSpec.clearedPaths, List.map_map]
        have : ∀ e : IpSpec.PathMtu,
            ((fun e : IpSpec.PathMtu => (e.ipv6, e.source, e.destination, e.tos)) ∘
              (fun e => if m.routes.any (fun r => r.on e.ipv6 e.destination e.tos &&
                  (IpSpec.redirectTo (isV6 destination) (addr sender) (addr destination)
                    (tos.map (·.val)) (addr gateway) r).gateway != r.gateway) then
                { e with probeMtu := none } else e)) e =
              (e.ipv6, e.source, e.destination, e.tos) := by
          intro e; simp only [Function.comp_apply]; split <;> rfl
        rw [List.map_congr_left (fun e _ => this e)]
        exact rel1.onePath
      pathFamily := fun e he => by
        obtain ⟨e0, h0, -, a, b, -⟩ := pkeys e he
        rw [a, b]
        exact rel1.pathFamily e0 h0
      routeFamily := fun r hr0 => by
        obtain ⟨r0, h0, rfl⟩ := List.mem_map.mp hr0
        unfold IpSpec.redirectTo
        split
        · rename_i hit
          simp only [IpSpec.Route.redirected, Bool.and_eq_true, beq_iff_eq] at hit
          simp only [hit.1.1.1, length_addr, fam]
        · exact rel1.routeFamily r0 h0
      oneFailed := rel1.oneFailed
      freshSlots := rel1.freshSlots, zeroHeaders := rel1.zeroHeaders, valid := rel1.valid, ids := rel1.ids, issued := rel1.issued }

set_option maxHeartbeats 4000000 in
/-- RFC 1122 3.2.2.2, RFC 4861 8.1 and 8.3: a Redirect, two-sided
(`UpperStep`). An invalid Redirect is discarded with the engine as it was
(`redirectBad`). A valid one is taken exactly when `Machine.redirect`'s
state fits, and the engine after it is related to that state; otherwise the
engine is as it was and the spec admits no step. -/
theorem redirect_refines {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (sender destination : fictionet_core.net.header.Address) (tos : Option U8) (gateway : fictionet_core.net.header.Address) :
    ∃ r s', send.Ip.redirect inst s sender destination tos gateway = ok (r, s') ∧
      UpperStep bytes s m (.redirect (isV6 destination) (addr sender) (addr destination)
        (tos.map (·.val)) (addr gateway)) r s' := by
  have bad : ¬ IpSpec.RedirectValid (conf s.config Q S F H) m (isV6 destination) (addr sender)
      (addr destination) (tos.map (·.val)) (addr gateway) →
      UpperStep bytes s m (.redirect (isV6 destination) (addr sender) (addr destination)
        (tos.map (·.val)) (addr gateway)) true s := fun nv =>
    ⟨rfl, HandlesStep.refl s, by
      simp only [↓reduceIte]
      exact ⟨m, (IpSpec.redirect_admitted _ m _ _ _ _ _ m).mpr (.inr ⟨nv, rfl, rel.fits⟩), rel⟩⟩
  have free := free_slot_end bytes inst s m rel
  -- A new gateway of the other family.
  by_cases hf : isV6 gateway = isV6 destination
  swap
  · have hb : (isV6 gateway != isV6 destination) = true := by simpa using hf
    refine ⟨true, s, by
      unfold send.Ip.redirect send.Ip.redirect_freeing
      simp [is_v6_spec, hb, hf, free], bad ?_⟩
    rintro ⟨-, -, len⟩
    rw [length_addr] at len
    apply hf
    revert len
    cases isV6 gateway <;> cases isV6 destination <;> simp
  obtain ⟨xs, hr, hm⟩ := rel.routes
  obtain ⟨a, b, c, hrr, ha, hbv, hc⟩ :=
    redirected_routes_spec bytes inst s m rel hr hm sender destination gateway tos hf
  -- No route cache entry through the sender for the destination.
  by_cases ha0 : a = 0#u64
  · refine ⟨true, s, by
      unfold send.Ip.redirect send.Ip.redirect_freeing
      simp [is_v6_spec, hf, hrr, ha0, free], bad ?_⟩
    rintro ⟨hany, -, -⟩
    obtain ⟨x, mem, hx⟩ := List.any_eq_true.mp hany
    rw [hm] at mem
    obtain ⟨r, rmem, rfl⟩ := List.mem_map.mp mem
    have pos : 0 < (xs.filter (redir sender destination tos)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨rmem, hx⟩)
    rw [← ha, ha0] at pos
    simp at pos
  obtain ⟨r0, r0mem, r0hit⟩ : ∃ r ∈ xs, redir sender destination tos r = true := by
    by_contra none_
    apply ha0
    have zero : (xs.filter (redir sender destination tos)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro x mem hx
      exact none_ ⟨x, mem, hx⟩
    rw [zero] at ha
    scalar_tac
  have sfam := sender_family bytes rel hm r0mem r0hit
  have hany : m.routes.any (fun r => r.redirected (isV6 destination) (addr sender)
      (addr destination) (tos.map (·.val))) = true :=
    List.any_eq_true.mpr ⟨route r0, by rw [hm]; exact List.mem_map_of_mem r0mem, r0hit⟩
  -- An IPv4 gateway on no connected network.
  obtain ⟨b2, hb2, iff2⟩ := redirect_on_net_spec s.config Q S F H sender gateway (sfam.trans hf.symm)
  cases b2 with
  | false =>
    refine ⟨true, s, by
      unfold send.Ip.redirect send.Ip.redirect_freeing
      simp [is_v6_spec, hf, hrr, ha0, hb2, free], bad ?_⟩
    rintro ⟨-, near, -⟩
    have := iff2.mpr (fun v4 => near (by rw [← hf]; exact v4))
    cases this
  | true =>
  have valid : IpSpec.RedirectValid (conf s.config Q S F H) m (isV6 destination) (addr sender)
      (addr destination) (tos.map (·.val)) (addr gateway) :=
    ⟨hany, fun v4 => iff2.mp rfl (by rw [hf]; exact v4), by rw [length_addr, hf]⟩
  -- The valid Redirect: the only admitted step is to its state, when it fits.
  have adm : ∀ m', IpSpec.Admitted (conf s.config Q S F H) m (.redirect (isV6 destination)
      (addr sender) (addr destination) (tos.map (·.val)) (addr gateway)) m' ↔
      m' = m.redirect (isV6 destination) (addr sender) (addr destination) (tos.map (·.val))
        (addr gateway) ∧
      (m.redirect (isV6 destination) (addr sender) (addr destination) (tos.map (·.val))
        (addr gateway)).Fits (conf s.config Q S F H) := by
    intro m'
    rw [IpSpec.redirect_admitted]
    constructor
    · rintro (⟨-, e, f⟩ | ⟨nv, -, -⟩)
      · exact ⟨e, e ▸ f⟩
      · exact absurd valid nv
    · rintro ⟨e, f⟩
      exact .inl ⟨valid, e, e ▸ f⟩
  -- Its cost.
  have one := rel.oneRoute
  obtain ⟨rr, rt, ri, rd, rs, rrec, rp, rro, rf⟩ := IpSpec.redirect_rows m (isV6 destination)
    (addr sender) (addr destination) (tos.map (·.val)) (addr gateway) one
  have flt : (xs.filter (changes sender destination tos gateway)).map route =
      m.routes.filter (fun r => r.redirected (isV6 destination) (addr sender) (addr destination)
        (tos.map (·.val)) && r.gateway != addr gateway) := by
    rw [hm, List.filter_map]
    congr 1
    apply List.filter_congr
    intro r _
    simp only [Function.comp_apply]
    exact changes_route sender destination gateway tos r
  have glen : ∀ r ∈ m.routes, r.redirected (isV6 destination) (addr sender) (addr destination)
      (tos.map (·.val)) = true → r.gateway.length = (addr gateway).length := by
    intro r mem hit
    have fam' := rel.routeFamily r mem
    simp only [IpSpec.Route.redirected, Bool.and_eq_true, beq_iff_eq] at hit
    rw [fam', length_addr, hf, hit.1.1.1]
  have stm := IpSpec.redirect_storage m (isV6 destination) (addr sender) (addr destination)
    (tos.map (·.val)) (addr gateway) one glen
  have charges : c.val = IpSpec.storageList (fun r => r.destination.length + (addr gateway).length)
      (m.routes.filter (fun r => r.redirected (isV6 destination) (addr sender)
        (addr destination) (tos.map (·.val)) && r.gateway != addr gateway)) := by
    rw [hc, ← flt]
    simp only [IpSpec.storageList, Admission.charge, List.map_map]
    congr 1
    apply List.map_congr_left
    intro r _
    simp [moveCharge, route, Nat.add_assoc]
  have bval : b.val = (m.routes.filter (fun r => r.redirected (isV6 destination) (addr sender)
      (addr destination) (tos.map (·.val)) && r.gateway != addr gateway)).length := by
    rw [hbv, ← flt, List.length_map]
  -- The sender's mark.
  obtain ⟨cm, hcm, cmv, cmle⟩ := marks_spec bytes inst s m rel sender
  rw [sfam] at cmv
  have markStorage : IpSpec.storageList (fun e => e.2.length)
      (m.failed.filter (· == (isV6 destination, addr sender))) =
      cm.val * (1 + (addr sender).length) := by
    have all : ∀ e ∈ m.failed.filter (· == (isV6 destination, addr sender)),
        e = (isV6 destination, addr sender) := by
      intro e he; simpa using (List.mem_filter.mp he).2
    rw [cmv]
    generalize m.failed.filter (· == (isV6 destination, addr sender)) = ys at all
    induction ys with
    | nil => simp [IpSpec.storageList_nil]
    | cons y ys ih =>
      rw [IpSpec.storageList_cons, ih (fun e he => all e (by simp [he])), all y (by simp)]
      simp only [List.length_cons]
      ring
  have markLe : IpSpec.storageList (fun e => e.2.length)
      (m.failed.filter (· == (isV6 destination, addr sender))) ≤ m.storage := by
    have split := storage_failed_split (isV6 destination, addr sender) m.failed
    unfold IpSpec.Machine.storage
    omega
  have sl := length_addr sender
  obtain ⟨mk, hmk, mkv⟩ : ∃ mk : U64, (if cm = 0#usize then ok 0#u64 else
      (do let i4 ← fictionet_core.endpoints.Address.octets sender; 1#u64 + i4)) = ok mk ∧
      mk.val = cm.val * (1 + (addr sender).length) := by
    by_cases c0 : cm = 0#usize
    · refine ⟨0#u64, by simp [c0], ?_⟩
      have : cm.val = 0 := by rw [c0]; rfl
      simp [this]
    · have c1 : cm.val = 1 := by
        have : cm.val ≠ 0 := fun e => c0 (by scalar_tac)
        omega
      obtain ⟨o8, ho8, ho8v⟩ := octets_addr sender
      obtain ⟨i7, h7, h7v⟩ := ok_of_spec (UScalar.add_spec (x := 1#u64) (y := o8) (by
        rw [ho8v, sl]; split <;> scalar_tac))
      refine ⟨i7, by simp [c0, ho8, h7], ?_⟩
      simp at h7v
      rw [h7v, ho8v, c1]
      omega
  have markMk : IpSpec.storageList (fun e => e.2.length)
      (m.failed.filter (· == (isV6 destination, addr sender))) = mk.val := by
    rw [markStorage, mkv]
  obtain ⟨ad, had, adv⟩ : ∃ ad : U64, (if mk.val < c.val then c - mk else ok 0#u64) = ok ad ∧
      ad.val = c.val - mk.val := by
    by_cases gt : mk.val < c.val
    · obtain ⟨d, hd, hdv⟩ := ok_of_spec (UScalar.sub_spec (x := c) (y := mk) (by omega))
      exact ⟨d, by simp [gt, hd], hdv.1⟩
    · exact ⟨0#u64, by simp [gt], by simp; omega⟩
  -- The rows check.
  obtain ⟨ys, hq, hmq, hin, hfresh⟩ := rel.received
  obtain ⟨n, hn, hnv⟩ := Upper.len_spec bytes s ys hq
  have nv : n.val = m.received.length := by rw [hnv, hmq, List.length_map]
  have qrows : m.received.length ≤ Q.val := rel.fits.2.1
  obtain ⟨q2, hq2, hq2v⟩ := ok_of_spec (Usize.sub_spec (x := Q) (y := n) (by omega))
  have bH : b.val ≤ H.val := by
    rw [hbv]; exact (List.length_filter_le _ _).trans hr.2.1
  have iv : (UScalar.cast .Usize b).val = b.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by have := H.hBounds; omega)
  have am : b.val % 2 ^ System.Platform.numBits = b.val := by
    have h := iv
    rw [UScalar.cast_val_eq] at h
    exact h
  have room := rel.room
  have st := rel.storage
  have bv : (conf s.config Q S F H).stateBudget = s.config.state_budget.val := rfl
  have qv : (conf s.config Q S F H).receivedRows = Q.val := rfl
  by_cases rowsBad : q2.val < b.val
  · have r1 : UScalar.cast .Usize b > q2 := (UScalar.lt_equiv _ _).mpr (by rw [iv]; exact rowsBad)
    have rb : ¬ b.val ≤ q2.val := by omega
    refine ⟨false, s, ?_, rfl, HandlesStep.refl s, ?_⟩
    · unfold send.Ip.redirect send.Ip.redirect_freeing
      simp [is_v6_spec, hf, hrr, ha0, hb2, lift, hn, hq2, r1, am, rb]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, ?_⟩
      rintro ⟨m', h⟩
      obtain ⟨-, f⟩ := (adm m').mp h
      have := f.2.1
      rw [rr, qv] at this
      omega
  have r1 : ¬ UScalar.cast .Usize b > q2 := fun e => by
    have := (UScalar.lt_equiv _ _).mp e
    rw [iv] at this
    exact rowsBad this
  have rowsOk : m.received.length + b.val ≤ Q.val := by
    omega
  have rok : b.val ≤ q2.val := by omega
  have fitsAfter := fits_after_none bytes inst s m rel ad
  have slot0 := slot_charge_end bytes inst s m rel
  -- The budget check.
  by_cases budgetOk : s.storage.val + ad.val ≤ s.config.state_budget.val
  swap
  · refine ⟨false, s, ?_, rfl, HandlesStep.refl s, ?_⟩
    · unfold send.Ip.redirect send.Ip.redirect_freeing
      simp [is_v6_spec, hf, hrr, ha0, hb2, lift, hn, hq2, r1, am, rok, hcm, hmk,
        had, slot0, fitsAfter, budgetOk]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, ?_⟩
      rintro ⟨m', h⟩
      obtain ⟨-, f⟩ := (adm m').mp h
      have := f.1
      rw [bv] at this
      rw [markMk, ← charges] at stm
      rw [markMk] at markLe
      omega
  -- Taken: the mark first, then the moves.
  have mfit : (m.redirect (isV6 destination) (addr sender) (addr destination) (tos.map (·.val))
      (addr gateway)).Fits (conf s.config Q S F H) := by
    obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := rel.fits
    refine ⟨?_, ?_, by rw [rt]; exact f2, by rw [ri]; exact f3, by rw [rd]; exact f4,
      by rw [rs]; exact f5, by rw [rrec]; exact f6, by rw [rp]; exact f7, by rw [rro]; exact f8,
      le_trans rf f9⟩
    · rw [bv]
      rw [markMk, ← charges] at stm
      rw [markMk] at markLe
      omega
    · rw [rr, qv, ← bval]; exact rowsOk
  obtain ⟨rf1, st1, hun, rel1⟩ := unfail_rel bytes inst s m rel sender
  rw [sfam] at rel1
  obtain ⟨ps, hp, hmp⟩ := rel.paths
  have st1v : st1.val + mk.val = s.storage.val := by
    have := rel1.storage
    have split := storage_failed_split (isV6 destination, addr sender) m.failed
    rw [← markMk, ← st]
    simp only [IpSpec.Machine.storage] at this ⊢
    omega
  obtain ⟨r', q', o', p', st', run, hr', hq', hp', hst'⟩ := redirect_loop_spec bytes inst sender
    destination
    tos gateway (ys := ys) (ps := ps) st1.val
    (by
      rw [← hbv]
      have yl : ys.length = m.received.length := by rw [hmq, List.length_map]
      omega)
    (by
      have := s.config.state_budget.hBounds
      have mf := mfit.1
      rw [bv] at mf
      rw [markMk, ← charges] at stm
      rw [← hc]
      simp at this
      omega)
    _ { s with failed := rf1, storage := st1 } 0#usize (by simpa using hr)
    (by simpa [notices] using Upper.of_fields bytes { s with failed := rf1, storage := st1 } hq
          rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (by
      have : ps.map (clearAll ((xs.take (0#usize).val).filter
          (changes sender destination tos gateway))) = ps := by
        simp only [show (0#usize).val = 0 by simp, List.take_zero, List.filter_nil]
        conv => rhs; rw [← List.map_id ps]
        apply List.map_congr_left
        intro e _
        simp [clearAll]
      rw [this]; exact hp)
    (by simp) rfl (by simp)
  have relM := redirect_moves_rel bytes { s with failed := rf1, storage := st1 } m sender
    destination gateway tos rel1 hf mfit hm hmq hin (fun x hx => hfresh x hx) hmp r' q' o' p' st'
    hr' hq' hp' hst'
  refine ⟨true, { ({ s with failed := rf1, storage := st1 } : engine.Ip B Q S F H) with
    routes := r', received := q', outputs := o', paths := p', storage := st' }, ?_, rfl,
    HandlesStep.of_same rfl rfl rfl rfl, ?_⟩
  · unfold send.Ip.redirect send.Ip.redirect_freeing
    simp [is_v6_spec, hf, hrr, ha0, hb2, lift, hn, hq2, r1, am, rok, hcm, hmk, had, slot0,
      fitsAfter, budgetOk, free, hun, run, fieldsOf]
  · simp only [↓reduceIte]
    exact ⟨_, (adm _).mpr ⟨rfl, mfit⟩, relM⟩

/-- `step` runs `redirect` for its message. -/
theorem step_redirect {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (sender destination : fictionet_core.net.header.Address) (tos : Option U8)
    (gateway : fictionet_core.net.header.Address) :
    engine.Ip.step inst s (.Redirect sender destination tos gateway) =
      send.Ip.redirect inst s sender destination tos gateway := rfl

/-- A Redirect the engine took is a call of a run. -/
theorem CallStep.of_redirect {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    {s s' : engine.Ip B Q S F H} {m : IpSpec.Machine} (rel : Rel bytes s m)
    {sender destination : fictionet_core.net.header.Address} {tos : Option U8} {gateway : fictionet_core.net.header.Address}
    (runs : send.Ip.redirect inst s sender destination tos gateway = ok (true, s')) :
    ∃ m', CallStep bytes inst (.step (.Redirect sender destination tos gateway))
      (.redirect (isV6 destination) (addr sender) (addr destination) (tos.map (·.val))
        (addr gateway)) s m s' m' := by
  obtain ⟨r, s2, go, up⟩ := redirect_refines bytes inst s m rel sender destination tos gateway
  rw [runs] at go
  simp only [ok.injEq, Prod.mk.injEq] at go
  obtain ⟨hr, hs⟩ := go
  subst hr hs
  exact CallStep.of_upper bytes rel (Call.next_step (by rw [step_redirect]; exact runs)) up

end Redirect

end IpRust

#print axioms IpRust.redirect_on_net_spec
#print axioms IpRust.redirTo_route
#print axioms IpRust.redirected_routes_spec
#print axioms IpRust.fits_after_none
#print axioms IpRust.redirect_moves_rel
#print axioms IpRust.redirect_refines
#print axioms IpRust.CallStep.of_redirect
