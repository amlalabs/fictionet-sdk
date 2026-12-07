import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Results
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Recv.SilentAt

/-! # Link layer Neighbor Discovery receive path

This file: `NdRecvDeps`, `RsFieldsPreserved`, `rsFieldsPreserved_refl`, `rsFieldsPreserved_trans`, `IsRecvCleanEv`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerNdRecv

/-! ## Section 2: Helper-spec dependency bundle `NdRecvDeps` -/

/-- Exact helper-spec bundle linking `LinkLayerNdCore` and `LinkLayerNdWire`
into `LinkLayerNdRecv`. Every field from `LinkLayerNdCore`/`LinkLayerNdWire`
matches its proved theorem signature directly. -/
structure NdRecvDeps (c : _root_.Link.Calls.Config) : Prop where
  owned_spec :
    ∀ (n : ArrayNd), n.own_len.val ≤ 4 →
      ∃ sl, nd.Nd.owned Mem n = ok sl ∧
        sl.val = n.own.val.take n.own_len.val ∧ sl.length = n.own_len.val
  own_place_spec :
    ∀ (n : ArrayNd) (addr : U128), n.own_len.val ≤ 4 →
      ∃ idx, LinkLayerNdCore.OwnPlaceSpecPost n addr idx
  listens_spec :
    ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
      StateInv c s q → ∀ dst : U128,
        nd.Nd.listens Mem s.nd dst =
          ok (decide (_root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) (ip6Of dst)))
  entry_spec :
    ∀ (n : ArrayNd) (addr : U128),
      ∃ r, nd.Nd.entry Mem n addr = ok r ∧
        r = (n.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr))).bind
          (fun nb => if nb.failed then none else some nb.entry)
  resolved_spec :
    ∀ (n : ArrayNd) (addr : U128),
      ∃ r, nd.Nd.resolved Mem n addr = ok r ∧
        r = (n.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr))).bind
          (fun nb => if nb.failed then none else
            match nb.entry.reach with | .Incomplete => none | _ => some nb.entry.link)
  set_dest_pure :
    ∀ (n : ArrayNd) (dst hop : U128),
      n.dest_next.val < 8 → dst ≠ 0#u128 →
      (∀ i j, i < 8 → j < 8 → i ≠ j →
        ∀ d1 d2, n.dests.val[i]? = some d1 → n.dests.val[j]? = some d2 →
          d1.destination ≠ 0#u128 → d2.destination ≠ 0#u128 → d1.destination ≠ d2.destination) →
      ∃ (n' : ArrayNd) (at2 : Usize), LinkLayerNdCore.SetDestPurePost n dst hop n' at2
  owe_up_spec :
    ∀ (s : ArrayLink) (item : OwedUp),
      s.owed_up_start.val < 32 → s.upward_notices.val ≤ 32 →
      s.owed_up_len.val < s.upward_notices.val →
      ∃ s', OweUpSpecPost s item s'
  owe_up_any_spec :
    ∀ (s : ArrayLink) (item : OwedUp),
      s.owed_up_start.val < 32 → s.owed_up_len.val ≤ 32 → s.upward_notices.val ≤ 32 →
      ∃ b s', LinkLayerNdCore.OweUpAnySpecPost s item b s'
  next_due_spec :
    ∀ (s : ArrayLink), s.nd.own_len.val ≤ 4 →
      ∃ d, discovery.Link.next_due Mem s = ok d ∧
        dueBound { s with due := d } ∧
        (d = s.nd.solicit_at ∨
          (∃ i < s.nd.own_len.val, ∃ o, s.nd.own.val[i]? = some o ∧ o.state = .Tentative ∧ d = o.deadline) ∨
          (∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧
            (d = n.deadline ∨ (n.want_ns ≠ .Nothing ∧
              d.val = activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val)))) ∨
          (∃ r ∈ s.nd.routers.val, r.address ≠ 0#u128 ∧ d = r.until))
  found_duplicate_spec :
    ∀ (s : ArrayLink) (at' : Usize) (o : nd.Own),
      at'.val < 4 → s.nd.own.val[at'.val]? = some o →
      s.owed_up_start.val < 32 → s.owed_up_len.val ≤ 32 → s.upward_notices.val ≤ 32 →
      ∃ s', LinkLayerNdCore.FoundDuplicateSpecPost s at' o s'
  refresh_deadlines_spec :
    ∀ (s : ArrayLink), s.nd.own_len.val ≤ 4 →
      ∃ s', LinkLayerNdCore.RefreshDeadlinesSpecPost s s'
  router_lifetime_spec :
    ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
      StateInv c s q → ∀ (router : U128) (seconds : U16),
      router ≠ 0#u128 →
      (∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val) →
      ∃ (s' : ArrayLink) (fullOmit : Bool),
        discovery.Link.router_lifetime Mem s s.now router seconds = ok s' ∧
        s' = { s with
          nd := { s.nd with routers := s'.nd.routers, dests := s'.nd.dests, generation := s'.nd.generation }
          due := s'.due } ∧
        (fullOmit = true ↔
          q.nd.routers (ip6Of router) = none ∧ 0 < seconds.val ∧
          _root_.Link.Calls.routersFull c q.nd s.now.val) ∧
        StateInv c s'
          (if fullOmit then q
           else if seconds = 0#u16 then
             { q with nd := { q.nd with
                 routers := fun x => if x = ip6Of router then none else q.nd.routers x
                 dest := if (q.nd.routers (ip6Of router)).isSome then q.nd.dest.dropRouter (ip6Of router) else q.nd.dest } }
           else
             { q with nd := { q.nd with
                 routers := fun x => if x = ip6Of router then some (s.now.val + 1000 * seconds.val) else q.nd.routers x } })
  group_link_spec :
    ∀ (g : U128), ∃ m, nd.group_link g = ok m ∧ macOf m = _root_.Link.Nd.multicastMac (ip6Of g)
  owe_nd_na_writable :
    ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
      StateInv c s q → ∀ (out : ndwire.NdOut) (sol : _root_.Link.Calls.Solicited),
        NdNaRel c q s.address out sol →
        ndwire.writable out s.address = ok true
  apply6_spec :
    ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
      StateInv c s q →
      (q.nd.Overdue c s.now.val → q.nd.missedDeadline = true) →
      ∀ (addr : U128) (after : Option nd.Entry) (actions : nd.Actions) (confirmed : discovery.Confirmed),
      (after.isSome → addr ≠ 0#u128 ∧ addr.val / 2 ^ 120 ≠ 0xff) →
      (∀ en, after = some en →
        (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) → addr ≠ 1#u128) →
      actions.queued ≠ .Unreachable →
      actions.solicit = .Nothing →
      (∀ en, after = some en →
        (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) →
        ∃ nb ∈ s.nd.cache.val, nb.address = addr ∧ nb.failed = false ∧ nb.entry.reach = en.reach) →
      (∀ en, after = some en → (∀ nb ∈ s.nd.cache.val, nb.address ≠ addr) → actions = nd.NO_ACTIONS) →
      let confBool : Bool := (match confirmed with | .Yes => true | .No => false) &&
        after.any (fun e => match e.reach with | .Reachable => true | _ => false)
      let q_app : _root_.Link.Calls.State :=
        { q with nd :=
            ((q.nd.setObservedEntry s.now.val (ip6Of addr) (after.map readEntry) confBool).act
              (ip6Of addr) (readActions actions)) }
      ∃ s' es q',
        discovery.Link.apply6 Mem s s.now addr after actions confirmed = ok s' ∧
        s' = { s with
          nd := { s.nd with
            cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
            generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
          owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len,
          owed_up := s'.owed_up, owed_up_len := s'.owed_up_len, due := s'.due } ∧
        (actions = nd.NO_ACTIONS →
          s'.nd.routers = s.nd.routers ∧ s'.nd.dests = s.nd.dests ∧
          s'.nd.generation = s.nd.generation ∧
          s'.owed_len.val ≤ s.owed_len.val ∧
          (TimersQuiescent s →
            (∀ en, after = some en → en.reach = .Stale ∨
              ∃ en0, (s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr))).bind
                (fun nb => if nb.failed then none else some nb.entry) = some en0 ∧
                en0.reach = en.reach) →
            TimersQuiescent s')) ∧
        (Machines.Rfc.Runs (fun x => x = q_app) (_root_.Link.Calls.Step c) es q' ∨
          LinkLayerNdCore.Apply6Refusal c s q addr after q.nd.missedDeadline s' es q') ∧
        (∀ e ∈ es,
          (∃ cl a, a ≠ ip6Of addr ∧ e = .evict s.now.val cl a) ∨
          (∃ act, e = .nsUnsendable s.now.val (ip6Of addr) act) ∨
          (∃ sol mac, e = .retargetNa s.now.val sol mac)) ∧
        (∀ e ∈ es.tail, ¬ ∃ cl a, e = .evict s.now.val cl a) ∧
        (((after = none ∨ ∃ nb ∈ s.nd.cache.val, nb.address = addr) →
            q'.nd.cache (ip6Of addr) = after.map readEntry) ∧
          ∀ en, q'.nd.cache (ip6Of addr) = some en → after.map readEntry = some en) ∧
      StateInv c s' q'
  timers_spec :
    ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
      StateInv c s q →
      s.due.val ≤ s.now.val →
      ∃ s' es q',
        discovery.Link.timers Mem s s.now = ok s' ∧
        s'.now = s.now ∧
        s'.nd.solicitations = s.nd.solicitations ∧
        s'.nd.enabled_at = s.nd.enabled_at ∧
        s'.nd.rs_delay = s.nd.rs_delay ∧
        s'.nd.last_rs = s.nd.last_rs ∧
        (s'.nd.solicit_at = s.nd.solicit_at ∨ s'.nd.solicit_at = core.num.U64.MAX) ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
        (∀ e ∈ es, SilentAt c s.now.val e) ∧
        (q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
          q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c s.now.val) ∧
        StateInv c s' q' ∧
        TimersQuiescent s'
  expire_anycast_owed_spec :
    ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
      StateInv c s q →
      ∃ s' es q',
        discovery.Link.expire_anycast_owed Mem s s.now = ok s' ∧
        s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
        s'.owed_len.val ≤ s.owed_len.val ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
        (∀ e ∈ es, SilentAt c s.now.val e) ∧
        q'.nd.own = q.nd.own ∧ q'.nd.cache = q.nd.cache ∧ q'.nd.routers = q.nd.routers ∧
        q'.nd.dest = q.nd.dest ∧ q'.nd.vars = q.nd.vars ∧ q'.nd.ipv6Disabled = q.nd.ipv6Disabled ∧
        (q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
          q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c s.now.val) ∧
        StateInv c s' q' ∧
        NoExpiredAnycast s'

/-- Read the receive event's refusal flag and the model run after observing an entry. -/
theorem apply6_observation_run {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q q' : _root_.Link.Calls.State} {address : U128} {after : Option nd.Entry}
    {es : List _root_.Link.Calls.Ev}
    (outcome : Machines.Rfc.Runs
        (fun x => x = { q with nd := q.nd.setObservedEntry s.now.val (ip6Of address) (after.map readEntry) false })
        (_root_.Link.Calls.Step c) es q' ∨
        LinkLayerNdCore.Apply6Refusal c s q address after q.nd.missedDeadline s' es q') :
    ∃ declined : Bool,
      (declined = true → q.nd.CanDecline c (ip6Of address) (after.map readEntry) ∧ es = []) ∧
      Machines.Rfc.Runs
        (fun x => x = { q with nd := q.nd.observe s.now.val (ip6Of address) (after.map readEntry) declined })
        (_root_.Link.Calls.Step c) es q' := by
  rcases outcome with admitted | refused
  · exact ⟨false, by simp, admitted⟩
  · refine ⟨true, fun _ => ⟨refused.canDecline, refused.eventsEq⟩, ?_⟩
    rw [refused.eventsEq, refused.modelEq]
    exact .nil rfl

/-- Preservation of the 5 Router Solicitation fields needed by `SolicitAtInv`. -/
abbrev RsFieldsPreserved := LinkLayerState.RsFieldsKept

theorem rsFieldsPreserved_refl (s : ArrayLink) : RsFieldsPreserved s s :=
  { solicitations := rfl, enabled_at := rfl, rs_delay := rfl, last_rs := rfl, solicit_at := Or.inl rfl }

theorem rsFieldsPreserved_trans {s₁ s₂ s₃ : ArrayLink}
    (h1 : RsFieldsPreserved s₁ s₂) (h2 : RsFieldsPreserved s₂ s₃) :
    RsFieldsPreserved s₁ s₃ :=
  { solicitations := h2.solicitations.trans h1.solicitations
    enabled_at := h2.enabled_at.trans h1.enabled_at
    rs_delay := h2.rs_delay.trans h1.rs_delay
    last_rs := h2.last_rs.trans h1.last_rs
    solicit_at := h2.solicit_at.elim (fun h => h1.solicit_at.elim (fun h' => Or.inl (h.trans h')) (fun h' => Or.inr (h.trans h'))) Or.inr }

/-- Events produced during ND packet receive/dispatch that preserve `missedDeadline = false`,
`¬ Overdue c t`, and non-expired anycast NAs at `t`. -/
def IsRecvCleanEv (t : Nat) : _root_.Link.Calls.Ev → Prop
  | .nd _ _ t' _ _ _ _ _ => t' = t
  | .collect t' _ => t' = t
  | .evict t' _ _ => t' = t
  | .retargetNa t' _ _ => t' = t
  | .nsUnsendable t' _ _ => t' = t
  | .collectRouter t' _ => t' = t
  | .resolve t' _ => t' = t
  | .dropUnresolvedNa t' _ => t' = t
  | .expireUnresolvedAnycastNa t' _ => t' = t
  | _ => False

theorem own_any_anycast_of_setTest (own : List _root_.Link.Nd.Host.OwnAddress)
    (a target : _root_.Link.Nd.Ip6) (d : _root_.Link.Nd.Host.Dad)
    (h : ((own.map fun o => if o.address = a then
        match o.status with | .tentative _ => { o with status := .tentative d } | .assigned _ => o
      else o).any fun o => o.address == target && o.anycast) = true) :
    (own.any fun o => o.address == target && o.anycast) = true := by
  simp only [List.any_eq_true, List.mem_map] at h ⊢
  obtain ⟨_, ⟨o, ho, rfl⟩, hpred⟩ := h
  refine ⟨o, ho, ?_⟩
  split at hpred
  · cases hst : o.status <;> rw [hst] at hpred <;> exact hpred
  · exact hpred

theorem overdue_of_ends_step {c : _root_.Link.Calls.Config} {n n' : _root_.Link.Calls.NdState}
    {a : _root_.Link.Nd.Ip6} {v : _root_.Link.Nd.Host.DadVerdict} {t : Nat}
    (hends : n.Ends c a v n') (hnod : ¬ n.Overdue c t)
    (hnoexp : ∀ sol ∈ n.owedNa, (n.own.any fun o => o.address == sol.target && o.anycast) = true →
      t ≤ sol.received + 1000) :
    ¬ n'.Overdue c t ∧
    (∀ sol ∈ n'.owedNa, (n'.own.any fun o => o.address == sol.target && o.anycast) = true →
      t ≤ sol.received + 1000) := by
  obtain ⟨own', reports, hte, rfl⟩ := hends
  have hown_sub : ∀ o ∈ own', o ∈ n.own ∨
      ∃ o0 ∈ n.own, o0.address = o.address ∧ o0.anycast = o.anycast ∧
        (∀ d, o.status ≠ .tentative d) := by
    intro o ho
    obtain ⟨_, -, -, hown'⟩ := hte
    cases v with
    | unique =>
      dsimp only at hown'; subst hown'
      simp only [List.mem_map] at ho
      obtain ⟨o0, ho0, rfl⟩ := ho
      split
      · exact Or.inr ⟨o0, ho0, rfl, rfl, fun _ h => by cases h⟩
      · exact Or.inl ho0
    | duplicate =>
      dsimp only at hown'; subst hown'
      rw [_root_.Link.Nd.Host.without, List.mem_filter] at ho
      exact Or.inl ho.1
    | pending =>
      dsimp only at hown'; subst hown'
      exact Or.inl ho
  have hnoexp' : ∀ sol ∈ (if (n.ipv6Disabled || reports.any fun | .duplicate _ d => d | _ => false) then [] else n.owedNa),
      ((if (n.ipv6Disabled || reports.any fun | .duplicate _ d => d | _ => false) then
          own'.filter (fun o => match o.status with | .assigned _ => true | .tentative _ => false)
        else own').any fun o => o.address == sol.target && o.anycast) = true →
      t ≤ sol.received + 1000 := by
    intro sol hsol hany
    split at hsol
    · cases hsol
    · rename_i hndis
      simp only [hndis, List.any_eq_true] at hany
      obtain ⟨o, ho, hpred⟩ := hany
      apply hnoexp sol hsol
      rw [List.any_eq_true]
      rcases hown_sub o ho with hm | ⟨o0, ho0, ha0, hany0, -⟩
      · exact ⟨o, hm, hpred⟩
      · exact ⟨o0, ho0, by rw [ha0, hany0]; exact hpred⟩
  refine ⟨?_, hnoexp'⟩
  intro hov
  obtain ⟨hdis_f, hbody⟩ := hov
  dsimp only at hdis_f
  have hn_en : n.ipv6Disabled = false := by cases h : n.ipv6Disabled <;> simp [h] at hdis_f ⊢
  apply hnod
  refine ⟨hn_en, ?_⟩
  rcases _root_.Link.Calls.or5_last hbody with h5 | ⟨x, d, htx, hdt⟩ | ⟨x, en, hcx, hor⟩ | ⟨x, act, hm, hlt⟩ | ⟨sol, hsol, hany, -, hgt⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  · left
    have htx' : ({ n with own := own' }.test x) = some d := by
      simpa [_root_.Link.Calls.NdState.test, hdis_f] using htx
    have hmem_o : ∃ o ∈ own', o.address = x ∧ o.status = .tentative d := by
      unfold _root_.Link.Calls.NdState.test at htx'
      dsimp only at htx'
      rw [List.findSome?_eq_some_iff] at htx'
      obtain ⟨_, o, _, hsp, hs, -⟩ := htx'
      split at hs
      · rename_i hax
        cases hst : o.status with
        | assigned _ => rw [hst] at hs; cases hs
        | tentative d' => rw [hst] at hs; cases hs; exact ⟨o, by rw [hsp]; simp, hax, hst⟩
      · cases hs
    obtain ⟨o, ho, hox, host⟩ := hmem_o
    have htest_n : n.test x = some d := by
      obtain ⟨_, -, -, hown'⟩ := hte
      cases v with
      | unique =>
        dsimp only at hown'; subst hown'
        unfold _root_.Link.Calls.NdState.test at htx' ⊢
        have hxa : x ≠ a := by
          intro h; subst h
          simp only [List.mem_map] at ho
          obtain ⟨o0, -, ho0_eq⟩ := ho
          by_cases h0a : o0.address = x
          · simp only [h0a, ↓reduceIte] at ho0_eq; rw [← ho0_eq] at host; cases host
          · simp only [h0a, ↓reduceIte] at ho0_eq; rw [← ho0_eq] at hox; exact h0a hox
        dsimp only at htx'
        rw [List.findSome?_map] at htx'
        rw [← htx']
        congr 1; funext o; simp only [Function.comp]
        by_cases hoa : o.address = a
        · simp [hoa, hxa.symm]
        · simp [hoa]
      | duplicate =>
        dsimp only at hown'; subst hown'
        unfold _root_.Link.Calls.NdState.test at htx' ⊢
        have hxa : x ≠ a := by
          rw [_root_.Link.Nd.Host.without, List.mem_filter] at ho
          intro h; subst h; simp [hox] at ho
        dsimp only at htx'
        have hfilt : ∀ (l : List _root_.Link.Nd.Host.OwnAddress)
            (f : _root_.Link.Nd.Host.OwnAddress → Option _root_.Link.Nd.Host.Dad),
            (∀ y, y.address = a → f y = none) →
            (_root_.Link.Nd.Host.without l a).findSome? f = l.findSome? f := by
          intro l f hf
          induction l with
          | nil => rfl
          | cons y ys ih =>
            simp only [_root_.Link.Nd.Host.without, List.filter_cons, List.findSome?_cons]
            by_cases hya : y.address = a
            · simp only [hya, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hf y hya]
              exact ih
            · have hbn : (y.address != a) = true := bne_iff_ne.mpr hya
              simp only [hbn, ↓reduceIte, List.findSome?_cons]
              unfold _root_.Link.Nd.Host.without at ih
              rw [ih]
        rw [hfilt] at htx'
        · exact htx'
        · intro y hya; have : y.address ≠ x := fun e => hxa (e.symm.trans hya); simp [this]
      | pending =>
        dsimp only at hown'; subst hown'
        exact htx'
    exact ⟨x, d, htest_n, hdt⟩
  · dsimp only at hcx hor
    simp only [hdis_f, Bool.false_eq_true, ↓reduceIte] at hcx hor
    exact Or.inr (Or.inl ⟨x, en, hcx, hor⟩)
  · dsimp only at hm
    simp only [hdis_f, Bool.false_eq_true, ↓reduceIte] at hm
    exact Or.inr (Or.inr (Or.inl ⟨x, act, hm, hlt⟩))
  · exfalso
    have hle := hnoexp' sol hsol hany
    have : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl
    omega

def OwedNsReachCompat (n : _root_.Link.Calls.NdState) : Prop :=
  ∀ a act, (a, act) ∈ n.owedNs →
    (act = .multicastNs → (n.cache a).any (·.reach == .incomplete) = true) ∧
    (act = .unicastNs → (n.cache a).any (·.reach == .probe) = true)

theorem owedNsReachCompat_setEntry {n : _root_.Link.Calls.NdState} {t : Nat}
    {a : _root_.Link.Nd.Ip6} {after : Option _root_.Link.Nd.Host.Entry} {conf : Bool}
    (h : OwedNsReachCompat n) :
    OwedNsReachCompat (n.setEntry t a after conf) := by
  intro x act hmem
  simp only [_root_.Link.Calls.NdState.setEntry, List.mem_filter] at hmem ⊢
  by_cases hxa : x = a
  · subst hxa
    simp only [↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmem ⊢
    constructor
    · intro hact; subst hact
      rcases hmem.2 with ⟨-, hinc⟩ | ⟨habs, -⟩
      · exact hinc
      · cases habs
    · intro hact; subst hact
      rcases hmem.2 with ⟨habs, -⟩ | ⟨-, hpr⟩
      · cases habs
      · exact hpr
  · simp only [hxa, ↓reduceIte]
    exact h x act hmem.1

theorem naUpdate_actions_mem (router solicited overrides : Bool)
    (tlla : Option _root_.Link.Eth.Mac) (before : Option _root_.Link.Nd.Host.Entry)
    (x : _root_.Link.Nd.Host.Action)
    (hx : x ∈ (_root_.Link.Nd.Host.naUpdate router solicited overrides tlla before).2) :
    x ≠ .multicastNs ∧ x ≠ .unicastNs ∧ x ≠ .addressUnreachable := by
  cases before with
  | none => simp [_root_.Link.Nd.Host.naUpdate] at hx
  | some en0 =>
    obtain ⟨r0, la0, ir0⟩ := en0
    unfold _root_.Link.Nd.Host.naUpdate at hx
    have hdisj : x = .sendQueued ∨ x = .removeRouter := by
      cases r0 <;> cases tlla <;> cases solicited <;> cases overrides <;> cases router <;> cases ir0 <;>
        dsimp only at hx <;> (try split at hx) <;> (try split at hx) <;> simp at hx <;>
        first | exact Or.inl hx | exact Or.inr hx | exact hx.symm
    rcases hdisj with rfl | rfl <;> decide

theorem naUpdate_reach_stable (router solicited overrides : Bool)
    (tlla : Option _root_.Link.Eth.Mac) (before : Option _root_.Link.Nd.Host.Entry)
    (en : _root_.Link.Nd.Host.Entry)
    (h : (_root_.Link.Nd.Host.naUpdate router solicited overrides tlla before).1 = some en) :
    en.reach = .stale ∨ en.reach = .reachable ∨ ∃ en0, before = some en0 ∧ en0.reach = en.reach := by
  cases before with
  | none => simp [_root_.Link.Nd.Host.naUpdate] at h
  | some en0 =>
    obtain ⟨r0, la0, ir0⟩ := en0
    unfold _root_.Link.Nd.Host.naUpdate at h
    have hreach : en.reach = .stale ∨ en.reach = .reachable ∨ en.reach = r0 := by
      have h1 := congrArg (Option.map _root_.Link.Nd.Host.Entry.reach) h
      simp only [Option.map_some] at h1
      cases r0 <;> cases tlla <;> cases solicited <;> cases overrides <;> cases router <;>
        simp only [Bool.false_eq_true, Bool.and_false, Bool.and_true, Bool.true_and,
          Bool.false_and, Bool.not_true, Bool.not_false, ↓reduceIte, Option.isSome_none,
          Option.isSome_some, Option.map_some, Option.some.injEq] at h1 <;>
        (try split at h1) <;> (try split at h1) <;>
        (try simp only [Option.map_some, Option.some.injEq] at h1) <;>
        (try (rw [← h1]; simp))
    rcases hreach with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨⟨r0, la0, ir0⟩, rfl, h3.symm⟩)

theorem overdue_after_setEntry_stable {c : _root_.Link.Calls.Config}
    {n : _root_.Link.Calls.NdState} {t : Nat} {a : _root_.Link.Nd.Ip6}
    {after : Option _root_.Link.Nd.Host.Entry} {conf : Bool}
    (hnod : ¬ n.Overdue c t) (hcomp : OwedNsReachCompat n)
    (hnoexp : ∀ sol ∈ n.owedNa, (n.own.any fun o => o.address == sol.target && o.anycast) = true →
      t ≤ sol.received + 1000)
    (hstable : ∀ en, after = some en → en.reach = .stale ∨ en.reach = .reachable ∨
      ∃ en0, n.cache a = some en0 ∧ en0.reach = en.reach) :
    ¬ (n.setEntry t a after conf).Overdue c t := by
  intro hov
  obtain ⟨hen, hbody⟩ := hov
  rcases _root_.Link.Calls.or5_last hbody with h5 | h1 | ⟨x, en, hcx, hor⟩ | ⟨x, act, hmem, hlt⟩ | ⟨sol, hsol, hany, -, hgt⟩
  · exact hnod ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
  · exact hnod ⟨hen, Or.inl h1⟩
  · simp only [_root_.Link.Calls.NdState.setEntry] at hcx hor
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte] at hcx
      rcases hstable en hcx with hst | hrch | ⟨en0, hca0, hr0⟩
      · rcases hor with ⟨h, -⟩ | ⟨h | h, -⟩ <;> rw [hst] at h <;> cases h
      · rcases hor with ⟨h, -⟩ | ⟨h | h, -⟩ <;> rw [hrch] at h <;> cases h
      · apply hnod; refine ⟨hen, Or.inr (Or.inl ⟨x, en0, hca0, ?_⟩)⟩
        have hmv_eq : (n.cache x).map (·.reach) = after.map (·.reach) := by
          rw [hca0, hcx, Option.map_some, Option.map_some, hr0]
        rcases hor with ⟨hd, hlt⟩ | ⟨hact, hnm, hnu, hlt⟩
        · left
          refine ⟨hr0.trans hd, ?_⟩
          cases hc : conf
          · simpa [hmv_eq, hc] using hlt
          · simp [hmv_eq, hc] at hlt; omega
        · right
          have hnm0 : (x, _root_.Link.Nd.Host.Action.multicastNs) ∉ n.owedNs := by
            intro hm
            rcases hact with hinc | hpr
            · apply hnm; rw [List.mem_filter]; exact ⟨hm, by simp [hcx, hinc]⟩
            · have := (hcomp x .multicastNs hm).1 rfl; rw [hca0] at this; simp [hr0, hpr] at this
          have hnu0 : (x, _root_.Link.Nd.Host.Action.unicastNs) ∉ n.owedNs := by
            intro hm
            rcases hact with hinc | hpr
            · have := (hcomp x .unicastNs hm).2 rfl; rw [hca0] at this; simp [hr0, hinc] at this
            · apply hnu; rw [List.mem_filter]; exact ⟨hm, by simp [hcx, hpr]⟩
          refine ⟨hr0 ▸ hact, hnm0, hnu0, ?_⟩
          cases hc : conf
          · simpa [hmv_eq, hc] using hlt
          · simp [hmv_eq, hc] at hlt; omega
    · simp only [hxa, ↓reduceIte, false_and] at hcx hor
      apply hnod; refine ⟨hen, Or.inr (Or.inl ⟨x, en, hcx, ?_⟩)⟩
      rcases hor with ⟨hd, hlt⟩ | ⟨hact, hnm, hnu, hlt⟩
      · exact Or.inl ⟨hd, hlt⟩
      · refine Or.inr ⟨hact, fun hm => hnm (List.mem_filter.mpr ⟨hm, by simp [hxa]⟩),
          fun hm => hnu (List.mem_filter.mpr ⟨hm, by simp [hxa]⟩), hlt⟩
  · simp only [_root_.Link.Calls.NdState.setEntry, List.mem_filter] at hmem hlt
    apply hnod; refine ⟨hen, Or.inr (Or.inr (Or.inl ⟨x, act, hmem.1, ?_⟩))⟩
    by_cases hxa : x = a
    · subst hxa
      by_cases hmv : ¬ (n.cache x).map (·.reach) = after.map (·.reach) ∨ conf = true
      · simp [hmv] at hlt; omega
      · simpa [hmv] using hlt
    · simp [hxa] at hlt; exact hlt
  · have hle := hnoexp sol hsol hany
    have : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl
    omega

theorem test_setTest_ne (n : _root_.Link.Calls.NdState) (target x : _root_.Link.Nd.Ip6)
    (d' : _root_.Link.Nd.Host.Dad) (hne : x ≠ target) :
    (n.setTest target d').test x = n.test x := by
  unfold _root_.Link.Calls.NdState.test _root_.Link.Calls.NdState.setTest
  dsimp only
  rw [List.findSome?_map]
  congr 1; funext o; simp only [Function.comp]
  by_cases hot : o.address = target
  · cases o.status <;> simp [hot, hne.symm]
  · simp [hot]

theorem test_setTest_eq (n : _root_.Link.Calls.NdState) (target : _root_.Link.Nd.Ip6)
    (d d' : _root_.Link.Nd.Host.Dad) (htest : n.test target = some d) :
    (n.setTest target d').test target = some d' := by
  unfold _root_.Link.Calls.NdState.test at htest ⊢
  unfold _root_.Link.Calls.NdState.setTest
  dsimp only
  have hgen : ∀ l : List _root_.Link.Nd.Host.OwnAddress,
      (l.findSome? fun o => if o.address = target then match o.status with | .tentative d => some d | .assigned _ => none else none) = some d →
      ((l.map fun o => if o.address = target then match o.status with | .tentative _ => { o with status := .tentative d' } | .assigned _ => o else o).findSome?
        fun o => if o.address = target then match o.status with | .tentative d => some d | .assigned _ => none else none) = some d' := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons y ys ih =>
      intro h
      simp only [List.map_cons, List.findSome?_cons] at h ⊢
      by_cases hy : y.address = target
      · cases hys : y.status with
        | assigned _ => simp only [hy, hys, ↓reduceIte] at h ⊢; exact ih h
        | tentative _ => simp [hy]
      · simp only [hy, ↓reduceIte] at h ⊢; exact ih h
  exact hgen n.own htest

theorem dadOnNs_sent_eq (lb : Bool) (src : _root_.Link.Nd.Ip6) (d : _root_.Link.Nd.Host.Dad) :
    (_root_.Link.Nd.Host.dadOnNs lb src d).1.sent = d.sent := by
  unfold _root_.Link.Nd.Host.dadOnNs
  split
  · rfl
  · dsimp only; split <;> (split <;> rfl)

theorem observation_clean {c : _root_.Link.Calls.Config}
    {n : _root_.Link.Calls.NdState} {t : Nat} {a : _root_.Link.Nd.Ip6}
    {after : Option _root_.Link.Nd.Host.Entry} (declined : Bool)
    (hnod : ¬ n.Overdue c t) (hcomp : OwedNsReachCompat n)
    (hnoexp : ∀ sol ∈ n.owedNa, (n.own.any fun o => o.address == sol.target && o.anycast) = true →
      t ≤ sol.received + 1000)
    (hstable : ∀ en, after = some en → en.reach = .stale ∨ en.reach = .reachable ∨
      ∃ en0, n.cache a = some en0 ∧ en0.reach = en.reach) :
    ¬ (n.observe t a after declined).Overdue c t ∧ OwedNsReachCompat (n.observe t a after declined) := by
  cases declined
  · exact ⟨overdue_after_setEntry_stable (conf := false) hnod hcomp hnoexp hstable,
      owedNsReachCompat_setEntry (t := t) (conf := false) hcomp⟩
  · exact ⟨hnod, hcomp⟩

end LinkLayerNdRecv
