import LinkLayer.Lemmas.Progress.Agree
import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Lemmas.Progress.SimInv
import LinkLayer.Record.Clause.Calls
import LinkLayer.Lemmas.Progress.NdBuild

/-! # Progress, recoverability, `wake`, quiescence, and `linkRank` for `Link<Arrays>`

This file: `sim_step_delay`, `applyNud_retrans_room`, `sim_step_retrans`, `sim_step_ns`, `sim_finish_quiescent`, `simRouters`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

/-- What `sim_step_delay` gives about `q'`. -/
structure SimStepDelayPost (c : _root_.Link.Calls.Config) (dom : List Ip6) (rdom : List Ip6) (q : _root_.Link.Calls.State) (next_t : Nat) (a : Ip6) (q' : _root_.Link.Calls.State) : Prop where
  step : _root_.Link.Calls.Step c q (.nud next_t a .delayTimeout) q'
  routers_eq : q'.nd.routers = q.nd.routers
  own : (_root_.Link.Calls.rfc c).Own (.nud next_t a .delayTimeout)
  from_at : (_root_.Link.Calls.rfc c).From next_t [.nud next_t a .delayTimeout]
  sim_inv : SimInv c dom rdom q' next_t
  rank_lt : simRank dom q' < simRank dom q

/-- Priority 5b-delay: fire `.nud next_t a .delayTimeout` for a `Delay` cache entry. -/
theorem sim_step_delay {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t next_t : Nat}
    (si : SimInv c dom rdom q cur_t) (hle : cur_t ≤ next_t) (hnod_next : ¬ Late c q.nd next_t)
    {a : Ip6} {en : Entry} (hc : q.nd.cache a = some en) (hr : en.reach = .delay)
    (hdue : q.nd.since a + delayFirstProbeTime ≤ next_t) :
    ∃ q', SimStepDelayPost c dom rdom q next_t a q' := by
  have ha_dom : a ∈ dom := si.cache_dom a en hc (Or.inr (Or.inl hr))
  have hnot_in_ns : ∀ act, (a, act) ∉ q.nd.owedNs := by
    intro act hmem
    obtain ⟨-, -, hcas⟩ := si.owedNs_inv a act hmem
    rcases hcas with ⟨-, en', hc', hr'⟩ | ⟨-, en', hc', hr'⟩ <;>
      (rw [hc] at hc'; cases hc'; rw [hr] at hr'; cases hr')
  let r := nudStep (q.nd.cache a) .delayTimeout
  let n1 := (q.nd.setEntry next_t a r.1 false).act a r.2 c.resolutionOwedUp
  let q' : _root_.Link.Calls.State := { q.at next_t with nd := { n1 with missedDeadline := false } }
  have hr_eq : r = (some { en with reach := .probe }, [.unicastNs]) := by simp [r, hc, nudStep, hr]
  have happly : q.nd.applyNud c.resolutionOwedUp next_t a .delayTimeout = n1 := by
    have hf : (nudStep (q.nd.cache a) Event.delayTimeout).2.contains Action.addressUnreachable = false := by
      have hr' : nudStep (q.nd.cache a) Event.delayTimeout = r := rfl
      rw [hr', hr_eq]; rfl
    unfold _root_.Link.Calls.NdState.applyNud
    simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    all_goals rfl
  have hstep : _root_.Link.Calls.Step c q (.nud next_t a .delayTimeout) q' :=
    LinkStep.nud_iff.mpr ⟨false, { clock_le := Nat.le_trans si.clock_le hle, kind := Or.inr (Or.inl rfl), timer := hdue, missed := (missedAt_of_not_late si.missed_false hnod_next), selects := (fun hp => by rw [_root_.Link.Calls.NdState.passesRouter_delayTimeout] at hp; cases hp), next := by rw [_root_.Link.Calls.NdState.afterNud_of_not_passes _
        (_root_.Link.Calls.NdState.passesRouter_delayTimeout _ _ _), happly] }⟩
  have hcache' : ∀ x, q'.nd.cache x = if x = a then some { en with reach := .probe } else q.nd.cache x := by
    intro x; simp [q', n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
  have hsince' : ∀ x, q'.nd.since x = if x = a then next_t else q.nd.since x := by
    intro x; simp [q', n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hc, hr]
  have hsent' : ∀ x, q'.nd.sent x = if x = a then 0 else q.nd.sent x := by
    intro x; simp [q', n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hc, hr]
  have howedNs' : q'.nd.owedNs = q.nd.owedNs ++ [(a, .unicastNs)] := by
    have hfilt : (q.nd.owedNs.filter fun p =>
        if p.1 = a then (p.2 == .multicastNs && false) || (p.2 == .unicastNs && true) else true) = q.nd.owedNs := by
      apply List.filter_eq_self.mpr
      intro p hp
      have hne : p.1 ≠ a := fun h => hnot_in_ns p.2 (h ▸ hp)
      simp [hne]
    simpa [q', n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] using
      congrArg (· ++ [(a, Action.unicastNs)]) hfilt
  have hnod' : ¬ Late c q'.nd next_t := by
    rintro ⟨-, h1 | ⟨x, en', hcx, hcas⟩ | ⟨x, act, hxmem, hlt⟩ | ⟨s', hs', hany', hready', hlt'⟩ | h5⟩
    · exact hnod_next ⟨si.ipv6_enabled, Or.inl h1⟩
    · rw [hcache'] at hcx
      by_cases hxa : x = a
      · subst hxa; simp only [↓reduceIte, Option.some.injEq] at hcx; subst hcx
        rcases hcas with ⟨h1, -⟩ | ⟨-, -, hnu, -⟩
        · cases h1
        · exact hnu (by rw [howedNs']; simp)
      · simp only [hxa, ↓reduceIte] at hcx
        have hsi_x : q'.nd.since x = q.nd.since x := by rw [hsince']; simp [hxa]
        rcases hcas with ⟨h1, h2⟩ | ⟨h1, hnm, hnu, hlt⟩
        · rw [hsi_x] at h2
          exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inl ⟨x, en', hcx, Or.inl ⟨h1, h2⟩⟩)⟩
        · rw [hsi_x] at hlt; rw [howedNs'] at hnm hnu
          exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inl ⟨x, en', hcx, Or.inr ⟨h1,
            fun h => hnm (List.mem_append_left _ h), fun h => hnu (List.mem_append_left _ h), hlt⟩⟩)⟩
    · rw [howedNs', List.mem_append, List.mem_singleton] at hxmem
      rcases hxmem with hm | heq
      · have hne : x ≠ a := fun h => hnot_in_ns act (h ▸ hm)
        rw [show q'.nd.since x = q.nd.since x by rw [hsince']; simp [hne],
            show q'.nd.unsendableBase x = q.nd.unsendableBase x by
              simp [_root_.Link.Calls.NdState.unsendableBase, q', n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hne]] at hlt
        exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inl ⟨x, act, hm, hlt⟩))⟩
      · cases heq
        rw [show q'.nd.since a = next_t by rw [hsince']; simp,
            show q'.nd.unsendableBase a = next_t by
              simp [_root_.Link.Calls.NdState.unsendableBase, q', n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hc, hr]] at hlt
        rcases hlt with ⟨hlt, -⟩ | ⟨hlt, -⟩ <;> omega
    · have howedNa_eq : q'.nd.owedNa = q.nd.owedNa := by
        simp [q', n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
      rw [howedNa_eq] at hs'
      have hready0 : isUnspecified s'.ip.src = true ∨ (q.nd.cache s'.ip.src).any (·.reach != .incomplete) = true := by
        rcases hready' with h1 | h2
        · exact Or.inl h1
        · rw [hcache'] at h2
          by_cases hxa : s'.ip.src = a
          · rw [hxa, hc]; right; simp [hr]
          · simp only [hxa, ↓reduceIte] at h2; exact Or.inr h2
      exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨s', hs', hany', hready0, hlt'⟩)))⟩
    · exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inr (by
        simpa [q', n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] using h5))))⟩
  have hsi' : SimInv c dom rdom q' next_t := by
    refine
      { dom_nodup := si.dom_nodup, dom_valid := si.dom_valid
        arp_owed_nil := si.arp_owed_nil, clock_le := le_refl _
        ipv6_enabled := si.ipv6_enabled, missed_false := rfl, not_overdue := hnod'
        transmits_one := si.transmits_one, bareIp_false := si.bareIp_false, mtu_bounds := si.mtu_bounds
        own_nodup := si.own_nodup, own_valid := si.own_valid, dad_inv := si.dad_inv
        cache_dom := fun x en' hcx hr' => by
          rw [hcache'] at hcx
          by_cases hxa : x = a
          · subst hxa; exact ha_dom
          · simp only [hxa, ↓reduceIte] at hcx; exact si.cache_dom x en' hcx hr'
        cache_link := fun x en' hcx hne => by
          rw [hcache'] at hcx
          by_cases hxa : x = a
          · subst hxa; simp only [↓reduceIte, Option.some.injEq] at hcx; subst hcx
            exact si.cache_link x en hc (by rw [hr]; intro h; cases h)
          · simp only [hxa, ↓reduceIte] at hcx; exact si.cache_link x en' hcx hne
        sent_le := fun x en' hcx hr' => by
          rw [hcache'] at hcx; rw [hsent']
          by_cases hxa : x = a
          · simp [hxa]
          · simp only [hxa, ↓reduceIte] at hcx ⊢; exact si.sent_le x en' hcx hr'
        owedNs_nodup := by
          rw [howedNs', List.nodup_append]
          exact ⟨si.owedNs_nodup, List.nodup_singleton _, fun p hp p' hp' heq => by
            simp only [List.mem_singleton] at hp'; subst hp'; subst heq; exact hnot_in_ns .unicastNs hp⟩
        owedNs_uniq := fun x a₁ a₂ h1 h2 => by
          rw [howedNs', List.mem_append, List.mem_singleton] at h1 h2
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact si.owedNs_uniq x a₁ a₂ h1 h2
          · cases h2; exact absurd h1 (hnot_in_ns a₁)
          · cases h1; exact absurd h2 (hnot_in_ns a₂)
          · cases h1; cases h2; rfl
        owedNs_inv := fun x act hx => by
          rw [howedNs', List.mem_append, List.mem_singleton] at hx
          rcases hx with hm | heq
          · have hne : x ≠ a := fun h => hnot_in_ns act (h ▸ hm)
            obtain ⟨hd, hs, hcas⟩ := si.owedNs_inv x act hm
            refine ⟨hd, by rw [hsent']; simp [hne]; exact hs, ?_⟩
            rcases hcas with ⟨hact, en', hcx, hrx⟩ | ⟨hact, en', hcx, hrx⟩
            · exact Or.inl ⟨hact, en', by rw [hcache']; simp [hne]; exact hcx, hrx⟩
            · exact Or.inr ⟨hact, en', by rw [hcache']; simp [hne]; exact hcx, hrx⟩
          · cases heq
            exact ⟨ha_dom, by rw [hsent']; simp, Or.inr ⟨rfl, { en with reach := .probe }, by rw [hcache']; simp, rfl⟩⟩
        owedNa_inv := fun s' hs' => by
          have howedNa_eq : q'.nd.owedNa = q.nd.owedNa := by
            simp [q', n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
          rw [howedNa_eq] at hs'
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := si.owedNa_inv s' hs'
          exact ⟨Nat.le_trans h1 hle, h2, h3, h4, h5, h6, h7, h8⟩
        routers_dom := fun x d hx => by
          have hrt_eq : q'.nd.routers = q.nd.routers := by
            simp [q', n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
          rw [hrt_eq] at hx; exact si.routers_dom x d hx
        places_agree := _root_.Link.Calls.NdState.placesAgree_of_eq si.places_agree
          (by simp [q', n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry])
          (by simp [q', n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry])
        unsendable := fun x en' hcx hr' hnm' hnu' => by
          rw [hcache'] at hcx; by_cases hxa : x = a
          · subst hxa; exact absurd (by rw [howedNs']; simp) hnu'
          · simp only [hxa, ↓reduceIte] at hcx
            rw [show q'.nd.since x = q.nd.since x by rw [hsince']; simp [hxa],
                show q'.nd.unsendableBase x = q.nd.unsendableBase x by
                  simp [_root_.Link.Calls.NdState.unsendableBase, q', n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hxa]]
            exact si.unsendable x en' hcx hr' (fun h => hnm' (by rw [howedNs']; exact List.mem_append_left _ h))
              (fun h => hnu' (by rw [howedNs']; exact List.mem_append_left _ h)) }
  refine ⟨q', hstep, by simp [q', n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry], ⟨rfl, rfl⟩,
    fun e he t' ht => by
      simp only [List.mem_singleton] at he; subst he
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; omega,
    hsi', ?_⟩
  unfold simRank
  have hup_eq : q'.nd.owedUp.length = q.nd.owedUp.length := by
    simp [q', n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
  have hown_eq : (q'.nd.own.map simOwnWeight).sum = (q.nd.own.map simOwnWeight).sum := rfl
  have hc_sub : (dom.map (simCacheWeight q')).sum + 120 ≤ (dom.map (simCacheWeight q)).sum := by
    apply list_sum_map_sub dom (simCacheWeight q) (simCacheWeight q') a 120 si.dom_nodup ha_dom
    · intro x _ hne
      unfold simCacheWeight
      rw [hcache', hsent', howedNs']
      simp only [hne, ↓reduceIte, List.mem_append, List.mem_singleton, Prod.mk.injEq, false_and, or_false]
      exact le_refl _
    · unfold simCacheWeight
      rw [hcache', hsent', howedNs', hc]
      simp [hr]
  have hna_le : (q'.nd.owedNa.map (simNaWeight q')).sum ≤ (q.nd.owedNa.map (simNaWeight q)).sum := by
    have howedNa_eq : q'.nd.owedNa = q.nd.owedNa := by
      simp [q', n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
    rw [howedNa_eq]
    apply list_sum_map_le
    intro s' _
    unfold simNaWeight
    rw [hcache']
    by_cases hxa : s'.ip.src = a
    · simp [hxa, hc]
    · simp [hxa]
  omega

/-- With room in `owedUp`, a retransmission timer applies its result and
restarts the entry's timer; whether it also records a failure cooldown is
left to the result. -/
theorem applyNud_retrans_room (n : _root_.Link.Calls.NdState) (cap : Option Nat) (t : Nat)
    (a : Ip6) (k : Nat) (hcap : cap.any (· ≤ n.owedUp.length) = false) :
    n.applyNud cap t a (.retransTimeout k) =
      { ((n.setEntry t a (nudStep (n.cache a) (.retransTimeout k)).1 false).act a
            (nudStep (n.cache a) (.retransTimeout k)).2 cap) with
        since := fun x => if x = a then t else
          ((n.setEntry t a (nudStep (n.cache a) (.retransTimeout k)).1 false).act a
            (nudStep (n.cache a) (.retransTimeout k)).2 cap).since x
        failedUntil := (n.applyNud cap t a (.retransTimeout k)).failedUntil } := by
  unfold _root_.Link.Calls.NdState.applyNud
  simp only [hcap, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  cases (nudStep (n.cache a) (.retransTimeout k)).2.contains .addressUnreachable <;> rfl

/-- What `sim_step_retrans` gives about `q'`. -/
structure SimStepRetransPost (c : _root_.Link.Calls.Config) (dom : List Ip6) (rdom : List Ip6) (q : _root_.Link.Calls.State) (next_t : Nat) (a : Ip6) (router : Option Ip6) (q' : _root_.Link.Calls.State) : Prop where
  step : _root_.Link.Calls.Step c q (.nud next_t a (.retransTimeout (q.nd.sent a)) router) q'
  routers_eq : q'.nd.routers = q.nd.routers
  own : (_root_.Link.Calls.rfc c).Own (.nud next_t a (.retransTimeout (q.nd.sent a)) router)
  from_time : (_root_.Link.Calls.rfc c).From next_t [.nud next_t a (.retransTimeout (q.nd.sent a)) router]
  sim_inv : SimInv c dom rdom q' next_t
  rank_lt : simRank dom q' < simRank dom q

/-- Priority 5b-retrans: fire `.nud next_t a (.retransTimeout (q.nd.sent a))` for an `Incomplete` or `Probe` cache entry. -/
theorem sim_step_retrans {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t next_t : Nat}
    (si : SimInv c dom rdom q cur_t) (hle : cur_t ≤ next_t) (hnod_next : ¬ Late c q.nd next_t)
    (hno_ready : ∀ s' ∈ q.nd.owedNa, (q.nd.cache s'.ip.src).any (·.reach != .incomplete) = false)
    {a : Ip6} {en : Entry} (hc : q.nd.cache a = some en)
    (hr : en.reach = .incomplete ∨ en.reach = .probe)
    (hnm : (a, .multicastNs) ∉ q.nd.owedNs) (hnu : (a, .unicastNs) ∉ q.nd.owedNs)
    (hdue : q.nd.since a + q.nd.vars.retransTimer ≤ next_t)
    (hcap : c.resolutionOwedUp.any (· ≤ q.nd.owedUp.length) = false) :
    ∃ router q', SimStepRetransPost c dom rdom q next_t a router q' := by
  have ha_dom : a ∈ dom := si.cache_dom a en hc (by rcases hr with h | h <;> simp [h])
  have hsent_le3 : q.nd.sent a ≤ 3 := si.sent_le a en hc hr
  have hnot_in_ns : ∀ act, (a, act) ∉ q.nd.owedNs := by
    intro act hmem
    obtain ⟨-, -, hcas⟩ := si.owedNs_inv a act hmem
    rcases hcas with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hnm hmem
    · exact hnu hmem
  let ev : Event := .retransTimeout (q.nd.sent a)
  let r := nudStep (q.nd.cache a) ev
  let n1 := (q.nd.setEntry next_t a r.1 false).act a r.2 c.resolutionOwedUp
  let n2 := { n1 with since := fun x => if x = a then next_t else n1.since x }
  let q' : _root_.Link.Calls.State := { q.at next_t with nd := { n2 with missedDeadline := false } }
  -- the step's state: `q'` with the failure cooldown the timer records
  let qf : _root_.Link.Calls.State :=
    { q' with nd := { q'.nd with failedUntil := (q.nd.applyNud c.resolutionOwedUp next_t a ev).failedUntil } }
  have happly : q.nd.applyNud c.resolutionOwedUp next_t a ev =
      { n2 with failedUntil := (q.nd.applyNud c.resolutionOwedUp next_t a ev).failedUntil } :=
    applyNud_retrans_room q.nd c.resolutionOwedUp next_t a (q.nd.sent a) hcap
  -- the default router the timer names when it passes over a listed router
  obtain ⟨router, hrouter⟩ : ∃ router : Option Ip6, q.nd.passesRouter c.resolutionOwedUp a ev = true →
      (q.nd.passedNud c next_t a ev).DefaultRouter router := by
    obtain ⟨d, hd⟩ := (q.nd.passedNud c next_t a ev).exists_defaultRouter
      (_root_.Link.Calls.NdState.placesAgree_passedNud si.places_agree c next_t a ev)
    exact ⟨d, fun _ => hd⟩
  obtain ⟨k, o, rt, hafter⟩ := q.nd.afterNud_eq c next_t a ev router
  let qfinal : _root_.Link.Calls.State :=
    { qf with nd := { qf.nd with routerNext := k, owedUp := o, routerTold := rt } }
  have hstep : _root_.Link.Calls.Step c q (.nud next_t a ev router) qfinal :=
    LinkStep.nud_iff.mpr ⟨false, { clock_le := Nat.le_trans si.clock_le hle, kind := Or.inr (Or.inr ⟨rfl, by rw [hc]; rcases hr with h | h <;> simp [h], hnm, hnu⟩), timer := hdue, missed := (missedAt_of_not_late si.missed_false hnod_next), selects := hrouter, next := by rw [hafter, happly] }⟩
  have hafterLen : o.length ≤ q'.nd.owedUp.length + 1 := by
    have h := q.nd.afterNud_owedUp_length c next_t a ev router
    rw [hafter, happly] at h
    exact h
  have finalRank : simRank dom qfinal ≤ simRank dom q' + 1 := by
    have h := simRank_told dom qf k o rt
    have same : simRank dom qf = simRank dom q' := rfl
    have up : qf.nd.owedUp = q'.nd.owedUp := rfl
    rw [same, up] at h
    change simRank dom qfinal + q'.nd.owedUp.length = simRank dom q' + o.length at h
    omega
  by_cases hlt3 : q.nd.sent a < 3
  · -- Subcase 1: sent a < 3 -> keep entry, add owedNs
    let act : Action := match en.reach with | .incomplete => .multicastNs | _ => .unicastNs
    have hr_eq : r = (some en, [act]) := by
      rcases hr with h | h <;> simp [r, ev, hc, nudStep, h, act, maxMulticastSolicit, maxUnicastSolicit, hlt3]
    have hcache' : ∀ x, q'.nd.cache x = q.nd.cache x := by
      intro x
      simp only [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
      split
      · rename_i hxa; subst hxa; exact hc.symm
      · rfl
    have hsince' : ∀ x, q'.nd.since x = if x = a then next_t else q.nd.since x := by
      intro x
      by_cases hxa : x = a
      · simp [q', n2, hxa]
      · simp [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hxa]
    have hsent' : ∀ x, q'.nd.sent x = q.nd.sent x := by
      intro x
      simp only [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hc]
      simp
    have hact_is : (act == .multicastNs || act == .unicastNs) = true := by
      rcases hr with h | h <;> simp [act, h]
    have hact_ne_u : Action.addressUnreachable ≠ act := by
      rcases hr with h | h <;> simp [act, h]
    have hact_ne_r : Action.removeRouter ≠ act := by
      rcases hr with h | h <;> simp [act, h]
    have howedNa_eq1 : q'.nd.owedNa = q.nd.owedNa := by
      simp [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hact_ne_u]
    have hrouters_eq1 : q'.nd.routers = q.nd.routers := by
      simp [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hact_ne_r]
    have howedUp_eq1 : q'.nd.owedUp = q.nd.owedUp := by
      simp [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hact_ne_u]
    have howedNs' : q'.nd.owedNs = q.nd.owedNs ++ [(a, act)] := by
      have hfilt : (q.nd.owedNs.filter fun p =>
          if p.1 = a then (p.2 == .multicastNs && (some en).any (·.reach == .incomplete)) ||
            (p.2 == .unicastNs && (some en).any (·.reach == .probe)) else true) = q.nd.owedNs := by
        apply List.filter_eq_self.mpr
        intro p hp
        have hne : p.1 ≠ a := fun h => hnot_in_ns p.2 (h ▸ hp)
        simp [hne]
      simp only [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
        hfilt, List.filter_cons, hact_is, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil]
    have hnod' : ¬ Late c q'.nd next_t := by
      rintro ⟨-, h1 | ⟨x, en', hcx, hcas⟩ | ⟨x, act', hxmem, hlt⟩ | ⟨s', hs', hany', hready', hlt'⟩ | h5⟩
      · exact hnod_next ⟨si.ipv6_enabled, Or.inl h1⟩
      · rw [hcache'] at hcx
        by_cases hxa : x = a
        · subst hxa
          rcases hcas with ⟨h1, -⟩ | ⟨-, -, -, hlt⟩
          · rw [hc] at hcx; cases hcx; rcases hr with h | h <;> (rw [h] at h1; cases h1)
          · rw [hsince'] at hlt; simp at hlt; omega
        · have hsi_x : q'.nd.since x = q.nd.since x := by rw [hsince']; simp [hxa]
          rcases hcas with ⟨h1, h2⟩ | ⟨h1, hnm', hnu', hlt⟩
          · rw [hsi_x] at h2
            exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inl ⟨x, en', hcx, Or.inl ⟨h1, h2⟩⟩)⟩
          · rw [hsi_x] at hlt; rw [howedNs'] at hnm' hnu'
            exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inl ⟨x, en', hcx, Or.inr ⟨h1,
              fun h => hnm' (List.mem_append_left _ h), fun h => hnu' (List.mem_append_left _ h), hlt⟩⟩)⟩
      · rw [howedNs', List.mem_append, List.mem_singleton] at hxmem
        rcases hxmem with hm | heq
        · have hne : x ≠ a := fun h => hnot_in_ns act' (h ▸ hm)
          rw [show q'.nd.since x = q.nd.since x by rw [hsince']; simp [hne],
              show q'.nd.unsendableBase x = q.nd.unsendableBase x by
                simp [_root_.Link.Calls.NdState.unsendableBase, q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hc]] at hlt
          exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inl ⟨x, act', hm, hlt⟩))⟩
        · cases heq
          rw [show q'.nd.since a = next_t by rw [hsince']; simp,
              show q'.nd.unsendableBase a = q.nd.unsendableBase a by
                simp [_root_.Link.Calls.NdState.unsendableBase, q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hc]] at hlt
          rcases hlt with ⟨hlt, -⟩ | ⟨hlt, -⟩
          · omega
          · have hle_base := si.unsendable a en hc hr hnm hnu
            have h3 : maxMulticastSolicit = 3 := rfl
            rw [h3, show q'.nd.vars.retransTimer = q.nd.vars.retransTimer from rfl,
                show q'.nd.retransChangedAt = q.nd.retransChangedAt from rfl] at hlt
            exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inl ⟨a, en, hc, Or.inr ⟨hr, hnm, hnu, by omega⟩⟩)⟩
      · rw [howedNa_eq1] at hs'
        have hready0 : isUnspecified s'.ip.src = true ∨ (q.nd.cache s'.ip.src).any (·.reach != .incomplete) = true := by
          simpa [hcache'] using hready'
        exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨s', hs', hany', hready0, hlt'⟩)))⟩
      · exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inr (by rw [hrouters_eq1] at h5; exact h5))))⟩
    have hsi' : SimInv c dom rdom q' next_t := by
      refine
        { dom_nodup := si.dom_nodup, dom_valid := si.dom_valid
          arp_owed_nil := si.arp_owed_nil, clock_le := le_refl _
          ipv6_enabled := si.ipv6_enabled, missed_false := rfl, not_overdue := hnod'
          transmits_one := si.transmits_one, bareIp_false := si.bareIp_false, mtu_bounds := si.mtu_bounds
          own_nodup := si.own_nodup, own_valid := si.own_valid, dad_inv := si.dad_inv
          cache_dom := fun x en' hcx => si.cache_dom x en' (by rwa [hcache'] at hcx)
          cache_link := fun x en' hcx => si.cache_link x en' (by rwa [hcache'] at hcx)
          sent_le := fun x en' hcx => by rw [hsent']; exact si.sent_le x en' (by rwa [hcache'] at hcx)
          owedNs_nodup := by
            rw [howedNs', List.nodup_append]
            exact ⟨si.owedNs_nodup, List.nodup_singleton _, fun p hp p' hp' heq => by
              simp only [List.mem_singleton] at hp'; subst hp'; subst heq; exact hnot_in_ns act hp⟩
          owedNs_uniq := fun x a₁ a₂ h1 h2 => by
            rw [howedNs', List.mem_append, List.mem_singleton] at h1 h2
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact si.owedNs_uniq x a₁ a₂ h1 h2
            · cases h2; exact absurd h1 (hnot_in_ns a₁)
            · cases h1; exact absurd h2 (hnot_in_ns a₂)
            · cases h1; cases h2; rfl
          owedNs_inv := fun x act' hx => by
            rw [howedNs', List.mem_append, List.mem_singleton] at hx
            rcases hx with hm | heq
            · obtain ⟨hd, hs, hcas⟩ := si.owedNs_inv x act' hm
              refine ⟨hd, by rw [hsent']; exact hs, ?_⟩
              rcases hcas with ⟨hact, en', hcx, hrx⟩ | ⟨hact, en', hcx, hrx⟩
              · exact Or.inl ⟨hact, en', by rw [hcache']; exact hcx, hrx⟩
              · exact Or.inr ⟨hact, en', by rw [hcache']; exact hcx, hrx⟩
            · cases heq
              refine ⟨ha_dom, by rw [hsent']; exact hlt3, ?_⟩
              rcases hr with h | h
              · exact Or.inl ⟨by simp [act, h], en, by rw [hcache']; exact hc, h⟩
              · exact Or.inr ⟨by simp [act, h], en, by rw [hcache']; exact hc, h⟩
          owedNa_inv := fun s' hs' => by
            rw [howedNa_eq1] at hs'
            obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := si.owedNa_inv s' hs'
            exact ⟨Nat.le_trans h1 hle, h2, h3, h4, h5, h6, h7, h8⟩
          routers_dom := fun x d hx => by
            rw [hrouters_eq1] at hx; exact si.routers_dom x d hx
          places_agree := _root_.Link.Calls.NdState.placesAgree_of_eq si.places_agree hrouters_eq1
            (by simp [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hact_ne_r])
          unsendable := fun x en' hcx hr' hnm' hnu' => by
            rw [hcache'] at hcx; by_cases hxa : x = a
            · subst hxa; rcases hr with h | h
              · exact absurd (by rw [howedNs']; simp [act, h]) hnm'
              · exact absurd (by rw [howedNs']; simp [act, h]) hnu'
            · rw [show q'.nd.since x = q.nd.since x by rw [hsince']; simp [hxa],
                  show q'.nd.unsendableBase x = q.nd.unsendableBase x by
                    simp [_root_.Link.Calls.NdState.unsendableBase, q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hc]]
              exact si.unsendable x en' hcx hr' (fun h => hnm' (by rw [howedNs']; exact List.mem_append_left _ h))
                (fun h => hnu' (by rw [howedNs']; exact List.mem_append_left _ h)) }
    refine ⟨router, qfinal, hstep, hrouters_eq1, ⟨rfl, rfl⟩,
      fun e he t' ht => by
        simp only [List.mem_singleton] at he; subst he
        simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; omega,
      (hsi'.with_failedUntil _).with_told k o rt, ?_⟩
    refine Nat.lt_of_le_of_lt finalRank ?_
    show simRank dom q' + 1 < simRank dom q
    unfold simRank
    have hup_eq : q'.nd.owedUp.length = q.nd.owedUp.length := by rw [howedUp_eq1]
    have hown_eq : (q'.nd.own.map simOwnWeight).sum = (q.nd.own.map simOwnWeight).sum := rfl
    have hc_sub : (dom.map (simCacheWeight q')).sum + 10 ≤ (dom.map (simCacheWeight q)).sum := by
      apply list_sum_map_sub dom (simCacheWeight q) (simCacheWeight q') a 10 si.dom_nodup ha_dom
      · intro x _ hne
        unfold simCacheWeight
        rw [hcache', hsent', howedNs']
        simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, hne, false_and, or_false]
        exact le_refl _
      · unfold simCacheWeight
        rw [hcache', hsent', howedNs', hc]
        have hnot0 : ¬ ((a, .multicastNs) ∈ q.nd.owedNs ∨ (a, .unicastNs) ∈ q.nd.owedNs) := by
          rintro (h | h)
          · exact hnm h
          · exact hnu h
        rcases hr with h | h <;> simp [h, act, hnot0]
    have hna_eq : (q'.nd.owedNa.map (simNaWeight q')).sum = (q.nd.owedNa.map (simNaWeight q)).sum := by
      have h2 : simNaWeight q' = simNaWeight q := by funext s'; simp [simNaWeight, hcache']
      rw [howedNa_eq1, h2]
    omega
  · -- Subcase 2: sent a = 3 -> delete entry (and for incomplete, emit unreachable & drop owedNa waiting on a)
    have hsent3 : q.nd.sent a = 3 := by omega
    let acts : List Action := match en.reach with | .incomplete => [.addressUnreachable] | _ => []
    have hr_eq : r = (none, acts) := by
      rcases hr with h | h <;> simp [r, ev, hc, nudStep, h, acts, maxMulticastSolicit, maxUnicastSolicit, hsent3]
    have hcache' : ∀ x, q'.nd.cache x = if x = a then none else q.nd.cache x := by
      intro x; simp [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
    have hsince' : ∀ x, q'.nd.since x = if x = a then next_t else q.nd.since x := by
      intro x
      by_cases hxa : x = a
      · simp [q', n2, hxa]
      · simp [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hxa]
    have hsent' : ∀ x, q'.nd.sent x = if x = a then 0 else q.nd.sent x := by
      intro x
      simp only [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hc]
      by_cases hxa : x = a <;> simp [hxa]
    have howedNs' : q'.nd.owedNs = q.nd.owedNs := by
      have hfilt : (q.nd.owedNs.filter fun p =>
          if p.1 = a then (p.2 == .multicastNs && false) || (p.2 == .unicastNs && false) else true) = q.nd.owedNs := by
        apply List.filter_eq_self.mpr
        intro p hp
        have hne : p.1 ≠ a := fun h => hnot_in_ns p.2 (h ▸ hp)
        simp [hne]
      have hacts_filt : (acts.filter fun x => x == .multicastNs || x == .unicastNs) = [] := by
        rcases hr with h | h <;> simp [acts, h]
      simpa [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hacts_filt] using hfilt
    have hacts_not_rem : Action.removeRouter ∉ acts := by
      rcases hr with h | h <;> simp [acts, h]
    have hna_sub_mem : ∀ s' ∈ q'.nd.owedNa, s' ∈ q.nd.owedNa := by
      intro s' hs'
      simp only [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act] at hs'
      split at hs'
      · exact (List.mem_filter.mp hs').1
      · exact hs'
    have hnod' : ¬ Late c q'.nd next_t := by
      rintro ⟨-, h1 | ⟨x, en', hcx, hcas⟩ | ⟨x, act', hxmem, hlt⟩ | ⟨s', hs', hany', hready', hlt'⟩ | h5⟩
      · exact hnod_next ⟨si.ipv6_enabled, Or.inl h1⟩
      · rw [hcache'] at hcx
        by_cases hxa : x = a
        · simp [hxa] at hcx
        · simp only [hxa, ↓reduceIte] at hcx
          have hsi_x : q'.nd.since x = q.nd.since x := by rw [hsince']; simp [hxa]
          rw [howedNs'] at hcas
          rcases hcas with ⟨h1, h2⟩ | ⟨h1, hnm', hnu', hlt⟩
          · rw [hsi_x] at h2
            exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inl ⟨x, en', hcx, Or.inl ⟨h1, h2⟩⟩)⟩
          · rw [hsi_x] at hlt
            exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inl ⟨x, en', hcx, Or.inr ⟨h1, hnm', hnu', hlt⟩⟩)⟩
      · rw [howedNs'] at hxmem
        have hne : x ≠ a := fun h => hnot_in_ns act' (h ▸ hxmem)
        rw [show q'.nd.since x = q.nd.since x by rw [hsince']; simp [hne],
            show q'.nd.unsendableBase x = q.nd.unsendableBase x by
              simp [_root_.Link.Calls.NdState.unsendableBase, q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hne]] at hlt
        exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inl ⟨x, act', hxmem, hlt⟩))⟩
      · have hs0 := hna_sub_mem s' hs'
        have hready0 : isUnspecified s'.ip.src = true ∨ (q.nd.cache s'.ip.src).any (·.reach != .incomplete) = true := by
          rcases hready' with h1 | h2
          · exact Or.inl h1
          · rw [hcache'] at h2
            by_cases hxa : s'.ip.src = a
            · simp [hxa] at h2
            · simp only [hxa, ↓reduceIte] at h2; exact Or.inr h2
        exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨s', hs0, hany', hready0, hlt'⟩)))⟩
      · exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inr (by
        simpa [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hacts_not_rem] using h5))))⟩
    have hsi' : SimInv c dom rdom q' next_t := by
      refine
        { dom_nodup := si.dom_nodup, dom_valid := si.dom_valid
          arp_owed_nil := si.arp_owed_nil, clock_le := le_refl _
          ipv6_enabled := si.ipv6_enabled, missed_false := rfl, not_overdue := hnod'
          transmits_one := si.transmits_one, bareIp_false := si.bareIp_false, mtu_bounds := si.mtu_bounds
          own_nodup := si.own_nodup, own_valid := si.own_valid, dad_inv := si.dad_inv
          cache_dom := fun x en' hcx hr' => by
            rw [hcache'] at hcx
            by_cases hxa : x = a
            · simp [hxa] at hcx
            · simp only [hxa, ↓reduceIte] at hcx; exact si.cache_dom x en' hcx hr'
          cache_link := fun x en' hcx hne => by
            rw [hcache'] at hcx
            by_cases hxa : x = a
            · simp [hxa] at hcx
            · simp only [hxa, ↓reduceIte] at hcx; exact si.cache_link x en' hcx hne
          sent_le := fun x en' hcx hr' => by
            rw [hcache'] at hcx
            by_cases hxa : x = a
            · simp [hxa] at hcx
            · simp only [hxa, ↓reduceIte] at hcx
              rw [hsent']; simp only [hxa, ↓reduceIte]; exact si.sent_le x en' hcx hr'
          owedNs_nodup := by rw [howedNs']; exact si.owedNs_nodup
          owedNs_uniq := by rw [howedNs']; exact si.owedNs_uniq
          owedNs_inv := fun x act' hx => by
            rw [howedNs'] at hx
            have hne : x ≠ a := fun h => hnot_in_ns act' (h ▸ hx)
            obtain ⟨hd, hs, hcas⟩ := si.owedNs_inv x act' hx
            refine ⟨hd, by rw [hsent']; simp [hne]; exact hs, ?_⟩
            rcases hcas with ⟨hact, en', hcx, hrx⟩ | ⟨hact, en', hcx, hrx⟩
            · exact Or.inl ⟨hact, en', by rw [hcache']; simp [hne]; exact hcx, hrx⟩
            · exact Or.inr ⟨hact, en', by rw [hcache']; simp [hne]; exact hcx, hrx⟩
          owedNa_inv := fun s' hs' => by
            obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := si.owedNa_inv s' (hna_sub_mem s' hs')
            exact ⟨Nat.le_trans h1 hle, h2, h3, h4, h5, h6, h7, h8⟩
          routers_dom := fun x d hx => by
            have hr_eq' : q'.nd.routers = q.nd.routers := by
              simp [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hacts_not_rem]
            rw [hr_eq'] at hx; exact si.routers_dom x d hx
          places_agree := _root_.Link.Calls.NdState.placesAgree_of_eq si.places_agree
            (by simp [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hacts_not_rem])
            (by simp [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hacts_not_rem])
          unsendable := fun x en' hcx hr' hnm' hnu' => by
            rw [hcache'] at hcx; by_cases hxa : x = a
            · simp [hxa] at hcx
            · simp only [hxa, ↓reduceIte] at hcx; rw [howedNs'] at hnm' hnu'
              rw [show q'.nd.since x = q.nd.since x by rw [hsince']; simp [hxa],
                  show q'.nd.unsendableBase x = q.nd.unsendableBase x by
                    simp [_root_.Link.Calls.NdState.unsendableBase, q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hxa]]
              exact si.unsendable x en' hcx hr' hnm' hnu' }
    refine ⟨router, qfinal, hstep, (show q'.nd.routers = q.nd.routers by
        simp [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hacts_not_rem]), ⟨rfl, rfl⟩,
      fun e he t' ht => by
        simp only [List.mem_singleton] at he; subst he
        simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; omega,
      (hsi'.with_failedUntil _).with_told k o rt, ?_⟩
    refine Nat.lt_of_le_of_lt finalRank ?_
    show simRank dom q' + 1 < simRank dom q
    unfold simRank
    have hup_le : q'.nd.owedUp.length ≤ q.nd.owedUp.length + 1 := by
      simp only [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
      exact Nat.le_trans (_root_.Link.Calls.pushOwedUp_length_le_add _ _ _) (by split <;> simp)
    have hown_eq : (q'.nd.own.map simOwnWeight).sum = (q.nd.own.map simOwnWeight).sum := rfl
    have hc_sub : (dom.map (simCacheWeight q')).sum + 30 ≤ (dom.map (simCacheWeight q)).sum := by
      apply list_sum_map_sub dom (simCacheWeight q) (simCacheWeight q') a 30 si.dom_nodup ha_dom
      · intro x _ hne
        unfold simCacheWeight
        rw [hcache', hsent', howedNs']
        simp only [hne, ↓reduceIte]
        exact le_refl _
      · unfold simCacheWeight
        rw [hcache', hc]
        have hnot0 : ¬ ((a, .multicastNs) ∈ q.nd.owedNs ∨ (a, .unicastNs) ∈ q.nd.owedNs) := by
          rintro (h | h)
          · exact hnm h
          · exact hnu h
        rcases hr with h | h <;> simp [h, hnot0, hsent3]
    have hna_le : (q'.nd.owedNa.map (simNaWeight q')).sum ≤ (q.nd.owedNa.map (simNaWeight q)).sum := by
      rcases hr with h | h
      · -- Incomplete: acts = [.addressUnreachable], so every s' with s'.ip.src = a and !isUnspecified is filtered out!
        have hna_eq : q'.nd.owedNa = q.nd.owedNa.filter (fun s => !(s.ip.src == a && !isUnspecified s.ip.src)) := by
          simp [q', n2, n1, hr_eq, acts, h, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
        rw [hna_eq]
        have hfilt_le : ∀ l : List _root_.Link.Calls.Solicited,
            ((l.filter (fun s => !(s.ip.src == a && !isUnspecified s.ip.src))).map (simNaWeight q')).sum ≤
            (l.map (simNaWeight q)).sum := by
          intro l; induction l with
          | nil => simp
          | cons s' rest ih =>
            simp only [List.filter_cons, List.map_cons, List.sum_cons]
            split
            · rename_i hkeep
              simp only [List.map_cons, List.sum_cons]
              have hle1 : simNaWeight q' s' ≤ simNaWeight q s' := by
                unfold simNaWeight
                rw [hcache']
                by_cases hxa : s'.ip.src = a
                · by_cases hu : isUnspecified s'.ip.src = false
                  · simp only [hxa, beq_self_eq_true, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false'] at hkeep
                    rw [hxa] at hu; rw [hu] at hkeep; cases hkeep
                  · simp [hu]
                · simp [hxa]
              omega
            · omega
        exact hfilt_le q.nd.owedNa
      · -- Probe: acts = [], and by hno_ready no s' ∈ owedNa has s'.ip.src = a!
        have hna_eq : q'.nd.owedNa = q.nd.owedNa := by
          simp [q', n2, n1, hr_eq, acts, h, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
        rw [hna_eq]
        apply list_sum_map_le
        intro s' hs'
        have hne : s'.ip.src ≠ a := by
          intro heq
          have hnr := hno_ready s' hs'
          rw [heq, hc] at hnr
          simp [h] at hnr
        unfold simNaWeight
        rw [hcache']
        simp [hne]
    omega

/-- What `sim_step_ns` gives about `e`, `q'`. -/
structure SimStepNsPost (c : _root_.Link.Calls.Config) (dom : List Ip6) (rdom : List Ip6) (q : _root_.Link.Calls.State) (next_t : Nat) (e : _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  step : _root_.Link.Calls.Step c q e q'
  routers_eq : q'.nd.routers = q.nd.routers
  own : (_root_.Link.Calls.rfc c).Own e
  from_time : (_root_.Link.Calls.rfc c).From next_t [e]
  sim_inv : SimInv c dom rdom q' next_t
  rank_lt : simRank dom q' < simRank dom q

/-- Priority 5c: send an owed Neighbor Solicitation at `next_t`. -/
theorem sim_step_ns {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t next_t : Nat}
    (si : SimInv c dom rdom q cur_t) (hle : cur_t ≤ next_t) (hnod_next : ¬ Late c q.nd next_t)
    {a : Ip6} {act : Action} (hmem : (a, act) ∈ q.nd.owedNs)
    {src : Ip6} (hsrc : q.nd.assignedUnicast src = true)
    (hdue : (q.nd.nsTimes a).getLast?.getD 0 + q.nd.vars.retransTimer ≤ next_t) :
    ∃ e q', SimStepNsPost c dom rdom q next_t e q' := by
  obtain ⟨ha_dom, hsent_lt, hact_cas⟩ := si.owedNs_inv a act hmem
  obtain ⟨ha_unspec, ha_loop, ha_mcast⟩ := si.dom_valid a ha_dom
  have hwf := si.solicitationSender_wf
  have henc_ex : ∃ opts ip icmp r w,
      _root_.Link.Calls.NsAddressed q.nd a act ip r ∧
      EncodesInEthernetUpTo c.deviceMtu (q.nd.solicitationSender c) .none (.ns a) opts ip icmp r w := by
    rcases hact_cas with ⟨rfl, en, hc, hr⟩ | ⟨rfl, en, hc, hr⟩
    · obtain ⟨opts, ip, icmp, r, w, build_ns_multicast_encodes_post⟩ :=
        build_ns_multicast_encodes hwf hsrc ha_unspec ha_loop ha_mcast
      have h1 := build_ns_multicast_encodes_post.src_eq
      have h2 := build_ns_multicast_encodes_post.dst_eq
      have heie := build_ns_multicast_encodes_post.encodes
      refine ⟨opts, ip, icmp, r, w, ⟨⟨src, by rw [h1]; exact hsrc, fun _ => h1⟩, h2⟩, heie⟩
    · obtain ⟨m, hm⟩ := si.cache_link a en hc (by rw [hr]; intro h; cases h)
      obtain ⟨opts, ip, icmp, r, w, build_ns_unicast_encodes_post⟩ :=
        build_ns_unicast_encodes hwf (dstMac := m) hsrc ha_unspec ha_loop ha_mcast
      have h1 := build_ns_unicast_encodes_post.src_eq
      have h2 := build_ns_unicast_encodes_post.dst_eq
      have h3 := build_ns_unicast_encodes_post.mac_eq
      have heie := build_ns_unicast_encodes_post.encodes
      refine ⟨opts, ip, icmp, r, w, ⟨⟨src, by rw [h1]; exact hsrc, fun _ => h1⟩, h2, en, m, hc, hm, h3⟩, heie⟩
  obtain ⟨opts, ip, icmp, r, w, haddr, heie⟩ := henc_ex
  have hspacing : NsSpacing q.nd.vars.retransTimer ((q.nd.nsTimes a).getLast?.toList ++ [next_t]) := by
    cases hgl : (q.nd.nsTimes a).getLast? with
    | none => simp [NsSpacing]
    | some prev =>
      have hple : prev = (q.nd.nsTimes a).getLast?.getD 0 := by rw [hgl]; rfl
      simp only [Option.toList_some, List.cons_append, List.nil_append, NsSpacing, List.pairwise_cons,
        List.mem_singleton, forall_eq, List.Pairwise.nil, and_true]
      exact ⟨hple ▸ hdue, fun _ h => by cases h⟩
  let q' : _root_.Link.Calls.State :=
    { q.at next_t with nd := { q.nd with
      owedNs := q.nd.owedNs.erase (a, act)
      nsTimes := fun x => if x = a then q.nd.nsTimes x ++ [next_t] else q.nd.nsTimes x
      sent := fun x => if x = a then q.nd.sent x + 1 else q.nd.sent x
      since := fun x => if x = a then next_t else q.nd.since x
      missedDeadline := false } }
  have hstep : _root_.Link.Calls.Step c q (.ns next_t a act opts ip icmp r w) q' :=
    LinkStep.ns_iff.mpr ⟨false, { clock_le := Nat.le_trans si.clock_le hle, ethernet := si.bareIp_false, ipv6_on := si.ipv6_enabled, owed := hmem, addressed := haddr, spacing := hspacing, encodes := heie, missed := missedAt_of_not_late si.missed_false hnod_next, next := rfl }⟩
  have hnot_in' : ∀ act', (a, act') ∉ q'.nd.owedNs := by
    intro act' h
    have hmem0 := List.mem_of_mem_erase h
    have heq := si.owedNs_uniq a act' act hmem0 hmem
    subst heq
    exact (List.Nodup.not_mem_erase si.owedNs_nodup) h
  have hnod' : ¬ Late c q'.nd next_t := by
    rintro ⟨-, h1 | ⟨x, en, hcx, hcase⟩ | ⟨x, act', hxmem, hlt⟩ | h4⟩
    · exact hnod_next ⟨si.ipv6_enabled, Or.inl h1⟩
    · by_cases hxa : x = a
      · subst hxa
        rcases hcase with ⟨hr, -⟩ | ⟨-, -, -, hlt⟩
        · rcases hact_cas with ⟨-, en', hc', hr'⟩ | ⟨-, en', hc', hr'⟩ <;>
            (rw [hc'] at hcx; cases hcx; rw [hr'] at hr; cases hr)
        · simp [q'] at hlt; omega
      · simp only [q', hxa, ↓reduceIte] at hcase
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, hnm, hnu, hlt⟩
        · exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inl ⟨x, en, hcx, Or.inl ⟨h1, h2⟩⟩)⟩
        · have hnm0 : (x, .multicastNs) ∉ q.nd.owedNs := fun h =>
            hnm ((List.mem_erase_of_ne (fun he => hxa (congrArg Prod.fst he))).mpr h)
          have hnu0 : (x, .unicastNs) ∉ q.nd.owedNs := fun h =>
            hnu ((List.mem_erase_of_ne (fun he => hxa (congrArg Prod.fst he))).mpr h)
          exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inl ⟨x, en, hcx, Or.inr ⟨h1, hnm0, hnu0, hlt⟩⟩)⟩
    · have hne : x ≠ a := fun h => hnot_in' act' (h ▸ hxmem)
      rw [show q'.nd.unsendableBase x = q.nd.unsendableBase x by simp [_root_.Link.Calls.NdState.unsendableBase, q', hne]] at hlt
      simp only [q', hne, ↓reduceIte] at hlt
      exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inl ⟨x, act', List.mem_of_mem_erase hxmem, hlt⟩))⟩
    · exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr h4))⟩
  have hsi' : SimInv c dom rdom q' next_t := by
    refine
      { dom_nodup := si.dom_nodup, dom_valid := si.dom_valid
        arp_owed_nil := si.arp_owed_nil, clock_le := le_refl _
        ipv6_enabled := si.ipv6_enabled, missed_false := rfl, not_overdue := hnod'
        transmits_one := si.transmits_one, bareIp_false := si.bareIp_false, mtu_bounds := si.mtu_bounds
        own_nodup := si.own_nodup, own_valid := si.own_valid, dad_inv := si.dad_inv
        cache_dom := si.cache_dom, cache_link := si.cache_link
        sent_le := fun x en hcx hr => by
          dsimp only [q']
          by_cases hxa : x = a
          · subst hxa; simp only [↓reduceIte]; omega
          · simp only [hxa, ↓reduceIte]; exact si.sent_le x en hcx hr
        owedNs_nodup := si.owedNs_nodup.erase _
        owedNs_uniq := fun x a₁ a₂ h1 h2 =>
          si.owedNs_uniq x a₁ a₂ (List.mem_of_mem_erase h1) (List.mem_of_mem_erase h2)
        owedNs_inv := fun x act' hx => by
          have hne : x ≠ a := fun h => hnot_in' act' (h ▸ hx)
          obtain ⟨hd, hs, hcas⟩ := si.owedNs_inv x act' (List.mem_of_mem_erase hx)
          exact ⟨hd, by simp [q', hne, hs], hcas⟩
        owedNa_inv := fun s' hs' => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := si.owedNa_inv s' hs'
          exact ⟨Nat.le_trans h1 hle, h2, h3, h4, h5, h6, h7, h8⟩
        routers_dom := si.routers_dom, places_agree := si.places_agree
        unsendable := fun x en hcx hr hnm hnu => by
          by_cases hxa : x = a
          · subst hxa; simp [_root_.Link.Calls.NdState.unsendableBase, q']
          · simp only [_root_.Link.Calls.NdState.unsendableBase, q', hxa, ↓reduceIte]
            exact si.unsendable x en hcx hr (fun h => hnm ((List.mem_erase_of_ne (fun he => hxa (congrArg Prod.fst he))).mpr h))
              (fun h => hnu ((List.mem_erase_of_ne (fun he => hxa (congrArg Prod.fst he))).mpr h)) }
  refine ⟨.ns next_t a act opts ip icmp r w, q', hstep, rfl, ⟨rfl, rfl⟩,
    fun e he t' ht => by
      simp only [List.mem_singleton] at he; subst he
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; omega,
    hsi', ?_⟩
  unfold simRank
  have hc_sub : (dom.map (simCacheWeight q')).sum + 10 ≤ (dom.map (simCacheWeight q)).sum := by
    apply list_sum_map_sub dom (simCacheWeight q) (simCacheWeight q') a 10 si.dom_nodup ha_dom
    · intro x _ hne
      unfold simCacheWeight
      simp only [q', hne, ↓reduceIte]
      have hm_iff : (x, .multicastNs) ∈ q.nd.owedNs.erase (a, act) ↔ (x, .multicastNs) ∈ q.nd.owedNs :=
        List.mem_erase_of_ne (fun h => hne (congrArg Prod.fst h))
      have hu_iff : (x, .unicastNs) ∈ q.nd.owedNs.erase (a, act) ↔ (x, .unicastNs) ∈ q.nd.owedNs :=
        List.mem_erase_of_ne (fun h => hne (congrArg Prod.fst h))
      simp only [hm_iff, hu_iff]
      exact le_refl _
    · unfold simCacheWeight
      rcases hact_cas with ⟨rfl, en, hc, hr⟩ | ⟨rfl, en, hc, hr⟩
      · rw [hc]; dsimp only; rw [hr]
        have h1 : ¬ ((a, .multicastNs) ∈ q'.nd.owedNs ∨ (a, .unicastNs) ∈ q'.nd.owedNs) := by
          rintro (h | h) <;> exact hnot_in' _ h
        have h2 : (a, .multicastNs) ∈ q.nd.owedNs ∨ (a, .unicastNs) ∈ q.nd.owedNs := Or.inl hmem
        simp only [h1, ↓reduceIte, h2, q']
        omega
      · rw [hc]; dsimp only; rw [hr]
        have h1 : ¬ ((a, .multicastNs) ∈ q'.nd.owedNs ∨ (a, .unicastNs) ∈ q'.nd.owedNs) := by
          rintro (h | h) <;> exact hnot_in' _ h
        have h2 : (a, .multicastNs) ∈ q.nd.owedNs ∨ (a, .unicastNs) ∈ q.nd.owedNs := Or.inr hmem
        simp only [h1, ↓reduceIte, h2, q']
        omega
  have hna_eq : (q'.nd.owedNa.map (simNaWeight q')).sum = (q.nd.owedNa.map (simNaWeight q)).sum := rfl
  simp only [q', hna_eq] at hc_sub ⊢
  omega

/-- What `sim_finish_quiescent` gives about `ext`, `q_fin`. -/
structure SimFinishQuiescentPost (c : _root_.Link.Calls.Config) (q : _root_.Link.Calls.State) (cur_t : Nat) (ext : List _root_.Link.Calls.Ev) (q_fin : _root_.Link.Calls.State) : Prop where
  own : (∀ e ∈ ext, (_root_.Link.Calls.rfc c).Own e)
  from_at : (_root_.Link.Calls.rfc c).From cur_t ext
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ext q_fin
  done : _root_.Link.Calls.Done c q_fin

/-- Finish from a quiescent ND state with no default router left: tick to
`cur_t`, flush stale ARP entries. -/
theorem sim_finish_quiescent {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t : Nat}
    (si : SimInv c dom rdom q cur_t)
    (hup : q.nd.owedUp = []) (hna : q.nd.owedNa = []) (hns : q.nd.owedNs = [])
    (hown : ∀ o ∈ q.nd.own, ∀ d, o.status ≠ .tentative d)
    (hcache : ∀ a en, q.nd.cache a = some en → en.reach = .reachable ∨ en.reach = .stale)
    (hrout : ∀ a, q.nd.routers a = none) :
    ∃ ext q_fin, SimFinishQuiescentPost c q cur_t ext q_fin := by
  let q1 : _root_.Link.Calls.State := { q.at cur_t with nd := { q.nd with missedDeadline := false } }
  have hstep1 : _root_.Link.Calls.Step c q (.tick cur_t) q1 :=
    ⟨si.clock_le, false, missedAt_of_not_late si.missed_false si.not_overdue, rfl⟩
  have hnd1 : q1.nd = q.nd := by
    cases q with
    | mk arp addrs4 dups nd =>
      cases nd; simp only [q1]; have hm := si.missed_false; simp only at hm; subst hm; rfl
  have hnod1 : ¬ Late c q1.nd cur_t := by rw [hnd1]; exact si.not_overdue
  have hclk1 : q1.arp.clock = cur_t := rfl
  obtain ⟨ext3, q3, flush_arp_table_post⟩ :=
    flush_arp_table si.bareIp_false cur_t q1.arp.table.length q1 rfl hclk1
      (by rw [hnd1]; exact si.missed_false) hnod1
  have hown3 := flush_arp_table_post.own
  have hfrom3 := flush_arp_table_post.from_at
  have hrun3 := flush_arp_table_post.runs
  have howed3 := flush_arp_table_post.owed_eq
  have hclk3 := flush_arp_table_post.clock_eq
  have hnd3 := flush_arp_table_post.nd_eq
  have hfresh3 := flush_arp_table_post.fresh
  refine ⟨[.tick cur_t] ++ ext3, q3, ?_, ?_, ?_, ?_⟩
  · apply own_append
    · intro e he; simp only [List.mem_singleton] at he; subst he; exact ⟨rfl, rfl⟩
    · exact hown3
  · apply from_append
    · intro e he t' ht; simp only [List.mem_singleton] at he; subst he
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; omega
    · exact hfrom3
  · exact runs_append (runs_single_step hstep1) hrun3
  · refine ⟨⟨by rw [howed3]; exact si.arp_owed_nil, by rw [hclk3]; exact hfresh3⟩,
      by rw [hnd3, hnd1, hup], by rw [hnd3, hnd1]; exact si.missed_false, fun _ =>
      ⟨by rw [hnd3, hnd1, hna], by rw [hnd3, hnd1, hns],
       fun o ho d => hown o (by rwa [hnd3, hnd1] at ho) d,
       fun a en hc => hcache a en (by rwa [hnd3, hnd1] at hc),
       fun a => by rw [hnd3, hnd1]; exact hrout a,
       by
         rw [hnd3, hnd1]
         exact ages_of_valid_none q3.arp.clock q.nd.own (fun o ho => by
           have hv := si.own_valid o ho
           exact ⟨hv.valid_none, hv.preferred_none, hv.not_optimistic⟩)⟩⟩

/-- The default routers listed, counted over `rdom`: what `routerExpires`
steps still have to discard. -/
def simRouters (rdom : List Ip6) (q : _root_.Link.Calls.State) : Nat :=
  2 * (rdom.filter fun a => (q.nd.routers a).isSome).length

theorem routers_none_of_simRouters {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t : Nat} (si : SimInv c dom rdom q cur_t)
    (h0 : simRouters rdom q = 0) (a : Ip6) : q.nd.routers a = none := by
  cases h : q.nd.routers a with
  | none => rfl
  | some d =>
    exfalso
    have ha := si.routers_dom a d h
    have : 0 < simRouters rdom q := by
      unfold simRouters
      have := List.length_pos_of_mem (l := rdom.filter fun a => (q.nd.routers a).isSome)
        (List.mem_filter.mpr ⟨ha, by simp [h]⟩)
      omega
    omega

theorem simRouters_eq_of {rdom : List Ip6} {q q' : _root_.Link.Calls.State}
    (h : q'.nd.routers = q.nd.routers) : simRouters rdom q' = simRouters rdom q := by
  unfold simRouters; rw [h]

/-- Taking one member `r` out of a predicate shortens what it keeps of a list
holding `r`. -/
theorem filter_remove_lt (rdom : List Ip6) (p p' : Ip6 → Bool) (r : Ip6) (hmem : r ∈ rdom)
    (hr : p r = true) (h' : ∀ x, p' x = (decide (x ≠ r) && p x)) :
    (rdom.filter p').length < (rdom.filter p).length := by
  induction rdom with
  | nil => cases hmem
  | cons x xs ih =>
    have hsub : (xs.filter p').length ≤ (xs.filter p).length := by
      apply List.Sublist.length_le
      apply List.monotone_filter_right
      intro a ha
      rw [h'] at ha
      simp only [ne_eq, Bool.and_eq_true, decide_eq_true_eq] at ha
      exact ha.2
    by_cases hx : x = r
    · subst hx
      have h1 : p' x = false := by rw [h']; simp
      simp only [List.filter_cons, h1, hr, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · have hxs : r ∈ xs := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h.symm hx
        · exact h
      have := ih hxs
      have h1 : p' x = p x := by rw [h']; simp [hx]
      simp only [List.filter_cons, h1]
      split <;> (try simp only [List.length_cons]) <;> omega

/-- What `sim_step_routerExpires` gives about `q'`. -/
structure SimStepRouterExpiresPost (c : _root_.Link.Calls.Config) (dom : List Ip6) (rdom : List Ip6) (q : _root_.Link.Calls.State) (next_t : Nat) (r : Ip6) (sel : Option Ip6) (q' : _root_.Link.Calls.State) : Prop where
  step : _root_.Link.Calls.Step c q (.routerExpires next_t r sel) q'
  own : (_root_.Link.Calls.rfc c).Own (.routerExpires next_t r sel)
  from_time : (_root_.Link.Calls.rfc c).From next_t [.routerExpires next_t r sel]
  sim_inv : SimInv c dom rdom q' next_t
  rank_le : simRank dom q' ≤ simRank dom q + 1
  routers_lt : simRouters rdom q' + 2 ≤ simRouters rdom q

/-- Priority 5, a default router: its lifetime ended by `next_t`, so it is
discarded at `next_t` (RFC 4861 section 6.3.5), naming a default router of
what is left. -/
theorem sim_step_routerExpires {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t next_t : Nat}
    (si : SimInv c dom rdom q cur_t) (hle : cur_t ≤ next_t) (hnod_next : ¬ Late c q.nd next_t)
    {r : Ip6} {d : Nat} (hr : q.nd.routers r = some d) (hdue : d ≤ next_t) :
    ∃ sel q', SimStepRouterExpiresPost c dom rdom q next_t r sel q' := by
  let removed : _root_.Link.Calls.NdState := { q.nd with
      routers := fun x => if x = r then none else q.nd.routers x
      routerPlaces := _root_.Link.Calls.unlistRouter q.nd.routerPlaces r
      dest := q.nd.dest.dropRouter r
      missedDeadline := false }
  have removedAgree : removed.PlacesAgree :=
    _root_.Link.Calls.NdState.placesAgree_unlist si.places_agree r rfl rfl
  obtain ⟨sel, hsel⟩ := removed.exists_defaultRouter removedAgree
  obtain ⟨o, rt, he⟩ := _root_.Link.Calls.NdState.eq_of_tellUnless
    (rfl : (if sel = removed.routerTold then removed else removed.tell c.maxOwedUp sel) = _)
  let q' : _root_.Link.Calls.State :=
    { q.at next_t with nd := { q.nd with
      routers := fun x => if x = r then none else q.nd.routers x
      routerPlaces := _root_.Link.Calls.unlistRouter q.nd.routerPlaces r
      dest := q.nd.dest.dropRouter r
      missedDeadline := false
      owedUp := o
      routerTold := rt } }
  have hstep : _root_.Link.Calls.Step c q (.routerExpires next_t r sel) q' :=
    LinkStep.routerExpires_iff.mpr ⟨d, false,
      { clock_le := Nat.le_trans si.clock_le hle
        router_eq := hr
        expired := hdue
        missed := missedAt_of_not_late si.missed_false hnod_next
        next := ⟨_, ⟨hsel, rfl⟩, by rw [he]⟩ }⟩
  have hsub : ∀ a dd, q'.nd.routers a = some dd → q.nd.routers a = some dd := by
    intro a dd h; simp only [q'] at h; split at h
    · cases h
    · exact h
  have ho : o.length ≤ q.nd.owedUp.length + 1 := by
    have := _root_.Link.Calls.NdState.tellUnless_owedUp_length removed c.maxOwedUp sel
    rw [he] at this
    exact this
  refine ⟨sel, q', hstep, ⟨rfl, rfl⟩, fun e he t' ht => by
      simp only [List.mem_singleton] at he; subst he
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; omega,
    ?_, ?_, ?_⟩
  · exact
      { dom_nodup := si.dom_nodup, dom_valid := si.dom_valid, arp_owed_nil := si.arp_owed_nil
        clock_le := le_refl _, ipv6_enabled := si.ipv6_enabled, missed_false := rfl
        not_overdue := fun late => hnod_next (late_after_routers_sub (dest := q'.nd.dest) hsub late)
        transmits_one := si.transmits_one, bareIp_false := si.bareIp_false, mtu_bounds := si.mtu_bounds
        own_nodup := si.own_nodup, own_valid := si.own_valid, dad_inv := si.dad_inv
        cache_dom := si.cache_dom, cache_link := si.cache_link, sent_le := si.sent_le
        owedNs_nodup := si.owedNs_nodup, owedNs_uniq := si.owedNs_uniq, owedNs_inv := si.owedNs_inv
        owedNa_inv := fun s hs => by
          obtain ⟨h1, h2⟩ := si.owedNa_inv s hs
          exact ⟨Nat.le_trans h1 hle, h2⟩
        routers_dom := fun a dd h => si.routers_dom a dd (hsub a dd h)
        places_agree := _root_.Link.Calls.NdState.placesAgree_unlist si.places_agree r rfl rfl
        unsendable := si.unsendable }
  · unfold simRank
    have e0 : q'.nd.owedUp = o := rfl
    have e1 : (q'.nd.own.map simOwnWeight).sum = (q.nd.own.map simOwnWeight).sum := rfl
    have e2 : (dom.map (simCacheWeight q')).sum = (dom.map (simCacheWeight q)).sum := rfl
    have e3 : (q'.nd.owedNa.map (simNaWeight q')).sum = (q.nd.owedNa.map (simNaWeight q)).sum := rfl
    rw [e0, e1, e2, e3]
    omega
  · unfold simRouters
    have := filter_remove_lt rdom (fun a => (q.nd.routers a).isSome) (fun a => (q'.nd.routers a).isSome) r
      (si.routers_dom r d hr) (by simp [hr]) (fun x => by
      by_cases hx : x = r <;> simp [q', hx])
    omega

/-- An empty `owedUp` has room for a terminal resolution notice when the configured capacity is
positive. -/
theorem owedUp_room_of_nil {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
    (hroom : ∀ k, c.resolutionOwedUp = some k → 0 < k) (hup : q.nd.owedUp = []) :
    c.resolutionOwedUp.any (· ≤ q.nd.owedUp.length) = false := by
  rw [hup, List.length_nil]
  cases hk : c.resolutionOwedUp with
  | none => rfl
  | some k =>
    have h0 := hroom k hk
    exact decide_eq_false (by omega)

end LinkLayerProgress
