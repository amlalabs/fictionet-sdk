import LinkLayer.Lemmas.Progress.SimInvDef.Base
import LinkLayer.Lemmas.Progress.SimInvDef.Na

/-! # The step of a duplicate address test -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

/-- What `sim_step_dadNs` gives about `e`, `q'`. -/
structure SimStepDadNsPost (c : _root_.Link.Calls.Config) (dom : List Ip6) (rdom : List Ip6) (q : _root_.Link.Calls.State) (next_t : Nat) (e : _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  step : _root_.Link.Calls.Step c q e q'
  routers_eq : q'.nd.routers = q.nd.routers
  own : (_root_.Link.Calls.rfc c).Own e
  from_time : (_root_.Link.Calls.rfc c).From next_t [e]
  sim_inv : SimInv c dom rdom q' next_t
  rank_lt : simRank dom q' < simRank dom q

/-- Priority 5a-0: send a DAD NS at `next_t` for a tentative address with `d.sent = 0`. -/
theorem sim_step_dadNs {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t next_t : Nat}
    (si : SimInv c dom rdom q cur_t) (hle : cur_t ≤ next_t) (hnod_next : ¬ Late c q.nd next_t)
    {o : OwnAddress} (ho : o ∈ q.nd.own) {d : Dad} (hst : o.status = .tentative d) (hs0 : d.sent = 0)
    (hdue : max (match (q.nd.dadTimes o.address).getLast? with
      | none => q.nd.started o.address
      | some prev => prev + q.nd.vars.retransTimer) (q.nd.dadRetryAt o.address) ≤ next_t) :
    ∃ e q', SimStepDadNsPost c dom rdom q next_t e q' := by
  have htest := si.test_of_mem ho hst
  have htent : q.nd.tentative o.address = true := by simp [_root_.Link.Calls.NdState.tentative, htest]
  let nonceOpt := if c.enhancedDad then q.nd.dadNonce o.address else none
  let opts := _root_.Link.Nd.Host.dadNonceOptions nonceOpt
  obtain ⟨ip, icmp, r, w, build_dadNs_encodes_post⟩ := build_dadNs_encodes si.sender_wf htent nonceOpt
  have hsrc := build_dadNs_encodes_post.src_eq
  have hdst := build_dadNs_encodes_post.dst_eq
  have heie := build_dadNs_encodes_post.encodes
  let a := o.address
  let q' : _root_.Link.Calls.State :=
    { q.at next_t with nd := { q.nd.setTest a { d with sent := d.sent + 1 } with
      dadTimes := fun x => if x = a then q.nd.dadTimes x ++ [next_t] else q.nd.dadTimes x
      dadRefused := fun x => if x = a then none else q.nd.dadRefused x
      missedDeadline := false } }
  have hstep : _root_.Link.Calls.Step c q (.dadNs next_t a opts ip icmp r w) q' :=
    LinkStep.dadNs_iff.mpr ⟨d, false, { clock_le := Nat.le_trans si.clock_le hle, ethernet := si.bareIp_false, ipv6_on := si.ipv6_enabled, test_eq := htest, sent_lt := by rw [si.transmits_one, hs0]; omega, due_le := hdue, src_eq := hsrc, dst_eq := hdst, encodes := heie, enhanced_opts := fun hed => by dsimp only [opts, nonceOpt, a]; rw [hed]; rfl, missed := missedAt_of_not_late si.missed_false hnod_next, next := rfl }⟩
  have hown_map : q'.nd.own.map (·.address) = q.nd.own.map (·.address) := by
    simp only [q', _root_.Link.Calls.NdState.setTest, List.map_map]
    congr 1; funext x; dsimp only [Function.comp_def]
    split
    · cases x.status <;> rfl
    · rfl
  have htest' : ∀ x, q'.nd.test x = if x = a then some { d with sent := d.sent + 1 } else q.nd.test x := by
    intro x
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte]
      have hmem' : { o with status := .tentative { d with sent := d.sent + 1 } } ∈ q'.nd.own := by
        simp only [q', _root_.Link.Calls.NdState.setTest, List.mem_map]
        exact ⟨o, ho, by simp [a, hst]⟩
      have hnodup' : (q'.nd.own.map (·.address)).Nodup := by rw [hown_map]; exact si.own_nodup
      -- Direct findSome? on own'
      unfold _root_.Link.Calls.NdState.test
      have hfind : ∀ l : List OwnAddress, (l.map (·.address)).Nodup →
          ∀ y ∈ l, y.address = a → y.status = .tentative { d with sent := d.sent + 1 } →
          l.findSome? (fun u => if u.address = a then
            (match u.status with | .tentative d => some d | .assigned _ => none) else none) =
            some { d with sent := d.sent + 1 } := by
        intro l hl y hy hya hyst
        induction l with
        | nil => cases hy
        | cons z zs ih =>
          rw [List.map_cons, List.nodup_cons] at hl
          rcases List.mem_cons.mp hy with rfl | hzs
          · simp [hya, hyst]
          · have hne : z.address ≠ a := fun h => hl.1 (h ▸ hya ▸ List.mem_map.mpr ⟨y, hzs, rfl⟩)
            simp only [List.findSome?_cons, hne, ↓reduceIte]
            exact ih hl.2 hzs
      exact hfind q'.nd.own hnodup' _ hmem' rfl rfl
    · simp only [hxa, ↓reduceIte]
      unfold _root_.Link.Calls.NdState.test
      simp only [q', _root_.Link.Calls.NdState.setTest]
      have hfeq : ∀ l : List OwnAddress,
          (l.map fun u => if u.address = a then (match u.status with | .tentative _ => { u with status := .tentative { d with sent := d.sent + 1 } } | .assigned _ => u) else u).findSome?
            (fun u => if u.address = x then (match u.status with | .tentative d => some d | .assigned _ => none) else none) =
          l.findSome? (fun u => if u.address = x then (match u.status with | .tentative d => some d | .assigned _ => none) else none) := by
        intro l; induction l with
        | nil => rfl
        | cons z zs ih =>
          simp only [List.map_cons, List.findSome?_cons]
          by_cases hza : z.address = a
          · have hax : a ≠ x := fun h => hxa h.symm
            cases z.status <;> simp [hza, hax, ih]
          · simp only [hza, ↓reduceIte]
            split
            · cases z.status <;> simp
            · exact ih
      exact hfeq q.nd.own
  have hnod' : ¬ Late c q'.nd next_t := by
    rintro ⟨-, ⟨x, d', htx, hcas⟩ | h2 | h3 | ⟨s', hs', hany', hready', hlt'⟩ | h5⟩
    · rw [htest'] at htx
      by_cases hxa : x = a
      · subst hxa; simp only [↓reduceIte, Option.some.injEq] at htx; subst htx
        rcases hcas with ⟨hlt1, -⟩ | ⟨-, hlt2⟩
        · dsimp only at hlt1; rw [si.transmits_one, hs0] at hlt1; omega
        · simp only [q', ↓reduceIte] at hlt2
          have hgl : (q.nd.dadTimes a ++ [next_t]).getLast? = some next_t := by simp
          rw [hgl] at hlt2
          simp only [Option.getD_some] at hlt2
          omega
      · simp only [hxa, ↓reduceIte] at htx
        exact hnod_next ⟨si.ipv6_enabled, Or.inl ⟨x, d', htx,
          by simpa [q', hxa, _root_.Link.Calls.NdState.setTest] using hcas⟩⟩
    · exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inl h2)⟩
    · exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inl h3))⟩
    · have hany0 : (q.nd.own.any fun u => u.address == s'.target && u.anycast) = true := by
        simp only [q', _root_.Link.Calls.NdState.setTest, List.any_map, List.any_eq_true] at hany' ⊢
        obtain ⟨u, hu, hm⟩ := hany'
        refine ⟨u, hu, ?_⟩
        dsimp only [Function.comp_def] at hm
        split at hm
        · cases hst0 : u.status <;> simp only [hst0] at hm <;> exact hm
        · exact hm
      exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨s', hs', hany0, hready', hlt'⟩)))⟩
    · exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
  have hass' : ∀ x, q'.nd.assigned x = q.nd.assigned x := by
    intro x
    simp only [q', _root_.Link.Calls.NdState.assigned, _root_.Link.Calls.NdState.setTest, List.any_map]
    congr 1; funext u; dsimp only [Function.comp_def]
    split
    · cases hst0 : u.status <;> simp [hst0]
    · rfl
  have hsi' : SimInv c dom rdom q' next_t := by
    refine
      { dom_nodup := si.dom_nodup, dom_valid := si.dom_valid
        arp_owed_nil := si.arp_owed_nil, clock_le := le_refl _
        ipv6_enabled := si.ipv6_enabled, missed_false := rfl, not_overdue := hnod'
        transmits_one := si.transmits_one, bareIp_false := si.bareIp_false, mtu_bounds := si.mtu_bounds
        own_nodup := by rw [hown_map]; exact si.own_nodup
        own_valid := fun u hu => by
          simp only [q', _root_.Link.Calls.NdState.setTest, List.mem_map] at hu
          obtain ⟨u0, hu0, rfl⟩ := hu
          have hv := si.own_valid u0 hu0
          split
          · cases hst0 : u0.status with
            | tentative _ => exact { hv with not_optimistic := fun b hb => by cases hb }
            | assigned _ => exact hv
          · exact hv
        dad_inv := fun u hu d' hst' => by
          simp only [q', _root_.Link.Calls.NdState.setTest, List.mem_map] at hu
          obtain ⟨u0, hu0, rfl⟩ := hu
          split at hst'
          · cases hst0 : u0.status with
            | tentative _ => simp only [hst0] at hst'; cases hst'; dsimp only; omega
            | assigned _ => simp only [hst0] at hst'; cases hst'
          · exact si.dad_inv u0 hu0 d' hst'
        cache_dom := si.cache_dom, cache_link := si.cache_link, sent_le := si.sent_le
        owedNs_nodup := si.owedNs_nodup, owedNs_uniq := si.owedNs_uniq, owedNs_inv := si.owedNs_inv
        owedNa_inv := fun s' hs' => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := si.owedNa_inv s' hs'
          exact ⟨Nat.le_trans h1 hle, by rw [hass']; exact h2, h3, h4, h5, h6, h7, h8⟩
        routers_dom := si.routers_dom, places_agree := si.places_agree, unsendable := si.unsendable }
  refine ⟨.dadNs next_t a opts ip icmp r w, q', hstep, rfl, ⟨rfl, rfl⟩,
    fun e he t' ht => by
      simp only [List.mem_singleton] at he; subst he
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; omega,
    hsi', ?_⟩
  unfold simRank
  have hown_lt : (q'.nd.own.map simOwnWeight).sum < (q.nd.own.map simOwnWeight).sum := by
    simp only [q', _root_.Link.Calls.NdState.setTest, List.map_map]
    have hnd : q.nd.own.Nodup := List.Nodup.of_map _ si.own_nodup
    have huniq : ∀ u ∈ q.nd.own, u ≠ o → u.address ≠ a := by
      intro u hu hne haddr
      obtain ⟨i1, hi1, hg1⟩ := List.getElem_of_mem hu
      obtain ⟨i2, hi2, hg2⟩ := List.getElem_of_mem ho
      have heq : (q.nd.own.map (·.address))[i1]'(by simpa using hi1) =
                 (q.nd.own.map (·.address))[i2]'(by simpa using hi2) := by
        simp [hg1, hg2, haddr, a]
      have hie := (List.Nodup.getElem_inj_iff si.own_nodup).mp heq
      subst hie; exact hne (by rw [← hg1, ← hg2])
    have hsub := list_sum_map_sub q.nd.own simOwnWeight
      (simOwnWeight ∘ fun u => if u.address = a then
        (match u.status with | .tentative _ => { u with status := .tentative { d with sent := d.sent + 1 } } | .assigned _ => u)
        else u) o 10 hnd ho
      (fun u hu hne => by
        simp only [Function.comp_def, huniq u hu hne, ↓reduceIte]; exact le_refl _)
      (by simp only [Function.comp_def, a, ↓reduceIte, hst, simOwnWeight, hs0]; omega)
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 10)) hsub
  have hc_eq : (dom.map (simCacheWeight q')).sum = (dom.map (simCacheWeight q)).sum := rfl
  have hna_eq : (q'.nd.owedNa.map (simNaWeight q')).sum = (q.nd.owedNa.map (simNaWeight q)).sum := rfl
  have hup_eq : q'.nd.owedUp.length = q.nd.owedUp.length := rfl
  rw [hup_eq, hc_eq, hna_eq]
  omega

/-- What `sim_step_dadEnd` gives about `q'`. -/
structure SimStepDadEndPost (c : _root_.Link.Calls.Config) (dom : List Ip6) (rdom : List Ip6) (q : _root_.Link.Calls.State) (next_t : Nat) (o : OwnAddress) (q' : _root_.Link.Calls.State) : Prop where
  step : _root_.Link.Calls.Step c q (.dadEnd next_t o.address) q'
  routers_eq : q'.nd.routers = q.nd.routers
  own : (_root_.Link.Calls.rfc c).Own (.dadEnd next_t o.address)
  from_at : (_root_.Link.Calls.rfc c).From next_t [.dadEnd next_t o.address]
  sim_inv : SimInv c dom rdom q' next_t
  rank_lt : simRank dom q' < simRank dom q

end LinkLayerProgress
