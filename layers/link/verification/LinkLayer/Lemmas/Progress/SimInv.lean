import LinkLayer.Lemmas.Progress.Agree
import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Record.Clause.Calls
import LinkLayer.Lemmas.Progress.StateAgree
import LinkLayer.Lemmas.Progress.NdBuild
import LinkLayer.Lemmas.Progress.SimInvDef

/-! # Progress, recoverability, `wake`, quiescence, and `linkRank` for `Link<Arrays>`

This file: `sim_step_dadEnd`. -/
open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerProgress

/-- Priority 5a-1: finish DAD uniquely at `next_t` for a tentative address with `d.sent = 1`. -/
theorem sim_step_dadEnd {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t next_t : Nat}
    (si : SimInv c dom rdom q cur_t) (hle : cur_t ≤ next_t) (hnod_next : ¬ q.nd.Overdue c next_t)
    {o : OwnAddress} (ho : o ∈ q.nd.own) {d : Dad} (hst : o.status = .tentative d) (hs1 : d.sent = 1)
    (hdue : (q.nd.dadTimes o.address).getLast?.getD 0 + q.nd.vars.retransTimer ≤ next_t) :
    ∃ q', SimStepDadEndPost c dom rdom q next_t o q' := by
  have htest := si.test_of_mem ho hst
  let a := o.address
  let own' : List OwnAddress := q.nd.own.map fun u =>
    if u.address = a then { u with status := .assigned false } else u
  let reports : List StackBoundary.AddressReport := [.assigned a.toList]
  let n' : _root_.Link.Calls.NdState :=
    { q.nd with own := own', owedUp := _root_.Link.Calls.pushOwedUp c.maxOwedUp q.nd.owedUp (reports.map _root_.Link.Calls.Up.report) }
  have hends : q.nd.Ends c a .unique n' := by
    refine ⟨own', reports, ⟨false, (fun h => by cases h), rfl, rfl⟩, ?_⟩
    simp [n', reports, si.ipv6_enabled]
  let q' : _root_.Link.Calls.State :=
    { q.at next_t with nd := { n' with dadFinished := n'.dadFinished ++ [next_t], missedDeadline := false } }
  have hdd : dadDone c.transmits q.nd.vars.retransTimer ((q.nd.dadTimes a).getLast?.getD 0) next_t d = .unique := by
    simp [dadDone, si.transmits_one, hs1, a, hdue]
  have hstep : _root_.Link.Calls.Step c q (.dadEnd next_t a) q' := by
    refine LinkStep.dadEnd_iff.mpr ⟨d, n', false, { clock_le := Nat.le_trans si.clock_le hle, test_eq := htest, done := hdd, ends := hends, missed := by simp [_root_.Link.Calls.missedAt, si.missed_false, hnod_next], next := ?_ }⟩
    simp [q', n', si.missed_false]
  have hown_map : q'.nd.own.map (·.address) = q.nd.own.map (·.address) := by
    simp only [q', n', own', List.map_map]
    congr 1; funext u; dsimp only [Function.comp_def]; split <;> rfl
  have htest' : ∀ x, q'.nd.test x = if x = a then none else q.nd.test x := by
    intro x
    unfold _root_.Link.Calls.NdState.test
    simp only [q', n', own']
    have hfeq : ∀ l : List OwnAddress,
        (l.map fun u => if u.address = a then { u with status := .assigned false } else u).findSome?
          (fun u => if u.address = x then (match u.status with | .tentative d => some d | .assigned _ => none) else none) =
        if x = a then none else l.findSome?
          (fun u => if u.address = x then (match u.status with | .tentative d => some d | .assigned _ => none) else none) := by
      intro l; induction l with
      | nil => split <;> rfl
      | cons z zs ih =>
        simp only [List.map_cons, List.findSome?_cons]
        by_cases hxa : x = a
        · subst hxa
          simp only [↓reduceIte] at ih ⊢
          by_cases hza : z.address = a <;> simp [hza, ih]
        · simp only [hxa, ↓reduceIte] at ih ⊢
          by_cases hza : z.address = a
          · have hax : a ≠ x := fun h => hxa h.symm
            simp [hza, hax, ih]
          · simp only [hza, ↓reduceIte]
            split
            · cases z.status <;> simp [ih]
            · exact ih
    exact hfeq q.nd.own
  have hany_eq : ∀ t', (q'.nd.own.any fun u => u.address == t' && u.anycast) =
      (q.nd.own.any fun u => u.address == t' && u.anycast) := by
    intro t'
    simp only [q', n', own', List.any_map]
    congr 1; funext u; dsimp only [Function.comp_def]; split <;> rfl
  have hnod' : ¬ q'.nd.Overdue c next_t := by
    rintro ⟨-, ⟨x, d', htx, hcas⟩ | h2 | h3 | ⟨s', hs', hany', hready', hlt'⟩ | h5⟩
    · rw [htest'] at htx
      by_cases hxa : x = a
      · simp [hxa] at htx
      · simp only [hxa, ↓reduceIte] at htx
        exact hnod_next ⟨si.ipv6_enabled, Or.inl ⟨x, d', htx, hcas⟩⟩
    · exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inl h2)⟩
    · exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inl h3))⟩
    · rw [hany_eq] at hany'
      exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨s', hs', hany', hready', hlt'⟩)))⟩
    · exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
  have hass_mono : ∀ x, q.nd.assigned x = true → q'.nd.assigned x = true := by
    intro x hx
    simp only [q', n', own', _root_.Link.Calls.NdState.assigned, List.any_map, List.any_eq_true] at hx ⊢
    obtain ⟨u, hu, hm⟩ := hx
    refine ⟨u, hu, ?_⟩
    dsimp only [Function.comp_def]
    simp only [Bool.and_eq_true, beq_iff_eq] at hm ⊢
    split
    · exact ⟨hm.1, rfl⟩
    · exact hm
  have hsi' : SimInv c dom rdom q' next_t := by
    refine
      { dom_nodup := si.dom_nodup, dom_valid := si.dom_valid
        arp_owed_nil := si.arp_owed_nil, clock_le := le_refl _
        ipv6_enabled := si.ipv6_enabled, missed_false := rfl, not_overdue := hnod'
        transmits_one := si.transmits_one, bareIp_false := si.bareIp_false, mtu_bounds := si.mtu_bounds
        own_nodup := by rw [hown_map]; exact si.own_nodup
        own_valid := fun u hu => by
          simp only [q', n', own', List.mem_map] at hu
          obtain ⟨u0, hu0, rfl⟩ := hu
          have hv := si.own_valid u0 hu0
          split
          · exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, fun b hb => by cases hb; rfl⟩
          · exact hv
        dad_inv := fun u hu d' hst' => by
          simp only [q', n', own', List.mem_map] at hu
          obtain ⟨u0, hu0, rfl⟩ := hu
          split at hst'
          · cases hst'
          · exact si.dad_inv u0 hu0 d' hst'
        cache_dom := si.cache_dom, cache_link := si.cache_link, sent_le := si.sent_le
        owedNs_nodup := si.owedNs_nodup, owedNs_uniq := si.owedNs_uniq, owedNs_inv := si.owedNs_inv
        owedNa_inv := fun s' hs' => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := si.owedNa_inv s' hs'
          exact ⟨Nat.le_trans h1 hle, hass_mono _ h2, h3, h4, h5, h6, h7, h8⟩
        routers_dom := si.routers_dom }
  refine ⟨q', hstep, rfl, ⟨rfl, rfl⟩,
    fun e he t' ht => by
      simp only [List.mem_singleton] at he; subst he
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; omega,
    hsi', ?_⟩
  unfold simRank
  have hup_len : q'.nd.owedUp.length ≤ q.nd.owedUp.length + 1 := by
    simpa [q', n', reports] using
      _root_.Link.Calls.pushOwedUp_length_le_add c.maxOwedUp q.nd.owedUp (reports.map _root_.Link.Calls.Up.report)
  have hown_sub : (q'.nd.own.map simOwnWeight).sum + 20 ≤ (q.nd.own.map simOwnWeight).sum := by
    simp only [q', n', own', List.map_map]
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
    exact list_sum_map_sub q.nd.own simOwnWeight
      (simOwnWeight ∘ fun u => if u.address = a then { u with status := .assigned false } else u)
      o 20 hnd ho
      (fun u hu hne => by simp only [Function.comp_def, huniq u hu hne, ↓reduceIte]; exact le_refl _)
      (by simp only [Function.comp_def, a, ↓reduceIte, hst, simOwnWeight, hs1]; omega)
  have hc_eq : (dom.map (simCacheWeight q')).sum = (dom.map (simCacheWeight q)).sum := rfl
  have hna_eq : (q'.nd.owedNa.map (simNaWeight q')).sum = (q.nd.owedNa.map (simNaWeight q)).sum := rfl
  rw [hc_eq, hna_eq]
  omega

end LinkLayerProgress
