import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Quiet
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Places
import LinkLayer.Lemmas.Progress.Agree
import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Lemmas.Progress.SimInv
import LinkLayer.Lemmas.Progress.SimStep
import LinkLayer.Lemmas.Progress.SimFinish

/-! # Progress, recoverability, `wake`, quiescence, and `linkRank` for a host's link

This file: `stateInv_to_simInv`, `settled_finishes`, `not_overdue_recoverable`, `onTime_of_not_overdue`, `onTime_of_stateInv`, `wake_spec`, `quiescent_finished`, and more. -/
open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Build `SimInv` from `StateInv` (after draining `q.arp.owed`) with ZERO extra side-conditions. -/
theorem stateInv_to_simInv {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} {t : Nat}
    (inv : StateInv c s q)
    (hnod : ¬ q.nd.Overdue c t)
    (hclk : q.arp.clock ≤ t)
    {live : List _root_.Link.Calls.Solicited}
    (hperm : q.nd.owedNa.Perm live)
    (hnodrop : List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live) :
    ∃ dom rdom, SimInv c dom rdom (started { q with arp := { q.arp with owed := [] } } t false) t := by
  let cacheDom : List Ip6 :=
    s.nd.cache.val.filterMap fun n =>
      if n.address != 0#u128 &&
          (match n.entry.reach with | .Incomplete | .Delay | .Probe => true | _ => false)
      then some (ip6Of n.address) else none
  let naDom : List Ip6 :=
    live.filterMap fun sol => if isUnspecified sol.ip.src = false then some sol.ip.src else none
  let dom : List Ip6 := listDedup (cacheDom ++ naDom)
  let rdom : List Ip6 :=
    s.nd.routers.val.filterMap fun r => if r.address != 0#u128 then some (ip6Of r.address) else none
  have hmem_dom : ∀ a, a ∈ dom ↔ a ∈ cacheDom ∨ a ∈ naDom := by
    intro a; simp [dom, mem_listDedup]
  refine ⟨dom, rdom, ?_⟩
  have hown_nodup : (q.nd.own.map (·.address)).Nodup := by
    rw [inv.own_eq]
    have hnd := inv.own_nodup
    have hsub : ∀ l : List nd.Own, (l.map nd.Own.address).Nodup →
        ((l.filterMap fun o => match o.state with
          | .Tentative => some (⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩ : OwnAddress)
          | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
          | .Duplicate => none).map (·.address)).Nodup := by
      intro l hl
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.map_cons, List.nodup_cons] at hl
        have ih' := ih hl.2
        cases hst : x.state with
        | Duplicate => simp [hst]; exact ih'
        | Tentative =>
          simp only [List.filterMap_cons, hst, List.map_cons, List.nodup_cons]
          refine ⟨?_, ih'⟩
          intro hm
          rw [List.mem_map] at hm
          obtain ⟨y, hy, hya⟩ := hm
          rw [List.mem_filterMap] at hy
          obtain ⟨z, hz, hzeq⟩ := hy
          have haddr_eq : ip6Of z.address = ip6Of x.address := by
            cases hsz : z.state <;> simp [hsz] at hzeq
            · subst hzeq; exact hya
            · subst hzeq; exact hya
          exact hl.1 ((ip6Of_inj haddr_eq) ▸ List.mem_map.mpr ⟨z, hz, rfl⟩)
        | Assigned =>
          simp only [List.filterMap_cons, hst, List.map_cons, List.nodup_cons]
          refine ⟨?_, ih'⟩
          intro hm
          rw [List.mem_map] at hm
          obtain ⟨y, hy, hya⟩ := hm
          rw [List.mem_filterMap] at hy
          obtain ⟨z, hz, hzeq⟩ := hy
          have haddr_eq : ip6Of z.address = ip6Of x.address := by
            cases hsz : z.state <;> simp [hsz] at hzeq
            · subst hzeq; exact hya
            · subst hzeq; exact hya
          exact hl.1 ((ip6Of_inj haddr_eq) ▸ List.mem_map.mpr ⟨z, hz, rfl⟩)
    exact hsub _ hnd
  have howedNs_nodup_raw : (s.nd.cache.val.filterMap fun n =>
      if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)).Nodup := by
    have haux : ∀ (l : List nd.Neighbour6),
        (∀ i j, i < l.length → j < l.length → i ≠ j →
          ∀ n1 n2, l[i]? = some n1 → l[j]? = some n2 →
            n1.address ≠ 0#u128 → n2.address ≠ 0#u128 → n1.address ≠ n2.address) →
        (l.filterMap fun n =>
          if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)).Nodup := by
      intro l hnd
      induction l with
      | nil => simp
      | cons x xs ih =>
        have hxs : ∀ i j, i < xs.length → j < xs.length → i ≠ j →
            ∀ n1 n2, xs[i]? = some n1 → xs[j]? = some n2 →
              n1.address ≠ 0#u128 → n2.address ≠ 0#u128 → n1.address ≠ n2.address := by
          intro i j hi hj hne n1 n2 h1 h2
          exact hnd (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega) n1 n2 h1 h2
        have ih' := ih hxs
        simp only [List.filterMap_cons]
        by_cases hxz : x.address = 0#u128
        · simp only [hxz, beq_self_eq_true, ↓reduceIte]; exact ih'
        · have hxb : (x.address == 0#u128) = false := beq_false_of_ne hxz
          simp only [hxb, Bool.false_eq_true, ↓reduceIte]
          cases hwn : readSolicit x.want_ns with
          | none => exact ih'
          | some act =>
            simp only [Option.map_some, List.nodup_cons]
            refine ⟨?_, ih'⟩
            intro hm
            rw [List.mem_filterMap] at hm
            obtain ⟨y, hy, hyeq⟩ := hm
            obtain ⟨j, hj, hjg⟩ := List.getElem_of_mem hy
            by_cases hyz : y.address = 0#u128
            · simp [hyz] at hyeq
            · have hyzb : (y.address == 0#u128) = false := beq_false_of_ne hyz
              simp only [hyzb, Bool.false_eq_true, ↓reduceIte] at hyeq
              cases hwy : readSolicit y.want_ns with
              | none => simp [hwy] at hyeq
              | some acty =>
                simp only [hwy, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hyeq
                have haddr_eq := ip6Of_inj hyeq.1
                have hne := hnd 0 (j + 1) (by simp) (by simp; omega) (by omega) x y rfl
                  (by rw [List.getElem?_cons_succ, List.getElem?_eq_getElem hj, hjg]) hxz hyz
                exact hne haddr_eq.symm
    exact haux s.nd.cache.val (fun i j hi hj => inv.cache_nodup i j (by omega) (by omega))
  have hfind_cache : ∀ a en, q.nd.cache a = some en →
      ∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ ip6Of n.address = a ∧ n.failed = false ∧
        readEntry n.entry = en := by
    intro a en hc
    rw [inv.cache_eq] at hc
    cases hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a)) with
    | none => rw [hf] at hc; cases hc
    | some n =>
      rw [hf] at hc
      have hlive : n.failed = false := by
        cases hfl : n.failed
        · rfl
        · simp [hfl] at hc
      simp only [Option.bind_some, hlive, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hc
      have hm := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
      exact ⟨n, hm, hp.1, hp.2, hlive, hc⟩
  have huniq_cache : ∀ n1 n2, n1 ∈ s.nd.cache.val → n2 ∈ s.nd.cache.val →
      n1.address ≠ 0#u128 → n2.address ≠ 0#u128 → ip6Of n1.address = ip6Of n2.address → n1 = n2 := by
    intro n1 n2 h1 h2 hnz1 hnz2 heq
    have haddr := ip6Of_inj heq
    obtain ⟨i1, hi1, hg1⟩ := List.getElem_of_mem h1
    obtain ⟨i2, hi2, hg2⟩ := List.getElem_of_mem h2
    by_cases hij : i1 = i2
    · subst hij; rw [← hg1, ← hg2]
    · exfalso
      exact inv.cache_nodup i1 i2 (by omega) (by omega) hij n1 n2
        (by rw [List.getElem?_eq_getElem hi1, hg1]) (by rw [List.getElem?_eq_getElem hi2, hg2])
        hnz1 hnz2 haddr
  refine
    { dom_nodup := nodup_listDedup _
      dom_valid := fun a ha => by
        rw [hmem_dom] at ha
        rcases ha with hc | hna
        · rw [List.mem_filterMap] at hc
          obtain ⟨n, hn_mem, hneq⟩ := hc
          by_cases hcond : (n.address != 0#u128 &&
              (match n.entry.reach with | .Incomplete | .Delay | .Probe => true | _ => false)) = true
          · simp only [hcond, ↓reduceIte, Option.some.injEq] at hneq; subst hneq
            simp only [Bool.and_eq_true, bne_iff_ne] at hcond
            have hnm := inv.cache_nonmcast n hn_mem hcond.1
            have hact : n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨ n.entry.reach = .Probe := by
              cases hr : n.entry.reach <;> simp [hr] at hcond
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
            have hne1 := (inv.cache_fields n hn_mem hcond.1).not_loopback hact
            exact ⟨by rw [isUnspecified_ip6Of]; simp only [decide_eq_false_iff_not]; exact hcond.1,
                   by rw [isLoopback_ip6Of]; simp only [decide_eq_false_iff_not]; exact hne1,
                   by rw [isMulticast_ip6Of]; simp only [decide_eq_false_iff_not]; exact hnm⟩
          · simp only [hcond] at hneq; cases hneq
        · rw [List.mem_filterMap] at hna
          obtain ⟨sol, hsol_mem, hsoleq⟩ := hna
          by_cases hunspec : isUnspecified sol.ip.src = false
          · simp only [hunspec, ↓reduceIte, Option.some.injEq] at hsoleq; subst hsoleq
            obtain ⟨out, -, hrel⟩ := forall₂_mem_right hnodrop hsol_mem
            exact ⟨hunspec, hrel.src_nonloopback, hrel.src_nonmcast⟩
          · simp only [hunspec] at hsoleq; cases hsoleq
      arp_owed_nil := rfl
      clock_le := le_rfl
      ipv6_enabled := inv.ipv6_enabled
      missed_false := rfl
      not_overdue := not_late_started hnod
      transmits_one := by rw [inv.transmits_eq, inv.dad_one]; rfl
      bareIp_false := inv.bareIp_false
      mtu_bounds := by
        change _ ≤ q.nd.vars.linkMtu ∧ q.nd.vars.linkMtu ≤ _
        rw [inv.vars_eq, inv.device_mtu_eq]; exact inv.mtu_bounds
      own_nodup := hown_nodup
      own_valid := fun o (ho : o ∈ q.nd.own) => by
        rw [inv.own_eq, List.mem_filterMap] at ho
        obtain ⟨o', ho'_take, ho'_eq⟩ := ho
        obtain ⟨i, hi_len, ho'_get⟩ : ∃ i < s.nd.own_len.val, s.nd.own.val[i]? = some o' := by
          obtain ⟨i, hi, hg⟩ := List.getElem_of_mem ho'_take
          have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
          have hown_le := inv.own_len_le
          have hi1 : i < s.nd.own_len.val := by simp [List.length_take] at hi; omega
          refine ⟨i, hi1, ?_⟩
          rw [List.getElem?_eq_getElem (by omega), ← hg, List.getElem_take]
        obtain ⟨hn0, hn1, hnm⟩ := inv.own_nonzero i hi_len o' ho'_get
        cases hs' : o'.state with
        | Tentative =>
          simp only [hs', Option.some.injEq] at ho'_eq; subst ho'_eq
          exact { specified := by rw [isUnspecified_ip6Of]; simp only [decide_eq_false_iff_not]; exact hn0
                  not_loopback := by rw [isLoopback_ip6Of]; simp only [decide_eq_false_iff_not]; exact hn1
                  not_multicast := by rw [isMulticast_ip6Of]; simp only [decide_eq_false_iff_not]; exact hnm
                  valid_none := rfl, preferred_none := rfl
                  not_optimistic := fun b hb => by cases hb }
        | Assigned =>
          simp only [hs', Option.some.injEq] at ho'_eq; subst ho'_eq
          exact { specified := by rw [isUnspecified_ip6Of]; simp only [decide_eq_false_iff_not]; exact hn0
                  not_loopback := by rw [isLoopback_ip6Of]; simp only [decide_eq_false_iff_not]; exact hn1
                  not_multicast := by rw [isMulticast_ip6Of]; simp only [decide_eq_false_iff_not]; exact hnm
                  valid_none := rfl, preferred_none := rfl
                  not_optimistic := fun b hb => by cases hb; rfl }
        | Duplicate => simp [hs'] at ho'_eq
      dad_inv := fun o (ho : o ∈ q.nd.own) d hst => by
        rw [inv.own_eq, List.mem_filterMap] at ho
        obtain ⟨o', ho'_take, ho'_eq⟩ := ho
        obtain ⟨i, hi_len, ho'_get⟩ : ∃ i < s.nd.own_len.val, s.nd.own.val[i]? = some o' := by
          obtain ⟨i, hi, hg⟩ := List.getElem_of_mem ho'_take
          have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
          have hown_le := inv.own_len_le
          have hi1 : i < s.nd.own_len.val := by simp [List.length_take] at hi; omega
          refine ⟨i, hi1, ?_⟩
          rw [List.getElem?_eq_getElem (by omega), ← hg, List.getElem_take]
        cases hs' : o'.state with
        | Tentative =>
          simp only [hs', Option.some.injEq] at ho'_eq; subst ho'_eq
          cases hst
          exact (inv.own_dad_inv i hi_len o' ho'_get hs').sent_le
        | Assigned => simp only [hs', Option.some.injEq] at ho'_eq; subst ho'_eq; cases hst
        | Duplicate => simp [hs'] at ho'_eq
      cache_dom := fun a en hc hr => by
        obtain ⟨n, hn_mem, hnz, ha_eq, -, hen_eq⟩ := hfind_cache a en hc
        rw [hmem_dom]; left
        rw [List.mem_filterMap]
        refine ⟨n, hn_mem, ?_⟩
        have hbz : (n.address != 0#u128) = true := bne_iff_ne.mpr hnz
        have hrm : (match n.entry.reach with | .Incomplete | .Delay | .Probe => true | _ => false) = true := by
          cases hnr : n.entry.reach <;> simp [← hen_eq, readEntry, readReach, hnr] at hr ⊢
        simp [hbz, hrm, ha_eq]
      cache_link := fun a en hc hne => by
        obtain ⟨n, -, -, -, -, hen_eq⟩ := hfind_cache a en hc
        rw [← hen_eq] at hne ⊢
        cases hnr : n.entry.reach with
        | Incomplete => simp [readEntry, readReach, hnr] at hne
        | Reachable | Stale | Delay | Probe => exact ⟨macOf n.entry.link, by simp [readEntry, hnr]⟩
      sent_le := fun a en hc _ => by
        obtain ⟨n, hn_mem, hnz, ha_eq, hlive, -⟩ := hfind_cache a en hc
        have n_cf := inv.cache_fields n hn_mem hnz
        have hsent_eq := n_cf.sent_eq
        have hsent_le := n_cf.sent_le
        change q.nd.sent a ≤ 3
        rw [← ha_eq, ← hsent_eq hlive]; exact hsent_le
      owedNs_nodup := inv.owedNs_perm.nodup_iff.mpr howedNs_nodup_raw
      owedNs_uniq := fun a act₁ act₂ h1 h2 => by
        have hm1 := inv.owedNs_perm.mem_iff.mp h1
        have hm2 := inv.owedNs_perm.mem_iff.mp h2
        rw [List.mem_filterMap] at hm1 hm2
        obtain ⟨n1, hn1, he1⟩ := hm1
        obtain ⟨n2, hn2, he2⟩ := hm2
        by_cases hz1 : n1.address = 0#u128
        · simp [hz1] at he1
        · by_cases hz2 : n2.address = 0#u128
          · simp [hz2] at he2
          · have hb1 : (n1.address == 0#u128) = false := beq_false_of_ne hz1
            have hb2 : (n2.address == 0#u128) = false := beq_false_of_ne hz2
            simp only [hb1, Bool.false_eq_true, ↓reduceIte] at he1
            simp only [hb2, Bool.false_eq_true, ↓reduceIte] at he2
            cases hw1 : readSolicit n1.want_ns <;> simp [hw1] at he1
            cases hw2 : readSolicit n2.want_ns <;> simp [hw2] at he2
            have hn_eq := huniq_cache n1 n2 hn1 hn2 hz1 hz2 (by rw [he1.1, he2.1])
            subst hn_eq
            rw [hw1] at hw2; cases hw2; rw [← he1.2, ← he2.2]
      owedNs_inv := fun a act hmem => by
        have hm := inv.owedNs_perm.mem_iff.mp hmem
        rw [List.mem_filterMap] at hm
        obtain ⟨n, hn_mem, hneq⟩ := hm
        by_cases hnz : n.address = 0#u128
        · simp [hnz] at hneq
        · have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
          simp only [hbz, Bool.false_eq_true, ↓reduceIte] at hneq
          cases hwn : n.want_ns with
          | Nothing => simp [hwn, readSolicit] at hneq
          | Multicast =>
            simp only [hwn, readSolicit, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hneq
            obtain ⟨ha_eq, hact_eq⟩ := hneq
            have n_cf := inv.cache_fields n hn_mem hnz
            have hsent_eq := n_cf.sent_eq
            have hwm := n_cf.multicast_incomplete
            have hwn_inv := n_cf.want_ns_sent
            have hlive := LinkLayerNdCore.live_of_want inv hn_mem hnz (by rw [hwn]; intro h; cases h)
            have hinc : n.entry.reach = .Incomplete := hwm hwn
            have hslt : n.sent.val < 3 := (hwn_inv (by rw [hwn]; intro h; cases h)).1
            have hfind_n : q.nd.cache a = some (readEntry n.entry) := by
              rw [inv.cache_eq]
              cases hf : s.nd.cache.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = a)) with
              | none =>
                have hnone := List.find?_eq_none.mp hf n hn_mem
                have hbz' : (n.address != 0#u128) = true := bne_iff_ne.mpr hnz
                simp [hbz', ha_eq] at hnone
              | some n' =>
                have hm' := List.mem_of_find?_eq_some hf
                have hp' := List.find?_some hf
                simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp'
                have heq' := huniq_cache n n' hn_mem hm' hnz hp'.1 (by rw [ha_eq, hp'.2])
                subst heq'; simp [hlive]
            refine ⟨by rw [hmem_dom]; left; rw [List.mem_filterMap]; exact ⟨n, hn_mem, by simp [bne_iff_ne.mpr hnz, hinc, ha_eq]⟩,
              by change q.nd.sent a < 3; rw [← ha_eq, ← hsent_eq hlive]; exact hslt,
              Or.inl ⟨hact_eq.symm, readEntry n.entry, hfind_n, by simp [readEntry, readReach, hinc]⟩⟩
          | Unicast =>
            simp only [hwn, readSolicit, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hneq
            obtain ⟨ha_eq, hact_eq⟩ := hneq
            have n_cf := inv.cache_fields n hn_mem hnz
            have hsent_eq := n_cf.sent_eq
            have hwu := n_cf.unicast_resolved
            have hwn_inv := n_cf.want_ns_sent
            have hlive := LinkLayerNdCore.live_of_want inv hn_mem hnz (by rw [hwn]; intro h; cases h)
            have hne_inc : n.entry.reach ≠ .Incomplete := hwu hwn
            have hwn_res := hwn_inv (by rw [hwn]; intro h; cases h)
            have hprb : n.entry.reach = .Probe := by
              rcases hwn_res.2 with h | h
              · exact absurd h hne_inc
              · exact h
            have hfind_n : q.nd.cache a = some (readEntry n.entry) := by
              rw [inv.cache_eq]
              cases hf : s.nd.cache.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = a)) with
              | none =>
                have hnone := List.find?_eq_none.mp hf n hn_mem
                have hbz' : (n.address != 0#u128) = true := bne_iff_ne.mpr hnz
                simp [hbz', ha_eq] at hnone
              | some n' =>
                have hm' := List.mem_of_find?_eq_some hf
                have hp' := List.find?_some hf
                simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp'
                have heq' := huniq_cache n n' hn_mem hm' hnz hp'.1 (by rw [ha_eq, hp'.2])
                subst heq'; simp [hlive]
            refine ⟨by rw [hmem_dom]; left; rw [List.mem_filterMap]; exact ⟨n, hn_mem, by simp [bne_iff_ne.mpr hnz, hprb, ha_eq]⟩,
              by change q.nd.sent a < 3; rw [← ha_eq, ← hsent_eq hlive]; exact hwn_res.1,
              Or.inr ⟨hact_eq.symm, readEntry n.entry, hfind_n, by simp [readEntry, readReach, hprb]⟩⟩
      owedNa_inv := fun sol hsol => by
        have hlive_mem := hperm.mem_iff.mp hsol
        obtain ⟨out, -, hrel⟩ := forall₂_mem_right hnodrop hlive_mem
        have hrl := hrel.reply_link_ok
        have hmcast := hrel.src_nonmcast
        refine ⟨Nat.le_trans hrel.received_le hclk, hrel.target_assigned, hrel.src_nonloopback,
          hmcast, fun hu => ?_, hrel.icmp_type, hrel.icmp_valid, hrel.icmp_target, fun _ hu => ?_⟩
        · rw [hmem_dom]; right; rw [List.mem_filterMap]
          exact ⟨sol, hlive_mem, by simp [hu]⟩
        · have hne : sol.ip.src ≠ unspecified := fun h => by
            rw [(isUnspecified_iff_eq _).mpr h] at hu; cases hu
          have hdst_eq : (ndNaReplyOf q.nd.own s.address sol).destination = sol.ip.src := by
            simp [ndNaReplyOf, naReply, hne]
          rw [hdst_eq, hmcast] at hrl
          simp only [Bool.false_eq_true, ↓reduceIte] at hrl
          simp [hrl]
      routers_dom := fun a d (hr : q.nd.routers a = some d) => by
        rw [inv.routers_eq] at hr
        cases hf : s.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a)) with
        | none => rw [hf] at hr; cases hr
        | some r =>
          have hm := List.mem_of_find?_eq_some hf
          have hp := List.find?_some hf
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
          rw [List.mem_filterMap]
          exact ⟨r, hm, by simp [bne_iff_ne.mpr hp.1, hp.2]⟩
      places_agree := fun x => LinkLayerNdCore.placesAgree_of_inv (q := q) inv x
      unsendable := fun a en hca hr hnm hnu => by
        obtain ⟨n, hn_mem, hnz, ha_eq, hlive, hen_eq⟩ := hfind_cache a en hca
        have hnone_act : ∀ act, (a, act) ∉ q.nd.owedNs := fun act hm => by
          have hm' := inv.owedNs_perm.mem_iff.mp hm
          rw [List.mem_filterMap] at hm'
          obtain ⟨n', -, he'⟩ := hm'
          split at he'
          · cases he'
          · cases hw : n'.want_ns <;> simp [hw, readSolicit] at he'
            · exact hnm (he'.2 ▸ hm)
            · exact hnu (he'.2 ▸ hm)
        have hsi_eq : (started { q with arp := { q.arp with owed := [] } } t false).nd.since a = q.nd.since a := by
          simp only [started, putOff, waiting]
          split
          · split
            · rename_i hm; obtain ⟨⟨_, act⟩, hmem, rfl⟩ := List.mem_map.mp hm; exact absurd hmem (hnone_act act)
            · rfl
          · simp
        have hwn : n.want_ns = .Nothing := by
          cases hwn' : n.want_ns with
          | Nothing => rfl
          | Multicast =>
            exfalso; apply hnm; apply inv.owedNs_perm.mem_iff.mpr
            rw [List.mem_filterMap]
            exact ⟨n, hn_mem, by simp [beq_false_of_ne hnz, hwn', readSolicit, ha_eq]⟩
          | Unicast =>
            exfalso; apply hnu; apply inv.owedNs_perm.mem_iff.mpr
            rw [List.mem_filterMap]
            exact ⟨n, hn_mem, by simp [beq_false_of_ne hnz, hwn', readSolicit, ha_eq]⟩
        have hr_n : n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe := by
          cases hnr : n.entry.reach <;> simp [← hen_eq, readEntry, readReach, hnr] at hr ⊢
        have hcu := inv.cache_unsendable n hn_mem hnz hlive
        obtain ⟨hpos, hsp⟩ := hcu.idle_since_eq hr_n hwn
        obtain ⟨t0, hsp0, hlast⟩ := hcu.sent_pos_spaced hpos
        rw [hsp] at hsp0; obtain rfl := When.At.inj hsp0
        have n_cf := inv.cache_fields n hn_mem hnz
        have hsent_eq := n_cf.sent_eq hlive
        have hsince_eq := n_cf.since_eq hlive hwn
        rw [hsi_eq]
        change q.nd.since a ≤ q.nd.unsendableBase a
        unfold _root_.Link.Calls.NdState.unsendableBase
        rw [← ha_eq, ← hsent_eq, ← hsince_eq, hlast]
        simp only [hpos, ↓reduceIte]
        exact le_rfl }

/-- The link's own events finish any `StateInv` state that missed no deadline and is not overdue at `t`. -/
theorem settled_finishes {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State} {t : Nat}
    (inv : StateInv c s q)
    (hnm : q.nd.missedDeadline = false)
    (hnod : ¬ q.nd.Overdue c t)
    (hclk : q.arp.clock ≤ t)
    {live : List _root_.Link.Calls.Solicited}
    (hperm : q.nd.owedNa.Perm live)
    (hnodrop : List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live) :
    ∃ ext fin, SimFinishPost c q t ext fin := by
  obtain ⟨replies, own, untimed, sent⟩ :=
    drain_arp_owed inv.bareIp_false q.arp.owed.length q rfl (arp_owed_encodable_of_stateInv inv)
  obtain ⟨dom, rdom, si⟩ := stateInv_to_simInv inv hnod hclk hperm hnodrop
  obtain ⟨ext, fin, post⟩ := sim_finish inv.answerOnlyKnownNs_eq
    (fun k hk => by rw [inv.notice_places.most] at hk; cases hk; exact Nat.zero_lt_of_lt inv.owed_up_start_lt) si
  have post := SimFinishPost.started (q := { q with arp := { q.arp with owed := [] } }) hclk le_rfl
    inv.ipv6_enabled hnm hnod post
  exact ⟨_, fin, own_append own post.own,
    from_append (fun e member t' time => by rw [untimed e member] at time; cases time) post.from_at,
    runs_append sent post.runs, post.done⟩

/-- Constructive `Recoverable`: any `StateInv` state with no missed deadline, not overdue at `t`,
`q.arp.clock ≤ t`, and `dropped = []` is `Recoverable` from `t` (zero extra side-conditions). -/
theorem not_overdue_recoverable {c : _root_.Link.Calls.Config} {s : lm.State}
    {l : List _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State} {t : Nat}
    (hrun : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q)
    (inv : StateInv c s q)
    (hnm : q.nd.missedDeadline = false)
    (hnod : ¬ q.nd.Overdue c t)
    (hclk : q.arp.clock ≤ t)
    {live : List _root_.Link.Calls.Solicited}
    (hperm : q.nd.owedNa.Perm live)
    (hnodrop : List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live) :
    (_root_.Link.Calls.rfc c).Recoverable l t := by
  obtain ⟨ext, fin, post⟩ := settled_finishes inv hnm hnod hclk hperm hnodrop
  exact ⟨ext, post.own, post.from_at, fin, runs_append hrun post.runs, post.done⟩

/-! ### Top-level `MeetsRfc` wrappers (`OnTime`, `wake`, `quiescent_finished`) -/

/-- General `OnTime` helper directly from post-step `StateInv` (no dropped NAs, not overdue at `t`). -/
theorem onTime_of_not_overdue {c : _root_.Link.Calls.Config} {s' : lm.State}
    {l es : List _root_.Link.Calls.Ev} {q' : _root_.Link.Calls.State} {t t' : Nat}
    (hrun : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) (l ++ es) q')
    (inv' : StateInv c s' q')
    (hnm : q'.nd.missedDeadline = false)
    (hnod : ¬ q'.nd.Overdue c t)
    (hclk : q'.arp.clock ≤ t)
    {live : List _root_.Link.Calls.Solicited}
    (hperm : q'.nd.owedNa.Perm live)
    (hnodrop : List.Forall₂ (NdNaRel c q' s'.address)
      (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) live) :
    Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es t t' :=
  fun _ => not_overdue_recoverable hrun inv' hnm hnod hclk hperm hnodrop

/-- General `OnTime` helper for `LinkLayer/Top/Deps/`: discharges `OnTime` by assuming pre-step
recoverability (`missedDeadline = false`, `¬ Overdue c t'`, and `dropped = []`) and showing the
post-step state preserves them at `t`. -/
theorem onTime_of_stateInv {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {l es : List _root_.Link.Calls.Ev} {q q' : _root_.Link.Calls.State} {t t' : Nat}
    (hrun : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q)
    (hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (inv : StateInv c s q) (inv' : StateInv c s' q') (quiet : Quiet c s q)
    (hclk_pre : s.now.val ≤ t') (hclk_post : q'.arp.clock ≤ t)
    (hpres :
      q.nd.missedDeadline = false →
      ¬ q.nd.Overdue c t' →
      (∀ live, q.nd.owedNa.Perm live →
        List.Forall₂ (NdNaRel c q s.address)
          (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live →
        q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c t ∧
          ∃ live', q'.nd.owedNa.Perm live' ∧
            List.Forall₂ (NdNaRel c q' s'.address)
              (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) live')) :
    Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es t t' := by
  intro hrec
  have hnm : q.nd.missedDeadline = false := by
    cases hm : q.nd.missedDeadline
    · rfl
    · exact absurd hrec (missedDeadline_not_recoverable hrun hm t')
  have hnod : ¬ q.nd.Overdue c t' := fun hod =>
    overdue_not_recoverable hrun hod (no_deferral_of_quiet inv quiet hnm hclk_pre hod) hrec
  obtain ⟨dropped, live, hperm, hdrop, hlive⟩ := inv.owed_nd_rel
  have hdrop_nil : dropped = [] := by
    cases hd : dropped with
    | nil => rfl
    | cons x rest =>
      exfalso
      have hx : x ∈ dropped := by rw [hd]; exact List.mem_cons_self
      exact dropped_not_recoverable inv hrun hperm hdrop hx t' hclk_pre hrec
  rw [hdrop_nil, List.nil_append] at hperm
  obtain ⟨hnm', hnod', live', hperm', hlive'⟩ := hpres hnm hnod live hperm hlive
  exact not_overdue_recoverable (runs_append hrun hrun_es) inv' hnm' hnod' hclk_post hperm' hlive'

/-- Exact `MeetsRfc.wake` theorem for `lm.State`. -/
theorem wake_spec {c : _root_.Link.Calls.Config} {s : lm.State}
    {l : List _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q)
    (hrun : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q) (qnext : QuietNext c s q) :
    ∃ w : U64, lm.layer.wake s = ok w ∧
      ((_root_.Link.Calls.rfc c).Recoverable l ((_root_.Link.Calls.rfc c).latest l) →
        ∀ t, ¬ (_root_.Link.Calls.rfc c).Recoverable l t → w.val ≠ U64.max ∧ w.val < t) := by
  obtain ⟨w, hw, wrun⟩ := LinkEffect.wake_effect lm.mem s
  refine ⟨w, hw, ?_⟩
  intro hrec t hnrec
  have big : 2 ≤ U64.max := by simp [U64.max, U64.numBits]
  have hclk_le : s.now.val ≤ (_root_.Link.Calls.rfc c).latest l := by
    rw [← inv.clock_eq]; exact runs_clock_le_latest hrun
  have hnm : q.nd.missedDeadline = false := by
    cases hm : q.nd.missedDeadline
    · rfl
    · exact absurd hrec (missedDeadline_not_recoverable hrun hm _)
  obtain ⟨dropped, live, hperm, hdrop, hlive⟩ := inv.owed_nd_rel
  have hdrop_nil : dropped = [] := by
    cases hd : dropped with
    | nil => rfl
    | cons x rest =>
      exfalso
      exact dropped_not_recoverable inv hrun hperm hdrop
        (by rw [hd]; exact List.mem_cons_self) _ hclk_le hrec
  rw [hdrop_nil, List.nil_append] at hperm
  have hlatest_lt : (_root_.Link.Calls.rfc c).latest l < t := by
    by_contra hle
    exact hnrec (hrec.mono (by omega))
  have hnow_lt : s.now.val < t := by omega
  -- The answers that are not the plain one: a record owed up (0), and a
  -- frame owed now while deferred (the next time).
  have hplain : w = LinkEffect.plainWake s ∨ w.val = 0 ∨
      (w.val = min (s.now.val + 1) (U64.max - 1) ∧
        LinkEffect.deferredAt s.deferred s.now = true) := by
    cases wrun with
    | plain _ => exact Or.inl rfl
    | held hh d =>
      cases d with
      | up _ => exact Or.inr (Or.inl rfl)
      | next _ _ hv => exact Or.inr (Or.inr ⟨hv, hh⟩)
      | timer hup hnow =>
        left
        simp only [LinkEffect.owedNow, not_or] at hnow
        have h1 : ¬ s.owed_len > 0#usize := hnow.1
        simp [LinkEffect.plainWake, h1, hup]
  rcases hplain with hplain | hzero | hnext
  rotate_left
  · exact ⟨by omega, by omega⟩
  · by_cases hfar : s.now.val + 1 < t
    · exact ⟨by omega, by omega⟩
    · -- Deferred at the link's time with a frame owed now: nothing is
      -- overdue the time after (`QuietNext`), so the log is finishable then.
      exfalso
      obtain ⟨-, hheld⟩ := hnext
      have hat : s.deferred = .At s.now := by
        cases hd : s.deferred with
        | Never => rw [hd] at hheld; cases hheld
        | At u =>
          rw [hd] at hheld
          simp only [LinkEffect.deferredAt, decide_eq_true_eq] at hheld
          rw [hheld]
      have hdef : (q.nd.deferrals s.now.val).isSome :=
        inv.deferrals_rel _ (Nat.le_succ _) (by simp [inv.deferred_last _ hat, LinkEffect.whenAt])
      have ht : t = s.now.val + 1 := by omega
      subst ht
      exact hnrec (not_overdue_recoverable hrun inv hnm (qnext hdef)
        (by rw [inv.clock_eq]; omega) hperm hlive)
  have hnot_ok : ¬ (w.val = U64.max ∨ t ≤ w.val) := by
    intro h
    have hnod := wake_not_overdue inv hperm hlive hplain hnow_lt h
    exact hnrec (not_overdue_recoverable hrun inv hnm hnod (by rw [inv.clock_eq]; omega) hperm hlive)
  push Not at hnot_ok
  exact ⟨hnot_ok.1, by omega⟩

/-- Exact `MeetsRfc.prepare` (`o = none`) quiescence theorem (`Recoverable → Finished`). -/
theorem quiescent_finished {c : _root_.Link.Calls.Config} {s : lm.State}
    {l : List _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q)
    (hrun : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q)
    {w : U64} (hw : lm.layer.wake s = ok w) (hw_max : w.val = U64.max)
    (htable_fresh : ∀ ea ∈ q.arp.table, q.arp.clock < ea.2.merged + c.station.timeout)
    (hrec : (_root_.Link.Calls.rfc c).Recoverable l ((_root_.Link.Calls.rfc c).latest l)) :
    (_root_.Link.Calls.rfc c).Finished l := by
  have howed0 : s.owed_len.val = 0 := (quiescent_owed_empty hw hw_max).1
  have hclk_le : s.now.val ≤ (_root_.Link.Calls.rfc c).latest l := by
    rw [← inv.clock_eq]; exact runs_clock_le_latest hrun
  have hnm : q.nd.missedDeadline = false := by
    cases hm : q.nd.missedDeadline
    · rfl
    · exact absurd hrec (missedDeadline_not_recoverable hrun hm _)
  obtain ⟨dropped, live, hperm, hdrop, hlive⟩ := inv.owed_nd_rel
  have hdrop_nil : dropped = [] := by
    cases hd : dropped with
    | nil => rfl
    | cons x rest =>
      exfalso
      exact dropped_not_recoverable inv hrun hperm hdrop
        (by rw [hd]; exact List.mem_cons_self) _ hclk_le hrec
  rw [hdrop_nil, List.nil_append] at hperm
  exact ⟨q, hrun, quiescent_finished_state inv hw hw_max howed0 hnm hperm hlive htable_fresh⟩

/-! ## Section 5: Combined progress rank `linkRank` -/

/-- Pure `Nat` value of `discovery.Link.next_due`. -/
noncomputable def pureNextDue (s : lm.State) : Nat :=
  let d0 := s.nd.solicit_at.val
  let d1 := (s.nd.own.val.take s.nd.own_len.val).foldl
    (fun acc o => match o.state with | .Tentative => min acc o.deadline.val | _ => acc) d0
  let d2 := s.nd.cache.val.foldl (fun acc n =>
    if n.address == 0#u128 then acc
    else
      let acc1 := min acc n.deadline.val
      match n.want_ns with
      | .Nothing => acc1
      | _ => min acc1 (nsDueAt s.nd n)) d1
  s.nd.routers.val.foldl (fun acc r =>
    if r.address == 0#u128 then acc else min acc r.until.val) d2

/-- Progress weight of one Neighbor Cache slot.
Notice `(want_ns == Nothing)` has HIGHER weight than `(want_ns ≠ Nothing)` so
that `neighbour_timer` moving `(sent, Nothing) → (sent, Multicast/Unicast)`
strictly decreases the weight even when `ns_unheld` delays immediate emission. -/
def cacheSlotWeight (n : nd.Neighbour6) : Nat :=
  if n.address == 0#u128 then 0
  else if n.failed then 1
  else match n.entry.reach with
    | .Reachable => 60
    | .Delay => 40
    | .Incomplete | .Probe =>
        4 * (4 - n.sent.val) + (match n.want_ns with | .Nothing => 2 | _ => 0)
    | .Stale => 0

abbrev liveCacheMatches (destination : U128) (n : nd.Neighbour6) : Bool :=
  n.address != 0#u128 && !n.failed && n.address == destination

end LinkLayerProgress
