import LinkLayer.Lemmas.Nd.Core.Apply6.SomeFresh

/-! # Neighbor Discovery `apply6` existing-entry update branch -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

variable {lm : _root_.Link.Calls.LinkMemory}

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqConfirmed_linkLayer

theorem apply6_some_update_ns_perm {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (address : U128) (en : nd.Entry) (actions : nd.Actions) (confirmed : discovery.Confirmed) (m : Bool)
    (at0 : Usize) (before place : nd.Neighbour6)
    (haddr_nz : address ≠ 0#u128) (hat0_lt8 : at0.val < s.nd.cache.val.length)
    (hbef_get : s.nd.cache.val[at0.val]? = some before)
    (hbef_addr : before.address = address)
    (hbef_el : s.nd.cache.val[at0.val]'hat0_lt8 = before)
    (hat0_ne : ∀ j < at0.val, ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address)
    (hother_ne : ∀ j < s.nd.cache.val.length, j ≠ at0.val → ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address)
    (hresolicit_wn : (!decide (before.entry.reach = en.reach)) = false → actions.solicit ≠ .Nothing → before.want_ns = .Nothing)
    (hpl_a : place.address = address)
    (hpl_w : place.want_ns = match actions.solicit with
      | .Nothing => if !decide (before.entry.reach = en.reach) then .Nothing else before.want_ns
      | s_ => s_) :
    (apply6QBase s q address (some en) actions confirmed m).nd.owedNs.Perm
      ((s.nd.cache.val.set at0.val place).filterMap fun n =>
        if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
  let q_base := apply6QBase s q address (some en) actions confirmed m
  let moved : Bool := !decide (before.entry.reach = en.reach)
  let want_ns1 : nd.Solicit := match actions.solicit with
    | .Nothing => if moved then .Nothing else before.want_ns
    | s_ => s_
  have hbef_cf := inv.cache_fields before (List.mem_of_getElem? hbef_get) (hbef_addr ▸ haddr_nz)
  let f : nd.Neighbour6 → Option (_root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action) :=
    fun n => if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)
  have hfm := filterMap_set_perm f s.nd.cache.val at0.val place hat0_lt8
  let p_ns : _root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action → Bool := fun p =>
    if p.1 = ip6Of address then
      (p.2 == .multicastNs && (Option.map readEntry (some en)).any (·.reach == .incomplete)) ||
      (p.2 == .unicastNs && (Option.map readEntry (some en)).any (·.reach == .probe))
    else true
  have hqb_ns : q_base.nd.owedNs = q.nd.owedNs.filter p_ns ++ (readSolicit actions.solicit).toList.map (ip6Of address, ·) := by
    dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
    rw [readActions_filter_solicit]
  change q_base.nd.owedNs.Perm _
  rw [hqb_ns, hfm.1]
  have h1 := (List.Perm.filter p_ns inv.owedNs_perm).append_right ((readSolicit actions.solicit).toList.map (ip6Of address, ·))
  rw [hfm.2, List.filter_append, List.filter_append] at h1
  have hkeep_list : ∀ l : List nd.Neighbour6, (∀ nb ∈ l, nb.address ≠ address) →
      (l.filterMap f).filter p_ns = l.filterMap f := by
    intro l hl
    rw [List.filter_eq_self]; intro p hp
    obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp hp
    have hne_a := hl nb hnb
    dsimp only [f] at hfp
    by_cases hz : (nb.address == 0#u128) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hfp; cases hfp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hfp
      cases hwn : nb.want_ns <;> simp only [readSolicit, hwn, Option.map_none, Option.map_some] at hfp
      · cases hfp
      · cases hfp; have hne_ip : ip6Of nb.address ≠ ip6Of address := fun e => hne_a (ip6Of_inj e); simp only [p_ns, hne_ip, ↓reduceIte]
      · cases hfp; have hne_ip : ip6Of nb.address ≠ ip6Of address := fun e => hne_a (ip6Of_inj e); simp only [p_ns, hne_ip, ↓reduceIte]
  have hkeep_take : ((s.nd.cache.val.take at0.val).filterMap f).filter p_ns = (s.nd.cache.val.take at0.val).filterMap f := by
    refine hkeep_list _ fun nb hnb => ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
    have hj_lt : j < at0.val := by rw [List.length_take] at hj; omega
    exact hat0_ne j hj_lt _ (by rw [← List.getElem?_take_of_lt hj_lt, List.getElem?_eq_getElem hj])
  have hkeep_drop : ((s.nd.cache.val.drop (at0.val + 1)).filterMap f).filter p_ns = (s.nd.cache.val.drop (at0.val + 1)).filterMap f := by
    refine hkeep_list _ fun nb hnb => ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
    have hj8 : at0.val + 1 + j < s.nd.cache.val.length := by rw [List.length_drop] at hj; omega
    exact hother_ne (at0.val + 1 + j) hj8 (by omega) _ (by rw [← List.getElem?_drop, List.getElem?_eq_getElem hj])
  rw [hkeep_take, hkeep_drop] at h1
  have hmid_eq : (f (s.nd.cache.val[at0.val]'hat0_lt8)).toList.filter p_ns ++ (readSolicit actions.solicit).toList.map (ip6Of address, ·) = (f place).toList := by
    rw [hbef_el]
    dsimp only [f]; rw [hbef_addr, hpl_a, hpl_w]; simp only [haddr_nz, beq_iff_eq, ↓reduceIte]
    cases hm_b : moved with
    | true =>
      have hne_r : before.entry.reach ≠ en.reach := by simp [moved] at hm_b; exact hm_b
      have hfb_nil : ((readSolicit before.want_ns).map (ip6Of address, ·)).toList.filter p_ns = [] := by
        cases hwn : before.want_ns with
        | Nothing => rfl
        | Multicast =>
          have hinc := hbef_cf.multicast_incomplete hwn
          have hne_inc : en.reach ≠ .Incomplete := fun e => hne_r (hinc.trans e.symm)
          cases hrc : en.reach <;> simp [hrc] at hne_inc ⊢ <;> simp [readSolicit, p_ns, readEntry, readReach, hrc]
        | Unicast =>
          have hpr : before.entry.reach = .Probe := by
            have h := (hbef_cf.want_ns_sent (by simp [hwn])).2
            have hni := hbef_cf.unicast_resolved hwn
            exact h.resolve_left hni
          have hne_pr : en.reach ≠ .Probe := fun e => hne_r (hpr.trans e.symm)
          cases hrc : en.reach <;> simp [hrc] at hne_pr ⊢ <;> simp [readSolicit, p_ns, readEntry, readReach, hrc]
      rw [hfb_nil, List.nil_append]
      dsimp only [moved] at hm_b; simp only [hm_b, ↓reduceIte]
      cases actions.solicit <;> rfl
    | false =>
      have hsame : before.entry.reach = en.reach := by simp [moved] at hm_b; exact hm_b
      cases hsn : actions.solicit with
      | Nothing =>
        dsimp only [moved] at hm_b
        simp only [hm_b, Bool.false_eq_true, ↓reduceIte, readSolicit, Option.toList_none, List.map_nil, List.append_nil]
        cases hwn : before.want_ns with
        | Nothing => rfl
        | Multicast =>
          have hinc : en.reach = .Incomplete := hsame.symm.trans (hbef_cf.multicast_incomplete hwn)
          dsimp only [p_ns]; simp [readEntry, readReach, hinc]
        | Unicast =>
          have hpr : en.reach = .Probe := by
            have h := (hbef_cf.want_ns_sent (by simp [hwn])).2
            exact hsame.symm.trans (h.resolve_left (hbef_cf.unicast_resolved hwn))
          dsimp only [p_ns]; simp [readEntry, readReach, hpr]
      | Multicast | Unicast =>
        have hwn0 : before.want_ns = .Nothing := hresolicit_wn hm_b (by simp [hsn])
        simp [hwn0, readSolicit]
  refine h1.trans ?_
  rw [← hmid_eq]
  simp only [List.append_assoc]
  exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)

theorem apply6_some_update_pre {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) (en : nd.Entry)
    (actions : nd.Actions) (confirmed : discovery.Confirmed) (m observed : Bool)
    (haddr_nz : address ≠ 0#u128)
    (haddr_active : ∀ en', some en = some en' →
      (en'.reach = .Incomplete ∨ en'.reach = .Delay ∨ en'.reach = .Probe) → address ≠ 1#u128)
    (hsol_reach : (actions.solicit = .Multicast → ∃ en', some en = some en' ∧ en'.reach = .Incomplete) ∧
      (actions.solicit = .Unicast → ∃ en', some en = some en' ∧ en'.reach = .Probe))
    (hinc_sol : ∀ en', some en = some en' → (en'.reach = .Incomplete ∨ en'.reach = .Probe) →
      (∀ nb ∈ s.nd.cache.val, nb.address = address → nb.failed = true ∨ nb.entry.reach ≠ en'.reach) →
      actions.solicit ≠ .Nothing)
    (hresolicit_ok : actions.solicit ≠ .Nothing →
      ∀ nb ∈ s.nd.cache.val, nb.address = address → (some en).any (fun e => decide (e.reach = nb.entry.reach)) = true →
        nb.want_ns = .Nothing ∧ nb.sent.val < 3)
    (h12 : Apply6Step12 c s q address (some en) actions confirmed m)
    (hfresh : h12.at0 ≠ s.nd.cache.to_slice.len)
    (hquiet : observed = false → ∀ row ∈ s.nd.cache.val, row.address = address →
      row.failed = true → row.deadline.val ≤ s.now.val) :
    Nonempty (Apply6Pre c s q address en actions confirmed m observed h12) := by
        let q_base := apply6QBase s q address (some en) actions confirmed m observed
        let s2 := h12.s2
        let at0 := h12.at0
        have hs2_keep := h12.hs2_keep
        have hat0_le : at0.val ≤ s.nd.cache.val.length := h12.hat0_le
        have hat0_lt : at0.val < s.nd.cache.val.length → ∃ nb, s.nd.cache.val[at0.val]? = some nb ∧ nb.address = address := h12.hat0_lt
        have hat0_ne : ∀ j < at0.val, ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address := h12.hat0_ne
        obtain ⟨dl_new, hdl_new_eq, hdl_new_val⟩ := apply6_dl_comp s en
        have hat0_lt8 : at0.val < s.nd.cache.val.length := by
          have hne : at0.val ≠ s.nd.cache.val.length := fun e => hfresh (UScalar.eq_of_val_eq (e.trans (cache_slice_len _).symm))
          omega
        obtain ⟨before, hbef_get, hbef_addr⟩ := hat0_lt hat0_lt8
        have hbef_el : s.nd.cache.val[at0.val]'hat0_lt8 = before := by
          have h := List.getElem?_eq_getElem (by exact hat0_lt8 : at0.val < s.nd.cache.val.length)
          rw [hbef_get] at h; exact Option.some.inj h.symm
        have hbef_mem : before ∈ s.nd.cache.val := List.mem_of_getElem? hbef_get
        have hbef_cf := inv.cache_fields before hbef_mem (hbef_addr ▸ haddr_nz)
        obtain ⟨before0, hbef0, hbef0v⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec s2.nd.cache.to_slice at0 (by rw [Slice.length, cache_slice_val, hs2_keep.nd_cache]; exact hat0_lt8))
        have hbef0_eq : before0 = before := by
          have hc2 : s2.nd.cache = s.nd.cache := hs2_keep.nd_cache
          simp only [cache_slice_val, hc2] at hbef0v; rw [hbef0v, hbef_el]
        rw [hbef0_eq] at hbef0
        have hother_ne : ∀ j < s.nd.cache.val.length, j ≠ at0.val → ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address := by
          intro j hj hne nb hnb heq
          exact inv.cache_nodup j at0.val hj hat0_lt8 hne nb before hnb hbef_get (heq ▸ haddr_nz) (hbef_addr ▸ haddr_nz) (heq.trans hbef_addr.symm)
        have hq_view : q.nd.cache (ip6Of address) =
            if before.failed then none else some (readEntry before.entry) := by
          rw [← hbef_addr]; exact cache_of_mem inv hbef_mem (hbef_addr ▸ haddr_nz)
        let moved : Bool := before.failed || !decide (before.entry.reach = en.reach)
        have hnm : moved = false → before.failed = false ∧ before.entry.reach = en.reach := by
          intro h; simp only [moved, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at h; exact h
        have hmv_t : moved = true → before.failed = true ∨ before.entry.reach ≠ en.reach := by
          intro h; simpa [moved] using h
        let confirms : Bool := readConfirmed confirmed && decide (en.reach = .Reachable)
        let re_solicit : Bool := !moved && (match actions.solicit with | .Nothing => false | _ => true)
        have hmoved_q : decide ((q.nd.cache (ip6Of address)).map (·.reach) ≠ (Option.map readEntry (some en)).map (·.reach)) = moved := by
          rw [hq_view]
          cases hbf : before.failed
          · simp only [hbf, Bool.false_eq_true, ↓reduceIte, Option.map_some, ne_eq, Option.some.injEq, moved,
              Bool.false_or]
            by_cases h : before.entry.reach = en.reach
            · simp [h, readEntry]
            · have hne : readReach before.entry.reach ≠ readReach en.reach := fun e => h (readReach_inj e)
              simp [h, hne, readEntry]
          · simp [moved, hbf]
        have hconf_q : (readConfirmed confirmed && (Option.map readEntry (some en)).any (·.reach == .reachable)) = confirms := by
          dsimp only [confirms]; cases confirmed <;> cases hrc : en.reach <;> simp [readConfirmed, readEntry, readReach, hrc]
        have hresolicit_bef : moved = false → actions.solicit ≠ .Nothing → before.want_ns = .Nothing ∧ before.sent.val < 3 := by
          intro hnm' hne_s
          have hsame : before.entry.reach = en.reach := (hnm hnm').2
          exact hresolicit_ok hne_s before hbef_mem hbef_addr (by simp [hsame])
        let want_ns1 : nd.Solicit := match actions.solicit with
          | .Nothing => if moved then .Nothing else before.want_ns
          | s_ => s_
        let place : nd.Neighbour6 :=
          if moved || confirms || re_solicit then
            { address, entry := en, since := s.now, deadline := dl_new,
              sent := if moved then 0#u8 else before.sent, failed := false, want_ns := want_ns1,
              ns_spaced_from := before.ns_spaced_from,
              confirmed := LinkEffect.apply6Confirmed s.now en.reach false before (moved || confirms || re_solicit) }
          else
            { address, entry := en, since := before.since, deadline := before.deadline,
              sent := before.sent, failed := false, want_ns := want_ns1, ns_spaced_from := before.ns_spaced_from,
              confirmed := LinkEffect.apply6Confirmed s.now en.reach false before (moved || confirms || re_solicit) }
        have hcache_eq' : ∀ a, q_base.nd.cache a =
            ((s.nd.cache.val.set at0.val place).find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) := by
          intro a
          have hpl_a : place.address = address := by dsimp only [place]; split_ifs <;> rfl
          have hpl_e : place.entry = en := by dsimp only [place]; split_ifs <;> rfl
          rw [cache_find?_set_other s.nd.cache.val at0.val place hat0_lt8
            (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j (hi) (hj) hij x y hx hy h1 h2)
            (fun _ j hj hne nb hnb => hpl_a.symm ▸ hother_ne j (hj) hne nb hnb) a, hbef_el, hbef_addr, hpl_a, hpl_e]
          dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
          by_cases ha : a = ip6Of address
          · subst ha
            have hpl_f : place.failed = false := by dsimp only [place]; split_ifs <;> rfl
            simp [haddr_nz, hpl_f]
          · simp [ha, inv.cache_eq a]
        have hfields' : ∀ n ∈ s.nd.cache.val.set at0.val place, n.address ≠ 0#u128 →
            CacheFields s.now.val (cacheDeadline s.nd n) (q_base.nd.since (ip6Of n.address)) (q_base.nd.sent (ip6Of n.address)) n := by
          intro n hn hnz
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
          have hj8 : j < s.nd.cache.val.length := by rw [List.length_set] at hj; exact hj
          by_cases hja : j = at0.val
          · subst hja; rw [List.getElem_set_self]
            have hpl_a : place.address = address := by dsimp only [place]; split_ifs <;> rfl
            have hpl_e : place.entry = en := by dsimp only [place]; split_ifs <;> rfl
            have hpl_l : place.ns_spaced_from = before.ns_spaced_from := by dsimp only [place]; split_ifs <;> rfl
            have hpl_w : place.want_ns = want_ns1 := by dsimp only [place]; split_ifs <;> rfl
            have hsince_q : q_base.nd.since (ip6Of address) = if (moved || confirms || re_solicit) = true then s.now.val else q.nd.since (ip6Of address) := by
              dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, re_solicit]
              rw [hmoved_q, hconf_q]
              have hsol_cases : actions.solicit = .Nothing ∨ actions.solicit = .Multicast ∨ actions.solicit = .Unicast := by
                cases actions.solicit <;> simp
              rcases hsol_cases with hws | hws | hws <;> simp only [hws] <;> cases moved <;> cases confirms <;> simp
            have hsent_q : q_base.nd.sent (ip6Of address) = if moved = true then 0 else q.nd.sent (ip6Of address) := by
              dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
              rw [hmoved_q]; simp
            rw [hpl_a, hsince_q, hsent_q]
            have hsince : (place.want_ns = .Nothing → place.since.val =
                  if (moved || confirms || re_solicit) = true then s.now.val else q.nd.since (ip6Of address)) ∧
                place.since.val ≤ (if (moved || confirms || re_solicit) = true then s.now.val else q.nd.since (ip6Of address)) ∧
                (if (moved || confirms || re_solicit) = true then s.now.val else q.nd.since (ip6Of address)) ≤ s.now.val := by
              by_cases hc : (moved || confirms || re_solicit) = true
              · have at_ : place.since = s.now := by dsimp only [place]; rw [ite_eq_left hc]
                simp only [hc, ↓reduceIte, at_, le_refl, and_self, implies_true]
              · have hmf : moved = false := by cases hm : moved <;> simp_all
                have at_ : place.since = before.since := by dsimp only [place]; rw [ite_eq_right hc]
                have asks : actions.solicit = .Nothing := by
                  cases hws : actions.solicit <;> simp_all [re_solicit]
                have wants : place.want_ns = before.want_ns := by rw [hpl_w]; simp [want_ns1, asks, hmf]
                rw [ite_eq_right hc, at_, wants, ← hbef_addr]
                exact ⟨hbef_cf.since_eq (hnm hmf).1, hbef_cf.since_owed (hnm hmf).1⟩
            have hsince_le : place.since.val ≤ s.now.val := by
              dsimp only [place]; split_ifs <;> first | exact le_refl _ | exact hbef_cf.since_le
            have hsent_eq : place.sent.val = if moved = true then 0 else q.nd.sent (ip6Of address) := by
              dsimp only [place]; cases hm_b : moved
              · have hl := (hnm hm_b).1
                cases confirms <;> cases re_solicit <;> simp [hbef_cf.sent_eq hl, hbef_addr]
              · cases confirms <;> cases re_solicit <;> simp
            have hsent_le : place.sent.val ≤ 3 := by
              dsimp only [place]; cases moved <;> cases confirms <;> cases re_solicit <;> simp [hbef_cf.sent_le]
            have hw_u : want_ns1 = .Unicast → en.reach ≠ .Incomplete := by
              intro hw; dsimp only [want_ns1] at hw
              cases hws : actions.solicit with
              | Unicast => obtain ⟨en', heq, hrc⟩ := hsol_reach.2 hws; cases heq; simp [hrc]
              | Multicast => simp [hws] at hw
              | Nothing =>
                simp only [hws] at hw
                cases hm_b : moved with
                | true => simp [hm_b] at hw
                | false =>
                  simp only [hm_b, Bool.false_eq_true, ↓reduceIte] at hw
                  have hsame : before.entry.reach = en.reach := (hnm hm_b).2
                  rw [← hsame]; exact hbef_cf.unicast_resolved hw
            have hw_m : want_ns1 = .Multicast → en.reach = .Incomplete := by
              intro hw; dsimp only [want_ns1] at hw
              cases hws : actions.solicit with
              | Multicast => obtain ⟨en', heq, hrc⟩ := hsol_reach.1 hws; cases heq; exact hrc
              | Unicast => simp [hws] at hw
              | Nothing =>
                simp only [hws] at hw
                cases hm_b : moved with
                | true => simp [hm_b] at hw
                | false =>
                  simp only [hm_b, Bool.false_eq_true, ↓reduceIte] at hw
                  have hsame : before.entry.reach = en.reach := (hnm hm_b).2
                  rw [← hsame]; exact hbef_cf.multicast_incomplete hw
            have hw_nz : want_ns1 ≠ .Nothing → place.sent.val < 3 ∧ (en.reach = .Incomplete ∨ en.reach = .Probe) := by
              intro hw
              cases hm_b : moved with
              | true =>
                have hs0 : place.sent.val = 0 := by dsimp only [place]; simp [hm_b]
                refine ⟨by omega, ?_⟩
                dsimp only [want_ns1] at hw; simp only [hm_b, ↓reduceIte] at hw
                cases hws : actions.solicit with
                | Nothing => simp [hws] at hw
                | Multicast => obtain ⟨en', heq, hrc⟩ := hsol_reach.1 hws; cases heq; exact Or.inl hrc
                | Unicast => obtain ⟨en', heq, hrc⟩ := hsol_reach.2 hws; cases heq; exact Or.inr hrc
              | false =>
                have hsame : before.entry.reach = en.reach := (hnm hm_b).2
                have hps : place.sent.val = before.sent.val := by
                  dsimp only [place]; cases confirms <;> cases re_solicit <;> simp [hm_b]
                cases hws : actions.solicit with
                | Nothing =>
                  have hw_eq : want_ns1 = before.want_ns := by simp [want_ns1, hws, hm_b]
                  rw [hw_eq] at hw
                  have hcfw := hbef_cf.want_ns_sent hw
                  rw [hps, ← hsame]; exact hcfw
                | Multicast =>
                  have hlt3 := (hresolicit_bef hm_b (by simp [hws])).2
                  obtain ⟨en', heq, hrc⟩ := hsol_reach.1 hws; cases heq
                  rw [hps]; exact ⟨hlt3, Or.inl hrc⟩
                | Unicast =>
                  have hlt3 := (hresolicit_bef hm_b (by simp [hws])).2
                  obtain ⟨en', heq, hrc⟩ := hsol_reach.2 hws; cases heq
                  rw [hps]; exact ⟨hlt3, Or.inr hrc⟩
            have hdl_eq : place.deadline.val = cacheDeadline s.nd place := by
              unfold cacheDeadline; rw [hpl_e, hpl_w]
              cases hm_b : moved with
              | true =>
                have hpd : place.deadline = dl_new := by dsimp only [place]; simp [hm_b]
                have hps : place.since = s.now := by dsimp only [place]; simp [hm_b]
                rw [hpd, hps, hdl_new_val]
                cases hrc : en.reach with
                | Reachable | Delay | Stale => rfl
                | Incomplete | Probe =>
                  have hne_r := hmv_t hm_b
                  have hne_sol := hinc_sol en rfl (by simp [hrc]) (fun nb hnb hna => by
                    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hnb
                    have hi8 : i < s.nd.cache.val.length := hi
                    by_cases hia : i = at0.val
                    · subst hia; rw [hbef_el]; exact hne_r
                    · exact absurd hna (hother_ne i hi8 hia _ (List.getElem?_eq_getElem hi)))
                  have hw_eq : want_ns1 = actions.solicit := by cases hws : actions.solicit <;> simp [want_ns1, hm_b, hws]
                  rw [hw_eq]; cases hws : actions.solicit with
                  | Nothing => exact absurd hws hne_sol
                  | Multicast | Unicast => rfl
              | false =>
                have hsame : before.entry.reach = en.reach := (hnm hm_b).2
                cases hws : actions.solicit with
                | Nothing =>
                  have hre_f : re_solicit = false := by simp [re_solicit, hws]
                  have hw_eq : want_ns1 = before.want_ns := by simp [want_ns1, hws, hm_b]
                  cases hc_b : confirms with
                  | true =>
                    have hrc : en.reach = .Reachable := by simp [confirms] at hc_b; exact hc_b.2
                    have hpd : place.deadline = dl_new := by dsimp only [place]; simp [hm_b, hc_b]
                    have hps : place.since = s.now := by dsimp only [place]; simp [hm_b, hc_b]
                    rw [hpd, hps, hdl_new_val, hrc]
                  | false =>
                    have hpd : place.deadline = before.deadline := by dsimp only [place]; simp [hm_b, hc_b, hre_f]
                    have hps : place.since = before.since := by dsimp only [place]; simp [hm_b, hc_b, hre_f]
                    rw [hpd, hps, hw_eq, ← hsame]; exact hbef_cf.deadline_eq (hnm hm_b).1
                | Multicast =>
                  have hre_t : re_solicit = true := by simp [re_solicit, hm_b, hws]
                  have hpd : place.deadline = dl_new := by dsimp only [place]; simp [hre_t]
                  have hw_eq : want_ns1 = .Multicast := by simp [want_ns1, hws]
                  obtain ⟨en', heq, hrc⟩ := hsol_reach.1 hws; cases heq
                  rw [hpd, hdl_new_val, hw_eq, hrc]
                | Unicast =>
                  have hre_t : re_solicit = true := by simp [re_solicit, hm_b, hws]
                  have hpd : place.deadline = dl_new := by dsimp only [place]; simp [hre_t]
                  have hw_eq : want_ns1 = .Unicast := by simp [want_ns1, hws]
                  obtain ⟨en', heq, hrc⟩ := hsol_reach.2 hws; cases heq
                  rw [hpd, hdl_new_val, hw_eq, hrc]
            exact { since_eq := fun _ => hsince.1
                    since_owed := fun _ => hsince.2
                    since_le := hsince_le
                    sent_eq := fun _ => hsent_eq
                    sent_le := hsent_le
                    unicast_resolved := by rw [hpl_w, hpl_e]; exact hw_u
                    multicast_incomplete := by rw [hpl_w, hpl_e]; exact hw_m
                    want_ns_sent := by rw [hpl_w, hpl_e]; exact hw_nz
                    not_loopback := by rw [hpl_e, hpl_a]; exact fun h => haddr_active en rfl h
                    deadline_eq := fun _ => hdl_eq
                    spaced_le := by rw [hpl_l]; exact hbef_cf.spaced_le }
          · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
            have hne_a : (s.nd.cache.val[j]'hj8).address ≠ address :=
              hother_ne j hj8 hja _ (List.getElem?_eq_getElem hj8)
            have hne_ip : ip6Of (s.nd.cache.val[j]'hj8).address ≠ ip6Of address :=
              fun e => hne_a (ip6Of_inj e)
            have hsince_j : q_base.nd.since (ip6Of (s.nd.cache.val[j]'hj8).address) =
                q.nd.since (ip6Of (s.nd.cache.val[j]'hj8).address) := by
              simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hne_ip]
            have hsent_j : q_base.nd.sent (ip6Of (s.nd.cache.val[j]'hj8).address) =
                q.nd.sent (ip6Of (s.nd.cache.val[j]'hj8).address) := by
              simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hne_ip]
            rw [hsince_j, hsent_j]
            exact inv.cache_fields _ (List.getElem_mem hj8) hnz
        have hns_perm' : q_base.nd.owedNs.Perm ((s.nd.cache.val.set at0.val place).filterMap fun n =>
            if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) :=
          apply6_some_update_ns_perm inv address en actions confirmed m at0 before place
            haddr_nz hat0_lt8 hbef_get hbef_addr hbef_el hat0_ne hother_ne
            (fun hnm' hne => by
              rcases Bool.eq_false_or_eq_true before.failed with hbf | hbf
              · exact (inv.cache_failed before hbef_mem (hbef_addr ▸ haddr_nz) hbf).2.1
              · exact (hresolicit_bef (by simpa [moved, hbf] using hnm') hne).1)
            (by dsimp only [place]; split_ifs <;> rfl)
            (by
              have hpw : place.want_ns = want_ns1 := by dsimp only [place]; split_ifs <;> rfl
              rw [hpw]; dsimp only [want_ns1, moved]
              rcases Bool.eq_false_or_eq_true before.failed with hbf | hbf
              · have hwn := (inv.cache_failed before hbef_mem (hbef_addr ▸ haddr_nz) hbf).2.1
                cases actions.solicit <;> simp [hbf, hwn]
              · simp [hbf])
        have hpl_live : place.failed = false := by dsimp only [place]; split_ifs <;> rfl
        have hcooldown_col : NdCooldownInv (s.nd.cache.val.set at0.val place) s.now.val q_base.nd := by
          cases hobs : observed
          · refine inv.nd_cooldown.writeWithoutFailure hbef_get ?_ (by simp [hpl_live]) ?_
            · intro valid failed
              exact hquiet hobs before hbef_mem hbef_addr failed
            · funext a
              simp [q_base, hobs, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
          · refine NdCooldownInv.update (key := address) (expiry := none) inv.nd_cooldown hbef_get
              ?_ ?_ (by simp [hpl_live]) ?_ (by simp [hpl_live])
            · intro i row hrow same
              obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hrow
              by_contra distinct
              exact hother_ne i (by simpa using hi) distinct row hrow same
            · intro _ distinct _; exact (distinct hbef_addr).elim
            · intro a
              simpa [q_base, hobs] using apply6QBase_failedUntil s q address (some en) actions confirmed m observed a
        have hpre_run : ∀ s', discovery.Link.finish_apply6 lm.mem s2 s.now at0 place = ok s' →
            discovery.Link.apply6 lm.mem s s.now address (some en) actions confirmed = ok s' := by
          intro s' hfin
          have hmv_eq : LinkEffect.apply6Moved false before (decide (before.entry.reach = en.reach)) = moved := by
            simp [LinkEffect.apply6Moved, moved]
          have hrs_eq : LinkEffect.apply6Restamp moved confirmed en.reach actions.solicit = (moved || confirms || re_solicit) := by
            dsimp only [LinkEffect.apply6Restamp, LinkEffect.apply6IsReachable, LinkEffect.apply6Solicits,
              readConfirmed, confirms, re_solicit]
            generalize moved = mv
            cases mv <;> cases confirmed <;> cases en.reach <;> cases actions.solicit <;> rfl
          have hwn_eq : LinkEffect.apply6WantNs actions.solicit moved before.want_ns = want_ns1 := by
            dsimp only [LinkEffect.apply6WantNs, LinkEffect.apply6Solicits, want_ns1]
            generalize moved = mv
            cases actions.solicit <;> cases mv <;> rfl
          have hstamp : LinkEffect.Apply6Stamp s.now s2.nd.reachable_ms en.reach before moved
              (moved || confirms || re_solicit) place.since place.deadline place.sent := by
            by_cases hcond : (moved || confirms || re_solicit) = true
            · have hps : place.since = s.now := by dsimp only [place]; simp [hcond]
              have hpd : place.deadline = dl_new := by dsimp only [place]; simp [hcond]
              have hpse : place.sent = if moved = true then 0#u8 else before.sent := by dsimp only [place]; simp [hcond]
              rw [hps, hpd, hpse]
              exact .stamp hcond (by rw [hs2_keep.nd_reachable_ms]; exact hdl_new_eq)
            · have hcf : (moved || confirms || re_solicit) = false := Bool.eq_false_iff.mpr hcond
              have hps : place.since = before.since := by dsimp only [place]; simp [hcf]
              have hpd : place.deadline = before.deadline := by dsimp only [place]; simp [hcf]
              have hpse : place.sent = before.sent := by dsimp only [place]; simp [hcf]
              rw [hps, hpd, hpse]
              exact .keep hcf
          have hpl_rec :
              { address, entry := en, since := place.since, deadline := place.deadline,
                sent := place.sent, failed := false, want_ns := want_ns1,
                ns_spaced_from := before.ns_spaced_from,
                confirmed := LinkEffect.apply6Confirmed s.now en.reach false before
                  (moved || confirms || re_solicit) } = place := by
            dsimp only [place]; split_ifs <;> rfl
          exact LinkEffect.apply6_of_run lm.mem s s.now address (some en) actions confirmed s'
            (.kept h12.hsettle (.update hfresh
              { slice := mem_cache_ref s2.nd.cache
                row := hbef0
                evict := .keep (by simp)
                sameReach := same_reach_spec before.entry.reach en.reach
                spacing := rfl
                stamp := by rw [hmv_eq, hrs_eq]; exact hstamp
                finish := by
                  rw [hmv_eq, hwn_eq, hrs_eq]
                  change discovery.Link.finish_apply6 lm.mem s2
                    s.now at0
                    { address, entry := en, since := place.since, deadline := place.deadline,
                      sent := place.sent, failed := false, want_ns := want_ns1,
                      ns_spaced_from := before.ns_spaced_from,
                      confirmed := LinkEffect.apply6Confirmed s.now en.reach false before
                        (moved || confirms || re_solicit) } = ok s'
                  rw [hpl_rec]
                  exact hfin }))
        have hunsendable' : ∀ n ∈ s.nd.cache.val.set at0.val place, n.address ≠ 0#u128 → n.failed = false →
            CacheUnsendable (q_base.nd.entered (ip6Of n.address)) (q_base.nd.nsTimes (ip6Of n.address)).getLast? n := by
          intro n hn hnz hnl
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
          have hj8 : j < s.nd.cache.val.length := by rw [List.length_set] at hj; exact hj
          by_cases hja : j = at0.val
          · subst hja; rw [List.getElem_set_self]
            have hpl_addr : place.address = address := by dsimp only [place]; split_ifs <;> rfl
            have hpl_en : place.entry = en := by dsimp only [place]; split_ifs <;> rfl
            have hpl_sp : place.ns_spaced_from = before.ns_spaced_from := by dsimp only [place]; split_ifs <;> rfl
            have hpl_wn : place.want_ns = want_ns1 := by dsimp only [place]; split_ifs <;> rfl
            have hpl_sent : place.sent = if moved = true then 0#u8 else before.sent := by
              dsimp only [place]; cases moved <;> cases confirms <;> cases re_solicit <;> rfl
            by_cases hmv : moved = true
            · have hent : q_base.nd.entered (ip6Of place.address) = s.now.val := by
                rw [hpl_addr]; cases observed <;>
                  (dsimp only [q_base, apply6QBase, _root_.Link.Calls.NdState.setObservedEntry,
                    _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
                   rw [hmoved_q, hmv]; simp)
              have hps0 : place.sent = 0#u8 := by rw [hpl_sent, hmv]; rfl
              have hpsince : place.since = s.now := by dsimp only [place]; simp [hmv]
              refine ⟨fun h => by rw [hps0] at h; simp at h, fun _ _ => by rw [hpsince, hent], fun hr hwn => ?_⟩
              rw [hpl_en] at hr
              have hsol_nz : actions.solicit ≠ .Nothing := hinc_sol en rfl hr (fun nb hnb he => by
                have heq : nb = before := by
                  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hnb
                  by_cases hka : k = at0.val
                  · subst hka; exact hbef_el
                  · exact absurd he (hother_ne k hk hka _ (List.getElem?_eq_getElem hk))
                subst nb
                cases hbf : before.failed with
                | true => exact .inl rfl
                | false =>
                  refine .inr fun hreq => ?_
                  simp [moved, hbf, hreq] at hmv)
              rw [hpl_wn] at hwn
              cases hs : actions.solicit with
              | Nothing => exact absurd hs hsol_nz
              | Multicast | Unicast => simp [want_ns1, hs] at hwn
            · have hmv_f : moved = false := Bool.eq_false_iff.mpr hmv
              obtain ⟨hbf_f, hrc_eq⟩ := hnm hmv_f
              have hbu := inv.cache_unsendable before hbef_mem (hbef_addr ▸ haddr_nz) hbf_f
              rw [hbef_addr] at hbu
              have hent : q_base.nd.entered (ip6Of place.address) = q.nd.entered (ip6Of address) := by
                rw [hpl_addr]; cases observed <;>
                  (dsimp only [q_base, apply6QBase, _root_.Link.Calls.NdState.setObservedEntry,
                    _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
                   rw [hmoved_q, hmv_f]; simp)
              have hnst : q_base.nd.nsTimes (ip6Of place.address) = q.nd.nsTimes (ip6Of address) := by
                rw [hpl_addr]; cases observed <;> rfl
              rw [hent, hnst]
              have hps_eq : place.sent = before.sent := by rw [hpl_sent, hmv_f]; rfl
              refine ⟨fun h => ?_, fun h0 hwn => ?_, fun hr hwn => ?_⟩
              · rw [hpl_sp]; exact hbu.sent_pos_spaced (hps_eq ▸ h)
              · rw [hps_eq] at h0
                have hno_conf : confirms = false := by
                  cases hc : confirms with
                  | false => rfl
                  | true =>
                    have hr : en.reach = .Reachable := by
                      dsimp only [confirms] at hc
                      cases hre : en.reach <;> simp [hre] at hc
                      rfl
                    have hsol_n : actions.solicit = .Nothing := by
                      cases hs : actions.solicit with
                      | Nothing => rfl
                      | Multicast => obtain ⟨_, h1, h2⟩ := hsol_reach.1 hs; cases h1; rw [hr] at h2; cases h2
                      | Unicast => obtain ⟨_, h1, h2⟩ := hsol_reach.2 hs; cases h1; rw [hr] at h2; cases h2
                    have hbw : before.want_ns = .Nothing := by
                      by_contra hbw
                      rcases (inv.cache_fields before hbef_mem (hbef_addr ▸ haddr_nz)).want_ns_sent hbw with ⟨_, h | h⟩ <;>
                        rw [hrc_eq, hr] at h <;> cases h
                    rw [hpl_wn] at hwn; simp [want_ns1, hsol_n, hmv_f, hbw] at hwn
                have hno_rs : re_solicit = false := by
                  cases hrs : re_solicit with
                  | false => rfl
                  | true =>
                    have hsol_nz : actions.solicit ≠ .Nothing := by
                      dsimp only [re_solicit] at hrs
                      cases hs : actions.solicit <;> simp [hs] at hrs ⊢
                    have hbw : before.want_ns = .Nothing := (hresolicit_bef hmv_f hsol_nz).1
                    have hr_ip : before.entry.reach = .Incomplete ∨ before.entry.reach = .Probe := by
                      rw [hrc_eq]
                      cases hs : actions.solicit with
                      | Nothing => exact absurd hs hsol_nz
                      | Multicast => obtain ⟨_, h1, h2⟩ := hsol_reach.1 hs; cases h1; exact .inl h2
                      | Unicast => obtain ⟨_, h1, h2⟩ := hsol_reach.2 hs; cases h1; exact .inr h2
                    have hpos := (hbu.idle_since_eq hr_ip hbw).1
                    omega
                have hsince_eq : place.since = before.since := by
                  dsimp only [place]; simp [hmv_f, hno_conf, hno_rs]
                have hsol_n : actions.solicit = .Nothing := by
                  dsimp only [re_solicit] at hno_rs
                  cases hs : actions.solicit <;> simp [hmv_f, hs] at hno_rs ⊢
                rw [hpl_wn] at hwn; simp [want_ns1, hsol_n, hmv_f] at hwn
                rw [hsince_eq]; exact hbu.unsent_entered h0 hwn
              · rw [hps_eq, hpl_sp]; rw [hpl_en, ← hrc_eq] at hr; rw [hpl_wn] at hwn
                have hsol_n : actions.solicit = .Nothing := by
                  cases hs : actions.solicit <;> simp [want_ns1, hs, hmv_f] at hwn
                  rfl
                have hbw : before.want_ns = .Nothing := by
                  simpa [want_ns1, hsol_n, hmv_f] using hwn
                have hno_conf : confirms = false := by
                  cases hc : confirms with
                  | false => rfl
                  | true =>
                    dsimp only [confirms] at hc
                    cases hre : en.reach <;> simp [hre] at hc
                    rw [hrc_eq, hre] at hr; rcases hr with h | h <;> cases h
                have hno_rs : re_solicit = false := by simp [re_solicit, hsol_n]
                have hsince_eq : place.since = before.since := by
                  dsimp only [place]; simp [hmv_f, hno_conf, hno_rs]
                rw [hsince_eq]
                exact hbu.idle_since_eq hr hbw
          · rw [List.getElem_set_ne (Ne.symm hja)] at hnz hnl ⊢
            have hne_a : (s.nd.cache.val[j]'hj8).address ≠ address :=
              hother_ne j hj8 hja _ (List.getElem?_eq_getElem hj8)
            have hne_ip : ip6Of (s.nd.cache.val[j]'hj8).address ≠ ip6Of address :=
              fun e => hne_a (ip6Of_inj e)
            have hent : q_base.nd.entered (ip6Of (s.nd.cache.val[j]'hj8).address) =
                q.nd.entered (ip6Of (s.nd.cache.val[j]'hj8).address) := by
              simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hne_ip]
            rw [hent]
            exact inv.cache_unsendable _ (List.getElem_mem hj8) hnz hnl
        refine ⟨⟨at0, s2, place, [], q_base, hpre_run, hat0_lt8, rfl, h12.hs2_ulen, le_refl _,
          Or.inl ⟨rfl, rfl⟩, h12.hs2_upeq,
          by dsimp only [place]; split_ifs <;> rfl,
          by dsimp only [place]; split_ifs <;> rfl,
          .nil rfl, by simp, by simp,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, inv.ipv6_enabled, rfl, rfl, id, rfl, rfl, rfl⟩,
          hother_ne, hcache_eq', hfields', hunsendable', hns_perm', ?_, ?_, ?_, ?_, ?_, ?_,
          hpl_live, hcooldown_col⟩⟩
        · intro a t ht
          rcases inv.nsTimes_bound a t ht with ⟨nb, hnb, hnbz, hnba, l, hnl, htl⟩ | ⟨hnc, u, hu, htu⟩
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
            by_cases hja : j = at0.val
            · subst hja; rw [hbef_el] at hnba hnl
              have hpl_a : place.address = address := by dsimp only [place]; split_ifs <;> rfl
              have hpl_l : place.ns_spaced_from = before.ns_spaced_from := by dsimp only [place]; split_ifs <;> rfl
              left; refine ⟨place, ?_, hpl_a ▸ haddr_nz, by rw [hpl_a, ← hbef_addr]; exact hnba, l, hpl_l ▸ hnl, htl⟩
              have hms : (s.nd.cache.val.set at0.val place)[at0.val]'(by rw [List.length_set]; exact hj) = place :=
                List.getElem_set_self _
              have hmem : (s.nd.cache.val.set at0.val place)[at0.val]'(by rw [List.length_set]; exact hj) ∈ s.nd.cache.val.set at0.val place :=
                List.getElem_mem _
              rw [hms] at hmem; exact hmem
            · left; refine ⟨s.nd.cache.val[j]'hj, ?_, hnbz, hnba, l, hnl, htl⟩
              have hms : (s.nd.cache.val.set at0.val place)[j]'(by rw [List.length_set]; exact hj) = s.nd.cache.val[j]'hj :=
                List.getElem_set_ne (Ne.symm hja) _
              exact hms ▸ List.getElem_mem (by rw [List.length_set]; exact hj)
          · have hpl_a : place.address = address := by dsimp only [place]; split_ifs <;> rfl
            refine Or.inr ⟨uncached_set hnc (fun _ => ?_), u,
              by rw [hs2_keep.nd_ns_unheld]; exact hu, htu⟩
            rw [hpl_a, ← hbef_addr]; exact hnc before hbef_mem (hbef_addr ▸ haddr_nz)
        · exact hs2_keep.nd_ns_unheld ▸ inv.ns_unheld_le
        · have hpl_a : place.address = before.address := by dsimp only [place]; split_ifs <;> exact hbef_addr.symm
          have hpl_l : place.ns_spaced_from = before.ns_spaced_from := by dsimp only [place]; split_ifs <;> rfl
          rw [hs2_keep.nd_ns_unheld]
          have based := inv.ns_sourced.entry s.now.val (ip6Of address) (some (readEntry en))
            (readConfirmed confirmed && (some (readEntry en)).any (·.reach == .reachable))
          exact based.write _ (by rw [hpl_a, hpl_l]; exact based.rows before hbef_mem)
        · intro l hl
          have hpl_l : place.ns_spaced_from = before.ns_spaced_from := by dsimp only [place]; split_ifs <;> rfl
          rw [hpl_l] at hl
          have h1 := inv.cache_spaced_le_since before hbef_mem (hbef_addr ▸ haddr_nz) l hl
          have h2 := (inv.cache_fields before hbef_mem (hbef_addr ▸ haddr_nz)).since_le
          dsimp only [place]; split_ifs <;> dsimp only <;> omega
        · dsimp only [place]
          by_cases hcond : (moved || confirms || re_solicit) = true
          · exact Or.inr (by simp only [hcond, ↓reduceIte])
          · have hmv_f : moved = false := by cases hm : moved; rfl; simp [hm] at hcond
            have hrc_eq : before.entry.reach = en.reach := (hnm hmv_f).2
            have hsol_n : actions.solicit = .Nothing := by
              cases hws : actions.solicit with
              | Nothing => rfl
              | Multicast | Unicast =>
                have hre_t : re_solicit = true := by simp [re_solicit, hmv_f, hws]
                simp [hre_t] at hcond
            have hwn_eq : want_ns1 = before.want_ns := by simp [want_ns1, hsol_n, hmv_f]
            have hcond_f : (moved || confirms || re_solicit) = false := Bool.eq_false_iff.mpr hcond
            simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
            exact Or.inl ⟨before, hbef_mem, hbef_addr, hrc_eq, rfl, rfl, hwn_eq⟩
        · intro hsol_nz
          have hpw : place.want_ns = want_ns1 := by dsimp only [place]; split_ifs <;> rfl
          rw [hpw]; cases h : actions.solicit <;> simp [want_ns1, h] at hsol_nz ⊢


end LinkLayerNdCore
