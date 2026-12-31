import LinkLayer.Lemmas.Nd.Core.Apply6.Prefix

/-! # `apply6` with no entry to write: the row is forgotten -/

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

/-- What `apply6` leaves when it has no entry to write. -/
structure WithoutEntry (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) (address : U128)
    (actions : nd.Actions) (confirmed : discovery.Confirmed) (m observed : Bool) (s' : lm.State) : Prop where
  frame : s' = { s with
    nd := { s.nd with
      cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
      generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
    owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
    owed_up := s'.owed_up, owed_up_len := s'.owed_up_len
    due := s'.due }
  post : Apply6Post s address none actions s'
  inv : StateInv c s' (apply6QBase s q address none actions confirmed m observed)

/-- Forgetting the row of `address` after the first steps of `apply6`: a live row, or a failed one whose hold is over. -/
theorem apply6_forget_row {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (m : Bool) (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m) (haddr_nz : address ≠ 0#u128)
    (hsol_none : actions.solicit = .Nothing) (h12 : Apply6Step12 c s q address none actions confirmed m) (observed : Bool)
    (found : h12.at0.val < s.nd.cache.val.length)
    (over : ∀ row ∈ s.nd.cache.val, row.address = address → row.failed = true → row.deadline.val ≤ s.now.val) :
    ∃ s', discovery.Link.forget6 lm.mem h12.s2 h12.at0 = ok s' ∧
      WithoutEntry c s q address actions confirmed m observed s' := by
  let q_base := apply6QBase s q address none actions confirmed m observed
  obtain ⟨s1, s2, hs1_eq, hs2_eq, hs12_step, hr_nodup1, hr_eq1, hr_f1, hr_due1, hd_nodup1, hd_nm1, hd_eq1,
    hs2_ost, hs2_olen, hs2_arp, hs2_ust, hs2_ulen, hs2_upeq, hs2_nd, hs2_dnf, hs2_keep, hs2_no_unr, hs12_keep,
    at0, hat0, hat0_le, hat0_lt, hat0_ne, hqb_keep, hqb_routers, hqb_dests, _, hqb_places, hs2_places⟩ := h12
  have hs2_nd_eq : s2.nd = { s.nd with routers := s2.nd.routers, dests := s2.nd.dests, generation := s2.nd.generation } := by
    rw [hs2_eq, hs1_eq]
  have hact_sol_nil : ((readActions actions).filter fun x => x == .multicastNs || x == .unicastNs) = [] := by
    rw [readActions_filter_solicit, hsol_none]; rfl
  have hat0_8 : at0.val < s.nd.cache.val.length := found
  obtain ⟨evic, hevic_get, hevic_addr⟩ := hat0_lt hat0_8
  obtain ⟨c_arr, hc_val, forgotten⟩ := forget6_spec s2 at0 (row := evic) (by rw [hs2_keep.nd_cache]; exact hevic_get)
  rw [hs2_keep.nd_cache] at hc_val
  let s' : lm.State := { s2 with nd := { s2.nd with ns_unheld := noted s2.nd.ns_unheld evic, cache := c_arr } }
  have hs'_nd : s'.nd = { s.nd with
      cache := c_arr, routers := s2.nd.routers, dests := s2.nd.dests,
      generation := s2.nd.generation, ns_unheld := noted s.nd.ns_unheld evic } := by
    dsimp only [s']
    rw [hs2_nd_eq]
  have hevic_el : s.nd.cache.val[at0.val]'hat0_8 = evic := by
    have h := List.getElem?_eq_getElem (by exact hat0_8 : at0.val < s.nd.cache.val.length)
    rw [hevic_get] at h; exact Option.some.inj h.symm
  have hevic_mem : evic ∈ s.nd.cache.val := List.mem_of_getElem? hevic_get
  have hcache_nodup' : ∀ i j, i < s'.nd.cache.val.length → j < s'.nd.cache.val.length → i ≠ j → ∀ n1 n2,
      s'.nd.cache.val[i]? = some n1 → s'.nd.cache.val[j]? = some n2 →
      n1.address ≠ 0#u128 → n2.address ≠ 0#u128 → n1.address ≠ n2.address := by
    intro i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
    have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
    rw [hcs, hc_val, List.length_set] at hi hj
    rw [hcs, hc_val] at hn1 hn2
    by_cases hi0 : i = at0.val
    · subst hi0; rw [List.getElem?_set_self hat0_8] at hn1; cases hn1; simp [LinkEffect.no_neighbour6_eq] at h1nz
    · rw [List.getElem?_set_ne (Ne.symm hi0)] at hn1
      by_cases hj0 : j = at0.val
      · subst hj0; rw [List.getElem?_set_self hat0_8] at hn2; cases hn2; simp [LinkEffect.no_neighbour6_eq] at h2nz
      · rw [List.getElem?_set_ne (Ne.symm hj0)] at hn2
        exact inv.cache_nodup i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
  have hcache_eq' : ∀ a, q_base.nd.cache a =
      (s'.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) := by
    intro a
    have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
    rw [hcs, hc_val, cache_find?_set_other s.nd.cache.val at0.val nd.NO_NEIGHBOUR6 hat0_8
      (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j (hi) (hj) hij x y hx hy h1 h2)
      (fun h => by simp [LinkEffect.no_neighbour6_eq] at h) a, hevic_el, hevic_addr]
    have hno0 : nd.NO_NEIGHBOUR6.address = 0#u128 := by simp [LinkEffect.no_neighbour6_eq]
    rw [hno0]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, haddr_nz]
    by_cases ha : a = ip6Of address
    · subst ha
      simp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
        Option.map_none, not_false_eq_true, and_self, ↓reduceIte]
    · simp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
        Option.map_none, ha, ↓reduceIte]
      exact inv.cache_eq a
  have howed_nd' : ∃ dropped live, q_base.nd.owedNa.Perm (dropped ++ live) ∧
      (∀ x ∈ dropped, (q_base.nd.assigned x.target = true ∧
          (q_base.nd.own.any fun o => o.address == x.target && o.anycast) = true) ∧
        (q_base.nd.missedDeadline = true ∨
          (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
            (q_base.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
          x.received + 1000 < s'.now.val ∧
      ∀ t, s'.now.val ≤ t + 1 → q_base.nd.deferrals t = none)) ∧
      List.Forall₂ (NdNaRel c q_base s'.address) (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) live := by
    obtain ⟨dr, lv, hp, hd, hl⟩ := hs2_nd
    refine ⟨dr, lv, hp, fun x hx => ⟨by unfold _root_.Link.Calls.NdState.assigned; rw [hqb_keep.own]; exact (hd x hx).1,
          Or.inl (by rw [hqb_keep.missed_deadline]; exact (hd x hx).2)⟩, ?_⟩
    have hs'_ow : s'.owed = s2.owed ∧ s'.owed_start = s2.owed_start ∧ s'.owed_len = s2.owed_len ∧ s'.address = s.address :=
      ⟨rfl, rfl, rfl, hs2_keep.address⟩
    rw [hs'_ow.1, hs'_ow.2.1, hs'_ow.2.2.1, hs'_ow.2.2.2]
    refine hl.imp fun out sol hrel => ?_
    refine ndNaRel_congr hrel hqb_keep.arp hqb_keep.own fun a => ?_
    by_cases same : a = ip6Of address
    · left
      simp [q_base, _root_.Link.Calls.NdState.act,
        _root_.Link.Calls.NdState.setEntry, same]
    · right
      simp [q_base, _root_.Link.Calls.NdState.act,
        _root_.Link.Calls.NdState.setEntry, same]
  have hns_perm' : q_base.nd.owedNs.Perm (s'.nd.cache.val.filterMap fun n =>
      if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
    have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
    rw [hcs, hc_val]
    let f : nd.Neighbour6 → Option (_root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action) :=
      fun n => if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)
    have hfm := filterMap_set_perm f s.nd.cache.val at0.val nd.NO_NEIGHBOUR6 hat0_8
    have hfno : f nd.NO_NEIGHBOUR6 = none := by simp [f, LinkEffect.no_neighbour6_eq]
    have hqb_ns : q_base.nd.owedNs = q.nd.owedNs.filter (fun p => if p.1 = ip6Of address then false else true) := by
      simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hact_sol_nil]
    rw [hqb_ns, hfm.1, hfno, Option.toList_none, List.append_nil]
    have hfilt_perm := List.Perm.filter (fun p : _root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action => if p.1 = ip6Of address then false else true) inv.owedNs_perm
    refine hfilt_perm.trans ?_
    rw [hfm.2, List.filter_append, List.filter_append]
    have hmid : ((f (s.nd.cache.val[at0.val]'hat0_8)).toList).filter (fun p => if p.1 = ip6Of address then false else true) = [] := by
      rw [hevic_el]; dsimp only [f]; rw [hevic_addr]
      cases hwn : evic.want_ns <;> simp [readSolicit, haddr_nz]
    have hkeep_list : ∀ l : List nd.Neighbour6, (∀ nb ∈ l, nb.address ≠ address) →
        (l.filterMap f).filter (fun p => if p.1 = ip6Of address then false else true) = l.filterMap f := by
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
        · cases hfp; have hne_ip : ip6Of nb.address ≠ ip6Of address := fun e => hne_a (ip6Of_inj e); simp [hne_ip]
        · cases hfp; have hne_ip : ip6Of nb.address ≠ ip6Of address := fun e => hne_a (ip6Of_inj e); simp [hne_ip]
    have hkeep_take : ((s.nd.cache.val.take at0.val).filterMap f).filter (fun p => if p.1 = ip6Of address then false else true) =
        (s.nd.cache.val.take at0.val).filterMap f := by
      refine hkeep_list _ fun nb hnb => ?_
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
      have hj_lt : j < at0.val := by rw [List.length_take] at hj; omega
      exact hat0_ne j hj_lt _ (by rw [← List.getElem?_take_of_lt hj_lt, List.getElem?_eq_getElem hj])
    have hkeep_drop : ((s.nd.cache.val.drop (at0.val + 1)).filterMap f).filter (fun p => if p.1 = ip6Of address then false else true) =
        (s.nd.cache.val.drop (at0.val + 1)).filterMap f := by
      refine hkeep_list _ fun nb hnb => ?_
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
      have hj8 : at0.val + 1 + j < s.nd.cache.val.length := by rw [List.length_drop] at hj; omega
      have hget : s.nd.cache.val[at0.val + 1 + j]? = some ((s.nd.cache.val.drop (at0.val + 1))[j]'hj) := by
        rw [← List.getElem?_drop, List.getElem?_eq_getElem hj]
      by_cases hnz : ((s.nd.cache.val.drop (at0.val + 1))[j]'hj).address = 0#u128
      · rw [hnz]; exact Ne.symm haddr_nz
      · rw [← hevic_addr]
        exact inv.cache_nodup (at0.val + 1 + j) at0.val hj8 hat0_8 (by omega) _ _ hget hevic_get hnz (hevic_addr ▸ haddr_nz)
    rw [hmid, hkeep_take, hkeep_drop, List.append_nil]
  refine ⟨s', forgotten, ?_, ?_, ?_⟩
  · dsimp only [s']; rw [hs2_eq, hs1_eq]
  · refine ⟨by dsimp only [s']; rw [hs2_keep.due],
      fun hnu _ => by dsimp only [s']; exact hs2_no_unr.1 hnu, ?_, ?_, ?_, (fun _ h _ => by cases h),
      by dsimp only [s']; exact hs2_olen.2,
      (fun hr hq => by
        obtain ⟨_, hs2_id⟩ := hs2_no_unr.2 hr hq
        dsimp only [s']; rw [hs2_id]; exact ⟨rfl, rfl, rfl, le_refl _, Or.inl ⟨rfl, rfl⟩⟩),
      (fun _ h _ => by cases h),
      nofun⟩
    · intro nb' hnb' hnz _
      have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
      rw [hcs, hc_val] at hnb'
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'
      by_cases hja : j = at0.val
      · subst hja; rw [List.getElem_set_self] at hnz; simp [LinkEffect.no_neighbour6_eq] at hnz
      · rw [List.getElem_set_ne (Ne.symm hja)]; exact List.getElem_mem (by simpa using hj)
    · intro nb' hnb' hna _
      have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
      rw [hcs, hc_val] at hnb'
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'
      have hj8 : j < s.nd.cache.val.length := by rw [List.length_set] at hj; exact hj
      by_cases hja : j = at0.val
      · subst hja; rw [List.getElem_set_self] at hna; exact absurd (by simpa [LinkEffect.no_neighbour6_eq] using hna) haddr_nz.symm
      · rw [List.getElem_set_ne (Ne.symm hja)] at hna
        have hget : s.nd.cache.val[j]? = some (s.nd.cache.val[j]'hj8) :=
          List.getElem?_eq_getElem hj8
        exact absurd (hna.trans hevic_addr.symm)
          (inv.cache_nodup j at0.val hj8 hat0_8 hja _ _ hget hevic_get (hna ▸ haddr_nz) (hevic_addr ▸ haddr_nz))
    · intro r hr hrz
      rw [hs'_nd, hs12_keep.nd_routers] at hr
      exact routers_mem_of_find?_eq inv (routers_len_2 s1.nd) hr_nodup1 address actions hr_eq1 r hr hrz
  · have hinv_m := inv.with_missedDeadline m (by intro h; unfold _root_.Link.Calls.missedAt at hm; exact hm.mpr (Or.inl h))
    exact
      (LinkStateFrame.inv_frame hinv_m [.medium, .ipv4Broadcasts, .owed, .owedStart, .owedLen, .owedUp, .owedUpStart, .owedUpLen, .ndCache, .ndRouters, .ndGeneration, .ndDests, .ndNsUnheld] [.ndCache, .ndLost, .ndFailedUntil, .ndSince, .ndEntered, .ndSent, .ndRouters, .ndRouterPlaces, .ndDest, .ndOwedNa, .ndOwedNs, .ndOwedUp]
        (by frame_same using hs2_keep)
        (by
          frame_same [hqb_keep.arp, hqb_keep.addrs4, hqb_keep.own, hqb_keep.dups, hqb_keep.started, hqb_keep.dad_times, hqb_keep.ns_times, hqb_keep.retrans_changed_at, hqb_keep.vars, hqb_keep.enabled, hqb_keep.rs, hqb_keep.ras])
        (by
          state_frame_rest
          case noticePlaces =>
            obtain ⟨rows, cache, ups⟩ := tablePlaces_eq.mp hs2_places
            exact inv.notice_places.same (tablePlaces_eq.mpr ⟨rows, by rw [hs'_nd, hc_val, List.length_set], ups⟩)
              hs2_keep.upward_notices
          case medium =>
            exact hs2_keep.medium.trans inv.medium
          case stationBroadcasts =>
            dsimp only [s']; rw [hs2_eq, hs1_eq]; exact inv.station_broadcasts
          case owedStartLt =>
            exact hs2_ost
          case owedLenLe =>
            exact hs2_olen.1
          case owedArpRel =>
            rw [hqb_keep.arp, hs2_keep.address]; exact hs2_arp
          case deferredNowFresh =>
            exact deferredNowFresh_of_sublist hs2_dnf rfl rfl rfl (fun o ho => ho)
          case owedNdRel =>
            exact howed_nd'
          case owedUpStartLt =>
            exact hs2_ust
          case nbTold =>
            rw [hs2_keep.neighbours]
            exact inv.nb_told.of_failures4 (failures4_act ..)
          case owedUpLenLe =>
            exact hs2_ulen
          case owedUpEq =>
            exact hs2_upeq
          case cacheNodup =>
            exact hcache_nodup'
          case cacheNonmcast =>
            intro n hn hnz
            have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
            rw [hcs, hc_val] at hn
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
            by_cases hja : j = at0.val
            · subst hja; rw [List.getElem_set_self] at hnz; simp [LinkEffect.no_neighbour6_eq] at hnz
            · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
              exact inv.cache_nonmcast _ (List.getElem_mem (by simpa using hj)) hnz
          case cacheEq =>
            exact hcache_eq'
          case cacheFields =>
            intro n hn hnz
            have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
            rw [hcs, hc_val] at hn
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
            have hj8 : j < s.nd.cache.val.length := by rw [List.length_set] at hj; exact hj
            by_cases hja : j = at0.val
            · subst hja; rw [List.getElem_set_self] at hnz; simp [LinkEffect.no_neighbour6_eq] at hnz
            · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
              have hget : s.nd.cache.val[j]? = some (s.nd.cache.val[j]'hj8) :=
                List.getElem?_eq_getElem hj8
              have hne_a : (s.nd.cache.val[j]'hj8).address ≠ address := by
                rw [← hevic_addr]
                exact inv.cache_nodup j at0.val hj8 hat0_8 hja _ _ hget hevic_get hnz (hevic_addr ▸ haddr_nz)
              have hne_ip : ip6Of (s.nd.cache.val[j]'hj8).address ≠ ip6Of address :=
                fun e => hne_a (ip6Of_inj e)
              have hcf := inv.cache_fields _ (List.getElem_mem hj8) hnz
              have hdl_eq : cacheDeadline s'.nd (s.nd.cache.val[j]'hj8) =
                  cacheDeadline s.nd (s.nd.cache.val[j]'hj8) := by
                unfold cacheDeadline; rw [hs'_nd]
              have hsince_q : q_base.nd.since (ip6Of (s.nd.cache.val[j]'hj8).address) =
                  q.nd.since (ip6Of (s.nd.cache.val[j]'hj8).address) := by
                simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hne_ip]
              have hsent_q : q_base.nd.sent (ip6Of (s.nd.cache.val[j]'hj8).address) =
                  q.nd.sent (ip6Of (s.nd.cache.val[j]'hj8).address) := by
                simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hne_ip]
              rw [hsince_q, hsent_q, hdl_eq, hs2_keep.now]; exact hcf
          case cacheFailed =>
            have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
            rw [hcs, hc_val]
            exact cacheFailed_set _ _ _ inv.cache_failed (fun h => (h (by simp [LinkEffect.no_neighbour6_eq])).elim)
          case ndCooldown =>
            have cache : s'.nd.cache = c_arr := by rw [hs'_nd]
            have clock : s'.now = s.now := by dsimp only [s']; rw [hs2_eq, hs1_eq]
            rw [cache, hc_val, clock]
            have empty : nd.NO_NEIGHBOUR6.failed = false := by simp [LinkEffect.no_neighbour6_eq]
            exact inv.nd_cooldown.writeWithoutFailure hevic_get
              (fun _ => over _ (List.mem_of_getElem? hevic_get) hevic_addr) (by simp [empty])
              (by simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry])
          case owedNsPerm =>
            exact hns_perm'
          case nsTimesBound =>
            intro a t ht
            rw [hqb_keep.ns_times] at ht
            have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
            have hnu : s'.nd.ns_unheld = noted s.nd.ns_unheld evic := by rw [hs'_nd]
            rcases inv.nsTimes_bound a t ht with ⟨nb, hnb, hnbz, hnba, l, hnl, htl⟩ | ⟨hnc, u, hu, htu⟩
            · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
              have hj8 : j < s.nd.cache.val.length := hj
              by_cases hja : j = at0.val
              · subst hja; rw [hevic_el] at hnl hnba
                subst hnba
                obtain ⟨u', hu', hle'⟩ := lastAsked_noted_own s.nd.ns_unheld hnl
                refine Or.inr ⟨fun nb' hnb' => ?_, u', hnu ▸ hu', by omega⟩
                rw [hcs, hc_val] at hnb'
                exact uncached_of_replaced hevic_get (hevic_addr ▸ haddr_nz) inv.cache_nodup
                  (fun h => by simp [LinkEffect.no_neighbour6_eq] at h) nb' hnb'
              · left
                refine ⟨s.nd.cache.val[j]'hj, ?_, hnbz, hnba, l, hnl, htl⟩
                rw [hcs, hc_val]
                have hmem_s : (s.nd.cache.val.set at0.val nd.NO_NEIGHBOUR6)[j]'(by rw [List.length_set]; exact hj) = s.nd.cache.val[j]'hj :=
                  List.getElem_set_ne (Ne.symm hja) _
                rw [← hmem_s]; exact List.getElem_mem _
            · obtain ⟨u', hu', hle'⟩ := lastAsked_noted_other (hnc evic hevic_mem (hevic_addr ▸ haddr_nz)).symm hu
              refine Or.inr ⟨fun nb' hnb' => ?_, u', hnu ▸ hu', by omega⟩
              rw [hcs, hc_val] at hnb'
              exact uncached_set hnc (fun h => by simp [LinkEffect.no_neighbour6_eq] at h) nb' hnb'
          case nsSourced =>
            rw [hs'_nd]
            dsimp only
            rw [hc_val]
            exact (inv.ns_sourced.entry s.now.val _ _ false).lose _ hevic_mem (hevic_addr ▸ haddr_nz)
              (by simp [_root_.Link.Calls.NdState.setEntry, hevic_addr])
          case nsUnheldLe =>
            rw [hs'_nd, hs2_keep.now]
            exact inv.ns_unheld_le.noted (inv.cache_fields evic hevic_mem (hevic_addr ▸ haddr_nz)).spaced_le
          case cacheSpacedLeSince =>
            intro n hn hnz l hl
            have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
            rw [hcs, hc_val] at hn
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
            by_cases hja : j = at0.val
            · subst hja; rw [List.getElem_set_self] at hnz; simp [LinkEffect.no_neighbour6_eq] at hnz
            · rw [List.getElem_set_ne (Ne.symm hja)] at hnz hl ⊢
              exact inv.cache_spaced_le_since _ (List.getElem_mem (by simpa using hj)) hnz l hl
          case cacheUnsendable =>
            intro n hn hnz hnl
            have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
            rw [hcs, hc_val] at hn
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
            have hj8 : j < s.nd.cache.val.length := by rw [List.length_set] at hj; exact hj
            by_cases hja : j = at0.val
            · subst hja; rw [List.getElem_set_self] at hnz; simp [LinkEffect.no_neighbour6_eq] at hnz
            · rw [List.getElem_set_ne (Ne.symm hja)] at hnz hnl ⊢
              have hne_a : (s.nd.cache.val[j]'hj8).address ≠ address :=
                fun e => inv.cache_nodup j at0.val hj8 hat0_8 hja _ _
                  (List.getElem?_eq_getElem hj8) hevic_get hnz (hevic_addr ▸ haddr_nz) (e.trans hevic_addr.symm)
              have hne_ip : ip6Of (s.nd.cache.val[j]'hj8).address ≠ ip6Of address :=
                fun e => hne_a (ip6Of_inj e)
              have hent : q_base.nd.entered (ip6Of (s.nd.cache.val[j]'hj8).address) =
                  q.nd.entered (ip6Of (s.nd.cache.val[j]'hj8).address) := by
                simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hne_ip]
              rw [hent, hqb_keep.ns_times]
              exact inv.cache_unsendable _ (List.getElem_mem hj8) hnz hnl
          case routersNodup =>
            rw [hs'_nd, hs12_keep.nd_routers]; exact hr_nodup1
          case routersEq =>
            intro a; rw [hs'_nd]; exact hqb_routers a
          case routerPlaces =>
            rw [hs'_nd]; exact hqb_places
          case routersFields =>
            rw [hs'_nd, hs12_keep.nd_routers, hs2_keep.now]; exact hr_f1
          case destsNodup =>
            rw [hs'_nd, hs12_keep.nd_dests]; exact hd_nodup1
          case destsNonmcast =>
            rw [hs'_nd, hs12_keep.nd_dests]; exact hd_nm1
          case destsEq =>
            intro a; rw [hs'_nd]; exact hqb_dests a
          case dueBoundFld =>
            obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
            refine ⟨by rw [hs'_nd, hs2_keep.due]; exact d1,
              by rw [hs'_nd, hs2_keep.due]; exact d2, ?_,
              by rw [hs'_nd, hs12_keep.nd_routers, hs2_keep.due]; exact hr_due1⟩
            intro n hn hnz
            have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
            have hrt : s'.nd.retrans_ms = s.nd.retrans_ms := by rw [hs'_nd]
            rw [hcs, hc_val] at hn
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
            by_cases hja : j = at0.val
            · subst hja; rw [List.getElem_set_self] at hnz; simp [LinkEffect.no_neighbour6_eq] at hnz
            · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
              obtain ⟨ha, hb⟩ := d3 _ (List.getElem_mem (by simpa using hj)) hnz
              refine ⟨by rw [hs2_keep.due]; exact ha, fun hwn => ?_⟩
              rw [hs2_keep.due, nsDueAt_congr (by rw [hs'_nd]) (by rw [hs'_nd]) hrt]
              exact hb hwn))

end LinkLayerNdCore
