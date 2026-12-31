import LinkLayer.Lemmas.Nd.Core.Apply6.ForgetRow

/-! # `apply6` with no entry to write: the row stays -/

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

/-- After the first steps of `apply6`, nothing more is done for an address the cache does not hold or holds as failed. -/
theorem apply6_keep_row {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (m : Bool) (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m) (haddr_nz : address ≠ 0#u128)
    (hsol_none : actions.solicit = .Nothing) (h12 : Apply6Step12 c s q address none actions confirmed m) (observed : Bool)
    (idle : ∀ row ∈ s.nd.cache.val, row.address = address → row.failed = true) :
    WithoutEntry c s q address actions confirmed m observed h12.s2 := by
  let q_base := apply6QBase s q address none actions confirmed m observed
  obtain ⟨s1, s2, hs1_eq, hs2_eq, hs12_step, hr_nodup1, hr_eq1, hr_f1, hr_due1, hd_nodup1, hd_nm1, hd_eq1,
    hs2_ost, hs2_olen, hs2_arp, hs2_ust, hs2_ulen, hs2_upeq, hs2_nd, hs2_dnf, hs2_keep, hs2_no_unr, hs12_keep,
    at0, hat0, hat0_le, hat0_lt, hat0_ne, hqb_keep, hqb_routers, hqb_dests, _, hqb_places, hs2_places⟩ := h12
  change WithoutEntry c s q address actions confirmed m observed s2
  have hs2_nd_eq : s2.nd = { s.nd with routers := s2.nd.routers, dests := s2.nd.dests, generation := s2.nd.generation } := by
    rw [hs2_eq, hs1_eq]
  have hact_sol_nil : ((readActions actions).filter fun x => x == .multicastNs || x == .unicastNs) = [] := by
    rw [readActions_filter_solicit, hsol_none]; rfl
  have hnone_q : q.nd.cache (ip6Of address) = none := by
    by_cases held : ∃ row ∈ s.nd.cache.val, row.address = address
    · obtain ⟨row, member, rfl⟩ := held
      rw [cache_of_mem inv member haddr_nz, idle row member rfl]; rfl
    · exact cache_none_of_absent inv address fun row member same => held ⟨row, member, same⟩
  have hqb_cache : q_base.nd.cache = q.nd.cache := by
    funext a; dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
    split_ifs with ha
    · subst ha; exact hnone_q.symm
    · rfl
  have hqb_since : q_base.nd.since = q.nd.since := by
    funext a; simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hnone_q, hsol_none]
  have hqb_entered : q_base.nd.entered = q.nd.entered := by
    funext a; simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hnone_q]
  have hqb_sent : q_base.nd.sent = q.nd.sent := by
    funext a; simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hnone_q]
  have hqb_lost : q_base.nd.lost = q.nd.lost := by
    funext a; simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hnone_q]
  have hqb_ns : q_base.nd.owedNs = q.nd.owedNs := by
    simp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hact_sol_nil, List.map_nil, List.append_nil]
    rw [List.filter_eq_self]
    intro p hp
    have hmem := inv.owedNs_perm.subset hp
    obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp hmem
    by_cases hz : nb.address = 0#u128
    · simp [hz] at hfp
    have other : nb.address ≠ address := fun same => by
      simp [hz, (inv.cache_failed nb hnb hz (idle nb hnb same)).2.1, readSolicit] at hfp
    obtain ⟨_, _, rfl⟩ : ∃ act, readSolicit nb.want_ns = some act ∧ (ip6Of nb.address, act) = p := by
      simpa [hz] using hfp
    simpa using fun same => other (ip6Of_inj same)
  have hqb_failed : q_base.nd.failedUntil = q.nd.failedUntil := by
    simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
  refine ⟨by rw [hs2_eq, hs1_eq], ?_, ?_⟩
  · refine ⟨by rw [hs2_keep.due], fun hnu _ => hs2_no_unr.1 hnu,
      fun nb' hnb' _ _ => by rw [hs2_keep.nd_cache] at hnb'; exact hnb', ?_, ?_, (fun _ h _ => by cases h),
      hs2_olen.2,
      (fun hr hq => by
        obtain ⟨hs1_id, hs2_id⟩ := hs2_no_unr.2 hr hq
        rw [hs2_id]; exact ⟨rfl, rfl, rfl, le_refl _, Or.inl ⟨rfl, rfl⟩⟩),
      (fun _ h _ => by cases h),
      nofun⟩
    · intro nb' hnb' hna live
      rw [hs2_keep.nd_cache] at hnb'
      rw [idle nb' hnb' hna] at live; cases live
    · intro r hr hrz
      rw [hs12_keep.nd_routers] at hr
      exact routers_mem_of_find?_eq inv (routers_len_2 s1.nd) hr_nodup1 address actions hr_eq1 r hr hrz
  have hinv_m := inv.with_missedDeadline m (by intro h; unfold _root_.Link.Calls.missedAt at hm; exact hm.mpr (Or.inl h))
  obtain ⟨dr, lv, hp, hd, hl⟩ := hs2_nd
  change StateInv c s2 q_base
  exact
    (LinkStateFrame.inv_frame hinv_m [.owed, .owedStart, .owedLen, .owedUp, .owedUpLen, .ndRouters, .ndGeneration, .ndDests] [.ndRouters, .ndRouterPlaces, .ndDest, .ndOwedNa, .ndOwedUp]
      (by frame_same using hs2_keep)
      (by
        frame_same [hqb_keep.arp, hqb_keep.addrs4, hqb_keep.missed_deadline, hqb_cache, hqb_keep.own, hqb_keep.dups, hqb_keep.started, hqb_keep.dad_times, hqb_failed, hqb_since, hqb_entered, hqb_sent, hqb_lost, hqb_ns, hqb_keep.ns_times, hqb_keep.retrans_changed_at, hqb_keep.vars, hqb_keep.enabled, hqb_keep.rs, hqb_keep.ras])
      (by
        state_frame_rest
        case noticePlaces => exact inv.notice_places.same hs2_places hs2_keep.upward_notices
        case owedUpStartLt => exact hs2_ust
        case owedStartLt =>
          exact hs2_ost
        case owedLenLe =>
          exact hs2_olen.1
        case owedArpRel =>
          rw [hqb_keep.arp, hs2_keep.address]; exact hs2_arp
        case deferredNowFresh =>
          exact hs2_dnf
        case owedNdRel =>
          exact ⟨dr, lv, hp, fun x hx => ⟨by unfold _root_.Link.Calls.NdState.assigned; rw [hqb_keep.own]; exact (hd x hx).1,
          Or.inl (by rw [hqb_keep.missed_deadline]; exact (hd x hx).2)⟩, by
              rw [hs2_keep.address]
              have hqb_arp : q_base.arp = q.arp := hqb_keep.arp
              have hqb_own : q_base.nd.own = q.nd.own := hqb_keep.own
              exact hl.imp fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned, hqb_arp, hqb_own, hqb_cache] using h⟩
        case nbTold =>
          rw [hs2_keep.neighbours]
          exact inv.nb_told.of_failures4 (failures4_act ..)
        case owedUpLenLe =>
          exact hs2_ulen
        case owedUpEq =>
          exact hs2_upeq
        case routersNodup =>
          rw [hs12_keep.nd_routers]; exact hr_nodup1
        case routersEq =>
          exact hqb_routers
        case routerPlaces =>
          exact hqb_places
        case routersFields =>
          rw [hs12_keep.nd_routers, hs2_keep.now]; exact hr_f1
        case destsNodup =>
          rw [hs12_keep.nd_dests]; exact hd_nodup1
        case destsNonmcast =>
          rw [hs12_keep.nd_dests]; exact hd_nm1
        case destsEq =>
          exact hqb_dests
        case dueBoundFld =>
          obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
          exact ⟨by rw [hs2_nd_eq, hs2_keep.due]; exact d1,
            by rw [hs2_nd_eq, hs2_keep.due]; exact d2,
            by rw [hs2_nd_eq, hs2_keep.due]; exact d3,
            by rw [hs12_keep.nd_routers, hs2_keep.due]; exact hr_due1⟩))

end LinkLayerNdCore
