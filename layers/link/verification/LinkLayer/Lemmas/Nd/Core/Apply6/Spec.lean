import LinkLayer.Lemmas.Nd.Core.Apply6.NoneBranch
import LinkLayer.Lemmas.Nd.Core.Apply6.SomeUpdate
import LinkLayer.Lemmas.Nd.Core.Apply6.Finish
import LinkLayer.Effect.QueueUp

/-! # Core specification for `discovery.Link.apply6` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqConfirmed_linkLayer

/-- Core spec for `discovery.Link.apply6` when no address resolution failed:
router removal, cache deletion or insertion/update (with optional `.collect` /
`.evict` eviction), optional `.nsUnsendable` when no assigned address exists,
deadline scheduling, and `resolve_owed_na` (with optional `.retargetNa`). -/
theorem apply6_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) (after1 : Option nd.Entry)
    (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (m : Bool) (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m)
    (haddr_nz : address ≠ 0#u128)
    (haddr_nm : address.val / 2 ^ 120 ≠ 0xff)
    (haddr_active : ∀ en, after1 = some en →
      (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) → address ≠ 1#u128)
    (hsol_reach : (actions.solicit = .Multicast → ∃ en, after1 = some en ∧ en.reach = .Incomplete) ∧
      (actions.solicit = .Unicast → ∃ en, after1 = some en ∧ en.reach = .Probe))
    (hinc_sol : ∀ en, after1 = some en → (en.reach = .Incomplete ∨ en.reach = .Probe) →
      (∀ nb ∈ s.nd.cache.val, nb.address = address → nb.failed = true ∨ nb.entry.reach ≠ en.reach) →
      actions.solicit ≠ .Nothing)
    (hnu : actions.queued ≠ .Unreachable)
    (hresolicit_ok : actions.solicit ≠ .Nothing →
      ∀ nb ∈ s.nd.cache.val, nb.address = address → after1.any (fun e => decide (e.reach = nb.entry.reach)) = true →
        nb.want_ns = .Nothing ∧ nb.sent.val < 3)
    (hfresh_keep_routers : ∀ en, after1 = some en →
      (∀ nb ∈ s.nd.cache.val, nb.address ≠ address) → actions.routers = .Keep)
    (hfull_or_refused : ∀ en, after1 = some en →
      (∀ nb ∈ s.nd.cache.val, nb.address ≠ address) →
      (en.reach = .Stale ∨ en.reach = .Reachable) ∨
      ((∃ v, nd.Nd.victim Mem s.nd (apply6ClaimVal s address actions.solicit) = ok v ∧ v.val < 8) ∧
        s.owed_up_len.val < 32))
    (observed : Bool)
    (hquiet : observed = false → ∀ row ∈ s.nd.cache.val, row.address = address →
      row.failed = true → row.deadline.val ≤ s.now.val)
    (resolution : ∀ en, after1 = some en → en.reach = .Incomplete →
      s.resolution_serial ≠ core.num.U64.MAX ∨
        ∃ row ∈ s.nd.cache.val, row.address = address ∧ row.failed = false ∧ row.entry.reach = .Incomplete)
    (hkeep : actions.routers = .Keep := by first | rfl | simp [LinkEffect.no_actions_eq] | simp_all) :
    let q_base := apply6QBase s q address after1 actions confirmed m observed
    ∃ s' es q',
      discovery.Link.apply6 Mem s s.now address after1 actions confirmed = ok s' ∧
      s' = { s with
        resolution_serial := s'.resolution_serial
        nd := { s.nd with
          cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
          generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len
        due := s'.due } ∧
      Apply6Post s address after1 actions s' ∧
      (Machines.Rfc.Runs (fun x => x = q_base) (_root_.Link.Calls.Step c) es q' ∨
        Apply6Refusal c s q address after1 m s' es q') ∧
      (∀ e ∈ es, Apply6SilentEvent c s q address actions.solicit e) ∧
      ((∀ en, after1 = some en → en.reach = .Incomplete → ∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨
        (∃ cl a, e = .evict s.now.val cl a) ∨
        ((∃ act, e = .nsUnsendable s.now.val (ip6Of address) act) ∧ ¬ ∃ a, q.nd.assigned a = true)) ∧
       (∀ e ∈ es.tail, ¬ ∃ cl a, e = .evict s.now.val cl a)) ∧
      StateInv c s' q' := by
  obtain ⟨h12⟩ := apply6_step12 inv address after1 actions confirmed m hm haddr_nz hnu hkeep
  cases after1 with
  | none =>
    obtain ⟨s', es, q', hrun, hshape, hpost, hruns, rfl, hinv'⟩ :=
      apply6_none_branch inv address actions confirmed m hm haddr_nz hsol_reach h12 observed hquiet
    have serialFrame : s'.resolution_serial = s.resolution_serial :=
      by conv_lhs => rw [hshape]
    exact ⟨s', [], q', hrun, by rw [serialFrame]; exact hshape, hpost, Or.inl hruns, by simp, ⟨(fun _ h => by cases h), by simp⟩, hinv'⟩
  | some en =>
    by_cases hfresh : h12.at0 = 8#usize
    · have h08 : h12.at0.val = 8 := by rw [hfresh]; rfl
      have hnot_mem : ∀ nb ∈ s.nd.cache.val, nb.address ≠ address := by
        intro nb hnb; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        exact h12.hat0_ne j (by rw [cache_len_8] at hj; omega) _ (List.getElem?_eq_getElem hj)
      have hkeep_r : actions.routers = .Keep := hfresh_keep_routers en rfl hnot_mem
      have hs2_eq_s : h12.s2 = s := (h12.hs2_no_unr.2 hkeep_r hnu).2
      let claim := apply6ClaimVal h12.s2 address actions.solicit
      have hclaim_run : discovery.Link.claim_of Mem h12.s2 address actions.solicit = ok claim :=
        claim_of_spec h12.s2 address actions.solicit
      obtain ⟨v, victim_post⟩ := victim_spec h12.s2.nd claim
      have hv := victim_post.run
      have hv_le := victim_post.idx_le
      have hv_lt := victim_post.found
      have refusedApply6 (hreach : en.reach = .Stale ∨ en.reach = .Reachable)
          (hrefused : (∀ v', nd.Nd.victim Mem s.nd (apply6ClaimVal s address actions.solicit) = ok v' → ¬ v'.val < 8) ∨
            ¬ s.owed_up_len.val < 32)
          (hcapacity : (q.nd.routers (ip6Of address)).isNone = true ∨
            c.resolutionOwedUp.any (· ≤ q.nd.owedUp.length) = true) :
          let q' : _root_.Link.Calls.State := { q with nd := { q.nd with missedDeadline := m } }
          Apply6Post s address (some en) actions s ∧
            Apply6Refusal c s q address (some en) m s [] q' ∧ StateInv c s q' := by
        intro q'
        have noTarget (hcond : (∃ nb ∈ s.nd.cache.val, nb.address = address) ∨
            ((∃ v', nd.Nd.victim Mem s.nd (apply6ClaimVal s address actions.solicit) = ok v' ∧ v'.val < 8) ∧
              s.owed_up_len.val < 32)) : False := by
          rcases hcond with ⟨nb, hnb, ha⟩ | ⟨⟨v', hv', hv'lt⟩, hup⟩
          · exact hnot_mem nb hnb ha
          · rcases hrefused with hno_v | hno_up
            · exact hno_v v' hv' hv'lt
            · exact hno_up hup
        have hpost_s : Apply6Post s address (some en) actions s := {
          due_le := le_refl _
          owed_unchanged := fun _ _ => ⟨rfl, rfl, rfl⟩
          other_cache_mem := fun _ h _ _ => h
          target_cache_entry := fun nb hnb ha => absurd ha (hnot_mem nb hnb)
          routers_preserved := fun r hr hnz => ⟨r, hr, hnz, rfl⟩
          target_cache_exists := fun _ _ hcond => (noTarget hcond).elim,
          owed_len_le := le_refl _
          routers_kept := fun _ _ => ⟨rfl, rfl, rfl, le_refl _, Or.inl ⟨rfl, rfl⟩⟩
          target_cache_set := fun _ _ hcond => (noTarget hcond).elim,
          target_cache_live := fun nb hnb ha => absurd ha (hnot_mem nb hnb) }
        refine ⟨hpost_s, ⟨hnot_mem, ?_, rfl, rfl, rfl⟩, ?_⟩
        · refine ⟨inv.allowClaimEviction_eq, cache_none_of_absent inv address hnot_mem,
            ⟨readEntry en, rfl, ?_⟩, hcapacity⟩
          rcases hreach with h | h
          · exact Or.inl (by simp [readEntry, readReach, h])
          · exact Or.inr (by simp [readEntry, readReach, h])
        · exact inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
      by_cases hv8 : v.val < 8
      · obtain ⟨before, hbef_get2, _⟩ := hv_lt hv8
        by_cases href : before.address ≠ 0#u128 ∧ before.entry.reach = .Incomplete ∧
            before.failed = false ∧ ¬ h12.s2.owed_up_len.val < 32
        · -- `give_up_place` refused because `owed_up` is full!
          obtain ⟨hbef_nz, hbef_inc, hbef_live, hup_full⟩ := href
          have hup_full_s : ¬ s.owed_up_len.val < 32 := by rwa [hs2_eq_s] at hup_full
          have hreach : en.reach = .Stale ∨ en.reach = .Reachable := by
            rcases hfull_or_refused en rfl hnot_mem with h | ⟨_, hup⟩
            · exact h
            · exact absurd hup hup_full_s
          have hv_ne8 : v ≠ 8#usize := fun e => by rw [e] at hv8; exact absurd hv8 (by decide)
          obtain ⟨before0, hbef0, hbef0v⟩ := LinkStationSend.ok_of_spec
            (Slice.index_usize_spec h12.s2.nd.cache.to_slice v (by simp [Slice.length, Array.val_to_slice]; exact hv8))
          have hbef0_eq : before0 = before := by
            have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hv8 : v.val < h12.s2.nd.cache.val.length)
            rw [hbef_get2] at h; simp only [Array.val_to_slice] at hbef0v; rw [hbef0v]; exact Option.some.inj h.symm
          rw [hbef0_eq] at hbef0
          have hup_nlt : ¬ (h12.s2.owed_up_len < 32#usize) := by scalar_tac
          have hq_ref : Link.queue_up Mem h12.s2 (.Unreachable before.address before.resolution) 32#usize = ok (false, h12.s2) :=
            (LinkEffect.queue_up_effect Mem _ _ _ _ _).mpr (.full (Nat.le_of_not_lt hup_nlt))
          have hgive_ref : discovery.Link.give_up_place Mem h12.s2 before = ok (false, h12.s2) :=
            (LinkEffect.give_up_place_effect Mem h12.s2 before false h12.s2).mpr
              (.resolving hbef_inc hbef_live (up_capacity_spec h12.s2) hq_ref)
          have hrun_s : discovery.Link.apply6 Mem s s.now address (some en) actions confirmed = ok s := by
            have h := LinkEffect.apply6_of_run Mem s s.now address (some en) actions confirmed h12.s2
              (.kept h12.hsettle (.evictRefused hfresh hclaim_run hv hv_ne8 (mem_cache_ref h12.s2.nd.cache)
                hbef0 (same_reach_spec before.entry.reach en.reach)
                ((LinkEffect.apply6Exhausted_eq_false _ _ _).2 (fun incomplete _ => by
                  rcases hreach with stale | reachable
                  · cases incomplete.symm.trans stale
                  · cases incomplete.symm.trans reachable))
                hbef_nz hgive_ref))
            rwa [hs2_eq_s] at h
          have hcapacity : c.resolutionOwedUp.any (· ≤ q.nd.owedUp.length) = true := by
            rw [inv.maxResolutionOwedUp_eq, inv.owed_up_eq]
            simp only [List.length_map, ringElems, List.length_range, Option.any_some, decide_eq_true_eq]
            exact Nat.le_of_not_gt hup_full_s
          obtain ⟨hpost, refusal, finalInv⟩ := refusedApply6 hreach (Or.inr hup_full_s) (Or.inr hcapacity)
          exact ⟨s, [], _, hrun_s, rfl, hpost, Or.inr refusal, by simp, by simp, finalInv⟩
        · -- `v.val < 8` and `give_up_place` succeeds!
          obtain ⟨hpre⟩ := apply6_some_fresh_pre inv address en actions confirmed m observed haddr_nz
            haddr_active hsol_reach hinc_sol h12 hfresh
            (fun incomplete => (resolution en rfl incomplete).resolve_right (by
              rintro ⟨row, member, same, _, _⟩
              exact hnot_mem row member same))
            (fun v' hv' => by rw [hv, ok.injEq] at hv'; subst hv'; exact hv8)
            (fun v' hv' nb hnb hnz hinc hlive => by
              rw [hv, ok.injEq] at hv'; subst hv'
              rw [hbef_get2, Option.some.injEq] at hnb; subst hnb
              by_contra hge
              exact href ⟨hnz, hinc, hlive, hge⟩)
          obtain ⟨s', es, q', hrun, hshape, hpost, hruns, hsil, ⟨hinc_ev, htail⟩, hinv'⟩ :=
            apply6_finish inv address en actions confirmed m observed hm haddr_nz haddr_nm h12 hpre
          exact ⟨s', es, q', hrun, hshape, hpost, Or.inl hruns, hsil,
            ⟨fun en' heq hrc => by cases heq; exact hinc_ev hrc, htail⟩, hinv'⟩
      · -- `v.val = 8`: cache full for this claim!
        have hv_eq8 : v = 8#usize := UScalar.eq_of_val_eq (by have : (8#usize).val = 8 := rfl; omega)
        rw [hv_eq8] at hv
        have hv_s : nd.Nd.victim Mem s.nd (apply6ClaimVal s address actions.solicit) = ok 8#usize := by
          simpa only [hs2_eq_s, claim] using hv
        have hno_v : ∀ v', nd.Nd.victim Mem s.nd (apply6ClaimVal s address actions.solicit) = ok v' → ¬ v'.val < 8 := by
          intro v' hv' hlt; rw [hv_s, ok.injEq] at hv'; subst hv'; exact absurd hlt (by decide)
        have hreach : en.reach = .Stale ∨ en.reach = .Reachable := by
          rcases hfull_or_refused en rfl hnot_mem with h | ⟨⟨v', hv', hv'lt⟩, _⟩
          · exact h
          · exact absurd hv'lt (hno_v v' hv')
        have hrun_s : discovery.Link.apply6 Mem s s.now address (some en) actions confirmed = ok s := by
          have h := LinkEffect.apply6_of_run Mem s s.now address (some en) actions confirmed h12.s2
            (.kept h12.hsettle (.full hfresh hclaim_run hv))
          rwa [hs2_eq_s] at h
        have hnotRouter : (q.nd.routers (ip6Of address)).isNone = true := by
          cases hrouter : q.nd.routers (ip6Of address) with
          | none => rfl
          | some expiry =>
            have hlisted := is_router_iff inv address
            rw [hrouter] at hlisted
            simp only [is_router_spec, ok.injEq, Option.isSome_some] at hlisted
            have routerClaim : claim = .Router := by
              unfold claim apply6ClaimVal
              rw [hs2_eq_s, ite_eq_left hlisted]
            have fullRouter : VictimSpecPost s.nd .Router v := by
              simpa [hs2_eq_s, routerClaim] using victim_post
            exact False.elim (hv8 (victim_router_has_place inv fullRouter))
        obtain ⟨hpost, refusal, finalInv⟩ := refusedApply6 hreach (Or.inl hno_v) (Or.inl hnotRouter)
        exact ⟨s, [], _, hrun_s, rfl, hpost, Or.inr refusal, by simp, by simp, finalInv⟩
    · obtain ⟨hpre⟩ := apply6_some_update_pre inv address en actions confirmed m observed haddr_nz
        haddr_active hsol_reach hinc_sol hresolicit_ok h12 hfresh (resolution en rfl) hquiet
      obtain ⟨s', es, q', hrun, hshape, hpost, hruns, hsil, ⟨hinc_ev, htail⟩, hinv'⟩ :=
        apply6_finish inv address en actions confirmed m observed hm haddr_nz haddr_nm h12 hpre
      exact ⟨s', es, q', hrun, hshape, hpost, Or.inl hruns, hsil,
        ⟨fun en' heq hrc => by cases heq; exact hinc_ev hrc, htail⟩, hinv'⟩


end LinkLayerNdCore
