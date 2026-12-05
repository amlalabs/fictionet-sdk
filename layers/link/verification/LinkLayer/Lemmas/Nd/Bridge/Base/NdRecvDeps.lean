import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Bridge.Base.Apply6
import LinkLayer.Lemmas.Nd.Bridge.Base.CleanAt
import LinkLayer.Lemmas.Nd.Bridge.Base.LiveRow
import LinkLayer.Lemmas.Nd.Bridge.Base.Quiescent
import LinkLayer.Lemmas.Nd.Core.ExpireAnycastOwed
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Lemmas.Nd.Recv.Deps
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls
import LinkLayer.Lemmas.Nd.Bridge.Base.TimersQuiet

/-! # ND Bridge: Instantiating `LinkLayerNdRecv.NdRecvDeps` and `LinkLayerTop.TopDeps`

This file: `resolve6_ndRecv`, `ndRecvDeps`. -/
open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp LinkLayerNdWire LinkLayerNdCore
open LinkLayerNdRecv LinkLayerProgress

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdBridge

attribute [local instance] LinkLayerNdBridge.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdBridge.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdBridge.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdBridge.instDecidableEqReach_linkLayer

/-- `NdRecvDeps.resolve6_spec` bridge: when `TimersQuiescent s`, `∃ a, q.nd.assigned a = true`,
and `(q.nd.cache (ip6Of addr)).all (·.reach == .incomplete) = true`, `resolve6` only modifies
`cache`, `ns_unheld`, `solicit_at`, and `due`, emits only `.collect` / `.resolve`, and preserves
`(q'.nd.cache (ip6Of addr)).all (·.reach == .incomplete) = true`. -/
private theorem resolve6_ndRecv {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hq : TimersQuiescent s) (hass : ∃ a, q.nd.assigned a = true)
    (addr : U128)
    (hall_inc : (q.nd.cache (ip6Of addr)).all (·.reach == .incomplete) = true) :
    ∃ s' es q',
      discovery.Link.resolve6 Mem s s.now addr = ok s' ∧
      s' = { s with
        nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld, solicit_at := s'.nd.solicit_at }
        due := s'.due } ∧
      (s'.nd.solicit_at = s.nd.solicit_at ∨ s'.nd.solicit_at = core.num.U64.MAX) ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨ e = .resolve s.now.val (ip6Of addr)) ∧
      (q'.nd.cache (ip6Of addr)).all (·.reach == .incomplete) = true ∧
      StateInv c s' q' := by
  have hmcast := (is_multicast_spec addr).1
  by_cases hskip : addr = 0#u128 ∨ addr = 1#u128 ∨ addr.val / 2 ^ 120 = 0xff
  · have hcond : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = true := by
      rcases hskip with h | h | h
      · simp only [h, decide_true, Bool.true_or]
      · simp only [h, decide_true, Bool.or_true, Bool.true_or]
      · simp only [h, decide_true, Bool.or_true]
    refine ⟨s, [], q, ?_, by cases s with | mk _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ => cases nd0; rfl,
      Or.inl rfl, .nil rfl, by simp, hall_inc, inv⟩
    unfold discovery.Link.resolve6; rw [hmcast, Std.bind_ok, ite_eq_left hcond]
  · push Not at hskip
    obtain ⟨haddr_nz, haddr_ne1, haddr_nm⟩ := hskip
    have hcond_f : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = false := by
      simp only [decide_eq_false haddr_nz, decide_eq_false haddr_ne1, decide_eq_false haddr_nm, Bool.or_false]
    have hasrc_nz : nd.Nd.assigned_source Mem s.nd ≠ ok 0#u128 := by
      obtain ⟨asrc, hasrc, hnz⟩ := assigned_source_ne_zero_of_assigned inv hass
      rw [hasrc]; intro h; rw [ok.injEq] at h; exact hnz h
    -- Phase 1: `if s.now ≥ s.due then timers else ok s` only changes `cache`, `ns_unheld`, `solicit_at`, and `due`, with ZERO RFC steps!
    have hphase1 : ∃ s1 : ArrayLink,
        (if s.now ≥ s.due then discovery.Link.timers Mem s s.now else ok s) = ok s1 ∧
        s1 = { s with nd := { s.nd with cache := s1.nd.cache, ns_unheld := s1.nd.ns_unheld, solicit_at := s1.nd.solicit_at }, due := s1.due } ∧
        (s1.nd.solicit_at = s.nd.solicit_at ∨ s1.nd.solicit_at = core.num.U64.MAX) ∧
        StateInv c s1 q := by
      by_cases hdue : s.due ≤ s.now
      · obtain ⟨s1, _, _, timers_quiescent_full_post⟩ :=
          timers_quiescent_full inv hdue
        have htim := timers_quiescent_full_post.run
        have hrs1 := timers_quiescent_full_post.preserved
        have hquiet1 := timers_quiescent_full_post.quiet
        obtain ⟨hs1_eq, inv1_q⟩ := hquiet1 (timersQuiescentFull_of_timersQuiescent hq) (fun h => absurd h hasrc_nz)
        exact ⟨s1, by rw [ite_eq_left hdue]; exact htim, hs1_eq, hrs1.solicit_at, inv1_q⟩
      · exact ⟨s, by rw [ite_eq_right hdue],
          by cases s with | mk _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ => cases nd0; rfl, Or.inl rfl, inv⟩
    obtain ⟨s1, hs1_exec, hs1_eq, hsol1, inv1⟩ := hphase1
    have hs1_now : s1.now = s.now := by rw [hs1_eq]
    obtain ⟨s', es, q', resolve6_now_post⟩ :=
      LinkLayerNdCore.resolve6_now_spec inv1 addr
    have hrn := resolve6_now_post.run
    have hruns := resolve6_now_post.runs
    have hall_none := resolve6_now_post.cache_incomplete
    have hf2 := resolve6_now_post.fields_kept
    have inv' := resolve6_now_post.inv
    have hs'_eq_s1 := hf2.2.2.2.2.2.2.2.2.2.2.1
    have hes_kind := hf2.2.2.2.2.2.2.2.2.2.2.2 hass
    have hs'_eq : s' = { s with
        nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld, solicit_at := s'.nd.solicit_at }
        due := s'.due } := by
      rw [hs'_eq_s1, hs1_eq]
    have hsol' : s'.nd.solicit_at = s.nd.solicit_at ∨ s'.nd.solicit_at = core.num.U64.MAX := by
      have : s'.nd.solicit_at = s1.nd.solicit_at := by rw [hs'_eq_s1]
      rw [this]; exact hsol1
    have hall_inc' : (q'.nd.cache (ip6Of addr)).all (·.reach == .incomplete) = true := by
      cases hc : q.nd.cache (ip6Of addr) with
      | none => exact hall_none hc
      | some en =>
        have hinc : en.reach = .incomplete := by simpa [hc] using hall_inc
        have hstep_pres : ∀ (qa qb : _root_.Link.Calls.State) (xs : List _root_.Link.Calls.Ev),
            Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) xs qb →
            (∀ e ∈ xs, (∃ a, e = .collect s1.now.val a) ∨ e = .resolve s1.now.val (ip6Of addr)) →
            (qa.nd.cache (ip6Of addr)).all (·.reach == .incomplete) = true →
            (qb.nd.cache (ip6Of addr)).all (·.reach == .incomplete) = true := by
          intro qa qb xs hr hks hpre
          induction hr with
          | nil h => subst h; exact hpre
          | snoc _ hst ih =>
            have hmid := ih (fun e he => hks e (List.mem_append_left _ he))
            rcases hks _ (List.mem_append_right _ (List.mem_singleton_self _)) with ⟨a, rfl⟩ | rfl
            · replace hst := LinkStep.collect_iff.mp hst; obtain ⟨_, _, hst⟩ := hst; obtain rfl := hst.next
              by_cases ha : ip6Of addr = a
              · simp [_root_.Link.Calls.NdState.setEntry, ha]
              · simpa [_root_.Link.Calls.NdState.setEntry, ha] using hmid
            · replace hst := LinkStep.resolve_iff.mp hst; obtain ⟨_, hst⟩ := hst; have hca := hst.uncached; obtain rfl := hst.next
              simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
                _root_.Link.Nd.Host.nudStep, hca]
        exact hstep_pres q q' es hruns hes_kind hall_inc
    refine ⟨s', es, q', ?_, hs'_eq, hsol', hruns, by simpa [hs1_now] using hes_kind, hall_inc', inv'⟩
    unfold discovery.Link.resolve6
    rw [hmcast, Std.bind_ok]
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
    rw [hs1_exec, Std.bind_ok, ← hs1_now]
    exact hrn

/-- Complete instantiation of all fields of `LinkLayerNdRecv.NdRecvDeps`. -/
theorem ndRecvDeps (c : _root_.Link.Calls.Config) : LinkLayerNdRecv.NdRecvDeps c where
  owned_spec := LinkLayerNdCore.owned_spec
  own_place_spec := LinkLayerNdCore.own_place_spec
  listens_spec := LinkLayerNdCore.listens_spec
  entry_spec := LinkLayerNdCore.entry_spec
  resolved_spec := fun n addr => by
    obtain ⟨r, hr, hrv⟩ := LinkLayerNdCore.resolved_spec n addr
    refine ⟨r, hr, ?_⟩
    rw [hrv]
    cases n.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr)) with
    | none => rfl
    | some nb =>
      simp only [Option.bind_some]
      cases nb.failed with
      | true => rfl
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; cases nb.entry.reach <;> rfl
  set_dest_pure := LinkLayerNdCore.set_dest_pure
  owe_up_spec := LinkLayerNdCore.owe_up_spec
  owe_up_any_spec := LinkLayerNdCore.owe_up_any_spec
  drop_oldest_unresolved_spec := LinkLayerNdRecv.drop_oldest_unresolved_dep
  next_due_spec := LinkLayerNdCore.next_due_spec
  found_duplicate_spec := LinkLayerNdCore.found_duplicate_spec
  refresh_deadlines_spec := LinkLayerNdCore.refresh_deadlines_spec
  router_lifetime_spec := LinkLayerNdCore.router_lifetime_spec
  group_link_spec := LinkLayerNdWire.group_link_spec
  owe_nd_na_writable := owe_nd_na_writable_bridge
  apply6_spec := apply6_ndRecv
  resolve6_spec := resolve6_ndRecv
  timers_spec := fun inv hdue_le => by
    obtain ⟨s', es, q', timers_quiescent_full_post⟩ :=
      timers_quiescent_full inv hdue_le
    have htim := timers_quiescent_full_post.run
    have hruns := timers_quiescent_full_post.runs
    have hsil := timers_quiescent_full_post.silent
    have hnow' := timers_quiescent_full_post.now_eq
    have hrs := timers_quiescent_full_post.preserved
    have inv' := timers_quiescent_full_post.inv
    have hq' := timers_quiescent_full_post.quiescent
    exact ⟨s', es, q', htim, hnow', hrs.solicitations, hrs.enabled_at, hrs.rs_delay, hrs.last_rs, hrs.solicit_at,
      hruns, hsil, fun hnm hnod => runs_silent_preserves_not_overdue hruns hsil hnm hnod (owedNsMatched_of_stateInv inv), inv', hq'⟩
  expire_anycast_owed_spec := fun {s q} inv => by
    obtain ⟨s', es, q', expire_anycast_owed_post⟩ :=
      LinkLayerNdCore.expire_anycast_owed_spec inv
    have hexp := expire_anycast_owed_post.run
    have hruns := expire_anycast_owed_post.runs
    have hsil := expire_anycast_owed_post.silent
    have hs'_eq := expire_anycast_owed_post.frame
    have hs'_len := expire_anycast_owed_post.owed_len_le
    have hnoexp := expire_anycast_owed_post.anycast_fresh
    have hcl := expire_anycast_owed_post.deadline_clean
    have inv' := expire_anycast_owed_post.inv
    have hq_fields : q'.nd.own = q.nd.own ∧ q'.nd.cache = q.nd.cache ∧ q'.nd.routers = q.nd.routers ∧
        q'.nd.dest = q.nd.dest ∧ q'.nd.vars = q.nd.vars ∧ q'.nd.ipv6Disabled = q.nd.ipv6Disabled := by
      have hs'_nd : s'.nd = s.nd := by rw [hs'_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, by rw [inv'.ipv6_enabled, inv.ipv6_enabled]⟩
      · rw [inv'.own_eq, inv.own_eq, hs'_nd]
      · funext a; rw [inv'.cache_eq, inv.cache_eq, hs'_nd]
      · funext a; rw [inv'.routers_eq, inv.routers_eq, hs'_nd]
      · funext a; rw [inv'.dests_eq, inv.dests_eq, hs'_nd]
      · rw [inv'.vars_eq, inv.vars_eq, hs'_nd]
    have hnoexp' : NoExpiredAnycast s' := by
      intro out hout t0 ht0
      have hs'_now : s'.now = s.now := by rw [hs'_eq]
      rw [hs'_now]; exact hnoexp out hout t0 ht0
    exact ⟨s', es, q', hexp, hs'_eq, hs'_len, hruns, hsil,
      hq_fields.1, hq_fields.2.1, hq_fields.2.2.1, hq_fields.2.2.2.1, hq_fields.2.2.2.2.1, hq_fields.2.2.2.2.2,
      fun hnm hnod => let ⟨h1, h2, _⟩ := hcl hnm hnod; ⟨h1, h2⟩, inv', hnoexp'⟩

end LinkLayerNdBridge
