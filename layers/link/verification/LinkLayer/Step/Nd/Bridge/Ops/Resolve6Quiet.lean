import LinkLayer.Effect.Prepare
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Request
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Bridge.Base.CleanAt
import LinkLayer.Lemmas.Nd.Bridge.Results
import LinkLayer.Lemmas.Nd.Bridge.Base.LiveRow
import LinkLayer.Lemmas.Nd.Bridge.Base.NdRecvDeps
import LinkLayer.Lemmas.Nd.Bridge.Base.Quiescent
import LinkLayer.Lemmas.Nd.Bridge.Ops.Apply6
import LinkLayer.Lemmas.Nd.Bridge.Ops.PruneOwed
import LinkLayer.Lemmas.Nd.Bridge.Ops.Request
import LinkLayer.Lemmas.Nd.Bridge.Ops.Timers
import LinkLayer.Lemmas.Nd.Core.Apply6
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Lemmas.Nd.Recv.Deps
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Lemmas.Nd.Wire.Header
import LinkLayer.Lemmas.StationSend
import LinkLayer.Effect.Nd.NoActions
import LinkLayer.Effect.Nd.NudStep

/-! # ND Bridge: a quiet Neighbor Cache with a reachable row

`timers_preserves_cache_of_quiet_nonactive` and `reachable_quiet_wake_and_prepare`,
used by `resolve6_top_spec`.
-/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp LinkLayerNdWire LinkLayerNdCore
open LinkLayerNdRecv LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerNdBridge

theorem timers_preserves_cache_of_quiet_nonactive {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (htim : discovery.Link.timers Mem s s.now = ok s')
    (hq : ∀ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 →
      nb.failed = false ∧ nb.want_ns = .Nothing ∧ LiveRowQuiet s nb) :
    s'.nd.cache = s.nd.cache ∧ s'.nd.reachable_ms = s.nd.reachable_ms ∧
      s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.now = s.now ∧ s.owed_up_len.val ≤ s'.owed_up_len.val := by
  obtain ⟨s0, _, q0, lp0⟩ := timers_loop0_quiescent s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp)
  have hl0 := lp0.run
  have hs0_eq := lp0.frame
  have inv0 := lp0.inv
  have hs0_now : s0.now = s.now := by rw [hs0_eq]
  have hs0_cache : s0.nd.cache = s.nd.cache := by rw [hs0_eq]
  have hs0_rch : s0.nd.reachable_ms = s.nd.reachable_ms := by rw [hs0_eq]
  have hs0_ret : s0.nd.retrans_ms = s.nd.retrans_ms := by rw [hs0_eq]
  have hs0_up : s.owed_up_len.val ≤ s0.owed_up_len.val := lp0.owed_up_len_le
  obtain ⟨s2, lp1⟩ := timers_loop1_quiescent_pure 8 s0 (cachePure_of_stateInv inv0) 0#usize (by decide) rfl
  have hs2_eq_s0 : s2 = s0 := lp1.noop (fun j _ _ nb hnb hnz => by
    have hnb_s : nb ∈ s.nd.cache.val := hs0_cache ▸ List.mem_of_getElem? hnb
    obtain ⟨hnf, hwn, hlr⟩ := hq nb hnb_s hnz
    refine ⟨fun _ _ => liveRowQuiet_mono hlr hs0_now hs0_ret hs0_rch hs0_up,
      fun hf => absurd hf (by rw [hnf]; decide), fun _ => hwn⟩)
  have hlp1 := hs2_eq_s0 ▸ lp1.run
  obtain ⟨n3, lp2⟩ := timers_loop2_pure 2 s0 s0.now 0#usize (by decide) rfl
    inv0.owed_up_start_lt inv0.owed_up_len_le (inv0.upward_notices_le.trans (by decide)) inv0.router_next.2
  have htim_u := htim
  unfold discovery.Link.timers at htim_u
  rw [hl0, Std.bind_ok] at htim_u
  simp only [uncurry_apply_pair, ← hs0_now, hlp1, Std.bind_ok, lp2.run, timerLinkFields] at htim_u
  obtain ⟨_, -, htim_u⟩ := result_bind_eq_ok htim_u
  obtain ⟨_, -, htim_u⟩ := result_bind_eq_ok htim_u
  obtain ⟨sol3, -, htim_u⟩ := result_bind_eq_ok htim_u
  obtain ⟨d', -, htim_u⟩ := result_bind_eq_ok htim_u
  rw [ok.injEq] at htim_u; subst htim_u
  exact ⟨lp2.cache_eq.trans hs0_cache, lp2.reachable_ms_eq.trans hs0_rch, lp2.retrans_ms_eq.trans hs0_ret, lp2.now_eq.trans hs0_now, hs0_up.trans lp2.len_ge⟩

theorem reachable_quiet_wake_and_prepare {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hq : ∀ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 →
      nb.failed = false ∧ nb.want_ns = .Nothing ∧ LiveRowQuiet s nb)
    (hreach : ∃ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 ∧ nb.failed = false ∧ nb.entry.reach = .Reachable) :
    Machines.Calls.Busy linkTakes s s.now ∧
    ∀ s'', linkLayer.prepare s s.now = ok (none, s'') →
      ∃ w, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max := by
  have hwake_of_reach : ∀ {t : ArrayLink} {qt : _root_.Link.Calls.State}, StateInv c t qt →
      (∃ nb ∈ t.nd.cache.val, nb.address ≠ 0#u128 ∧ nb.failed = false ∧ nb.entry.reach = .Reachable) →
      ∃ w : U64, linkLayer.wake t = ok w ∧ w.val ≠ U64.max := by
    intro t qt inv_t ⟨nb, hnb, hnz, hnf, hrc⟩
    have hdb := (inv_t.due_bound.2.2.1 nb hnb hnz).1
    have hdl := (inv_t.cache_fields nb hnb hnz).deadline_eq hnf
    have hwn : nb.want_ns = .Nothing := by
      by_contra hne
      rcases ((inv_t.cache_fields nb hnb hnz).want_ns_sent hne).2 with h | h <;> rw [hrc] at h <;> cases h
    have hdue_lt : t.due.val < U64.max := by
      rw [hdl] at hdb; unfold cacheDeadline at hdb
      simp only [hrc] at hdb; unfold activeAt at hdb; have := u64_max_nat; omega
    apply LinkEffect.wake_ne_max_of_plain Mem t
    unfold LinkEffect.plainWake
    by_cases hnow : ((t.owed_len > 0#usize) || (t.owed_up_len > 0#usize)) = true
    · simp only [hnow, ↓reduceIte]; have h0 : (0#u64).val = 0 := rfl; have := u64_max_nat; omega
    · simp only [hnow, Bool.false_eq_true, ↓reduceIte]
      split_ifs with ha
      · have : t.arp_due.val < t.due.val := ha; omega
      · omega
  refine ⟨Or.inl (hwake_of_reach inv hreach), fun s'' hprep => ?_⟩
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s s.now = ok (none, s'') at hprep
  have run := (LinkEffect.prepare_effect Mem s s.now none s'').mp hprep
  have hng : ¬ (callNow s.now > s.now) := not_callNow_gt (Nat.min_le_left _ _)
  have hadv : fictionet_layer_link.Link.advance Mem s s.now = ok s := by
    rw [advance_spec]; simp only [hng, ↓reduceIte]
  obtain ⟨s2, q2, hs2_exec, hs2_now, inv2, hs2_c, hs2_r, hs2_ret, hs2_up⟩ : ∃ s2 q2,
      LinkEffect.PrepareTimers Mem s s2 ∧ s2.now = s.now ∧ StateInv c s2 q2 ∧
      s2.nd.cache = s.nd.cache ∧ s2.nd.reachable_ms = s.nd.reachable_ms ∧
      s2.nd.retrans_ms = s.nd.retrans_ms ∧ s.owed_up_len.val ≤ s2.owed_up_len.val := by
    by_cases hdue : s.due ≤ s.now
    · obtain ⟨s2, _, q2, tp⟩ := LinkLayerNdCore.timers_spec inv hdue
      obtain ⟨cache, reachable, retrans, _, upLen⟩ := timers_preserves_cache_of_quiet_nonactive inv tp.run hq
      exact ⟨s2, q2, .due hdue tp.run, tp.now_eq, tp.inv, cache, reachable, retrans, upLen⟩
    · exact ⟨s, q, .early hdue, rfl, inv, rfl, rfl, rfl, le_refl _⟩
  have hq2 : ∀ nb ∈ s2.nd.cache.val, nb.address ≠ 0#u128 →
      nb.failed = false ∧ nb.want_ns = .Nothing ∧ LiveRowQuiet s2 nb := by
    intro nb hnb hnz
    obtain ⟨hnf, hwn, hlr⟩ := hq nb (hs2_c ▸ hnb) hnz
    exact ⟨hnf, hwn, liveRowQuiet_mono hlr hs2_now hs2_ret hs2_r hs2_up⟩
  obtain ⟨s3, q3, hs3_exec, hs3_now, inv3, hs3_c⟩ : ∃ s3 q3,
      LinkEffect.PreparePrune Mem s2 s.now s3 ∧ s3.now = s.now ∧ StateInv c s3 q3 ∧
      s3.nd.cache = s.nd.cache := by
    by_cases hpos : s2.owed_len > 0#usize
    · obtain ⟨s3, _, q3, pp⟩ := LinkLayerNdCore.prune_owed_spec inv2
      have hpr := pp.run
      have hs3_c2 : s3.nd.cache = s2.nd.cache := by
        rw [LinkEffect.prune_owed_eq] at hpr
        obtain ⟨sa, qa, hsa_run, inv_a, hsa_now, hsa_c⟩ : ∃ sa qa,
            (if s2.now ≥ s2.due then discovery.Link.timers Mem s2 s2.now else ok s2) = ok sa ∧
            StateInv c sa qa ∧ sa.now = s2.now ∧ sa.nd.cache = s2.nd.cache := by
          by_cases hd2 : s2.due ≤ s2.now
          · obtain ⟨sa, _, qa, tp⟩ := LinkLayerNdCore.timers_spec inv2 hd2
            exact ⟨sa, qa, by rw [ite_eq_left hd2]; exact tp.run, tp.inv, tp.now_eq,
              (timers_preserves_cache_of_quiet_nonactive inv2 tp.run hq2).1⟩
          · exact ⟨s2, q2, by rw [ite_eq_right hd2], inv2, rfl, rfl⟩
        rw [hsa_run, Std.bind_ok] at hpr
        obtain ⟨sb, _, qb, ep⟩ := LinkLayerNdCore.expire_anycast_owed_spec inv_a
        rw [← hsa_now, ep.run, ok.injEq] at hpr
        rw [← hpr, ep.frame, hsa_c]
      exact ⟨s3, q3, .owed hpos (by rw [← hs2_now]; exact hpr), pp.now_eq.trans hs2_now, pp.inv, hs3_c2.trans hs2_c⟩
    · exact ⟨s2, q2, .empty hpos, hs2_now, inv2, hs2_c⟩
  have settle : LinkEffect.PrepareSettle Mem s s.now s s2 s3 :=
    { advance := hadv, timers := hs2_exec, prune := hs3_exec }
  by_cases hheld : LinkEffect.deferredAt s3.deferred s3.now = true
  · obtain ⟨-, held⟩ := run.held_of settle hheld
    rcases held.eq_or_due with rfl | ⟨_, d, _, _, _, _, hd, rfl⟩
    · exact hwake_of_reach inv3 (hs3_c ▸ hreach)
    · obtain ⟨d', hd', hdb, -⟩ := LinkLayerNdCore.next_due_spec s3 inv3.own_len_le
      rw [hd, ok.injEq] at hd'; subst hd'
      exact hwake_of_reach (inv3.with_due hdb) (hs3_c ▸ hreach)
  have hdef : LinkEffect.deferredAt s3.deferred s3.now = false := by simpa using hheld
  have hreq_eq : s3.owed_len = 0#usize := run.owed_len_of_none settle hdef
  have hfinish : ∀ (sa : ArrayLink) (qa : _root_.Link.Calls.State),
      StateInv c sa qa → sa.nd.cache = s.nd.cache →
      LinkEffect.PrepareArp Mem s.now sa none s'' →
      ∃ w, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max := by
    intro sa qa inv_a hsa_c harp
    cases harp with
    | quiet _ => exact hwake_of_reach inv_a (hsa_c ▸ hreach)
    | request _ hreq =>
      obtain ⟨o_r, sb, _, qb, rhp⟩ := LinkLayerArp.request_header_spec_with_nd inv_a
      rw [rhp.run, ok.injEq, Prod.mk.injEq] at hreq
      obtain ⟨_, rfl⟩ := hreq
      have hsb_c : sb.nd.cache = s.nd.cache := by rw [rhp.frame, hsa_c]
      exact hwake_of_reach rhp.inv (hsb_c ▸ hreach)
  by_cases hdue3 : s.now ≥ s3.due
  · obtain ⟨len, _, _, _, _, ndp⟩ := LinkLayerNdWire.nd_ready_len_spec s3 s.now inv3.own_len_le
    by_cases hpos : len > 0#usize
    · cases (run.nd_of settle hdef hreq_eq hdue3 ndp.len_run hpos).1
    · obtain ⟨d4, hd4, hd4_b, -⟩ := LinkLayerNdCore.next_due_spec s3 inv3.own_len_le
      exact hfinish { s3 with due := d4 } q3 (inv3.with_due hd4_b) hs3_c
        (run.due_of settle hdef hreq_eq hdue3 ndp.len_run hpos hd4)
  · exact hfinish s3 q3 inv3 hs3_c (run.idle_of settle hdef hreq_eq hdue3)

end LinkLayerNdBridge
