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

/-! # ND Bridge: Instantiating `LinkLayerNdRecv.NdRecvDeps` and `LinkLayerTop.TopDeps`

This file: `resolve6_top_spec`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp LinkLayerNdWire LinkLayerNdCore
open LinkLayerNdRecv LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerNdBridge

private theorem timers_loop0_assigned_of_assigned_or_ready {c : _root_.Link.Calls.Config} :
    ∀ (m : Nat) {s s' : ArrayLink} {q : _root_.Link.Calls.State}, StateInv c s q →
      ∀ (at' : Usize), at'.val ≤ s.nd.own_len.val → s.nd.own_len.val - at'.val = m →
      discovery.Link.timers_loop0 Mem s s.now at' = ok
        (s'.medium, s'.receive_limit, s'.device_mtu, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts, s'.broadcasts_capacity, s'.broadcasts_len,
         s'.neighbours, s'.neighbours_used, s'.neighbour_hint, s'.keep_ms, s'.unreachable_ms, s'.nd.own, s'.nd.own_len,
         s'.nd.cache, s'.nd.routers, s'.nd.base_reachable_ms,
         s'.nd.reachable_ms, s'.nd.retrans_ms, s'.nd.cur_hop_limit,
         s'.nd.link_mtu, s'.nd.dad_transmits,
         s'.nd.solicitations, s'.nd.solicit_at, s'.nd.random, s'.nd.nonces,
         s'.nd.generation, s'.nd.router_told, s'.nd.dests, s'.nd.enabled, s'.nd.enabled_at,
         s'.nd.rs_delay, s'.nd.last_rs, s'.nd.ns_unheld, s'.nd.dest_next,
         s'.owed, s'.owed_start, s'.owed_len, s'.owed_up,
         s'.owed_up_start, s'.owed_up_len, s'.upward_notices, s'.now, s'.due, s'.arp_due, s'.deferred, s'.last_deferral, s'.prior_deferral) →
      ∀ j < s.nd.own_len.val, ∀ o, s.nd.own.val[j]? = some o →
        (o.state = .Assigned ∨
          (at'.val ≤ j ∧ o.state = .Tentative ∧ o.dad.sent.val = 1 ∧
            o.last.val + s.nd.retrans_ms.val ≤ s.now.val ∧ o.deadline ≤ s.now)) →
        ∃ o', s'.nd.own.val[j]? = some o' ∧ o'.state = .Assigned := by
  intro m; induction m with
  | zero =>
    intro s s' q inv at' hle hm hl0 j hj o ho hcond
    have hnot : ¬ (at' < s.nd.own_len) := by scalar_tac
    rw [discovery.Link.timers_loop0.eq_1, ite_eq_right hnot, ok.injEq] at hl0
    have hs_eq : s = s' := by
      cases s with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ _ =>
      cases s' with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd1 _ _ _ _ _ _ _ _ _ _ _ =>
      cases nd0; cases nd1; simp only [Prod.mk.injEq] at hl0
      rcases hl0 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
    subst hs_eq
    rcases hcond with h | ⟨hle2, -⟩
    · exact ⟨o, ho, h⟩
    · omega
  | succ m ih =>
    intro s s' q inv at' hle hm hl0 j hj o ho hcond
    have hlt : at' < s.nd.own_len := by scalar_tac
    have hlt_nat : at'.val < s.nd.own_len.val := hlt
    have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
    have hat4 : at'.val < 4 := by have := inv.own_len_le; omega
    obtain ⟨o_at, ho_at, hov_at⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, hown4]; exact hat4))
    have ho_at_get : s.nd.own.val[at'.val]? = some o_at := by
      rw [List.getElem?_eq_getElem (by omega)]; simp only [Array.val_to_slice] at hov_at; rw [hov_at]
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (usize_add1_bound (by omega)))
    have hat1e : at1.val = at'.val + 1 := by simpa using hat1v
    rw [discovery.Link.timers_loop0.eq_1] at hl0
    simp only [ite_eq_left hlt, array_as_ref_eq, Std.bind_ok, ho_at] at hl0
    cases hst_at : o_at.state with
    | Tentative =>
      by_cases hdl_at : o_at.deadline ≤ s.now
      · simp only [hst_at, decide_eq_true hdl_at] at hl0
        obtain ⟨s1, _, q1, dt⟩ := dad_timer_quiescent inv at' hlt_nat o_at ho_at_get hst_at
        have hdt := dt.run
        have hs1_eq := dt.frame
        have hoth1 := dt.other_own_eq
        have inv1 := dt.inv
        have hs1_now : s1.now = s.now := by rw [hs1_eq]
        have hs1_ownl : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
        have hs1_ret : s1.nd.retrans_ms = s.nd.retrans_ms := by rw [hs1_eq]
        rw [hdt] at hl0
        simp only [Bool.true_and, ↓reduceIte, Std.bind_ok, hat1] at hl0
        by_cases hj_eq : j = at'.val
        · subst hj_eq; rw [ho_at_get, Option.some.injEq] at ho; subst ho
          rcases hcond with h | ⟨_, _, hsent, hle_now, _⟩
          · rw [hst_at] at h; cases h
          · have hdt_u := hdt
            unfold discovery.Link.dad_timer at hdt_u
            simp only [array_as_ref_eq, Std.bind_ok, ho_at, lift] at hdt_u
            have htr : core.convert.num.FromU32U8.from s.nd.dad_transmits = 1#u32 := by rw [inv.dad_one]; decide
            obtain ⟨v, hv_exec, ready⟩ := LinkNdHostRfc.dad_done_once s.nd.retrans_ms o_at.last s.now o_at.dad
            have hv_uniq := ready.mpr ⟨hsent, hle_now⟩
            simp only [htr, hv_exec, hv_uniq, Std.bind_ok, ↓reduceIte, array_as_mut_eq] at hdt_u
            obtain ⟨⟨om, hbm⟩, him, homv, hbmv⟩ := LinkStationSend.ok_of_spec
              (Slice.index_mut_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, hown4]; exact hat4))
            let own_mid : Std.Array nd.Own 4#usize := arrayMutBack s.nd.own (hbm { om with state := nd.OwnState.Assigned })
            have hmid_val : own_mid.val = s.nd.own.val.set at'.val { om with state := .Assigned } := by
              have hb : (hbm { om with state := .Assigned }).val = s.nd.own.val.set at'.val { om with state := .Assigned } := by
                rw [show hbm _ = s.nd.own.to_slice.set at' _ from congrFun hbmv _, slice_set_val, Array.val_to_slice]
              exact (arrayMutBack_val s.nd.own _ (by rw [hb, List.length_set, hown4]; rfl)).trans hb
            have hmid4 : own_mid.val.length = 4 := by rw [hmid_val, List.length_set, hown4]
            obtain ⟨⟨om2, hbm2⟩, him2, hom2v, hbm2v⟩ := LinkStationSend.ok_of_spec
              (Slice.index_mut_usize_spec own_mid.to_slice at' (by simp [Slice.length, Array.val_to_slice, hmid4]; exact hat4))
            let own1 : Std.Array nd.Own 4#usize := arrayMutBack own_mid (hbm2 { om2 with deadline := core.num.U64.MAX })
            have hown1_val : own1.val = own_mid.val.set at'.val { om2 with deadline := core.num.U64.MAX } := by
              have hb : (hbm2 { om2 with deadline := core.num.U64.MAX }).val = own_mid.val.set at'.val { om2 with deadline := core.num.U64.MAX } := by
                rw [show hbm2 _ = own_mid.to_slice.set at' _ from congrFun hbm2v _, slice_set_val, Array.val_to_slice]
              exact (arrayMutBack_val own_mid _ (by rw [hb, List.length_set, hmid4]; rfl)).trans hb
            let s_pre : ArrayLink := { s with nd := { s.nd with own := own1, generation := core.num.U64.wrapping_add s.nd.generation 1#u64 } }
            obtain ⟨_, s_fin, owe_post⟩ := owe_up_any_spec s_pre (.Address (.Assigned o_at.address))
              inv.owed_up_start_lt inv.owed_up_len_le (Nat.le_trans inv.upward_notices_le (by decide))
            have howe := owe_post.run
            have hsfin_eq := owe_post.frame
            dsimp only [own_mid, own1] at him2
            simp only [him, Std.bind_ok, uncurry_apply_pair, him2] at hdt_u
            change (do
              let (_, after) ← Link.owe_up Mem s_pre (.Address (.Assigned o_at.address))
              ok after) = ok s1 at hdt_u
            rw [howe, Std.bind_ok] at hdt_u
            change ok s_fin = ok s1 at hdt_u
            rw [ok.injEq] at hdt_u
            have hs1_own_get : s1.nd.own.val[at'.val]? = some { om2 with deadline := core.num.U64.MAX } := by
              rw [← hdt_u, hsfin_eq]; change own1.val[at'.val]? = _; rw [hown1_val, List.getElem?_set_self (by rw [hmid4]; exact hat4)]
            have hom2_st : om2.state = .Assigned := by
              have hget : own_mid.val[at'.val]? = some { om with state := .Assigned } := by
                rw [hmid_val, List.getElem?_set_self (by omega)]
              simp only [Array.val_to_slice] at hom2v
              have h2 := List.getElem?_eq_getElem (by rw [hmid4]; exact hat4)
              rw [hget, ← hom2v, Option.some.injEq] at h2; rw [← h2]
            exact ih inv1 at1 (by rw [hs1_ownl]; omega) (by rw [hs1_ownl]; omega) (hs1_now ▸ hl0)
              at'.val (by rw [hs1_ownl]; exact hj) _ hs1_own_get (Or.inl hom2_st)
        · have ho1 : s1.nd.own.val[j]? = some o := by rw [hoth1 j (by have := inv.own_len_le; omega) hj_eq]; exact ho
          exact ih inv1 at1 (by rw [hs1_ownl]; omega) (by rw [hs1_ownl]; omega) (hs1_now ▸ hl0)
            j (by rw [hs1_ownl]; exact hj) o ho1
            (hcond.imp id (fun h => ⟨by omega, h.2.1, h.2.2.1, by rw [hs1_now, hs1_ret]; exact h.2.2.2.1,
              by rw [hs1_now]; exact h.2.2.2.2⟩))
      · simp only [hst_at, decide_eq_false hdl_at, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hat1] at hl0
        have hj_ne : j ≠ at'.val ∨ o.state = .Assigned := by
          rcases hcond with h | ⟨_, _, _, _, hdl⟩
          · exact Or.inr h
          · left; intro heq; subst heq; rw [ho_at_get, Option.some.injEq] at ho; subst ho; exact hdl_at hdl
        exact ih inv at1 (by omega) (by omega) hl0 j hj o ho
          (match hj_ne with
           | Or.inr ha => Or.inl ha
           | Or.inl hne => hcond.imp id (fun h => ⟨by omega, h.2⟩))
    | Assigned | Duplicate =>
      simp only [hst_at, Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hat1] at hl0
      have hj_ne : j ≠ at'.val ∨ o.state = .Assigned := by
        rcases hcond with h | ⟨_, hst, _⟩
        · exact Or.inr h
        · left; intro heq; subst heq; rw [ho_at_get, Option.some.injEq] at ho; subst ho; rw [hst_at] at hst; cases hst
      exact ih inv at1 (by omega) (by omega) hl0 j hj o ho
        (match hj_ne with
         | Or.inr ha => Or.inl ha
         | Or.inl hne => hcond.imp id (fun h => ⟨by omega, h.2⟩))

private theorem timers_preserves_cache_of_quiet_nonactive {c : _root_.Link.Calls.Config}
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
  obtain ⟨n3, lp2⟩ := timers_loop2_pure 2 s0.nd s0.now 0#usize (by decide) rfl
  have htim_u := htim
  unfold discovery.Link.timers at htim_u
  rw [hl0, Std.bind_ok] at htim_u
  simp only [uncurry_apply_pair, ← hs0_now, hlp1, Std.bind_ok, lp2.run] at htim_u
  obtain ⟨_, -, htim_u⟩ := result_bind_eq_ok htim_u
  obtain ⟨_, -, htim_u⟩ := result_bind_eq_ok htim_u
  obtain ⟨sol3, -, htim_u⟩ := result_bind_eq_ok htim_u
  obtain ⟨d', -, htim_u⟩ := result_bind_eq_ok htim_u
  rw [ok.injEq] at htim_u; subst htim_u
  exact ⟨lp2.cache_eq.trans hs0_cache, lp2.reachable_ms_eq.trans hs0_rch, lp2.retrans_ms_eq.trans hs0_ret, hs0_now, hs0_up⟩

private theorem reachable_quiet_wake_and_prepare {c : _root_.Link.Calls.Config}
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

/-- Bridge for `LinkLayerTop.TopDeps.resolve6_spec`. -/
theorem resolve6_top_spec {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (addr : U128) :
    ∃ s' es q', Resolve6TopSpecPost c s q addr s' es q' := by
  obtain ⟨s', es, q', resolve6_post⟩ := LinkLayerNdCore.resolve6_spec inv addr
  have hres := resolve6_post.run
  have hruns := resolve6_post.runs
  have hsil := resolve6_post.silent
  have hnow' := resolve6_post.now_eq
  have inv' := resolve6_post.inv
  refine ⟨s', es, q', { run := hres,
                        runs := hruns,
                        below_nil := flatMap_silent_below hsil,
                        above_nil := flatMap_silent_above hsil,
                        up_nil := flatMap_silent_up hsil,
                        down_nil := flatMap_silent_down hsil,
                        time_ok := fun e he => (hsil e he).time_eq,
                        inv := inv',
                        clean := ?_,
                        now_eq := hnow',
                        stale_fill := ?_ }⟩
  · intro hclean
    obtain ⟨hnm', hnod'⟩ := runs_silent_preserves_not_overdue hruns hsil hclean.1 hclean.2.1 (owedNsMatched_of_stateInv inv)
    exact hnow' ▸ cleanAt_of_not_overdue inv' hnm' (hnow'.symm ▸ hnod')
  · intro a haddr_eq hpre hguard
    suffices hres_or : HasActiveOrTentative s' ∨
        ((∀ nb ∈ s'.nd.cache.val, nb.address ≠ 0#u128 →
          nb.failed = false ∧ nb.want_ns = .Nothing ∧ LiveRowQuiet s' nb) ∧
         ∃ nb ∈ s'.nd.cache.val, nb.address ≠ 0#u128 ∧ nb.failed = false ∧ nb.entry.reach = .Reachable) by
      rcases hres_or with hhat' | ⟨hq', hreach'⟩
      · exact ⟨Or.inl (wake_ne_max_of_hasActiveOrTentative inv' hhat'),
          fun s'' hprep => prepare_none_wake_ne_max_of_hasActiveOrTentative inv' hhat' hprep⟩
      · exact reachable_quiet_wake_and_prepare inv' hq' hreach'
    have hresolve_pres : HasActiveOrTentative s → HasActiveOrTentative s' := by
      intro hhat
      have ipv6On := LinkEffect.ipv6_disabled_false Mem s inv.device_mtu_bounds.1
      have hmcast := (is_multicast_spec addr).1
      by_cases hskip : addr = 0#u128 ∨ addr = 1#u128 ∨ addr.val / 2 ^ 120 = 0xff
      · have hcond : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = true := by
          rcases hskip with h | h | h
          · simp [h]
          · simp [h]
          · rw [decide_eq_true h]; simp
        unfold discovery.Link.resolve6 at hres
        rw [ipv6On, Std.bind_ok, hmcast, Std.bind_ok] at hres
        simp only [Bool.false_or, hcond, ↓reduceIte, ok.injEq] at hres
        subst hres; exact hhat
      · push Not at hskip; obtain ⟨h0, h1, hm⟩ := hskip
        have hcond_f : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = false := by
          rw [decide_eq_false h0, decide_eq_false h1, decide_eq_false hm]; rfl
        unfold discovery.Link.resolve6 at hres
        rw [ipv6On, Std.bind_ok, hmcast, Std.bind_ok] at hres
        simp only [Bool.false_or, hcond_f, Bool.false_eq_true, ↓reduceIte] at hres
        by_cases hdue : s.due ≤ s.now
        · obtain ⟨s1, _, q1, timers_post⟩ := LinkLayerNdCore.timers_spec inv hdue
          have htim := timers_post.run
          have hs1_now := timers_post.now_eq
          have inv1 := timers_post.inv
          rw [ite_eq_left hdue, htim, Std.bind_ok] at hres
          have hhat1 := timers_preserves_hasActiveOrTentative inv htim hhat
            (UScalar.eq_of_val_eq (Option.some.inj (inv1.maxOwedUp_eq.symm.trans inv.maxOwedUp_eq)))
          exact resolve6_now_preserves_hasActiveOrTentative inv1 addr (hs1_now ▸ hres) hhat1
        · rw [ite_eq_right hdue, Std.bind_ok] at hres
          exact resolve6_now_preserves_hasActiveOrTentative inv addr hres hhat
    rcases hpre with ⟨hstale, hac7, h1⟩ | ⟨hdest_none, h0, h1, hm, src, hsrc, hsrc_or_tent⟩
    · left
      -- Case 1: `stale_would_fill_active s (.V6 a) = ok true ∧ activeCount s = 7 ∧ addr ≠ 1#u128`
      by_cases hhat0 : HasActiveOrTentative s
      · exact hresolve_pres hhat0
      · -- Unfold `stale_would_fill_active` to extract `a[0] ≠ 255`, `addr ≠ 0`, and a `.Stale` slot `k` for `addr`!
          have ha16 : a.val.length = 16 := a.property
          have hstale_info : a.val[0]'(by omega) ≠ 255#u8 ∧ addr ≠ 0#u128 ∧ addr.val / 2 ^ 120 ≠ 0xff ∧
              ∃ k < 8, ∃ nb, s.nd.cache.val[k]? = some nb ∧ nb.address = addr ∧ nb.failed = false ∧
                (nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) := by
            unfold Link.stale_would_fill_active at hstale
            obtain ⟨b0, hb0, hstale⟩ := result_bind_eq_ok hstale
            have hb0_eq : b0 = a.val[0]'(by omega) := by
              obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec a 0#usize (by scalar_tac))
              rw [hr, ok.injEq] at hb0; subst hb0; simpa using hrv
            subst hb0_eq
            by_cases h255 : a.val[0]'(by omega) = 255#u8
            · rw [ite_eq_left h255, ok.injEq] at hstale; cases hstale
            · rw [ite_eq_right h255] at hstale
              simp only [lift, Std.bind_ok, ← haddr_eq] at hstale
              obtain ⟨oe, hoe, hoe_spec⟩ := entry_spec s.nd addr
              rw [hoe, Std.bind_ok] at hstale
              cases oe with
              | none => simp only [ok.injEq] at hstale; cases hstale
              | some en =>
                have hreach_st : en.reach = .Stale ∨ en.reach = .Reachable := by
                  cases hr : en.reach <;> simp only [hr, Std.bind_ok] at hstale
                  all_goals
                    obtain ⟨_, -, hstale⟩ := result_bind_eq_ok hstale
                    obtain ⟨_, -, hstale⟩ := result_bind_eq_ok hstale
                    obtain ⟨_, -, hstale⟩ := result_bind_eq_ok hstale
                    try (simp only [Bool.false_and, ok.injEq] at hstale; cases hstale)
                  · exact Or.inr rfl
                  · exact Or.inl rfl
                have hfind := hoe_spec
                cases hfn : s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr)) with
                | none => rw [hfn] at hfind; simp at hfind
                | some nb =>
                  rw [hfn] at hfind; simp only [Option.bind_some] at hfind
                  have hnb_live : nb.failed = false := by
                    cases hfl : nb.failed
                    · rfl
                    · rw [hfl] at hfind; simp at hfind
                  simp only [hnb_live, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfind
                  have hnb_mem := List.mem_of_find?_eq_some hfn
                  have hnb_p := List.find?_some hfn
                  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hnb_p
                  have hnb_a : nb.address = addr := ip6Of_inj hnb_p.2
                  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hnb_mem
                  have hk8 : k < 8 := by rw [cache_len_8] at hk; exact hk
                  have hm : addr.val / 2 ^ 120 ≠ 0xff := by
                    intro hff
                    have hbyte0 : addr.val / 2 ^ 120 = (a.val[0]'(by omega)).val := by
                      rw [haddr_eq]
                      have hget := LinkNdHostRfc.addr_get (core.num.U128.from_be_bytes a).val 0 (by decide)
                      have hfb := LinkLayerNdWire.from_be_bytes_get a 0 (by decide)
                      have hpow : (256 : Nat) ^ 15 = 2 ^ 120 := by decide
                      have hlt : (core.num.U128.from_be_bytes a).val / 2 ^ 120 < 256 := by
                        have := (core.num.U128.from_be_bytes a).hBounds; simp [UScalarTy.numBits] at this; omega
                      have hv1 : ((ip6Of (core.num.U128.from_be_bytes a))[0]).toNat = (core.num.U128.from_be_bytes a).val / 2 ^ 120 := by
                        have : (ip6Of (core.num.U128.from_be_bytes a))[0] = _root_.Link.ofWire (Wire.byte ((core.num.U128.from_be_bytes a).val / 2 ^ 120)) := by
                          simpa [ip6Of, bytes16, hpow] using hget
                        rw [this]; exact (Wire.byte_val _).trans (Nat.mod_eq_of_lt hlt)
                      have hv2 : ((ip6Of (core.num.U128.from_be_bytes a))[0]).toNat = (a.val[0]'(by omega)).val := by
                        rw [hfb]; rfl
                      omega
                    exact h255 (UScalar.eq_of_val_eq (by rw [← hbyte0, hff]; rfl))
                  exact ⟨h255, hnb_a ▸ hnb_p.1, hm, k, hk8, _, List.getElem?_eq_getElem hk, hnb_a, hnb_live, hfind ▸ hreach_st⟩
          obtain ⟨ha0_ne255, h0, hm, k_st, hk_st8, nb_st, hnb_st_get, hnb_st_a, hnb_st_live, hnb_st_r⟩ := hstale_info
          -- Since `activeCount s = 7 > 0` and `¬ HasActiveOrTentative s`, we MUST have `s.due ≤ s.now`!
          have hdue : s.due ≤ s.now := by
            by_contra hnot
            have hac_pos : 0 < activeCount s.nd.cache.val := by omega
            unfold activeCount at hac_pos
            obtain ⟨nb, hnb_mem, hpred⟩ := List.countP_pos_iff.mp hac_pos
            simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hpred
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb_mem
            have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
            have hnz : (s.nd.cache.val[j]'hj).address ≠ 0#u128 := hpred.1.1
            have hnf : (s.nd.cache.val[j]'hj).failed = false := hpred.1.2
            apply hhat0; right; left
            refine ⟨j, hj8, _, List.getElem?_eq_getElem hj, hnz, Or.inr ⟨hnf, ?_⟩⟩
            cases hrc : (s.nd.cache.val[j]'hj).entry.reach <;> simp [hrc] at hpred
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · right; right; refine ⟨rfl, ?_⟩
              by_cases hwn : (s.nd.cache.val[j]'hj).want_ns = .Nothing
              · right; right
                have hdb := (inv.due_bound.2.2.1 _ hnb_mem hnz).1
                have hdl := (inv.cache_fields _ hnb_mem hnz).deadline_eq hnf
                have hlt_now : s.now.val < s.due.val := by have : ¬ (s.due.val ≤ s.now.val) := hnot; omega
                rw [hdl] at hdb; unfold cacheDeadline at hdb
                simp only [hwn, hrc] at hdb; unfold activeAt at hdb; omega
              · left; exact hwn
          rcases hguard with ⟨s₀, hprep₀⟩ | hguard_s'
          · -- Branch 1: `prepare s₀ s.now = ok (none, s)` contradicts `activeCount s = 7` + 1 `.Stale` + `¬ HasActiveOrTentative s`!
            exfalso
            have hret_pos : 0 < s.nd.retrans_ms.val := (cachePure_of_stateInv inv).retrans_pos
            have hp := prepare_none_no_all_expired_probes hprep₀ hdue hret_pos
            have hno_inc : ¬ HasInc s.nd.cache := by
              rintro ⟨j, hj8, nb, hnb, hnz, hnf, hinc⟩
              exact hhat0 (Or.inr (Or.inl ⟨j, hj8, nb, hnb, hnz, Or.inr ⟨hnf, Or.inl hinc⟩⟩))
            have hno_hole : ¬ HasHole s.nd.cache := by
              rintro ⟨j_h, hj_h8, nb_h, hnb_h, hzh⟩
              -- Counting: 7 active slots + 1 `.Stale` slot (`k_st`) + 1 hole (`j_h`) = 9 > 8!
              have hact_le : activeCount s.nd.cache.val ≤ 6 := by
                have hlen8 : s.nd.cache.val.length = 8 := cache_len_8 s.nd
                have hne_hk : j_h ≠ k_st := by
                  intro heq; subst heq; rw [hnb_st_get, Option.some.injEq] at hnb_h; subst hnb_h
                  exact h0 (hnb_st_a.symm.trans hzh)
                have hcp1 : ∀ (ys : List nd.Neighbour6) (p : nd.Neighbour6 → Bool) (k : Nat),
                    k < ys.length → (∀ y, ys[k]? = some y → p y = false) → ys.countP p + 1 ≤ ys.length := by
                  intro ys p; induction ys with
                  | nil => intro _ h; simp at h
                  | cons hd tl iha =>
                    intro k hk hpk; cases k with
                    | zero =>
                      have h0 : p hd = false := hpk hd rfl
                      have hle := List.countP_le_length (p := p) (l := tl)
                      rw [List.countP_cons, h0]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
                    | succ k' =>
                      have hih := iha k' (by simp at hk; omega) (fun y hy => hpk y hy)
                      rw [List.countP_cons, List.length_cons]; split_ifs <;> omega
                have hcp_sum : ∀ (l : List nd.Neighbour6) (p : nd.Neighbour6 → Bool) (i1 i2 : Nat),
                    i1 < l.length → i2 < l.length → i1 ≠ i2 →
                    (∀ x, l[i1]? = some x → p x = false) →
                    (∀ x, l[i2]? = some x → p x = false) →
                    l.countP p + 2 ≤ l.length := by
                  intro l p
                  induction l with
                  | nil => intro _ _ h1; simp at h1
                  | cons x xs ih =>
                    intro i1 i2 h1 h2 hne hp1 hp2
                    cases i1 with
                    | zero =>
                      cases i2 with
                      | zero => exact absurd rfl hne
                      | succ i2' =>
                        have hpx : p x = false := hp1 x rfl
                        have h1_xs := hcp1 xs p i2' (by simp at h2; omega) (fun y hy => hp2 y hy)
                        rw [List.countP_cons, hpx, List.length_cons]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
                    | succ i1' =>
                      cases i2 with
                      | zero =>
                        have hpx : p x = false := hp2 x rfl
                        have h1_xs := hcp1 xs p i1' (by simp at h1; omega) (fun y hy => hp1 y hy)
                        rw [List.countP_cons, hpx, List.length_cons]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
                      | succ i2' =>
                        have hih := ih i1' i2' (by simp at h1; omega) (by simp at h2; omega) (by omega)
                          (fun y hy => hp1 y hy) (fun y hy => hp2 y hy)
                        rw [List.countP_cons, List.length_cons]; split_ifs <;> omega
                unfold activeCount
                have hle8 : s.nd.cache.val.countP
                    (fun n => n.address != 0#u128 && !n.failed && match n.entry.reach with | .Incomplete | .Delay | .Probe => true | _ => false) + 2 ≤
                    s.nd.cache.val.length :=
                  hcp_sum s.nd.cache.val _ j_h k_st (by omega) (by omega) hne_hk
                    (fun x hx => by rw [hnb_h, Option.some.injEq] at hx; subst hx; simp [hzh])
                    (fun x hx => by
                      rw [hnb_st_get, Option.some.injEq] at hx; subst hx
                      rcases hnb_st_r with h | h <;> simp [h])
                have hle6 : s.nd.cache.val.countP
                    (fun n => n.address != 0#u128 && !n.failed && match n.entry.reach with | .Incomplete | .Delay | .Probe => true | _ => false) ≤ 6 := by
                  omega
                exact hle6
              omega
            rcases hp with hhole | hinc | hall_ok
            · exact hno_hole hhole
            · exact hno_inc hinc
            · have hac_pos : 0 < activeCount s.nd.cache.val := by omega
              unfold activeCount at hac_pos
              obtain ⟨nb, hnb_mem, hpred⟩ := List.countP_pos_iff.mp hac_pos
              simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hpred
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb_mem
              have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
              have hnz : (s.nd.cache.val[j]'hj).address ≠ 0#u128 := hpred.1.1
              have hnf : (s.nd.cache.val[j]'hj).failed = false := hpred.1.2
              apply hhat0; right; left
              refine ⟨j, hj8, _, List.getElem?_eq_getElem hj, hnz, Or.inr ⟨hnf, ?_⟩⟩
              cases hrc : (s.nd.cache.val[j]'hj).entry.reach <;> simp [hrc] at hpred
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · right; right; refine ⟨rfl, ?_⟩
                by_cases hwn : (s.nd.cache.val[j]'hj).want_ns = .Nothing
                · by_cases hdl : (s.nd.cache.val[j]'hj).deadline ≤ s.now
                  · exact Or.inr (hall_ok j hj8 _ (List.getElem?_eq_getElem hj) hnz hnf hrc hwn hdl)
                  · right; right
                    have hdl_eq := (inv.cache_fields _ hnb_mem hnz).deadline_eq hnf
                    have hgt : s.now.val < (s.nd.cache.val[j]'hj).deadline.val := by have : ¬ ((s.nd.cache.val[j]'hj).deadline.val ≤ s.now.val) := hdl; omega
                    rw [hdl_eq] at hgt; unfold cacheDeadline at hgt
                    simp only [hwn, hrc] at hgt; unfold activeAt at hgt; omega
                · left; exact hwn
          · -- Branch 2 or 3: unfold `resolve6` (`timers` -> `s1`, then `resolve6_now` -> `s'`)!
            have hcond_f : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = false := by
              rw [decide_eq_false h0, decide_eq_false h1, decide_eq_false hm]; rfl
            have hres_u := hres
            have hdis_f : Link.ipv6_disabled Mem s = ok false := by
              unfold Link.ipv6_disabled
              have h1280 : 1280 ≤ s.device_mtu.val := Nat.le_trans inv.mtu_bounds.1 inv.mtu_bounds.2
              have : ¬ (s.device_mtu < nd.MIN_LINK_MTU) := by
                intro hlt; have : s.device_mtu.val < nd.MIN_LINK_MTU.val := hlt; simp [nd.MIN_LINK_MTU] at this; omega
              simp [this]
            unfold discovery.Link.resolve6 at hres_u
            simp only [hdis_f, Std.bind_ok, Bool.false_or, (is_multicast_spec addr).1, hcond_f, Bool.false_eq_true, ↓reduceIte] at hres_u
            obtain ⟨s1, _, q1, timers_quiescent_full_post⟩ :=
              timers_quiescent_full inv hdue
            have htim := timers_quiescent_full_post.run
            have hs1_now := timers_quiescent_full_post.now_eq
            have inv1 := timers_quiescent_full_post.inv
            have hq1 := timers_quiescent_full_post.quiescent
            rw [ite_eq_left hdue, htim, Std.bind_ok] at hres_u
            have hrn1 : discovery.Link.resolve6_now Mem s1 s1.now addr = ok s' := hs1_now ▸ hres_u
            by_cases hhat1 : HasActiveOrTentative s1
            · exact resolve6_now_preserves_hasActiveOrTentative inv1 addr hrn1 hhat1
            · -- `¬ HasActiveOrTentative s1` + `TimersQuiescentFull s1` -> `activeCount s1 = 0`!
              have hac1_zero : activeCount s1.nd.cache.val = 0 := by
                by_contra hpos
                have hac_pos : 0 < activeCount s1.nd.cache.val := by omega
                unfold activeCount at hac_pos
                obtain ⟨nb, hnb_mem, hpred⟩ := List.countP_pos_iff.mp hac_pos
                simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hpred
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb_mem
                have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                have hnz : (s1.nd.cache.val[j]'hj).address ≠ 0#u128 := hpred.1.1
                have hnf : (s1.nd.cache.val[j]'hj).failed = false := hpred.1.2
                have hq := hq1
                apply hhat1; right; left
                refine ⟨j, hj8, _, List.getElem?_eq_getElem hj, hnz, Or.inr ⟨hnf, ?_⟩⟩
                cases hrc : (s1.nd.cache.val[j]'hj).entry.reach <;> simp [hrc] at hpred
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · right; right; refine ⟨rfl, ?_⟩
                  by_cases hwn : (s1.nd.cache.val[j]'hj).want_ns = .Nothing
                  · right; right; exact (hq.2.1 _ hnb_mem hnz hnf hwn).2.2 (Or.inr hrc)
                  · left; exact hwn
              -- `nb_st` (live `.Stale`/`.Reachable` for `addr`) is STILL at slot `k_st` in `s1`!
              obtain ⟨nb_st1, timers_preserves_inactive_post⟩ :=
                timers_preserves_inactive inv htim hk_st8 hnb_st_get hnb_st_live hnb_st_r
              have hs1_st := timers_preserves_inactive_post.slot
              have hnb_st1_a0 := timers_preserves_inactive_post.address_eq
              have hnb_st1_live := timers_preserves_inactive_post.failed_eq
              have hnb_st1_r := timers_preserves_inactive_post.reach
              have hnb_st1_a : nb_st1.address = addr := hnb_st1_a0.trans hnb_st_a
              -- Now analyze `resolve6_now Mem s1 s1.now addr = ok s'`!
              have hrn_p := resolve6_now_eq_or_hole_inc hrn1
              rcases hrn_p.2.2.2 with ⟨hc_eq, _⟩ | hhole_s' | hinc_s'
              · -- `s'.nd.cache = s1.nd.cache`: contradicts BOTH Branch 2 (`activeCount s' = 7`) and Branch 3 (`destination s' = none`)!
                exfalso
                rcases hguard_s' with ⟨_, hac7'⟩ | hdest_none'
                · rw [hc_eq] at hac7'; omega
                · obtain ⟨om, hom, -, hne255⟩ := LinkLayerNdWire.destination_v6_spec s' a (Nat.le_trans inv'.mtu_bounds.1 inv'.mtu_bounds.2)
                  rw [hdest_none', ok.injEq] at hom; subst hom
                  have hres_none' : nd.Nd.resolved Mem s'.nd addr = ok none := by
                    have := hne255 ha0_ne255; rw [haddr_eq, ← this]; exact hdest_none'
                  obtain ⟨r, hr, hrf⟩ := LinkLayerNdCore.resolved_spec s'.nd addr
                  rw [hres_none', ok.injEq] at hr; subst hr
                  have hnb_mem' : nb_st1 ∈ s'.nd.cache.val := List.mem_of_getElem? (hc_eq ▸ hs1_st)
                  have hfind_some : (s'.nd.cache.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of addr))).isSome = true := by
                    rw [List.find?_isSome]; exact ⟨nb_st1, hnb_mem', by rw [bne_iff_ne.mpr (hnb_st1_a ▸ h0), decide_eq_true (congrArg ip6Of hnb_st1_a)]; rfl⟩
                  cases hfn : s'.nd.cache.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of addr)) with
                  | none => rw [hfn] at hfind_some; cases hfind_some
                  | some x =>
                    rw [hfn] at hrf; simp only [Option.bind_some] at hrf
                    have hx_mem := List.mem_of_find?_eq_some hfn
                    have hx_p := List.find?_some hfn
                    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hx_p
                    have hx_a : x.address = addr := ip6Of_inj hx_p.2
                    obtain ⟨jx, hjx, rfl⟩ := List.getElem_of_mem hx_mem
                    have hjx8 : jx < 8 := by rw [cache_len_8] at hjx; exact hjx
                    have hjx_eq : jx = k_st := by
                      by_contra hne
                      exact inv1.cache_nodup jx k_st hjx8 hk_st8 hne _ nb_st1
                        (hc_eq ▸ List.getElem?_eq_getElem hjx) hs1_st hx_p.1 (hnb_st1_a ▸ h0) (hx_a.trans hnb_st1_a.symm)
                    subst hjx_eq
                    have hge : s1.nd.cache.val[jx]? = some (s'.nd.cache.val[jx]'hjx) := by
                      rw [← hc_eq]; exact List.getElem?_eq_getElem hjx
                    rw [hs1_st, Option.some.injEq] at hge
                    rw [← hge, hnb_st1_live] at hrf
                    rcases hnb_st1_r with hrc | hrc <;> simp [hrc] at hrf
              · -- `HasHole s'.nd.cache`: in `resolve6_now`, `pl < 8` eviction branch reaches `apply6` inserting `.Incomplete`!
                unfold discovery.Link.resolve6_now at hrn1
                simp only [(is_multicast_spec addr).1, Std.bind_ok, hcond_f, Bool.false_eq_true, ↓reduceIte] at hrn1
                obtain ⟨pl, place_post⟩ := place_spec s1.nd addr
                have hpl := place_post.run
                have hpl_le := place_post.idx_le
                have hpl_lt := place_post.found
                have hpl_ge := place_post.no_dup
                have hpl8 : pl < 8#usize := by
                  by_contra hge
                  have hpl_eq8 : pl.val = 8 := by have : ¬ (pl.val < 8) := hge; omega
                  exact hpl_ge h0 k_st (by omega) nb_st1 hs1_st hnb_st1_a
                rw [hpl, Std.bind_ok, cache_len_eq, Std.bind_ok, ite_eq_left hpl8] at hrn1
                obtain ⟨en0, hen0, -⟩ := LinkStationSend.ok_of_spec
                  (Slice.index_usize_spec s1.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice]; exact hpl8))
                obtain ⟨ac, hac_eq, hacv⟩ := active_count_spec s1.nd
                have hac0 : ac.val = 0 := by rw [hacv.1, hac1_zero]
                obtain ⟨ac1, hac1, hac1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := ac) (y := 1#usize) (usize_add1_bound (by omega)))
                have hac1e : ac1.val = ac.val + 1 := by simpa using hac1v
                have hlt8 : ac1 < 8#usize := by show ac1.val < (8#usize).val; have : (8#usize).val = 8 := rfl; omega
                simp only [array_as_ref_eq, Std.bind_ok, hen0, hac_eq, hac1, cache_len_eq] at hrn1
                have hnot_eq : s' ≠ s1 := by
                  intro heq; subst s'
                  rcases hguard_s' with ⟨_, hac7'⟩ | hdest_none'
                  · omega
                  · obtain ⟨om, hom, -, hne255⟩ := LinkLayerNdWire.destination_v6_spec s1 a (Nat.le_trans inv1.mtu_bounds.1 inv1.mtu_bounds.2)
                    rw [hdest_none', ok.injEq] at hom; subst hom
                    have hres_none' : nd.Nd.resolved Mem s1.nd addr = ok none := by
                      have := hne255 ha0_ne255; rw [haddr_eq, ← this]; exact hdest_none'
                    obtain ⟨r, hr, hrf⟩ := LinkLayerNdCore.resolved_spec s1.nd addr
                    rw [hres_none', ok.injEq] at hr; subst hr
                    have hnb_mem' : nb_st1 ∈ s1.nd.cache.val := List.mem_of_getElem? hs1_st
                    have hfind_some : (s1.nd.cache.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of addr))).isSome = true := by
                      rw [List.find?_isSome]; exact ⟨nb_st1, hnb_mem', by rw [bne_iff_ne.mpr (hnb_st1_a ▸ h0), decide_eq_true (congrArg ip6Of hnb_st1_a)]; rfl⟩
                    cases hfn : s1.nd.cache.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of addr)) with
                    | none => rw [hfn] at hfind_some; cases hfind_some
                    | some x =>
                      rw [hfn] at hrf; simp only [Option.bind_some] at hrf
                      have hx_mem := List.mem_of_find?_eq_some hfn
                      have hx_p := List.find?_some hfn
                      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hx_p
                      have hx_a : x.address = addr := ip6Of_inj hx_p.2
                      obtain ⟨jx, hjx, rfl⟩ := List.getElem_of_mem hx_mem
                      have hjx8 : jx < 8 := by rw [cache_len_8] at hjx; exact hjx
                      have hjx_eq : jx = k_st := by
                        by_contra hne
                        exact inv1.cache_nodup jx k_st hjx8 hk_st8 hne _ nb_st1
                          (List.getElem?_eq_getElem hjx) hs1_st hx_p.1 (hnb_st1_a ▸ h0) (hx_a.trans hnb_st1_a.symm)
                      subst hjx_eq
                      have hge := List.getElem?_eq_getElem hjx
                      rw [hs1_st, Option.some.injEq] at hge
                      rw [← hge, hnb_st1_live] at hrf
                      rcases hnb_st1_r with hrc | hrc <;> simp [hrc] at hrf
                obtain ⟨b1, -, hrn1⟩ := result_bind_eq_ok hrn1
                by_cases htrig : (((b1 && decide (s1.due = core.num.U64.MAX)) && decide (s1.owed_up_len = 0#usize)) && decide (ac1 < 8#usize)) = true
                · rw [ite_eq_left htrig] at hrn1
                  obtain ⟨bcr, -, hrn1⟩ := result_bind_eq_ok hrn1
                  cases bcr with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hrn1
                    exact absurd hrn1.symm hnot_eq
                  | true =>
                  simp only [↓reduceIte, note_ns_evicted_spec, Std.bind_ok, array_as_mut_eq, uncurry_apply_pair] at hrn1
                  obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
                    (Slice.update_spec s1.nd.cache.to_slice pl nd.NO_NEIGHBOUR6
                      (by simp [Slice.length, Array.val_to_slice]; exact hpl8))
                  rw [hsl2, Std.bind_ok] at hrn1
                  let t_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack s1.nd.cache sl2
                  have ht_val : t_arr.val = s1.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by
                    have hb' : sl2.val = s1.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by rw [hsl2v, slice_set_val, Array.val_to_slice]
                    exact (arrayMutBack_val s1.nd.cache sl2 (by rw [hb', List.length_set, cache_len_8]; rfl)).trans hb'
                  let nd_ev : ArrayNd := { s1.nd with ns_unheld := whenMax s1.nd.ns_unheld en0.ns_spaced_from }
                  let nd_t : ArrayNd := { nd_ev with cache := t_arr }
                  have ht_ac0 : activeCount t_arr.val = 0 := by
                    by_contra hpos
                    have hp : 0 < activeCount t_arr.val := by omega
                    unfold activeCount at hp
                    obtain ⟨x, hx_mem, hxp⟩ := List.countP_pos_iff.mp hp
                    rw [ht_val] at hx_mem
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx_mem
                    by_cases hjp : j = pl.val
                    · subst hjp; rw [List.getElem_set_self] at hxp; simp [nd.NO_NEIGHBOUR6] at hxp
                    · rw [List.getElem_set_ne (Ne.symm hjp)] at hxp
                      have hpos1 : 0 < activeCount s1.nd.cache.val :=
                        List.countP_pos_iff.mpr ⟨_, List.getElem_mem (by simpa using hj), hxp⟩
                      omega
                  obtain ⟨ac', hac'_eq, hac'v⟩ := active_count_spec nd_t
                  have hac'0 : ac'.val = 0 := by rw [hac'v.1]; exact ht_ac0
                  obtain ⟨ac1', hac1', hac1'v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := ac') (y := 1#usize) (usize_add1_bound (by omega)))
                  have hac1'e : ac1'.val = ac'.val + 1 := by simpa using hac1'v
                  have hnot_ge : ¬ (ac1' ≥ 8#usize) := by intro h; have h8 : (8#usize).val = 8 := rfl; have : 8 ≤ ac1'.val := h; omega
                  let s_t : ArrayLink := { s1 with nd := nd_t }
                  obtain ⟨v', victim_post⟩ := victim_spec nd_t (apply6ClaimVal s_t addr .Multicast)
                  have hv' := victim_post.run
                  have hv'_ne := victim_post.full
                  have hv'_ne8 : v' ≠ 8#usize := by
                    intro hv8
                    have hpl_mem : nd.NO_NEIGHBOUR6 ∈ nd_t.cache.val := by
                      change nd.NO_NEIGHBOUR6 ∈ t_arr.val; rw [ht_val]
                      exact List.mem_of_getElem? (List.getElem?_set_self (by rw [cache_len_8]; exact hpl8))
                    exact (hv'_ne (by rw [hv8]; rfl) nd.NO_NEIGHBOUR6 hpl_mem).1 (by simp [nd.NO_NEIGHBOUR6])
                  rw [is_router_spec, Std.bind_ok] at hrn1
                  let b2 : Bool := decide (addr ≠ 0#u128 ∧ ∃ r ∈ nd_t.routers.val, r.address = addr)
                  obtain ⟨ac_r, hac_r, hrn1⟩ := result_bind_eq_ok hrn1
                  have hac_eq_r : ac_r = ac' := by
                    rw [← ok.injEq, ← hac_r, ← hac'_eq]
                  subst hac_eq_r
                  obtain ⟨ac1_r, hac1_r, hrn1⟩ := result_bind_eq_ok hrn1
                  rw [hac1', ok.injEq] at hac1_r; subst hac1_r
                  rw [ite_eq_right (by intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hnot_ge h.2)] at hrn1
                  rw [claim_of_spec s_t addr .Multicast, Std.bind_ok] at hrn1
                  obtain ⟨v_r, hv_r, hrn1⟩ := result_bind_eq_ok hrn1
                  have hv_eq_r : v_r = v' := by rw [← ok.injEq, ← hv_r, ← hv']
                  subst hv_eq_r
                  rw [ite_eq_right hv'_ne8] at hrn1
                  let rtr : nd.IsRouter := if b2 then .Yes else .No
                  have hrtr_eq : (if b2 = true then ok nd.IsRouter.Yes else ok nd.IsRouter.No) = ok rtr := by
                    dsimp only [rtr]; cases b2 <;> rfl
                  rw [hrtr_eq, Std.bind_ok] at hrn1
                  have hnud : nd.nud_step none (nd.Event.Send rtr) =
                      ok (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr }, { nd.NO_ACTIONS with solicit := .Multicast }) := by
                    exact LinkEffect.nud_step_none_send rtr
                  rw [hnud, Std.bind_ok] at hrn1
                  change discovery.Link.apply6 Mem s_t s1.now addr
                    (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr })
                    { nd.NO_ACTIONS with solicit := .Multicast } discovery.Confirmed.No = ok s' at hrn1
                  obtain ⟨-, -, -, hres_a⟩ := apply6_some_inc_makes_inc h0 rfl (by simp [LinkEffect.no_actions_eq]) (by simp [LinkEffect.no_actions_eq]) hrn1
                  rcases hres_a with ⟨_, _, hvac⟩ | ⟨j, hj8, nb, hnb, hnz, hnf, hinc⟩
                  · exact absurd (hvac v_r hv') hv'_ne8
                  · exact Or.inr (Or.inl ⟨j, hj8, nb, hnb, hnz, Or.inr ⟨hnf, Or.inl hinc⟩⟩)
                · exfalso; rw [ite_eq_right htrig, ok.injEq] at hrn1; exact hnot_eq hrn1.symm
              · obtain ⟨j, hj8, nb, hnb, hnz, hnf, hinc⟩ := hinc_s'
                exact Or.inr (Or.inl ⟨j, hj8, nb, hnb, hnz, Or.inr ⟨hnf, Or.inl hinc⟩⟩)
    · -- `assigned_source s.nd = ok src` (`src ≠ 0#u128` or `has_tentative = true`), `destination s (.V6 a) = ok none`
      by_cases hhat0 : HasActiveOrTentative s
      · exact Or.inl (hresolve_pres hhat0)
      ·
            have hcond_f : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = false := by
              rw [decide_eq_false h0, decide_eq_false h1, decide_eq_false hm]; rfl
            have hres_u := hres
            have hdis_f : Link.ipv6_disabled Mem s = ok false := by
              unfold Link.ipv6_disabled
              have h1280 : 1280 ≤ s.device_mtu.val := Nat.le_trans inv.mtu_bounds.1 inv.mtu_bounds.2
              have : ¬ (s.device_mtu < nd.MIN_LINK_MTU) := by
                intro hlt; have : s.device_mtu.val < nd.MIN_LINK_MTU.val := hlt; simp [nd.MIN_LINK_MTU] at this; omega
              simp [this]
            unfold discovery.Link.resolve6 at hres_u
            simp only [hdis_f, Std.bind_ok, Bool.false_or, (is_multicast_spec addr).1, hcond_f, Bool.false_eq_true, ↓reduceIte] at hres_u
            have hphase1 : ∃ s1 q1,
                (if s.now ≥ s.due then discovery.Link.timers Mem s s.now else ok s) = ok s1 ∧
                s1.now = s.now ∧ StateInv c s1 q1 ∧
                (∃ o ∈ s1.nd.own.val.take s1.nd.own_len.val, o.state = .Assigned) ∧
                (∀ nb ∈ s1.nd.cache.val, nb.address ≠ addr) ∧
                (¬ HasActiveOrTentative s1 → activeCount s1.nd.cache.val = 0) ∧
                (¬ HasActiveOrTentative s1 → ∀ nb ∈ s1.nd.cache.val, nb.address ≠ 0#u128 →
                  nb.failed = false ∧ nb.want_ns = .Nothing ∧ LiveRowQuiet s1 nb) := by
              have ha16 : a.val.length = 16 := a.property
              have ha0_ne255 : a.val[0]'(by omega) ≠ 255#u8 := by
                intro h255
                have hbyte0 : addr.val / 2 ^ 120 = (a.val[0]'(by omega)).val := by
                  rw [haddr_eq]
                  have hget := LinkNdHostRfc.addr_get (core.num.U128.from_be_bytes a).val 0 (by decide)
                  have hfb := LinkLayerNdWire.from_be_bytes_get a 0 (by decide)
                  have hpow : (256 : Nat) ^ 15 = 2 ^ 120 := by decide
                  have hlt : (core.num.U128.from_be_bytes a).val / 2 ^ 120 < 256 := by
                    have := (core.num.U128.from_be_bytes a).hBounds; simp [UScalarTy.numBits] at this; omega
                  have hv1 : ((ip6Of (core.num.U128.from_be_bytes a))[0]).toNat = (core.num.U128.from_be_bytes a).val / 2 ^ 120 := by
                    have : (ip6Of (core.num.U128.from_be_bytes a))[0] = _root_.Link.ofWire (Wire.byte ((core.num.U128.from_be_bytes a).val / 2 ^ 120)) := by
                      simpa [ip6Of, bytes16, hpow] using hget
                    rw [this]; exact (Wire.byte_val _).trans (Nat.mod_eq_of_lt hlt)
                  have hv2 : ((ip6Of (core.num.U128.from_be_bytes a))[0]).toNat = (a.val[0]'(by omega)).val := by
                    rw [hfb]; rfl
                  omega
                rw [h255] at hbyte0; exact hm hbyte0
              have hres_s_none : nd.Nd.resolved Mem s.nd addr = ok none := by
                obtain ⟨om, hom, -, hne255⟩ := LinkLayerNdWire.destination_v6_spec s a (Nat.le_trans inv.mtu_bounds.1 inv.mtu_bounds.2)
                rw [hdest_none, ok.injEq] at hom; subst hom
                have := hne255 ha0_ne255; rw [haddr_eq, ← this]; exact hdest_none
              have habs_or_failed_s : ∀ nb ∈ s.nd.cache.val, nb.address = addr → nb.failed = true ∧ nb.deadline.val ≤ s.now.val := by
                intro nb hnb heq
                obtain ⟨r, hr, hrf⟩ := LinkLayerNdCore.resolved_spec s.nd addr
                rw [hres_s_none, ok.injEq] at hr; subst hr
                have hnz : nb.address ≠ 0#u128 := heq ▸ h0
                have hfind_some : (s.nd.cache.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of addr))).isSome = true := by
                  rw [List.find?_isSome]; exact ⟨nb, hnb, by rw [bne_iff_ne.mpr hnz, decide_eq_true (congrArg ip6Of heq)]; rfl⟩
                cases hfn : s.nd.cache.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of addr)) with
                | none => rw [hfn] at hfind_some; cases hfind_some
                | some x =>
                  rw [hfn] at hrf; simp only [Option.bind_some] at hrf
                  have hx_mem := List.mem_of_find?_eq_some hfn
                  have hx_p := List.find?_some hfn
                  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hx_p
                  have hx_a : x.address = addr := ip6Of_inj hx_p.2
                  obtain ⟨jx, hjx, rfl⟩ := List.getElem_of_mem hx_mem
                  obtain ⟨jn, hjn, rfl⟩ := List.getElem_of_mem hnb
                  have hjx8 : jx < 8 := by rw [cache_len_8] at hjx; exact hjx
                  have hjn8 : jn < 8 := by rw [cache_len_8] at hjn; exact hjn
                  have hjeq : jx = jn := by
                    by_contra hne
                    exact inv.cache_nodup jx jn hjx8 hjn8 hne _ _
                      (List.getElem?_eq_getElem hjx) (List.getElem?_eq_getElem hjn) hx_p.1 hnz (hx_a.trans heq.symm)
                  subst hjeq
                  cases hfl : (s.nd.cache.val[jx]'hjx).failed with
                  | true =>
                    refine ⟨rfl, ?_⟩
                    by_contra hlt
                    exact hhat0 (Or.inr (Or.inl ⟨jx, hjx8, _, List.getElem?_eq_getElem hjx, hnz, Or.inl ⟨hfl, by omega⟩⟩))
                  | false =>
                    simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hrf
                    have hx_inc : (s.nd.cache.val[jx]'hjx).entry.reach = .Incomplete := by
                      cases hrc : (s.nd.cache.val[jx]'hjx).entry.reach <;> simp [hrc] at hrf; rfl
                    exact absurd (Or.inr (Or.inl ⟨jx, hjx8, _, List.getElem?_eq_getElem hjx, hnz, Or.inr ⟨hfl, Or.inl hx_inc⟩⟩)) hhat0
              have hseed :
                  (∃ j < s.nd.own_len.val, ∃ o, s.nd.own.val[j]? = some o ∧
                    (o.state = .Assigned ∨
                      (0 ≤ j ∧ o.state = .Tentative ∧ o.dad.sent.val = 1 ∧
                        o.last.val + s.nd.retrans_ms.val ≤ s.now.val ∧ o.deadline ≤ s.now))) ∧
                  (¬ s.due ≤ s.now → ∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Assigned) := by
                rcases hsrc_or_tent with hsrc_nz | htent
                · obtain ⟨r, hr, hnz_imp, _⟩ := assigned_source_spec s.nd inv.own_len_le
                    (fun i hi o ho => (inv.own_nonzero i hi o ho).1)
                  rw [hsrc, ok.injEq] at hr; subst hr
                  obtain ⟨o, ho, hst, _⟩ := hnz_imp hsrc_nz
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
                  have hj_lt : j < s.nd.own_len.val := by
                    have := inv.own_len_le; rw [List.length_take, s.nd.own.property] at hj; omega
                  have hj4 : j < s.nd.own.val.length := by
                    rw [s.nd.own.property]
                    change j < 4
                    have := inv.own_len_le
                    omega
                  refine ⟨⟨j, hj_lt, _, by rw [List.getElem_take, List.getElem?_eq_getElem hj4], Or.inl hst⟩, fun _ => ⟨_, ho, hst⟩⟩
                · obtain ⟨j_t, hj_t, o_t, ho_t, hst_t⟩ := (has_tentative_true_iff s.nd inv.own_len_le).mp htent
                  have hlive_not : ¬ (0 < s.upward_notices.val ∨ o_t.dad.sent.val = 0 ∨ s.now.val < o_t.last.val + s.nd.retrans_ms.val) :=
                    fun h => hhat0 (Or.inr (Or.inr ⟨j_t, hj_t, o_t, ho_t, hst_t, h⟩))
                  have hsent1 : o_t.dad.sent.val = 1 := by
                    have := (inv.own_dad_inv j_t hj_t o_t ho_t hst_t).sent_le; omega
                  have hle_now : o_t.last.val + s.nd.retrans_ms.val ≤ s.now.val := by omega
                  have hdl_eq := ((inv.own_dad_inv j_t hj_t o_t ho_t hst_t).sent_once hsent1).2.2
                  have hdl_le : o_t.deadline.val ≤ s.now.val := by
                    rw [hdl_eq]; have := activeAt_le (o_t.last.val + s.nd.retrans_ms.val); omega
                  have hdue_bound := inv.due_bound.2.1 j_t hj_t o_t ho_t hst_t
                  have hdue_le : s.due ≤ s.now := by change s.due.val ≤ s.now.val; omega
                  exact ⟨⟨j_t, hj_t, o_t, ho_t, Or.inr ⟨Nat.zero_le _, hst_t, hsent1, hle_now, hdl_le⟩⟩,
                    fun hnot => absurd hdue_le hnot⟩
              by_cases hdue : s.due ≤ s.now
              · obtain ⟨s1, _, q1, timers_quiescent_full_post⟩ :=
                  timers_quiescent_full inv hdue
                have htim := timers_quiescent_full_post.run
                have hs1_now := timers_quiescent_full_post.now_eq
                have inv1 := timers_quiescent_full_post.inv
                have hq1 := timers_quiescent_full_post.quiescent
                obtain ⟨s0, _, q0, timers_loop0_quiescent_post⟩ :=
                  timers_loop0_quiescent s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp)
                have hl0 := timers_loop0_quiescent_post.run
                have hs0_eq := timers_loop0_quiescent_post.frame
                have inv0 := timers_loop0_quiescent_post.inv
                have hs0_now : s0.now = s.now := by rw [hs0_eq]
                have hs0_ownl : s0.nd.own_len = s.nd.own_len := by rw [hs0_eq]
                have hs0_cache : s0.nd.cache = s.nd.cache := by rw [hs0_eq]
                have hass_s0 : ∃ o ∈ s0.nd.own.val.take s0.nd.own_len.val, o.state = .Assigned := by
                  obtain ⟨j, hj, o, ho, hc⟩ := hseed.1
                  obtain ⟨o', ho', hst'⟩ := timers_loop0_assigned_of_assigned_or_ready s.nd.own_len.val inv 0#usize
                    (Nat.zero_le _) (by simp) hl0 j hj o ho hc
                  have hj0 : j < s0.nd.own_len.val := by rw [hs0_ownl]; exact hj
                  have htake_get : (s0.nd.own.val.take s0.nd.own_len.val)[j]? = some o' := by
                    rw [List.getElem?_take_of_lt hj0]; exact ho'
                  exact ⟨o', List.mem_of_getElem? htake_get, hst'⟩
                obtain ⟨s2, timers_loop1_quiescent_pure_post⟩ :=
                  timers_loop1_quiescent_pure 8 s0 (cachePure_of_stateInv inv0) 0#usize (by decide) rfl
                have hl1 := timers_loop1_quiescent_pure_post.run
                have hs2_now := timers_loop1_quiescent_pure_post.now_eq
                have hs2_own := timers_loop1_quiescent_pure_post.nd_own_eq
                have hs2_ownl := timers_loop1_quiescent_pure_post.own_len_eq
                obtain ⟨habs2, hnf2⟩ := timers_loop1_abs_nf_pure addr h0 8 s0 (cachePure_of_stateInv inv0) 0#usize (by decide) rfl
                  (fun j hj => by have h0v : (0#usize).val = 0 := rfl; omega)
                  (fun j _ _ nb hnb => by rw [hs0_now]; rw [hs0_cache] at hnb; exact habs_or_failed_s nb (List.mem_of_getElem? hnb))
                  s2 hl1
                -- Match `s1` with `s2` on `own`, `own_len`, `cache`!
                have htim_u := htim
                unfold discovery.Link.timers at htim_u
                rw [hl0, Std.bind_ok] at htim_u
                simp only [uncurry_apply_pair, ← hs0_now, hl1, Std.bind_ok] at htim_u
                obtain ⟨n3, timers_loop2_pure_post⟩ :=
                  timers_loop2_pure 2 s2.nd s0.now 0#usize (by decide) rfl
                have hl2 := timers_loop2_pure_post.run
                have hn3_own := timers_loop2_pure_post.own_eq
                have hn3_ownl := timers_loop2_pure_post.own_len_eq
                have hn3_cache := timers_loop2_pure_post.cache_eq
                rw [hl2, Std.bind_ok] at htim_u
                have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
                  obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
                    (U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
                      (by simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := u64_max_nat; omega))
                  have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [nd.MAX_RTR_SOLICITATION_DELAY_MS])
                  rwa [this] at hr
                let sol3 : U64 :=
                  if ((n3.solicit_at ≤ s0.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s0.now.val)
                  then core.num.U64.MAX else n3.solicit_at
                have hsol_step : (if (((n3.solicit_at ≤ s0.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s0.now.val)) = true
                    then ok core.num.U64.MAX else ok n3.solicit_at) = ok sol3 := by
                  dsimp only [sol3]; split_ifs <;> rfl
                rw [h1001, Std.bind_ok, elapsed_spec, Std.bind_ok] at htim_u
                have h1001v : (1001#u64).val = 1001 := rfl
                rw [h1001v, hsol_step, Std.bind_ok] at htim_u
                have hs2_repack : ({
                    medium := s2.medium, receive_limit := s2.receive_limit, device_mtu := s2.device_mtu, address := s2.address, addresses := s2.addresses,
                    addresses_len := s2.addresses_len, ipv4_broadcasts := s2.ipv4_broadcasts, broadcasts_capacity := s2.broadcasts_capacity, broadcasts_len := s2.broadcasts_len,
                    neighbours := s2.neighbours, neighbours_used := s2.neighbours_used, neighbour_hint := s2.neighbour_hint, keep_ms := s2.keep_ms, unreachable_ms := s2.unreachable_ms,
                    nd := {
                      own := n3.own, own_len := n3.own_len, cache := n3.cache, routers := n3.routers,
                      base_reachable_ms := n3.base_reachable_ms, reachable_ms := n3.reachable_ms,
                      retrans_ms := n3.retrans_ms, cur_hop_limit := n3.cur_hop_limit,
                      link_mtu := n3.link_mtu, dad_transmits := n3.dad_transmits,
                      solicitations := n3.solicitations,
                      solicit_at := sol3, random := n3.random, nonces := n3.nonces, generation := n3.generation,
                      dests := n3.dests, enabled := n3.enabled, enabled_at := n3.enabled_at,
                      rs_delay := n3.rs_delay, last_rs := n3.last_rs, ns_unheld := n3.ns_unheld,
                      dest_next := n3.dest_next },
                    owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len,
                    owed_up := s2.owed_up, owed_up_start := s2.owed_up_start, owed_up_len := s2.owed_up_len,
                    upward_notices := s2.upward_notices,
                    now := s2.now, due := s2.due, arp_due := s2.arp_due, deferred := s2.deferred, last_deferral := s2.last_deferral, prior_deferral := s2.prior_deferral } : ArrayLink) =
                    { s2 with nd := { n3 with solicit_at := sol3 } } := by cases s2; cases n3; rfl
                obtain ⟨d', hd', -, -⟩ := LinkLayerNdCore.next_due_spec { s2 with nd := { n3 with solicit_at := sol3 } }
                  (by change n3.own_len.val ≤ 4; rw [hn3_ownl, hs2_ownl, hs0_ownl]; exact inv.own_len_le)
                rw [hs2_repack, hd', Std.bind_ok] at htim_u
                have hs1_eq_d' : ({
                    medium := s2.medium, receive_limit := s2.receive_limit, device_mtu := s2.device_mtu, address := s2.address, addresses := s2.addresses,
                    addresses_len := s2.addresses_len, ipv4_broadcasts := s2.ipv4_broadcasts, broadcasts_capacity := s2.broadcasts_capacity, broadcasts_len := s2.broadcasts_len,
                    neighbours := s2.neighbours, neighbours_used := s2.neighbours_used, neighbour_hint := s2.neighbour_hint, keep_ms := s2.keep_ms, unreachable_ms := s2.unreachable_ms,
                    nd := {
                      own := n3.own, own_len := n3.own_len, cache := n3.cache, routers := n3.routers,
                      base_reachable_ms := n3.base_reachable_ms, reachable_ms := n3.reachable_ms,
                      retrans_ms := n3.retrans_ms, cur_hop_limit := n3.cur_hop_limit,
                      link_mtu := n3.link_mtu, dad_transmits := n3.dad_transmits,
                      solicitations := n3.solicitations,
                      solicit_at := sol3, random := n3.random, nonces := n3.nonces, generation := n3.generation,
                      dests := n3.dests, enabled := n3.enabled, enabled_at := n3.enabled_at,
                      rs_delay := n3.rs_delay, last_rs := n3.last_rs, ns_unheld := n3.ns_unheld,
                      dest_next := n3.dest_next },
                    owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len,
                    owed_up := s2.owed_up, owed_up_start := s2.owed_up_start, owed_up_len := s2.owed_up_len,
                    upward_notices := s2.upward_notices,
                    now := s2.now, due := d', arp_due := s2.arp_due, deferred := s2.deferred, last_deferral := s2.last_deferral, prior_deferral := s2.prior_deferral } : ArrayLink) =
                    { s2 with nd := { n3 with solicit_at := sol3 }, due := d' } := by cases s2; cases n3; rfl
                rw [hs1_eq_d', ok.injEq] at htim_u; subst htim_u
                refine ⟨_, q1, by rw [ite_eq_left hdue]; exact htim, hs1_now, inv1,
                  by change ∃ o ∈ n3.own.val.take n3.own_len.val, o.state = .Assigned; rw [hn3_own, hn3_ownl, hs2_own, hs2_ownl]; exact hass_s0,
                  by change ∀ nb ∈ n3.cache.val, nb.address ≠ addr; rw [hn3_cache]; exact habs2, ?_, ?_⟩
                · intro hnh
                  by_contra hpos
                  dsimp only at hpos
                  have hac_pos : 0 < activeCount n3.cache.val := by omega
                  unfold activeCount at hac_pos
                  obtain ⟨nb, hnb_mem, hpred⟩ := List.countP_pos_iff.mp hac_pos
                  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hpred
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb_mem
                  have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                  have hnz : (n3.cache.val[j]'hj).address ≠ 0#u128 := hpred.1.1
                  have hnf : (n3.cache.val[j]'hj).failed = false := hpred.1.2
                  have hq := hq1
                  apply hnh; right; left
                  refine ⟨j, hj8, _, List.getElem?_eq_getElem hj, hnz, Or.inr ⟨hnf, ?_⟩⟩
                  cases hrc : (n3.cache.val[j]'hj).entry.reach <;> simp [hrc] at hpred
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · right; right; refine ⟨rfl, ?_⟩
                    by_cases hwn : (n3.cache.val[j]'hj).want_ns = .Nothing
                    · right; right; exact (hq.2.1 _ hnb_mem hnz hnf hwn).2.2 (Or.inr hrc)
                    · left; exact hwn
                · intro hnh nb hnb hnz
                  have hnf : nb.failed = false := by
                    cases hfl : nb.failed with
                    | false => rfl
                    | true =>
                      exfalso
                      have hup0 : s2.owed_up_len.val = 0 := by
                        by_contra hne; exact hnh (Or.inl (by change 0 < s2.owed_up_len.val; omega))
                      have hnb2 : nb ∈ s2.nd.cache.val := by change nb ∈ n3.cache.val at hnb; rwa [hn3_cache] at hnb
                      have hlt := hnf2 hup0 nb hnb2 hnz hfl
                      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                      have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                      exact hnh (Or.inr (Or.inl ⟨j, hj8, _, List.getElem?_eq_getElem hj, hnz, Or.inl ⟨hfl, hlt⟩⟩))
                  have hwn : nb.want_ns = .Nothing := by
                    by_contra hne
                    have hcf := inv1.cache_fields nb hnb hnz
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                    have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                    apply hnh; right; left
                    rcases (hcf.want_ns_sent hne).2 with hrc | hrc
                    · exact ⟨j, hj8, _, List.getElem?_eq_getElem hj, hnz, Or.inr ⟨hnf, Or.inl hrc⟩⟩
                    · exact ⟨j, hj8, _, List.getElem?_eq_getElem hj, hnz, Or.inr ⟨hnf, Or.inr (Or.inr ⟨hrc, Or.inl hne⟩)⟩⟩
                  exact ⟨hnf, hwn, hq1.2.1 nb hnb hnz hnf hwn⟩
              · have hno_failed_s : ∀ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 → nb.failed = false := by
                  intro nb hnb hnz
                  cases hfl : nb.failed with
                  | false => rfl
                  | true =>
                    exfalso
                    have hdb := (inv.due_bound.2.2.1 nb hnb hnz).1
                    have hlt_now : s.now.val < s.due.val := by have : ¬ (s.due.val ≤ s.now.val) := hdue; omega
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                    have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                    exact hhat0 (Or.inr (Or.inl ⟨j, hj8, _, List.getElem?_eq_getElem hj, hnz, Or.inl ⟨hfl, by omega⟩⟩))
                have habs_s : ∀ nb ∈ s.nd.cache.val, nb.address ≠ addr := fun nb hnb heq => by
                  have h1 := (habs_or_failed_s nb hnb heq).1
                  have h2 := hno_failed_s nb hnb (heq ▸ h0)
                  rw [h2] at h1; cases h1
                refine ⟨s, q, by rw [ite_eq_right hdue], rfl, inv, hseed.2 hdue, habs_s, ?_, ?_⟩
                · intro hnh
                  by_contra hpos
                  have hac_pos : 0 < activeCount s.nd.cache.val := by omega
                  unfold activeCount at hac_pos
                  obtain ⟨nb, hnb_mem, hpred⟩ := List.countP_pos_iff.mp hac_pos
                  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hpred
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb_mem
                  have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                  have hnz : (s.nd.cache.val[j]'hj).address ≠ 0#u128 := hpred.1.1
                  have hnf : (s.nd.cache.val[j]'hj).failed = false := hpred.1.2
                  apply hnh; right; left
                  refine ⟨j, hj8, _, List.getElem?_eq_getElem hj, hnz, Or.inr ⟨hnf, ?_⟩⟩
                  cases hrc : (s.nd.cache.val[j]'hj).entry.reach <;> simp [hrc] at hpred
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · right; right; refine ⟨rfl, ?_⟩
                    by_cases hwn : (s.nd.cache.val[j]'hj).want_ns = .Nothing
                    · right; right
                      have hdb := (inv.due_bound.2.2.1 _ hnb_mem hnz).1
                      have hdl := (inv.cache_fields _ hnb_mem hnz).deadline_eq hnf
                      have hlt_now : s.now.val < s.due.val := by have : ¬ (s.due.val ≤ s.now.val) := hdue; omega
                      rw [hdl] at hdb; unfold cacheDeadline at hdb
                      simp only [hwn, hrc] at hdb; unfold activeAt at hdb; omega
                    · left; exact hwn
                · intro hnh nb hnb hnz
                  have hnf := hno_failed_s nb hnb hnz
                  have hwn : nb.want_ns = .Nothing := by
                    by_contra hne
                    have hcf := inv.cache_fields nb hnb hnz
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                    have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                    apply hnh; right; left
                    rcases (hcf.want_ns_sent hne).2 with hrc | hrc
                    · exact ⟨j, hj8, _, List.getElem?_eq_getElem hj, hnz, Or.inr ⟨hnf, Or.inl hrc⟩⟩
                    · exact ⟨j, hj8, _, List.getElem?_eq_getElem hj, hnz, Or.inr ⟨hnf, Or.inr (Or.inr ⟨hrc, Or.inl hne⟩)⟩⟩
                  have hdb := (inv.due_bound.2.2.1 nb hnb hnz).1
                  have hdl := (inv.cache_fields nb hnb hnz).deadline_eq hnf
                  have hlt_now : s.now.val < s.due.val := by have : ¬ (s.due.val ≤ s.now.val) := hdue; omega
                  refine ⟨hnf, hwn, fun hrc => ?_, fun hrc => ?_, fun hrc => ?_⟩
                  · rw [hdl] at hdb; unfold cacheDeadline at hdb
                    simp only [hrc] at hdb; unfold activeAt at hdb; omega
                  · rw [hdl] at hdb; unfold cacheDeadline at hdb
                    simp only [hrc] at hdb; unfold activeAt at hdb; omega
                  · rcases hrc with ⟨hinc, _⟩ | hpr
                    · rw [hdl] at hdb; unfold cacheDeadline at hdb
                      simp only [hwn, hinc] at hdb; unfold activeAt at hdb; omega
                    · rw [hdl] at hdb; unfold cacheDeadline at hdb
                      simp only [hwn, hpr] at hdb; unfold activeAt at hdb; omega
            obtain ⟨s1, q1, hs1_exec, hs1_now, inv1, hass1, habs1, hac1_zero, hq_s1⟩ := hphase1
            rw [hs1_exec, Std.bind_ok] at hres_u
            by_cases hhat1 : HasActiveOrTentative s1
            · exact Or.inl (resolve6_now_preserves_hasActiveOrTentative inv1 addr (hs1_now ▸ hres_u) hhat1)
            · have hres_u' : discovery.Link.resolve6_now Mem s1 s1.now addr = ok s' := hs1_now ▸ hres_u
              unfold discovery.Link.resolve6_now at hres_u'
              simp only [(is_multicast_spec addr).1, Std.bind_ok, hcond_f, Bool.false_eq_true, ↓reduceIte] at hres_u'
              obtain ⟨pl, place_post⟩ := place_spec s1.nd addr
              have hpl := place_post.run
              have hpl_le := place_post.idx_le
              have hpl_lt := place_post.found
              have hpl8 : ¬ (pl < 8#usize) := by
                intro hlt
                obtain ⟨_, nb, hnb_get, hnb_a⟩ := hpl_lt hlt
                exact habs1 nb (List.mem_of_getElem? hnb_get) hnb_a
              rw [hpl, Std.bind_ok, cache_len_eq, Std.bind_ok, ite_eq_right hpl8] at hres_u'
              obtain ⟨asrc1, hasrc1, _, hzero_imp⟩ := assigned_source_spec s1.nd inv1.own_len_le
                (fun i hi o ho => (inv1.own_nonzero i hi o ho).1)
              have hasrc1_nz : asrc1 ≠ 0#u128 := by
                intro heq; obtain ⟨o, ho, hst⟩ := hass1; exact hzero_imp heq o ho hst
              rw [hasrc1, Std.bind_ok, ite_eq_right hasrc1_nz] at hres_u'
              have hup0_s1 : s1.owed_up_len.val = 0 := by
                by_contra hne; exact hhat1 (Or.inl (by omega))
              have hnd0_s1 : pendingNdCount s1 = 0 := by
                by_contra hpos
                have hp : 0 < pendingNdCount s1 := by omega
                unfold pendingNdCount at hp
                obtain ⟨nb, hnb_mem, hpred⟩ := List.countP_pos_iff.mp hp
                have hact : 0 < activeCount s1.nd.cache.val := by
                  unfold activeCount
                  refine List.countP_pos_iff.mpr ⟨nb, hnb_mem, ?_⟩
                  unfold isPendingNd at hpred
                  cases hrc : nb.entry.reach <;> simp [hrc] at hpred ⊢
                  exact hpred
                have := hac1_zero hhat1; omega
              have hcr1 : Link.has_resolution_credit Mem s1 true = ok true := by
                rw [has_resolution_credit_spec s1 true (by omega)]
                have harp := pending_arp_count_le s1
                simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                  Nat.add_zero, hup0_s1, hnd0_s1, Nat.zero_add, ok.injEq, decide_eq_true_eq]
                omega
              rw [hcr1, Std.bind_ok] at hres_u'
              simp only [↓reduceIte] at hres_u'
              rw [is_router_spec, Std.bind_ok] at hres_u'
              let b1 : Bool := decide (addr ≠ 0#u128 ∧ ∃ r ∈ s1.nd.routers.val, r.address = addr)
              obtain ⟨ac, hac_eq, hacv⟩ := active_count_spec s1.nd
              have hac0 : ac.val = 0 := by rw [hacv.1, hac1_zero hhat1]
              obtain ⟨ac1, hac1, hac1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := ac) (y := 1#usize) (usize_add1_bound (by omega)))
              have hac1e : ac1.val = ac.val + 1 := by simpa using hac1v
              have hlt8 : ¬ (ac1 ≥ 8#usize) := by
                intro h; have h8 : (8#usize).val = 8 := rfl; have : 8 ≤ ac1.val := h; omega
              rw [hac_eq, Std.bind_ok, hac1, Std.bind_ok] at hres_u'
              rw [ite_eq_right (by intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hlt8 h.2)] at hres_u'
              rw [claim_of_spec s1 addr .Multicast, Std.bind_ok] at hres_u'
              obtain ⟨v, victim_post⟩ := victim_spec s1.nd (apply6ClaimVal s1 addr .Multicast)
              have hv := victim_post.run
              have hv_le := victim_post.idx_le
              have hv_ne := victim_post.full
              rw [hv, Std.bind_ok] at hres_u'
              by_cases hv8 : v = 8#usize
              · rw [ite_eq_left hv8, ok.injEq] at hres_u'; subst hres_u'
                -- All 8 slots are occupied and protected: by 3-slot pigeonhole against 2 routers,
                -- at least one of slots 0..2 is not a listed router, hence must be `.Reachable`!
                have hlen8 : s1.nd.cache.val.length = 8 := cache_len_8 s1.nd
                have h0_lt : 0 < s1.nd.cache.val.length := by omega
                have h1_lt : 1 < s1.nd.cache.val.length := by omega
                have h2_lt : 2 < s1.nd.cache.val.length := by omega
                let c0 := s1.nd.cache.val[0]'h0_lt
                let c1 := s1.nd.cache.val[1]'h1_lt
                let c2 := s1.nd.cache.val[2]'h2_lt
                have hmem0 : c0 ∈ s1.nd.cache.val := List.getElem_mem h0_lt
                have hmem1 : c1 ∈ s1.nd.cache.val := List.getElem_mem h1_lt
                have hmem2 : c2 ∈ s1.nd.cache.val := List.getElem_mem h2_lt
                have hs0 := hv_ne (by rw [hv8]; rfl) c0 hmem0
                have hs1 := hv_ne (by rw [hv8]; rfl) c1 hmem1
                have hs2 := hv_ne (by rw [hv8]; rfl) c2 hmem2
                have hne01 : c0.address ≠ c1.address := fun heq =>
                  inv1.cache_nodup 0 1 (by decide) (by decide) (by decide) c0 c1
                    (List.getElem?_eq_getElem h0_lt) (List.getElem?_eq_getElem h1_lt) hs0.1 hs1.1 heq
                have hne02 : c0.address ≠ c2.address := fun heq =>
                  inv1.cache_nodup 0 2 (by decide) (by decide) (by decide) c0 c2
                    (List.getElem?_eq_getElem h0_lt) (List.getElem?_eq_getElem h2_lt) hs0.1 hs2.1 heq
                have hne12 : c1.address ≠ c2.address := fun heq =>
                  inv1.cache_nodup 1 2 (by decide) (by decide) (by decide) c1 c2
                    (List.getElem?_eq_getElem h1_lt) (List.getElem?_eq_getElem h2_lt) hs1.1 hs2.1 heq
                have hnonrtr : ∃ nb ∈ s1.nd.cache.val, nb.address ≠ 0#u128 ∧
                    (LinkEffect.claimMostValue (apply6ClaimVal s1 addr .Multicast)).val < (LinkEffect.placeRankValue nb).val := by
                  have hr2 : s1.nd.routers.val.length = 2 := s1.nd.routers.property
                  cases hrl : s1.nd.routers.val with
                  | nil => rw [hrl] at hr2; cases hr2
                  | cons r0 rt =>
                    cases rt with
                    | nil => rw [hrl] at hr2; cases hr2
                    | cons r1 rt2 =>
                      cases rt2 with
                      | cons _ _ => rw [hrl] at hr2; cases hr2
                      | nil =>
                        have hnr : ∀ nb ∈ s1.nd.cache.val, nb.address ≠ r0.address → nb.address ≠ r1.address →
                            nd.Nd.is_router Mem s1.nd nb.address = ok false := by
                          intro nb _ h0' h1'
                          rw [is_router_spec, hrl]
                          simp only [ok.injEq, decide_eq_false_iff_not, List.mem_cons, List.not_mem_nil, or_false]
                          intro ⟨_, r, hr, hreq⟩
                          rcases hr with rfl | rfl
                          · exact h0' hreq.symm
                          · exact h1' hreq.symm
                        by_cases hc0 : c0.address = r0.address ∨ c0.address = r1.address
                        · by_cases hc1 : c1.address = r0.address ∨ c1.address = r1.address
                          · have hc2 : c2.address ≠ r0.address ∧ c2.address ≠ r1.address := by
                              rcases hc0 with h | h <;> rcases hc1 with h' | h'
                              · exact absurd (h.trans h'.symm) hne01
                              · exact ⟨fun e => hne02 (h.trans e.symm), fun e => hne12 (h'.trans e.symm)⟩
                              · exact ⟨fun e => hne12 (h'.trans e.symm), fun e => hne02 (h.trans e.symm)⟩
                              · exact absurd (h.trans h'.symm) hne01
                            rcases hs2.2 with htr | hlt
                            · rw [hnr c2 hmem2 hc2.1 hc2.2, ok.injEq] at htr; cases htr
                            · exact ⟨c2, hmem2, hs2.1, hlt⟩
                          · push Not at hc1
                            rcases hs1.2 with htr | hlt
                            · rw [hnr c1 hmem1 hc1.1 hc1.2, ok.injEq] at htr; cases htr
                            · exact ⟨c1, hmem1, hs1.1, hlt⟩
                        · push Not at hc0
                          rcases hs0.2 with htr | hlt
                          · rw [hnr c0 hmem0 hc0.1 hc0.2, ok.injEq] at htr; cases htr
                          · exact ⟨c0, hmem0, hs0.1, hlt⟩
                obtain ⟨nb, hnb_mem, hnb_nz, hrank_lt⟩ := hnonrtr
                obtain ⟨hnf, hwn, _⟩ := hq_s1 hhat1 nb hnb_mem hnb_nz
                have hcl_ge1 : 1 ≤ (LinkEffect.claimMostValue (apply6ClaimVal s1 addr .Multicast)).val := by
                  unfold apply6ClaimVal; split <;> simp [LinkEffect.claimMostValue]
                have hrc_reach : nb.entry.reach = .Reachable := by
                  have hnot_act : ∀ h : nb.entry.reach = .Incomplete ∨ nb.entry.reach = .Delay ∨ nb.entry.reach = .Probe, False := by
                    intro hact
                    have hpos : 0 < activeCount s1.nd.cache.val := by
                      unfold activeCount
                      refine List.countP_pos_iff.mpr ⟨nb, hnb_mem, ?_⟩
                      rcases hact with hr | hr | hr <;> simp [hnb_nz, hnf, hr]
                    have := hac1_zero hhat1; omega
                  cases hrc : nb.entry.reach with
                  | Reachable => rfl
                  | Incomplete => exact (hnot_act (Or.inl hrc)).elim
                  | Delay => exact (hnot_act (Or.inr (Or.inl hrc))).elim
                  | Probe => exact (hnot_act (Or.inr (Or.inr hrc))).elim
                  | Stale =>
                    unfold LinkEffect.placeRankValue at hrank_lt
                    simp only [hnf, Bool.false_eq_true, ↓reduceIte, hrc, hwn] at hrank_lt
                    have : (1#u8).val = 1 := rfl
                    omega
                exact Or.inr ⟨hq_s1 hhat1, nb, hnb_mem, hnb_nz, hnf, hrc_reach⟩
              · rw [ite_eq_right hv8] at hres_u'
                have hv_lt8 : v.val < 8 := by have : v.val ≠ 8 := fun h => hv8 (UScalar.eq_of_val_eq h); omega
                let rtr : nd.IsRouter := if b1 then .Yes else .No
                have hrtr_eq : (if b1 = true then ok nd.IsRouter.Yes else ok nd.IsRouter.No) = ok rtr := by
                  dsimp only [rtr]; cases b1 <;> rfl
                rw [hrtr_eq, Std.bind_ok] at hres_u'
                have hnud : nd.nud_step none (nd.Event.Send rtr) =
                    ok (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr }, { nd.NO_ACTIONS with solicit := .Multicast }) := by
                  exact LinkEffect.nud_step_none_send rtr
                rw [hnud, Std.bind_ok] at hres_u'
                change discovery.Link.apply6 Mem s1 s1.now addr
                  (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr })
                  { nd.NO_ACTIONS with solicit := .Multicast } discovery.Confirmed.No = ok s' at hres_u'
                obtain ⟨m_a, hm_a⟩ := _root_.Link.Calls.exists_missedAt c q1.nd s1.now.val
                obtain ⟨sa, es_a, qa, happa, _, hpost_a, _, _, _, inv_a⟩ := LinkLayerNdCore.apply6_spec inv1 addr
                  (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr })
                  { nd.NO_ACTIONS with solicit := .Multicast } discovery.Confirmed.No m_a hm_a
                  h0 hm (fun _ _ _ => h1)
                  ⟨fun _ => ⟨_, rfl, rfl⟩, fun h => by simp at h⟩
                  (fun _ _ _ _ => by simp)
                  (by simp [LinkEffect.no_actions_eq])
                  (fun _ nb hnb heq => absurd heq (habs1 nb hnb))
                  (fun _ _ _ => by simp [LinkEffect.no_actions_eq])
                  (fun _ _ _ => Or.inr ⟨⟨v, hv, hv_lt8⟩, by omega⟩)
                  false (fun _ row hmem heq _ => absurd heq (habs1 row hmem))
                rw [happa, ok.injEq] at hres_u'; subst hres_u'
                have hass1_ex : ∃ i < s1.nd.own_len.val, ∃ o, s1.nd.own.val[i]? = some o ∧ o.state = .Assigned := by
                  obtain ⟨o, ho_mem, ho_st⟩ := hass1
                  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho_mem
                  have h4v : (4#usize).val = 4 := rfl
                  have hi_lt : i < s1.nd.own_len.val := by
                    have := inv1.own_len_le; rw [List.length_take, s1.nd.own.property] at hi; omega
                  exact ⟨i, hi_lt, _, by rw [List.getElem_take, List.getElem?_eq_getElem (by rw [s1.nd.own.property]; have := inv1.own_len_le; omega)], ho_st⟩
                obtain ⟨nb', hnb'_mem, hnb'_addr⟩ := hpost_a.target_cache_exists _ rfl (Or.inr ⟨⟨v, hv, hv_lt8⟩, by omega⟩)
                obtain ⟨en', hen'_eq, hnb'_entry, _, hnb'_want⟩ := hpost_a.target_cache_entry nb' hnb'_mem hnb'_addr
                have hwn_mc : nb'.want_ns = .Multicast := hnb'_want hass1_ex (by simp)
                have hnb'_live : nb'.failed = false := by
                  cases hfl : nb'.failed
                  · rfl
                  · have := (inv_a.cache_failed nb' hnb'_mem (hnb'_addr ▸ h0) hfl).2.1
                    rw [hwn_mc] at this; cases this
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'_mem
                have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                left; right; left
                refine ⟨j, hj8, _, List.getElem?_eq_getElem hj, hnb'_addr ▸ h0, Or.inr ⟨hnb'_live, Or.inl ?_⟩⟩
                rw [hnb'_entry]; cases hen'_eq; rfl

end LinkLayerNdBridge
