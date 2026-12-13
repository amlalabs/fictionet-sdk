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
import LinkLayer.Step.Nd.Bridge.Ops.Resolve6Loop0
import LinkLayer.Step.Nd.Bridge.Ops.Resolve6Quiet
import LinkLayer.Step.Nd.Bridge.Ops.Resolve6Stale

/-! # ND Bridge: Instantiating `LinkLayerNdRecv.NdRecvDeps` and `LinkLayerTop.TopDeps`

This file: `resolve6_top_spec`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp LinkLayerNdWire LinkLayerNdCore
open LinkLayerNdRecv LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerNdBridge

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
      · exact resolve6_stale_fill_active inv addr s' es q' resolve6_post hres hnow' inv' a haddr_eq
          hguard hresolve_pres hstale hac7 h1 hhat0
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
                have cache := timers_loop1_quiescent_pure_post.cache_pure
                have notice_limit : s2.upward_notices.val ≤ 32 := by
                  rw [timers_loop1_quiescent_pure_post.notices_eq, hs0_eq]
                  exact inv.upward_notices_le.trans (by decide)
                obtain ⟨n3, loop2⟩ := timers_loop2_pure 2 s2 s0.now 0#usize (by decide) rfl
                  cache.owed_up_start_lt cache.owed_up_len_le notice_limit cache.router_next_lt
                have hn3_own := loop2.own_eq
                have hn3_ownl := loop2.own_len_eq
                have hn3_cache := loop2.cache_eq
                simp only [loop2.run, Std.bind_ok, timerLinkFields, uncurry_apply_pair] at htim_u
                obtain ⟨_, -, htim_u⟩ := result_bind_eq_ok htim_u
                obtain ⟨_, -, htim_u⟩ := result_bind_eq_ok htim_u
                obtain ⟨_, -, htim_u⟩ := result_bind_eq_ok htim_u
                obtain ⟨_, -, htim_u⟩ := result_bind_eq_ok htim_u
                rw [ok.injEq] at htim_u
                subst htim_u
                refine ⟨_, q1, by rw [ite_eq_left hdue]; exact htim, hs1_now, inv1,
                  by change ∃ o ∈ n3.nd.own.val.take n3.nd.own_len.val, o.state = .Assigned; rw [hn3_own, hn3_ownl, hs2_own, hs2_ownl]; exact hass_s0,
                  by change ∀ nb ∈ n3.nd.cache.val, nb.address ≠ addr; rw [hn3_cache]; exact habs2, ?_, ?_⟩
                · intro hnh
                  by_contra hpos
                  dsimp only at hpos
                  have hac_pos : 0 < activeCount n3.nd.cache.val := by omega
                  unfold activeCount at hac_pos
                  obtain ⟨nb, hnb_mem, hpred⟩ := List.countP_pos_iff.mp hac_pos
                  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hpred
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb_mem
                  have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                  have hnz : (n3.nd.cache.val[j]'hj).address ≠ 0#u128 := hpred.1.1
                  have hnf : (n3.nd.cache.val[j]'hj).failed = false := hpred.1.2
                  have hq := hq1
                  apply hnh; right; left
                  refine ⟨j, hj8, _, List.getElem?_eq_getElem hj, hnz, Or.inr ⟨hnf, ?_⟩⟩
                  cases hrc : (n3.nd.cache.val[j]'hj).entry.reach <;> simp [hrc] at hpred
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · right; right; refine ⟨rfl, ?_⟩
                    by_cases hwn : (n3.nd.cache.val[j]'hj).want_ns = .Nothing
                    · right; right; exact (hq.2.1 _ hnb_mem hnz hnf hwn).2.2 (Or.inr hrc)
                    · left; exact hwn
                · intro hnh nb hnb hnz
                  have hnf : nb.failed = false := by
                    cases hfl : nb.failed with
                    | false => rfl
                    | true =>
                      exfalso
                      have hup0 : s2.owed_up_len.val = 0 := by
                        have grows := loop2.len_ge
                        by_contra hne
                        exact hnh (Or.inl (by change 0 < n3.owed_up_len.val; omega))
                      have hnb2 : nb ∈ s2.nd.cache.val := by change nb ∈ n3.nd.cache.val at hnb; rwa [hn3_cache] at hnb
                      have hlt := hnf2 hup0 nb hnb2 hnz hfl
                      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                      have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                      exact hnh (Or.inr (Or.inl ⟨j, hj8, _, List.getElem?_eq_getElem hj, hnz, Or.inl ⟨hfl, by change n3.now.val < _; rwa [loop2.now_eq]⟩⟩))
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
