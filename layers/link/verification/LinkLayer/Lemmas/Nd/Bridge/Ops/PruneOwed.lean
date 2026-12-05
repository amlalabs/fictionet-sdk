import LinkLayer.Inv.State.Builders
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Bridge.Base.CleanAt
import LinkLayer.Lemmas.Nd.Bridge.Base.LiveRow
import LinkLayer.Lemmas.Nd.Bridge.Base.Quiescent
import LinkLayer.Lemmas.Nd.Bridge.Ops.Request
import LinkLayer.Lemmas.Nd.Core.DadTimer
import LinkLayer.Lemmas.Nd.Core.ExpireAnycastOwed
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.PruneOwed
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Lemmas.Progress.Weight
import LinkLayer.Lemmas.StationSend

/-! # ND Bridge: Instantiating `LinkLayerNdRecv.NdRecvDeps` and `LinkLayerTop.TopDeps` -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp LinkLayerNdCore
open LinkLayerNdRecv LinkLayerProgress

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdBridge

/-- `prune_owed_loop0` preserves `HasActiveOrTentative`. -/
private theorem prune_owed_loop0_preserves_hasActiveOrTentative {c : _root_.Link.Calls.Config} :
    ∀ (m : Nat) {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
      (k : Usize), k.val ≤ s.owed_len.val → s.owed_len.val - k.val = m →
      discovery.Link.prune_owed_loop0 Mem s s.now 8#usize k = ok
        (s'.medium, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts,
         s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
         s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
         s'.now, s'.due, s'.unheld_since, s'.arp_due) →
      HasActiveOrTentative s → HasActiveOrTentative s' := by
  intro m; induction m with
  | zero =>
    intro s s' q inv k hk hm hloop hhat
    have hnot : ¬ (k < s.owed_len) := by scalar_tac
    rw [discovery.Link.prune_owed_loop0.eq_1, ite_eq_right hnot, ok.injEq] at hloop
    have : s = s' := by cases s; cases s'; simp only [Prod.mk.injEq] at hloop; rcases hloop with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
    subst this; exact hhat
  | succ m ih =>
    intro s s' q inv k hk hm hloop hhat
    have hlt : k < s.owed_len := by scalar_tac
    have hk8 : k.val < 8 := by have := inv.owed_len_le; omega
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize inv.owed_start_lt hk8 (by decide)
    have hidx8 : idx.val < 8 := by have h8 : (8#usize).val = 8 := rfl; rw [h8] at hidxv; omega
    obtain ⟨item, hitem, -⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, owed_len_8]; exact hidx8))
    obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
    have hk1e : k1.val = k.val + 1 := by simpa using hk1v
    rw [discovery.Link.prune_owed_loop0.eq_1] at hloop
    simp only [ite_eq_left hlt, hidx, Std.bind_ok, bind_tc_ok,
      mem_owed_ref, array_as_ref_eq, hitem] at hloop
    cases item with
    | Arp _ =>
      rw [Std.bind_ok, hk1, Std.bind_ok] at hloop
      exact ih inv k1 (by omega) (by omega) hloop hhat
    | Nd out =>
      dsimp only at hloop
      obtain ⟨oe, hoe, -⟩ := entry_spec s.nd out.destination
      rw [hoe, Std.bind_ok] at hloop
      by_cases hcond : ((out.destination != nd.ALL_NODES) && core.option.Option.is_none oe) = true
      · simp only [hcond, ↓reduceIte] at hloop
        obtain ⟨s1, _, q1, resolve6_now_post⟩ := resolve6_now_spec inv out.destination
        have hrn := resolve6_now_post.run
        have hs1_now := resolve6_now_post.now_eq
        have hs1_olen := resolve6_now_post.owed_len_eq
        have inv1 := resolve6_now_post.inv
        rw [hrn, Std.bind_ok, hk1, Std.bind_ok] at hloop
        have hhat1 := resolve6_now_preserves_hasActiveOrTentative inv out.destination hrn hhat
        exact ih inv1 k1 (by rw [hs1_olen]; omega) (by rw [hs1_olen]; omega) (hs1_now ▸ hloop) hhat1
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hk1] at hloop
        exact ih inv k1 (by omega) (by omega) hloop hhat

/-- `prune_owed` preserves `HasActiveOrTentative`. -/
private theorem prune_owed_preserves_hasActiveOrTentative {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hpr : discovery.Link.prune_owed Mem s s.now = ok s')
    (hhat : HasActiveOrTentative s) :
    HasActiveOrTentative s' := by
  have hphase1 : ∃ s1 q1,
      (if s.now ≥ s.due then discovery.Link.timers Mem s s.now else ok s) = ok s1 ∧
      s1.now = s.now ∧ StateInv c s1 q1 ∧ HasActiveOrTentative s1 := by
    by_cases hdue : s.due ≤ s.now
    · obtain ⟨s1, _, q1, timers_post⟩ := LinkLayerNdCore.timers_spec inv hdue
      have htim := timers_post.run
      have hs1_now := timers_post.now_eq
      have inv1 := timers_post.inv
      exact ⟨s1, q1, by rw [ite_eq_left hdue]; exact htim, hs1_now, inv1,
        timers_preserves_hasActiveOrTentative inv hdue htim hhat⟩
    · exact ⟨s, q, by rw [ite_eq_right hdue], rfl, inv, hhat⟩
  obtain ⟨s1, q1, hs1_exec, hs1_now, inv1, hhat1⟩ := hphase1
  obtain ⟨s2, _, q2, expire_anycast_owed_post⟩ := LinkLayerNdCore.expire_anycast_owed_spec inv1
  have hexp := expire_anycast_owed_post.run
  have hs2_eq := expire_anycast_owed_post.frame
  have hnoexp2 := expire_anycast_owed_post.anycast_fresh
  have inv2 := expire_anycast_owed_post.inv
  have hs2_now : s2.now = s.now := by rw [hs2_eq]; exact hs1_now
  have hhat2 : HasActiveOrTentative s2 := by
    have hnow2 : s2.now = s1.now := by rw [hs2_eq]
    have hnd2 : s2.nd = s1.nd := by rw [hs2_eq]
    rcases hhat1 with h1 | ⟨j, hj8, n, hn_get, hnz, hlive⟩ | ⟨i, hi, o, ho, ht⟩
    · exact Or.inl (by rw [hs2_eq]; exact h1)
    · exact Or.inr (Or.inl ⟨j, hj8, n, by rw [hnd2]; exact hn_get, hnz, by simpa [IsLiveActive, hnow2, hnd2] using hlive⟩)
    · exact Or.inr (Or.inr ⟨i, by rw [hnd2]; exact hi, o, by rw [hnd2]; exact ho, ht⟩)
  have hlen8 : s2.owed.to_slice.len = 8#usize :=
    UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8])
  obtain ⟨s3, _, q3, prune_owed_loop0_post⟩ :=
    prune_owed_loop0_spec s2.owed_len.val inv2 0#usize (Nat.zero_le _) (by simp)
  have hloop0 := prune_owed_loop0_post.run
  have hs3_now := prune_owed_loop0_post.now_eq
  have hs3_owed := prune_owed_loop0_post.owed_eq
  have hs3_os := prune_owed_loop0_post.owed_start_eq
  have hs3_ol := prune_owed_loop0_post.owed_len_eq
  have hloop0_f := prune_owed_loop0_post.fields_kept
  have inv3 := prune_owed_loop0_post.inv
  have hhat3 := prune_owed_loop0_preserves_hasActiveOrTentative s2.owed_len.val inv2 0#usize (Nat.zero_le _) (by simp) hloop0 hhat2
  obtain ⟨s4, -, -, hloop1, -, -, hs4_eq, _, _, _, _, _⟩ :=
    prune_owed_loop1_spec (2 * s3.owed_len.val) inv3 0#usize (Nat.zero_le _) (by simp)
      (fun out hout t0 ht0 => by
        rw [hs3_now, hs2_now, ← hs1_now]
        exact hnoexp2 out (by rwa [← hs3_owed, ← hs3_os, ← hs3_ol]) t0 ht0)
      (fun hmax quiet out hout hne => by
        obtain ⟨hs3_s2, hcache3⟩ := hloop0_f.2.2.2.2.2.2.2.2.2 hmax
        rw [hs3_s2] at hout ⊢
        exact hcache3 quiet out (by simpa using hout) hne)
      (fun _ h => by simp at h)
  unfold discovery.Link.prune_owed at hpr
  rw [hs1_exec, Std.bind_ok, ← hs1_now, hexp, Std.bind_ok, mem_owed_ref,
    Std.bind_ok, hlen8] at hpr
  dsimp only at hpr
  rw [hs1_now, ← hs2_now, hloop0, Std.bind_ok] at hpr
  simp only [uncurry_apply_pair, hloop1, Std.bind_ok, ok.injEq] at hpr
  have hs4_repack : ({
      medium := s3.medium, address := s3.address, addresses := s3.addresses,
      addresses_len := s3.addresses_len, ipv4_broadcasts := s3.ipv4_broadcasts,
      neighbours := s3.neighbours, keep_ms := s3.keep_ms,
      nd := s3.nd, owed := s4.owed, owed_start := s3.owed_start, owed_len := s3.owed_len,
      owed_up := s3.owed_up, owed_up_start := s3.owed_up_start, owed_up_len := s3.owed_up_len,
      now := s3.now, due := s3.due, unheld_since := s3.unheld_since, arp_due := s3.arp_due } : ArrayLink) = s4 := by
    rw [hs4_eq]
  rw [hs4_repack] at hpr; subst hpr
  have hnow4 : s4.now = s3.now := by rw [hs4_eq]
  have hnd4 : s4.nd = s3.nd := by rw [hs4_eq]
  rcases hhat3 with h1 | ⟨j, hj8, n, hn_get, hnz, hlive⟩ | ⟨i, hi, o, ho, ht⟩
  · exact Or.inl (by rw [hs4_eq]; exact h1)
  · exact Or.inr (Or.inl ⟨j, hj8, n, by rw [hnd4]; exact hn_get, hnz, by simpa [IsLiveActive, hnow4, hnd4] using hlive⟩)
  · exact Or.inr (Or.inr ⟨i, by rw [hnd4]; exact hi, o, by rw [hnd4]; exact ho, ht⟩)

/-- `linkLayer.prepare s s.now = ok (none, s'')` preserves `StateInv` (modulo `q''`) and `HasActiveOrTentative`
and gives `∃ w, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max`. -/
theorem prepare_none_wake_ne_max_of_hasActiveOrTentative {c : _root_.Link.Calls.Config}
    {s s'' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hhat : HasActiveOrTentative s)
    (hprep : linkLayer.prepare s s.now = ok (none, s'')) :
    ∃ w : U64, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s s.now = ok (none, s'') at hprep
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at hprep
  rw [advance_spec, Std.bind_ok] at hprep
  have hng : ¬ (callNow s.now > s.now) := not_callNow_gt (Nat.min_le_left _ _)
  have hs_id : ({ s with now := if callNow s.now > s.now then callNow s.now else s.now } : ArrayLink) = s := by
    simp only [hng, ↓reduceIte]
  rw [hs_id] at hprep
  -- Phase 1: `timers`
  have hphase1 : ∃ s2 q2,
      (if s.now ≥ s.due then discovery.Link.timers Mem s s.now else ok s) = ok s2 ∧
      s2.now = s.now ∧ StateInv c s2 q2 ∧ HasActiveOrTentative s2 := by
    by_cases hdue : s.due ≤ s.now
    · obtain ⟨s2, _, q2, timers_post⟩ := LinkLayerNdCore.timers_spec inv hdue
      have htim := timers_post.run
      have hs2_now := timers_post.now_eq
      have inv2 := timers_post.inv
      exact ⟨s2, q2, by rw [ite_eq_left hdue]; exact htim, hs2_now, inv2,
        timers_preserves_hasActiveOrTentative inv hdue htim hhat⟩
    · exact ⟨s, q, by rw [ite_eq_right hdue], rfl, inv, hhat⟩
  obtain ⟨s2, q2, hs2_exec, hs2_now, inv2, hhat2⟩ := hphase1
  rw [hs2_exec, Std.bind_ok] at hprep
  -- Phase 2: `prune_owed`
  have hphase2 : ∃ s3 q3,
      (if s2.owed_len > 0#usize then discovery.Link.prune_owed Mem s2 s.now else ok s2) = ok s3 ∧
      s3.now = s.now ∧ StateInv c s3 q3 ∧ HasActiveOrTentative s3 := by
    by_cases hpos : s2.owed_len > 0#usize
    · obtain ⟨s3, _, q3, prune_owed_post⟩ := LinkLayerNdCore.prune_owed_spec inv2
      have hpr := prune_owed_post.run
      have hs3_now := prune_owed_post.now_eq
      have inv3 := prune_owed_post.inv
      exact ⟨s3, q3, by rw [ite_eq_left hpos, ← hs2_now]; exact hpr, hs3_now.trans hs2_now, inv3,
        prune_owed_preserves_hasActiveOrTentative inv2 hpr hhat2⟩
    · exact ⟨s2, q2, by rw [ite_eq_right hpos], hs2_now, inv2, hhat2⟩
  obtain ⟨s3, q3, hs3_exec, hs3_now, inv3, hhat3⟩ := hphase2
  rw [hs3_exec, Std.bind_ok] at hprep
  obtain ⟨ready, hready, -⟩ := LinkLayerProgress.ready_owed_offset_spec s3 inv3.owed_start_lt inv3.owed_len_le
  rw [hready, Std.bind_ok] at hprep
  by_cases hreq_eq : ready = s3.owed_len
  · rw [ite_eq_left hreq_eq] at hprep
    -- Both branches (`s.now ≥ s3.due` and `¬ s.now ≥ s3.due`) end with optional `due := next_due` + optional `request_header = none`!
    -- Helper: finishing from any `s4` with `StateInv c s4 q3` and `HasActiveOrTentative s4`
    have hfinish : ∀ (s4 : ArrayLink), StateInv c s4 q3 → HasActiveOrTentative s4 →
        (if s.now < s4.arp_due then ok (none, s4) else Link.request_header Mem s4) = ok (none, s'') →
        ∃ w : U64, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max := by
      intro s4 inv4 hhat4 htail
      by_cases harp : s.now < s4.arp_due
      · rw [ite_eq_left harp, ok.injEq, Prod.mk.injEq] at htail
        obtain ⟨-, rfl⟩ := htail; exact wake_ne_max_of_hasActiveOrTentative inv4 hhat4
      · rw [ite_eq_right harp] at htail
        have hreq_none := request_header_none_exact inv4 htail
        have hs''_eq := hreq_none.fields
        have hquiet_s'' := hreq_none.quiet
        obtain ⟨off, w, wake_eval_post⟩ := wake_eval s'' (by rw [hs''_eq]; exact inv4.owed_start_lt) (by rw [hs''_eq]; exact inv4.owed_len_le)
        have hw := wake_eval_post.wake_run
        have hw_eq := wake_eval_post.wake_eq
        obtain ⟨off4, w4, wake_eval_post⟩ := wake_eval s4 inv4.owed_start_lt inv4.owed_len_le
        have hw4 := wake_eval_post.wake_run
        have hw4_eq := wake_eval_post.wake_eq
        obtain ⟨w4', hw4', hne4⟩ := wake_ne_max_of_hasActiveOrTentative inv4 hhat4
        rw [hw4, ok.injEq] at hw4'; subst hw4'
        have hs4_due_lt : s4.owed_up_len.val > 0 ∨ s4.due.val < U64.max := by
          rcases hhat4 with hup | ⟨j, hj8, n, hn_get, hnz, hlive⟩ | ⟨i, hi, o, ho, htent⟩
          · exact Or.inl hup
          · right
            have hn := List.mem_of_getElem? hn_get
            have hdb := inv4.due_bound.2.2.1 n hn hnz
            rcases hlive with ⟨hfl, _⟩ | ⟨hnf, hlive⟩
            · have := (inv4.cache_failed n hn hnz hfl).2.2; omega
            · have hact : n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨ n.entry.reach = .Probe :=
                hlive.imp_right (fun h => h.imp_right (fun h2 => h2.1))
              by_cases hwn : n.want_ns = .Nothing
              · have hdl := (inv4.cache_fields n hn hnz).2.2.2.2.2.2.2.2.1 hnf
                have hlt : n.deadline.val < U64.max := by
                  rw [hdl]; unfold cacheDeadline
                  rcases hact with h | h | h <;> simp only [h, hwn] <;> (unfold activeAt; have := u64_max_nat; omega)
                omega
              · have := hdb.2 hwn; unfold activeAt at this; have := u64_max_nat; omega
          · right; have hdb := inv4.due_bound.2.1 i hi o ho htent
            have hdad := inv4.own_dad_inv i hi o ho htent
            have hlt : o.deadline.val < U64.max := by
              have hle1 : o.dad.sent.val ≤ 1 := hdad.1
              by_cases hs0 : o.dad.sent.val = 0
              · rw [(hdad.2.2.2.1 hs0).2]; unfold activeAt; have := u64_max_nat; omega
              · rw [(hdad.2.2.2.2 (by omega)).2.2]; unfold activeAt; have := u64_max_nat; omega
            omega
        refine ⟨w, hw, ?_⟩
        rw [hw_eq]
        split_ifs with h1 h2
        · have h0 : (0#u64).val = 0 := rfl; have := u64_max_nat; omega
        · have hdue_eq : s''.due = s4.due := by rw [hs''_eq]
          have hs''_up0 : s''.owed_up_len.val = 0 := by
            simp only [Bool.or_eq_true, not_or] at h1
            have hng : ¬ (s''.owed_up_len > 0#usize) := fun h => h1.2 (decide_eq_true h)
            have : ¬ (0 < s''.owed_up_len.val) := fun h => hng h
            omega
          have hup_eq : s''.owed_up_len = s4.owed_up_len := by rw [hquiet_s'' hs''_up0]
          have hup0 : s4.owed_up_len.val = 0 := by rw [← hup_eq]; exact hs''_up0
          have hlt_due : s4.due.val < U64.max := hs4_due_lt.elim (fun h => by omega) id
          have : s''.arp_due.val < s''.due.val := h2; rw [hdue_eq] at this; omega
        · have hdue_eq : s''.due = s4.due := by rw [hs''_eq]
          have hs''_up0 : s''.owed_up_len.val = 0 := by
            simp only [Bool.or_eq_true, not_or] at h1
            have hng : ¬ (s''.owed_up_len > 0#usize) := fun h => h1.2 (decide_eq_true h)
            have : ¬ (0 < s''.owed_up_len.val) := fun h => hng h
            omega
          have hup_eq : s''.owed_up_len = s4.owed_up_len := by rw [hquiet_s'' hs''_up0]
          have hup0 : s4.owed_up_len.val = 0 := by rw [← hup_eq]; exact hs''_up0
          have hlt_due : s4.due.val < U64.max := hs4_due_lt.elim (fun h => by omega) id
          rw [hdue_eq]; omega
    by_cases hdue3 : s.now ≥ s3.due
    · rw [ite_eq_left hdue3] at hprep
      obtain ⟨len, hlen, hprep⟩ := result_bind_eq_ok hprep
      by_cases hpos : len > 0#usize
      · rw [ite_eq_left hpos, ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1
      · rw [ite_eq_right hpos] at hprep
        obtain ⟨d4, hd4, hd4_bound, -⟩ := LinkLayerNdCore.next_due_spec s3 inv3.own_len_le
        rw [hd4, Std.bind_ok] at hprep
        let s4 : ArrayLink := { s3 with due := d4 }
        have inv4 : StateInv c s4 q3 :=
          inv3.with_due hd4_bound
        exact hfinish s4 inv4 hhat3 hprep
    · rw [ite_eq_right hdue3] at hprep
      exact hfinish s3 inv3 hhat3 hprep
  · rw [ite_eq_right hreq_eq] at hprep
    -- `else` branch always returns `ok (some _, _)` (or error), never `ok (none, _)`!
    simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok, bind_tc_ok] at hprep
    obtain ⟨idx, -, hprep⟩ := result_bind_eq_ok hprep
    obtain ⟨o, -, hprep⟩ := result_bind_eq_ok hprep
    obtain ⟨l, -, hprep⟩ := result_bind_eq_ok hprep
    rw [ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1

/-- Helper: `has_tentative` returns `ok true` iff some own address `< own_len` is `.Tentative`. -/
theorem has_tentative_true_iff (n : ArrayNd) (hown : n.own_len.val ≤ 4) :
    nd.Nd.has_tentative Mem n = ok true ↔
      ∃ i < n.own_len.val, ∃ o, n.own.val[i]? = some o ∧ o.state = .Tentative := by
  obtain ⟨sl, hsl, hslv, hsll⟩ := owned_spec n hown
  have hsl_len : sl.val.length = n.own_len.val := by rw [hslv, List.length_take, own_len_4]; omega
  have hloop : ∀ (k : Nat) (i : Usize), sl.val.length - i.val = k → i.val ≤ sl.val.length →
      ∃ b : Bool, nd.Nd.has_tentative_loop sl i = ok b ∧
        (b = true ↔ ∃ j, i.val ≤ j ∧ j < sl.val.length ∧ ∃ o, sl.val[j]? = some o ∧ o.state = .Tentative) := by
    intro k; induction k with
    | zero =>
      intro i hk hle
      refine ⟨false, ?_, by simp; intro j hj1 hj2; omega⟩
      rw [nd.Nd.has_tentative_loop.eq_1, ite_eq_right (show ¬ (i < sl.len) by simp [Slice.len, Slice.length]; scalar_tac)]
    | succ k ih =>
      intro i hk hle
      have hlt : i < sl.len := by simp [Slice.len, Slice.length]; scalar_tac
      obtain ⟨o, ho, hov⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec sl i (by simp [Slice.length]; omega))
      have ho_get : sl.val[i.val]? = some o := by rw [List.getElem?_eq_getElem (by omega), hov]
      cases hst : o.state with
      | Tentative =>
        refine ⟨true, ?_, by simp; exact ⟨i.val, le_refl _, by omega, o, ho_get, hst⟩⟩
        rw [nd.Nd.has_tentative_loop.eq_1, ite_eq_left hlt, ho, Std.bind_ok]; simp [hst]
      | Assigned | Duplicate =>
        obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        have hi1e : i1.val = i.val + 1 := by simpa using hi1v
        obtain ⟨b, hb, hbi⟩ := ih i1 (by omega) (by omega)
        refine ⟨b, ?_, ?_⟩
        · rw [nd.Nd.has_tentative_loop.eq_1, ite_eq_left hlt, ho, Std.bind_ok]; simp only [hst, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hi1]; exact hb
        · rw [hbi]; constructor
          · rintro ⟨j, hj1, hj2, o', ho', ht'⟩; exact ⟨j, by omega, hj2, o', ho', ht'⟩
          · rintro ⟨j, hj1, hj2, o', ho', ht'⟩
            by_cases hje : j = i.val
            · subst hje; rw [ho_get, Option.some.injEq] at ho'; subst ho'; rw [hst] at ht'; cases ht'
            · exact ⟨j, by omega, hj2, o', ho', ht'⟩
  unfold nd.Nd.has_tentative; rw [hsl, Std.bind_ok]
  obtain ⟨b, hb, hbi⟩ := hloop sl.val.length 0#usize (by simp) (Nat.zero_le _)
  rw [hb, ok.injEq, hbi]
  constructor
  · rintro ⟨j, _, hj2, o, ho, ht⟩
    rw [hslv, List.getElem?_take_of_lt (by omega)] at ho
    exact ⟨j, by omega, o, ho, ht⟩
  · rintro ⟨j, hj, o, ho, ht⟩
    exact ⟨j, Nat.zero_le _, by omega, o, by rw [hslv, List.getElem?_take_of_lt hj]; exact ho, ht⟩

/-- What `timers_preserves_inactive` gives about `nb1`. -/
structure TimersPreservesInactivePost (s1 : ArrayLink) (k : Nat) (nb : nd.Neighbour6) (nb1 : fictionet_layer_link.nd.Neighbour6) : Prop where
  slot : s1.nd.cache.val[k]? = some nb1
  address_eq : nb1.address = nb.address
  failed_eq : nb1.failed = false
  reach : (nb1.entry.reach = .Stale ∨ nb1.entry.reach = .Reachable)

/-- `timers` preserves any live `.Stale` or `.Reachable` neighbor cache entry at its slot. -/
theorem timers_preserves_inactive {c : _root_.Link.Calls.Config}
    {s s1 : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (htim : discovery.Link.timers Mem s s.now = ok s1)
    {k : Nat} (hk8 : k < 8) {nb : nd.Neighbour6}
    (hnb : s.nd.cache.val[k]? = some nb) (hnz : nb.address ≠ 0#u128)
    (hn_live : nb.failed = false)
    (hstale : nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) :
    ∃ nb1, TimersPreservesInactivePost s1 k nb nb1 := by
  obtain ⟨s0, _, q0, timers_loop0_quiescent_post⟩ :=
    timers_loop0_quiescent s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp)
  have hl0 := timers_loop0_quiescent_post.run
  have hs0_eq := timers_loop0_quiescent_post.frame
  have inv0 := timers_loop0_quiescent_post.inv
  have hs0_now : s0.now = s.now := by rw [hs0_eq]
  have hs0_cache : s0.nd.cache = s.nd.cache := by rw [hs0_eq]
  obtain ⟨s2, timers_loop1_quiescent_pure_post⟩ :=
    timers_loop1_quiescent_pure 8 s0 (cachePure_of_stateInv inv0) 0#usize (by decide) rfl
  have hl1 := timers_loop1_quiescent_pure_post.run
  have hcp2 := timers_loop1_quiescent_pure_post.cache_pure
  have hs2_now := timers_loop1_quiescent_pure_post.now_eq
  have hl1_stale : ∀ (m : Nat) (x : ArrayLink) (hcp : CachePure x) (pl : Usize),
      pl.val ≤ 8 → 8 - pl.val = m →
      (∃ nb0, x.nd.cache.val[k]? = some nb0 ∧ nb0.address = nb.address ∧ nb0.failed = false ∧
        (nb0.entry.reach = .Stale ∨ nb0.entry.reach = .Reachable)) →
      ∀ (y : ArrayLink), discovery.Link.timers_loop1 Mem x x.now pl =
        ok (y.medium, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.neighbours, y.keep_ms,
            y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
            y.now, y.due, y.unheld_since, y.arp_due) →
      ∃ nb1, y.nd.cache.val[k]? = some nb1 ∧ nb1.address = nb.address ∧ nb1.failed = false ∧
        (nb1.entry.reach = .Stale ∨ nb1.entry.reach = .Reachable) := by
    intro m; induction m with
    | zero =>
      intro x _ pl hle hm hxk y hy
      have hnot : ¬ (pl < 8#usize) := fun h => by have : pl.val < 8 := h; omega
      rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok, ite_eq_right hnot, ok.injEq] at hy
      have : x = y := by cases x; cases y; simp only [Prod.mk.injEq] at hy; rcases hy with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
      subst this; exact hxk
    | succ m ih =>
      intro x hcp pl hle hm hxk y hy
      obtain ⟨nb0, hxk0, hnb0a, hnb0l, hnb0r⟩ := hxk
      have hpl8 : pl.val < 8 := by omega
      have hlt : pl < 8#usize := hpl8
      obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec x.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
      have hn_get : x.nd.cache.val[pl.val]? = some n := by
        rw [List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8)]; simp only [Array.val_to_slice] at hnv; rw [hnv]
      obtain ⟨asrc, hasrc⟩ := assigned_source_pure x.nd hcp.own_len_le
      obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := pl) (y := 1#usize) (usize_add1_bound (by omega)))
      have hpl1e : pl1.val = pl.val + 1 := by simpa using hpl1v
      rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok, ite_eq_left hlt,
        mem_cache_ref, Std.bind_ok, hn, Std.bind_ok] at hy
      by_cases hnz_n : n.address ≠ 0#u128
      · have hnz_b : (n.address != 0#u128) = true := by simp [hnz_n]
        cases hwn : n.want_ns with
        | Nothing =>
          have hn_eq : { n with want_ns := nd.Solicit.Nothing } = n := by cases n; simp only at hwn; subst hwn; rfl
          simp only [hnz_b, ↓reduceIte, hwn, Std.bind_ok, hasrc, uncurry_apply_pair,
            not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, Bool.true_and, hn_eq] at hy
          by_cases hdl : n.deadline ≤ x.now
          · simp only [decide_eq_true hdl, ↓reduceIte] at hy
            obtain ⟨x1, neighbour_timer_quiescent_pure_post⟩ :=
              neighbour_timer_quiescent_pure x hcp pl hpl8 n hn_get hnz_n hwn
            have hnt := neighbour_timer_quiescent_pure_post.run
            have hcp1 := neighbour_timer_quiescent_pure_post.cache_pure
            have hx1_now := neighbour_timer_quiescent_pure_post.now_eq
            have hx1_oth := neighbour_timer_quiescent_pure_post.others_kept
            rw [hnt, Std.bind_ok, hpl1, Std.bind_ok] at hy
            have hxk1 : ∃ nb1, x1.nd.cache.val[k]? = some nb1 ∧ nb1.address = nb.address ∧ nb1.failed = false ∧
                (nb1.entry.reach = .Stale ∨ nb1.entry.reach = .Reachable) := by
              by_cases hke : k = pl.val
              · subst hke
                rw [hxk0, Option.some.injEq] at hn_get; subst hn_get
                obtain ⟨nb1, neighbour_timer_inactive_slot_post⟩ :=
                  neighbour_timer_inactive_slot x hcp pl hpl8 nb0 hxk0 hnz_n hnb0l hwn hnb0r x1 hnt
                have hnb1 := neighbour_timer_inactive_slot_post.slot
                have hnb1a := neighbour_timer_inactive_slot_post.address_eq
                have hnb1l := neighbour_timer_inactive_slot_post.failed_eq
                have hnb1r := neighbour_timer_inactive_slot_post.reach
                exact ⟨nb1, hnb1, hnb1a.trans hnb0a, hnb1l, hnb1r⟩
              · exact ⟨nb0, by rw [hx1_oth k hk8 hke]; exact hxk0, hnb0a, hnb0l, hnb0r⟩
            exact ih x1 hcp1 pl1 (by omega) (by omega) hxk1 y (hx1_now ▸ hy)
          · simp only [decide_eq_false hdl, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hpl1] at hy
            exact ih x hcp pl1 (by omega) (by omega) ⟨nb0, hxk0, hnb0a, hnb0l, hnb0r⟩ y hy
        | Multicast | Unicast =>
          obtain ⟨hn_live_n, hrc_ip⟩ := hcp.want_ns_live n (List.mem_of_getElem? hn_get) hnz_n (by rw [hwn]; intro h; cases h)
          have hkne : k ≠ pl.val := by
            intro hke; subst hke; rw [hxk0, Option.some.injEq] at hn_get; subst hn_get
            rcases hrc_ip with h | h <;> rcases hnb0r with h' | h' <;> rw [h'] at h <;> cases h
          by_cases ha0 : asrc = 0#u128
          · obtain ⟨dl_ns, hdl_ns, hdl_nsv, _⟩ := active_at_val (core.num.U64.saturating_add x.now x.nd.retrans_ms)
            have hdl_ns_val : dl_ns.val = activeAt (x.now.val + x.nd.retrans_ms.val) := by
              rw [hdl_nsv, u64_saturating_add_val]; unfold activeAt; simp only [u64_max_nat]; omega
            obtain ⟨⟨entry, back_mut⟩, hidx_mut, hentry_eq, hback_val⟩ := LinkStationSend.ok_of_spec
              (Slice.index_mut_usize_spec x.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
            have hentry_n : entry = n := by rw [hentry_eq]; simp only [Array.val_to_slice] at hnv ⊢; rw [← hnv]
            let nb1 : nd.Neighbour6 := { n with since := x.now, deadline := dl_ns, sent := core.num.U8.saturating_add n.sent 1#u8, want_ns := .Nothing }
            let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack x.nd.cache (back_mut nb1)
            have hc_val : c_arr.val = x.nd.cache.val.set pl.val nb1 := by
              have hb : (back_mut nb1).val = x.nd.cache.val.set pl.val nb1 := by
                rw [hback_val, slice_set_val, Array.val_to_slice]
              exact (arrayMutBack_val x.nd.cache (back_mut nb1) (by rw [hb, List.length_set, cache_len_8]; rfl)).trans hb
            let x1 : ArrayLink := { x with nd := { x.nd with cache := c_arr } }
            simp only [hnz_b, ↓reduceIte, hwn, Std.bind_ok, hasrc, uncurry_apply_pair,
              ha0, decide_true, not_false_eq_true, Bool.and_self, mem_cache_mut, array_as_mut_eq,
              hidx_mut, lift, hentry_n] at hy
            rcases hrc_ip with hr | hr <;>
              simp only [hr, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, ↓reduceIte, hdl_ns, hpl1,
                not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true] at hy <;>
            ( have hcp1 : CachePure x1 := by
                obtain ⟨hr1, hr2, ho, hos, hol, hus, hul, hnd, hdl, hwni⟩ := hcp
                refine ⟨hr1, hr2, ho, hos, hol, hus, hul, ?_, ?_, ?_⟩
                · intro i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
                  change c_arr.val[i]? = some n1 at hn1; change c_arr.val[j]? = some n2 at hn2
                  rw [hc_val] at hn1 hn2
                  by_cases hip : i = pl.val
                  · subst hip; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn1; cases hn1
                    rw [List.getElem?_set_ne hij] at hn2
                    exact hnd pl.val j hpl8 hj hij n n2 hn_get hn2 hnz_n h2nz
                  · by_cases hjp : j = pl.val
                    · subst hjp; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn2; cases hn2
                      rw [List.getElem?_set_ne (Ne.symm hip)] at hn1
                      exact hnd i pl.val hi hpl8 hij n1 n hn1 hn_get h1nz hnz_n
                    · rw [List.getElem?_set_ne (Ne.symm hip)] at hn1; rw [List.getElem?_set_ne (Ne.symm hjp)] at hn2
                      exact hnd i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
                · intro nb' hnb' hnbz' hnb_live' hnbw'; change nb' ∈ c_arr.val at hnb'; rw [hc_val] at hnb'
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'
                  by_cases hjp : j = pl.val
                  · subst hjp; rw [List.getElem_set_self]; unfold cacheDeadline
                    simp only [nb1, hr, hdl_ns_val]; rfl
                  · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz' hnb_live' hnbw' ⊢
                    exact hdl _ (List.getElem_mem (by simpa using hj)) hnbz' hnb_live' hnbw'
                · intro nb' hnb' hnbz' hnbw'; change nb' ∈ c_arr.val at hnb'; rw [hc_val] at hnb'
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'
                  by_cases hjp : j = pl.val
                  · subst hjp; rw [List.getElem_set_self] at hnbw'; exact absurd rfl hnbw'
                  · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz' hnbw' ⊢
                    exact hwni _ (List.getElem_mem (by simpa using hj)) hnbz' hnbw'
              have hxk1 : ∃ nb1, x1.nd.cache.val[k]? = some nb1 ∧ nb1.address = nb.address ∧ nb1.failed = false ∧
                  (nb1.entry.reach = .Stale ∨ nb1.entry.reach = .Reachable) := by
                refine ⟨nb0, ?_, hnb0a, hnb0l, hnb0r⟩
                change c_arr.val[k]? = some nb0; rw [hc_val, List.getElem?_set_ne (Ne.symm hkne)]; exact hxk0
              exact ih x1 hcp1 pl1 (by omega) (by omega) hxk1 y (by simpa [x1, c_arr, nb1] using hy) )
          · simp only [hnz_b, ↓reduceIte, hwn, Std.bind_ok, hasrc, uncurry_apply_pair,
              decide_eq_false ha0, not_false_eq_true, decide_true, Bool.and_false, Bool.false_and,
              Bool.false_eq_true, hpl1] at hy
            exact ih x hcp pl1 (by omega) (by omega) ⟨nb0, hxk0, hnb0a, hnb0l, hnb0r⟩ y hy
      · have hnz_f : (n.address != 0#u128) = false := by simp [Classical.not_not.mp hnz_n]
        simp only [hnz_f, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hpl1] at hy
        exact ih x hcp pl1 (by omega) (by omega) ⟨nb0, hxk0, hnb0a, hnb0l, hnb0r⟩ y hy
  have hs2_k := hl1_stale 8 s0 (cachePure_of_stateInv inv0) 0#usize (by decide) rfl
    ⟨nb, hs0_cache ▸ hnb, rfl, hn_live, hstale⟩ s2 hl1
  unfold discovery.Link.timers at htim
  rw [hl0, Std.bind_ok] at htim
  have hs0_repack : ({
      medium := s0.medium, address := s0.address, addresses := s0.addresses,
      addresses_len := s0.addresses_len, ipv4_broadcasts := s0.ipv4_broadcasts,
      neighbours := s0.neighbours, keep_ms := s0.keep_ms,
      nd := {
        own := s0.nd.own, own_len := s0.nd.own_len, cache := s0.nd.cache, routers := s0.nd.routers,
        base_reachable_ms := s0.nd.base_reachable_ms, reachable_ms := s0.nd.reachable_ms,
        retrans_ms := s0.nd.retrans_ms, cur_hop_limit := s0.nd.cur_hop_limit,
        link_mtu := s0.nd.link_mtu, dad_transmits := s0.nd.dad_transmits,
        loopback := s0.nd.loopback, solicitations := s0.nd.solicitations,
        solicit_at := s0.nd.solicit_at, random := s0.nd.random, generation := s0.nd.generation,
        dests := s0.nd.dests, enabled := s0.nd.enabled, enabled_at := s0.nd.enabled_at,
        rs_delay := s0.nd.rs_delay, last_rs := s0.nd.last_rs, ns_unheld := s0.nd.ns_unheld,
        dest_next := s0.nd.dest_next }
      owed := s0.owed, owed_start := s0.owed_start, owed_len := s0.owed_len,
      owed_up := s0.owed_up, owed_up_start := s0.owed_up_start, owed_up_len := s0.owed_up_len,
      now := s0.now, due := s0.due, unheld_since := s0.unheld_since, arp_due := s0.arp_due } : ArrayLink) = s0 := by
    cases s0 with | mk _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ => cases nd0; rfl
  simp only [uncurry_apply_pair, hs0_repack, ← hs0_now, hl1, Std.bind_ok] at htim
  obtain ⟨n3, timers_loop2_pure_post⟩ :=
    timers_loop2_pure 2 s2.nd s0.now 0#usize (by decide) rfl
  have hl2 := timers_loop2_pure_post.run
  have hn3_ownl := timers_loop2_pure_post.own_len_eq
  have hn3_cache := timers_loop2_pure_post.cache_eq
  rw [hl2, Std.bind_ok] at htim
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
  rw [h1001, Std.bind_ok, elapsed_spec, Std.bind_ok] at htim
  have h1001v : (1001#u64).val = 1001 := rfl
  rw [h1001v, hsol_step, Std.bind_ok] at htim
  have hs2_repack : ({
      medium := s2.medium, address := s2.address, addresses := s2.addresses,
      addresses_len := s2.addresses_len, ipv4_broadcasts := s2.ipv4_broadcasts,
      neighbours := s2.neighbours, keep_ms := s2.keep_ms,
      nd := {
        own := n3.own, own_len := n3.own_len, cache := n3.cache, routers := n3.routers,
        base_reachable_ms := n3.base_reachable_ms, reachable_ms := n3.reachable_ms,
        retrans_ms := n3.retrans_ms, cur_hop_limit := n3.cur_hop_limit,
        link_mtu := n3.link_mtu, dad_transmits := n3.dad_transmits,
        loopback := n3.loopback, solicitations := n3.solicitations,
        solicit_at := sol3, random := n3.random, generation := n3.generation,
        dests := n3.dests, enabled := n3.enabled, enabled_at := n3.enabled_at,
        rs_delay := n3.rs_delay, last_rs := n3.last_rs, ns_unheld := n3.ns_unheld,
        dest_next := n3.dest_next },
      owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len,
      owed_up := s2.owed_up, owed_up_start := s2.owed_up_start, owed_up_len := s2.owed_up_len,
      now := s2.now, due := s2.due, unheld_since := s2.unheld_since, arp_due := s2.arp_due } : ArrayLink) =
      { s2 with nd := { n3 with solicit_at := sol3 } } := by cases s2; cases n3; rfl
  obtain ⟨d', hd', -, -⟩ := LinkLayerNdCore.next_due_spec { s2 with nd := { n3 with solicit_at := sol3 } }
    (by change n3.own_len.val ≤ 4; rw [hn3_ownl]; exact hcp2.own_len_le)
  rw [hs2_repack, hd', Std.bind_ok] at htim
  have hs1_eq_d' : ({
      medium := s2.medium, address := s2.address, addresses := s2.addresses,
      addresses_len := s2.addresses_len, ipv4_broadcasts := s2.ipv4_broadcasts,
      neighbours := s2.neighbours, keep_ms := s2.keep_ms,
      nd := {
        own := n3.own, own_len := n3.own_len, cache := n3.cache, routers := n3.routers,
        base_reachable_ms := n3.base_reachable_ms, reachable_ms := n3.reachable_ms,
        retrans_ms := n3.retrans_ms, cur_hop_limit := n3.cur_hop_limit,
        link_mtu := n3.link_mtu, dad_transmits := n3.dad_transmits,
        loopback := n3.loopback, solicitations := n3.solicitations,
        solicit_at := sol3, random := n3.random, generation := n3.generation,
        dests := n3.dests, enabled := n3.enabled, enabled_at := n3.enabled_at,
        rs_delay := n3.rs_delay, last_rs := n3.last_rs, ns_unheld := n3.ns_unheld,
        dest_next := n3.dest_next },
      owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len,
      owed_up := s2.owed_up, owed_up_start := s2.owed_up_start, owed_up_len := s2.owed_up_len,
      now := s2.now, due := d', unheld_since := s2.unheld_since, arp_due := s2.arp_due } : ArrayLink) =
      { s2 with nd := { n3 with solicit_at := sol3 }, due := d' } := by cases s2; cases n3; rfl
  rw [hs1_eq_d', ok.injEq] at htim; subst htim
  obtain ⟨nb1, hnb1, hnb1a, hnb1l, hnb1r⟩ := hs2_k
  exact ⟨nb1, by change n3.cache.val[k]? = some nb1; rw [hn3_cache]; exact hnb1, hnb1a, hnb1l, hnb1r⟩

def HasHole (cache : Std.Array nd.Neighbour6 8#usize) : Prop :=
  ∃ j < 8, ∃ n, cache.val[j]? = some n ∧ n.address = 0#u128

def HasInc (cache : Std.Array nd.Neighbour6 8#usize) : Prop :=
  ∃ j < 8, ∃ n, cache.val[j]? = some n ∧ n.address ≠ 0#u128 ∧ n.failed = false ∧ n.entry.reach = .Incomplete

def NotExpiredProbe (now retrans : U64) (n : nd.Neighbour6) : Prop :=
  n.address ≠ 0#u128 → n.failed = false → n.entry.reach = .Probe → n.want_ns = .Nothing → n.deadline ≤ now →
  n.sent.val < 3 ∨ now.val < n.since.val + retrans.val

theorem queue_up_preserves_nd_now {s s' : ArrayLink} {b : Bool} {item : OwedUp} {limit : Usize}
    (h : Link.queue_up Mem s item limit = ok (b, s')) :
    s'.nd = s.nd ∧ s'.now = s.now ∧ s'.due = s.due := by
  unfold Link.queue_up at h
  by_cases hlt : s.owed_up_len < limit
  · rw [ite_eq_left hlt] at h
    obtain ⟨_, _, h⟩ := result_bind_eq_ok h
    obtain ⟨_, _, h⟩ := result_bind_eq_ok h
    obtain ⟨_, _, h⟩ := result_bind_eq_ok h
    obtain ⟨_, _, h⟩ := result_bind_eq_ok h
    obtain ⟨_, _, h⟩ := result_bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩
  · rw [ite_eq_right hlt, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩

theorem owe_up_preserves_nd_now {s s' : ArrayLink} {b : Bool} {item : OwedUp}
    (h : Link.owe_up Mem s item = ok (b, s')) :
    s'.nd = s.nd ∧ s'.now = s.now ∧ s'.due = s.due := by
  unfold Link.owe_up at h
  exact queue_up_preserves_nd_now h

theorem pop_owed_preserves_nd_now {s s' : ArrayLink} {item : Owed} {k : Usize}
    (hk : k.val < s.owed_len.val)
    (hpop : Link.pop_owed Mem s k = ok (item, s')) :
    s'.nd = s.nd ∧ s'.now = s.now ∧ s'.due = s.due ∧ s'.owed_len.val + 1 = s.owed_len.val := by
  unfold Link.pop_owed at hpop
  obtain ⟨_, -, hpop⟩ := result_bind_eq_ok hpop
  obtain ⟨_, -, hpop⟩ := result_bind_eq_ok hpop
  obtain ⟨_, -, hpop⟩ := result_bind_eq_ok hpop
  obtain ⟨⟨_, _⟩, -, hpop⟩ := result_bind_eq_ok hpop
  obtain ⟨l1, hl1, hpop⟩ := result_bind_eq_ok hpop
  have hl1v : l1.val + 1 = s.owed_len.val := by
    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Usize.sub_spec (x := s.owed_len) (y := 1#usize) (by scalar_tac))
    rw [hr, ok.injEq] at hl1; subst hl1; have : (1#usize).val = 1 := rfl; omega
  rw [ok.injEq, Prod.mk.injEq] at hpop; rw [← hpop.2]
  exact ⟨rfl, rfl, rfl, hl1v⟩

theorem drop_owed_na_to_preserves_nd_now {s s' : ArrayLink} {dst : U128}
    (h : discovery.Link.drop_owed_na_to Mem s dst = ok s') :
    s'.nd = s.nd ∧ s'.now = s.now ∧ s'.due = s.due := by
  have hloop : ∀ (m : Nat) (x y : ArrayLink) (sz k : Usize),
      k.val ≤ x.owed_len.val → x.owed_len.val - k.val = m →
      discovery.Link.drop_owed_na_to_loop Mem x dst sz k = ok
        (y.medium, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.neighbours, y.keep_ms,
         y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
         y.now, y.due, y.unheld_since, y.arp_due) →
      y.nd = x.nd ∧ y.now = x.now ∧ y.due = x.due := by
    intro m; induction m with
    | zero =>
      intro x y sz k hle hm hl
      rw [discovery.Link.drop_owed_na_to_loop.eq_1, ite_eq_right (show ¬ (k < x.owed_len) by scalar_tac), ok.injEq] at hl
      have same : x = y := congrArg LinkLayerNdCore.linkOfFields hl
      subst y
      exact ⟨rfl, rfl, rfl⟩
    | succ m ih =>
      intro x y sz k hle hm hl
      have hlt : k < x.owed_len := by scalar_tac
      rw [discovery.Link.drop_owed_na_to_loop.eq_1, ite_eq_left hlt] at hl
      obtain ⟨idx, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨item, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨b, -, hl⟩ := result_bind_eq_ok hl
      cases b with
      | true =>
        simp only [↓reduceIte] at hl
        obtain ⟨⟨_, x1⟩, hpop, hl⟩ := result_bind_eq_ok hl
        have hp := pop_owed_preserves_nd_now hlt hpop
        have hrec := ih x1 y sz k (by omega) (by omega) hl
        exact ⟨hrec.1.trans hp.1, hrec.2.1.trans hp.2.1, hrec.2.2.trans hp.2.2.1⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hl
        obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
        have hk1v : k1.val = k.val + 1 := by
          obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
          rw [hr, ok.injEq] at hk1; subst hk1; simpa using hrv
        exact ih x y sz k1 (by omega) (by omega) hl
  unfold discovery.Link.drop_owed_na_to at h
  obtain ⟨sl, -, h⟩ := result_bind_eq_ok h
  obtain ⟨r, hr, h⟩ := result_bind_eq_ok h
  rcases r with ⟨m, a, t, i, ab, t1, i1, n, t2, i2, i3, a1, i4, i5, i6, i7, w, i8⟩
  simp only [uncurry_apply_pair, ok.injEq] at h; subst h
  exact hloop s.owed_len.val s _ sl.len 0#usize (Nat.zero_le _) (by simp) hr

theorem resolve_owed_na_preserves_nd_now {s s' : ArrayLink} {now : U64} {dst : U128} {en : nd.Entry}
    (h : discovery.Link.resolve_owed_na Mem s now dst en = ok s') :
    s'.nd = s.nd ∧ s'.now = s.now ∧ s'.due = s.due := by
  have hloop : ∀ (m : Nat) (x y : ArrayLink) (link : Std.Array U8 6#usize) (sz k : Usize),
      k.val ≤ x.owed_len.val → x.owed_len.val - k.val = m →
      discovery.Link.resolve_owed_na_loop Mem x now dst link sz k = ok
        (y.medium, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.neighbours, y.keep_ms,
         y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
         y.now, y.due, y.unheld_since, y.arp_due) →
      y.nd = x.nd ∧ y.now = x.now ∧ y.due = x.due := by
    intro m; induction m with
    | zero =>
      intro x y link sz k hle hm hl
      rw [discovery.Link.resolve_owed_na_loop.eq_1, ite_eq_right (show ¬ (k < x.owed_len) by scalar_tac), ok.injEq] at hl
      have same : x = y := congrArg LinkLayerNdCore.linkOfFields hl
      subst y
      exact ⟨rfl, rfl, rfl⟩
    | succ m ih =>
      intro x y link sz k hle hm hl
      have hlt : k < x.owed_len := by scalar_tac
      rw [discovery.Link.resolve_owed_na_loop.eq_1, ite_eq_left hlt] at hl
      obtain ⟨idx, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨item, -, hl⟩ := result_bind_eq_ok hl
      cases item with
      | Arp _ =>
        dsimp only at hl
        obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
        have hk1v : k1.val = k.val + 1 := by
          obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
          rw [hr, ok.injEq] at hk1; subst hk1; simpa using hrv
        exact ih x y link sz k1 (by omega) (by omega) hl
      | Nd out =>
        dsimp only at hl
        by_cases hdst : out.destination = dst
        · rw [ite_eq_left hdst] at hl
          obtain ⟨⟨_, expired⟩, -, hl⟩ := result_bind_eq_ok hl
          simp only [uncurry_apply_pair] at hl
          cases expired with
          | true =>
            simp only [↓reduceIte] at hl
            obtain ⟨⟨_, x1⟩, hpop, hl⟩ := result_bind_eq_ok hl
            have hp := pop_owed_preserves_nd_now hlt hpop
            have hrec := ih x1 y link sz k (by omega) (by omega) hl
            exact ⟨hrec.1.trans hp.1, hrec.2.1.trans hp.2.1, hrec.2.2.trans hp.2.2.1⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hl
            obtain ⟨⟨_, back⟩, -, hl⟩ := result_bind_eq_ok hl
            obtain ⟨s2, -, hl⟩ := result_bind_eq_ok hl
            obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
            have hk1v : k1.val = k.val + 1 := by
              obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
              rw [hr, ok.injEq] at hk1; subst hk1; simpa using hrv
            exact ih { x with owed := back s2 } y link sz k1 (by dsimp; omega) (by dsimp; omega) hl
        · rw [ite_eq_right hdst] at hl
          obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
          have hk1v : k1.val = k.val + 1 := by
            obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
            rw [hr, ok.injEq] at hk1; subst hk1; simpa using hrv
          exact ih x y link sz k1 (by omega) (by omega) hl
  unfold discovery.Link.resolve_owed_na at h
  obtain ⟨b, -, h⟩ := result_bind_eq_ok h
  by_cases hskip : ((b || decide (s.owed_len = 0#usize)) || decide (dst = nd.ALL_NODES)) = true
  · simp only [hskip, ↓reduceIte, ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl⟩
  · simp only [hskip, ↓reduceIte] at h
    obtain ⟨sl, -, h⟩ := result_bind_eq_ok h
    obtain ⟨r, hr, h⟩ := result_bind_eq_ok h
    rcases r with ⟨m, a, t, i, ab, t1, i1, n, t2, i2, i3, a1, i4, i5, i6, i7, w, i8⟩
    simp only [uncurry_apply_pair, ok.injEq] at h; subst h
    exact hloop s.owed_len.val s _ en.link sl.len 0#usize (Nat.zero_le _) (by simp) hr

end LinkLayerNdBridge
