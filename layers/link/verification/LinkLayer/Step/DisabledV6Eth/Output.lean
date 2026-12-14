import LinkLayer.Step.DisabledV6Eth.Mtu


/-! # Disabled Ethernet proof: Output -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerTop
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerDisabledV6Eth

/-! ## Section 5: `pull`, `prepare`, `emit`, `unsent` commutation under `DisabledV6EthInv` -/

private theorem retry_after_pop_no_router (s : ArrayLink) (start len : Usize)
    (empty : ∀ r ∈ s.nd.routers.val, r.address = 0#u128)
    (told : s.nd.router_told = 0#u128) (next : s.nd.router_next = 0#usize) :
    LinkEffect.retryAfterPop Mem s { s with owed_up_start := start, owed_up_len := len } =
      ok { s with owed_up_start := start, owed_up_len := len } := by
  let popped : ArrayLink := { s with owed_up_start := start, owed_up_len := len }
  change LinkEffect.retryAfterPop Mem s popped = ok popped
  have same : popped.medium = s.medium := rfl
  cases medium : s.medium with
  | Ip => exact LinkEffect.retryAfterPop_bare Mem medium same
  | Ethernet =>
    rw [LinkEffect.retryAfterPop_ethernet Mem medium same]
    by_cases full : s.owed_up_len = s.upward_notices
    · rw [ite_eq_left full, LinkLayerNdCore.default_router_eq _ (by rw [next]; decide),
        LinkLayerNdCore.selectedRouter_eq_zero empty, told, Std.bind_ok]
      rfl
    · rw [ite_eq_right full]

theorem pull_shadow_comm {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : DisabledV6EthInv c s q) (now : U64) :
    ∀ p s', linkTakes.pull s now = ok (p, s') →
      linkTakes.pull (shadowLink s) now = ok (p, shadowLink s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
  intro p s' h
  change Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = _ at h
  dsimp only [linkTakes]
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at h ⊢
  by_cases hfast : ((s.owed_up_len = 0#usize) && (now < s.due) && (now < s.arp_due)) = true
  · have hfast_sh : (((shadowLink s).owed_up_len = 0#usize) && (now < (shadowLink s).due) &&
      (now < (shadowLink s).arp_due)) = true := hfast
    simp only [hfast, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    simp only [hfast_sh, ↓reduceIte]
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hfast_f : ((s.owed_up_len = 0#usize) && (now < s.due) && (now < s.arp_due)) = false :=
      Bool.eq_false_iff.mpr hfast
    have hfast_sh_f : (((shadowLink s).owed_up_len = 0#usize) && (now < (shadowLink s).due) &&
      (now < (shadowLink s).arp_due)) = false := hfast_f
    simp only [hfast_f, Bool.false_eq_true, ↓reduceIte] at h
    simp only [hfast_sh_f, Bool.false_eq_true, ↓reduceIte]
    unfold Link.pull_owed at h ⊢
    rw [advance_spec s now, Std.bind_ok] at h
    rw [advance_spec (shadowLink s) now, Std.bind_ok]
    let now1 : U64 := if callNow now > s.now then callNow now else s.now
    let s1 : ArrayLink := { s with now := now1 }
    have hsh_s1 : { shadowLink s with now := if callNow now > (shadowLink s).now then callNow now else (shadowLink s).now } = shadowLink s1 := rfl
    rw [hsh_s1]
    have hlt_max : now1.val < U64.max := by
      have hval := advance_now_val s now
      have h1 := inv.now_lt_max
      have h2 : min now.val (U64.max - 1) < U64.max := by have := u64_max_nat; omega
      change now1.val = _ at hval; omega
    have hnot_due : ¬ (now1 >= s.due) := by
      rw [inv.nd_empty.due_max]
      intro hge
      have hge' : (core.num.U64.MAX).val ≤ now1.val := hge
      rw [u64_max_val] at hge'; omega
    have hnot_due' : ¬ (s1.now >= s1.due) := hnot_due
    have hnot_due_sh : ¬ ((shadowLink s1).now >= (shadowLink s1).due) := hnot_due
    rw [ite_eq_right hnot_due', Std.bind_ok] at h
    rw [ite_eq_right hnot_due_sh, Std.bind_ok]
    obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
    have hs3_comm :
        (if (shadowLink s1).now >= (shadowLink s1).arp_due then Link.fail_due_arp Mem (shadowLink s1) (shadowLink s1).now
         else ok (shadowLink s1)) = ok (shadowLink s3) ∧
        s3.device_mtu = s.device_mtu ∧ s3.nd = s.nd ∧ s3.due = s.due ∧
        s3.owed = s.owed ∧ s3.owed_start = s.owed_start ∧ s3.owed_len = s.owed_len := by
      by_cases hdue : now1 >= s.arp_due
      · rw [ite_eq_left hdue] at hs3
        have hdue' : (shadowLink s1).now >= (shadowLink s1).arp_due := hdue
        rw [ite_eq_left hdue']
        unfold Link.fail_due_arp at hs3 ⊢
        exact fail_due_arp_withMtu 1500#u32 now1 8 0#usize s1 s3 (by decide) rfl hs3
      · rw [ite_eq_right hdue] at hs3
        have hdue' : ¬ ((shadowLink s1).now >= (shadowLink s1).arp_due) := hdue
        rw [ite_eq_right hdue']
        rw [ok.injEq] at hs3; subst hs3
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hs3_comm.1, Std.bind_ok]
    by_cases h0 : s3.owed_up_len = 0#usize
    · have h0_sh : (shadowLink s3).owed_up_len = 0#usize := h0
      simp only [h0, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
      simp only [h0_sh, ↓reduceIte]
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, hs3_comm.2.1, hs3_comm.2.2.1, hs3_comm.2.2.2.1,
        hs3_comm.2.2.2.2.1, hs3_comm.2.2.2.2.2.1, hs3_comm.2.2.2.2.2.2⟩
    · have h0_sh : (shadowLink s3).owed_up_len ≠ 0#usize := h0
      simp only [h0, ↓reduceIte] at h
      simp only [h0_sh, ↓reduceIte]
      simp only [array_as_ref_eq, Std.bind_ok] at h ⊢
      obtain ⟨item, hitem, h⟩ := bind_ok_elim h
      rw [show Slice.index_usize (shadowLink s3).owed_up.to_slice (shadowLink s3).owed_up_start = ok item from hitem, Std.bind_ok]
      rw [up_capacity_withMtu]
      obtain ⟨cap, hcap, h⟩ := bind_ok_elim h; rw [hcap, Std.bind_ok]
      obtain ⟨i1, hi1, h⟩ := bind_ok_elim h
      rw [show after (shadowLink s3).owed_up_start cap = ok i1 from hi1, Std.bind_ok]
      obtain ⟨i2, hi2, h⟩ := bind_ok_elim h
      rw [show (shadowLink s3).owed_up_len - 1#usize = ok i2 from hi2, Std.bind_ok]
      have empty : ∀ r ∈ s3.nd.routers.val, r.address = 0#u128 := by
        rw [hs3_comm.2.2.1]
        exact inv.nd_empty.routers_empty
      have told : s3.nd.router_told = 0#u128 := by
        rw [hs3_comm.2.2.1]
        exact inv.nd_empty.router_told_zero
      have next : s3.nd.router_next = 0#usize := by
        rw [hs3_comm.2.2.1]
        exact inv.nd_empty.router_next_zero
      change (do
        let out ← LinkEffect.retryAfterPop Mem s3 { s3 with owed_up_start := i1, owed_up_len := i2 }
        _) = _ at h
      change ((do
        let out ← LinkEffect.retryAfterPop Mem (shadowLink s3)
          { shadowLink s3 with owed_up_start := i1, owed_up_len := i2 }
        _) = _) ∧ _
      rw [retry_after_pop_no_router s3 i1 i2 empty told next, bind_tc_ok] at h
      rw [retry_after_pop_no_router (shadowLink s3) i1 i2 empty told next, bind_tc_ok]
      cases item with
      | Address rep =>
        rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, hs3_comm.2.1, hs3_comm.2.2.1, hs3_comm.2.2.2.1,
          hs3_comm.2.2.2.2.1, hs3_comm.2.2.2.2.2.1, hs3_comm.2.2.2.2.2.2⟩
      | Parameters par =>
        rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, hs3_comm.2.1, hs3_comm.2.2.1, hs3_comm.2.2.2.1,
          hs3_comm.2.2.2.2.1, hs3_comm.2.2.2.2.2.1, hs3_comm.2.2.2.2.2.2⟩
      | Unreachable hop =>
        simp only [lift, Std.bind_ok] at h ⊢
        obtain ⟨sl, hsl, h⟩ := bind_ok_elim h; rw [hsl, Std.bind_ok]
        rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, hs3_comm.2.1, hs3_comm.2.2.1, hs3_comm.2.2.2.1,
          hs3_comm.2.2.2.2.1, hs3_comm.2.2.2.2.2.1, hs3_comm.2.2.2.2.2.2⟩
      | Unreachable4 hop =>
        simp only [lift, Std.bind_ok] at h ⊢
        obtain ⟨sl, hsl, h⟩ := bind_ok_elim h; rw [hsl, Std.bind_ok]
        rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, hs3_comm.2.1, hs3_comm.2.2.1, hs3_comm.2.2.2.1,
          hs3_comm.2.2.2.2.1, hs3_comm.2.2.2.2.2.1, hs3_comm.2.2.2.2.2.2⟩

theorem prepare_shadow_comm {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : DisabledV6EthInv c s q) (now : U64) :
    ∀ o s', linkLayer.prepare s now = ok (o, s') →
      linkLayer.prepare (shadowLink s) now = ok (o, shadowLink s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
  intro o s' h
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now = _ at h
  dsimp only [linkLayer]
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  obtain ⟨s1, hs1_def⟩ : ∃ s1 : ArrayLink, s1 = { s with now := now1 } := ⟨_, rfl⟩
  have hlt_max : now1.val < U64.max := by
    have hval := advance_now_val s now
    have h1 := inv.now_lt_max
    have h2 : min now.val (U64.max - 1) < U64.max := by have := u64_max_nat; omega
    change now1.val = _ at hval; omega
  have hnot_due : ¬ (s1.now >= s1.due) := by
    rw [hs1_def]; change ¬ (now1 >= s.due)
    rw [inv.nd_empty.due_max]
    intro hge
    have hge' : (core.num.U64.MAX).val ≤ now1.val := hge
    rw [u64_max_val] at hge'; omega
  have hpr : LinkEffect.PreparePrune Mem s1 s1.now s1 := by
    by_cases hpos : s1.owed_len > 0#usize
    · exact .owed hpos (prune_owed_noop hnot_due (by rw [hs1_def]; exact inv.shadow.owed_start_lt)
        (by rw [hs1_def]; exact inv.shadow.owed_len_le) (by rw [hs1_def]; exact inv.nd_empty.owed_no_nd))
    · exact .empty hpos
  have hpr_sh : LinkEffect.PreparePrune Mem (shadowLink s1) (shadowLink s1).now (shadowLink s1) := by
    by_cases hpos : s1.owed_len > 0#usize
    · exact .owed hpos (prune_owed_noop hnot_due (by rw [hs1_def]; exact inv.shadow.owed_start_lt)
        (by rw [hs1_def]; exact inv.shadow.owed_len_le) (by rw [hs1_def]; exact inv.nd_empty.owed_no_nd))
    · exact .empty hpos
  have hsettle : LinkEffect.PrepareSettle Mem s now s1 s1 s1 :=
    { advance := by rw [hs1_def]; exact advance_spec s now, timers := .early hnot_due, prune := hpr }
  have hsettle_sh : LinkEffect.PrepareSettle Mem (shadowLink s) now (shadowLink s1) (shadowLink s1) (shadowLink s1) :=
    { advance := by rw [hs1_def]; exact advance_spec (shadowLink s) now, timers := .early hnot_due, prune := hpr_sh }
  have hrun := (LinkEffect.prepare_effect Mem s now o s').mp h
  clear h
  by_cases hheld : LinkEffect.deferredAt s1.deferred s1.now = true
  · obtain ⟨rfl, held⟩ := hrun.held_of hsettle hheld
    rw [held.eq_of_not_due hnot_due]
    exact ⟨(LinkEffect.prepare_effect Mem (shadowLink s) now none (shadowLink s1)).mpr
        (.held hsettle_sh hheld (by
          by_cases hz : (shadowLink s1).owed_len = 0#usize
          · exact .idle hz hnot_due
          · exact .owed hz)),
      by rw [hs1_def], by rw [hs1_def], by rw [hs1_def], by rw [hs1_def], by rw [hs1_def], by rw [hs1_def]⟩
  have hdef : LinkEffect.deferredAt s1.deferred s1.now = false := by simpa using hheld
  by_cases h0 : s1.owed_len = 0#usize
  · have hreq_br := hrun.idle_of hsettle hdef h0 hnot_due
    clear hrun
    cases hreq_br with
    | quiet hlt =>
      exact ⟨(LinkEffect.prepare_effect Mem (shadowLink s) now none (shadowLink s')).mpr
          (.idle hsettle_sh hdef h0 hnot_due (.quiet hlt)),
        by rw [hs1_def], by rw [hs1_def], by rw [hs1_def],
        by rw [hs1_def], by rw [hs1_def], by rw [hs1_def]⟩
    | request hmed hreq =>
      obtain ⟨hreq', hd', hnd', hdue', ho', hos', hol'⟩ :=
        request_header_withMtu 1500#u32 s1 o s' hreq
      exact ⟨(LinkEffect.prepare_effect Mem (shadowLink s) now o (shadowLink s')).mpr
          (.idle hsettle_sh hdef h0 hnot_due (.request hmed hreq')),
        by rw [hd', hs1_def], by rw [hnd', hs1_def], by rw [hdue', hs1_def],
        by rw [ho', hs1_def], by rw [hos', hs1_def], by rw [hol', hs1_def]⟩
  · have start_lt : s1.owed_start.val < 8 := by rw [hs1_def]; exact inv.shadow.owed_start_lt
    obtain ⟨item, hitem, -⟩ := Library.ok_of_spec
      (Slice.index_usize_spec s1.owed.to_slice s1.owed_start
        (by simpa [Slice.length, Array.val_to_slice, s1.owed.property] using start_lt))
    obtain ⟨n_len, post_len⟩ := LinkLayerNdWire.owed_len_of_spec item
    obtain ⟨ho_eq, hs'_eq⟩ := hrun.owed_of hsettle hdef h0 (mem_owed_ref s1.owed) hitem post_len.run
    rw [← ho_eq, ← hs'_eq]
    exact ⟨(LinkEffect.prepare_effect Mem (shadowLink s) now _ (shadowLink s1)).mpr
        (.owed hsettle_sh hdef h0 (mem_owed_ref s1.owed) hitem post_len.run),
      by rw [hs1_def], by rw [hs1_def], by rw [hs1_def], by rw [hs1_def], by rw [hs1_def], by rw [hs1_def]⟩

theorem emit_shadow_comm_raw {s : ArrayLink}
    (hst : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8)
    (hown0 : s.nd.own_len = 0#usize)
    (hce : ∀ nb ∈ s.nd.cache.val, nb.address = 0#u128)
    (hsol : s.nd.solicit_at = core.num.U64.MAX)
    (hno_nd : ∀ out, Owed.Nd out ∉ ringElems s.owed.val s.owed_start.val s.owed_len.val 8)
    (now : U64) (out : Slice U8) :
    ∀ s' out', linkLayer.emit s now out = ok (s', out') →
      linkLayer.emit (shadowLink s) now out = ok (shadowLink s', out') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due := by
  intro s' out' h
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s now out = _ at h
  dsimp only [linkLayer]
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at h ⊢
  rw [advance_spec s now, Std.bind_ok] at h
  rw [advance_spec (shadowLink s) now, Std.bind_ok]
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hsh_s1 : { shadowLink s with now := if callNow now > (shadowLink s).now then callNow now else (shadowLink s).now } = shadowLink s1 := rfl
  rw [hsh_s1]
  by_cases h0 : s.owed_len = 0#usize
  · have h0_1 : s1.owed_len = 0#usize := h0
    have h0_sh : (shadowLink s1).owed_len = 0#usize := h0
    rw [ite_eq_left h0_1] at h
    rw [ite_eq_left h0_sh]
    have hnd_false : ∀ (st : ArrayLink), st.nd.own_len = 0#usize →
        (∀ nb ∈ st.nd.cache.val, nb.address = 0#u128) →
        st.nd.solicit_at = core.num.U64.MAX →
        discovery.Link.write_nd_ready Mem st st.now out = ok (false, st, out) := by
      intro st hown0' hce' hsol'
      obtain ⟨hdad, hns, hrs, -⟩ := nd_ready_idle_raw (now := st.now) hown0' hce' hsol'
      unfold discovery.Link.write_nd_ready
      rw [hdad, Std.bind_ok, ite_eq_right (by rw [hown0']; decide), hns, Std.bind_ok]
      have hcl : nd.Nd.cache_len Mem st.nd = ok 8#usize := by
        unfold nd.Nd.cache_len; simp only [array_as_ref_eq, Std.bind_ok]
        congr 1; exact UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, st.nd.cache.property])
      rw [hcl, Std.bind_ok, ite_eq_right (by decide), hrs, Std.bind_ok]
      rfl
    rw [hnd_false s1 hown0 hce hsol, Std.bind_ok] at h
    rw [hnd_false (shadowLink s1) hown0 hce hsol, Std.bind_ok]
    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨hwr', hd', hnd', hdue', -⟩ := write_request_withMtu 1500#u32 s1 out s' out' h
    exact ⟨hwr', hd', hnd', hdue'⟩
  · have h0_1 : ¬ (s1.owed_len = 0#usize) := h0
    have h0_sh : ¬ ((shadowLink s1).owed_len = 0#usize) := h0
    rw [ite_eq_right h0_1] at h
    rw [ite_eq_right h0_sh]
    obtain ⟨owed, s2, hpop, h⟩ := bind_pair_ok_elim h
    obtain ⟨hpop', hd2, hnd2, hdue2⟩ := pop_owed_withMtu 1500#u32 s1 0#usize owed s2 hpop
    rw [hpop', Std.bind_ok]
    simp only [uncurry_apply_pair] at h ⊢
    have hpos : 0 < s1.owed_len.val := by
      have : s1.owed_len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e); omega
    obtain ⟨item0, s2_0, post_pop⟩ := pop_owed_spec s1 0#usize hst hlen hpos
    cases owed with
    | Nd out_nd =>
      exfalso
      have hmem : Owed.Nd out_nd ∈ ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8 := by
        obtain ⟨rfl, -⟩ := Prod.mk.inj (ok.injEq.mp (post_pop.run.symm.trans hpop))
        rw [post_pop.split]; simp
      exact hno_nd out_nd hmem
    | Arp arp =>
      dsimp only at h ⊢
      obtain ⟨out1, hwa, h⟩ := bind_ok_elim h
      rw [show Link.write_arp Mem (shadowLink s2) arp out = ok out1 from hwa, Std.bind_ok]
      rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, hd2, hnd2, hdue2⟩

theorem emit_shadow_comm {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : DisabledV6EthInv c s q) (now : U64) (out : Slice U8) :
    ∀ s' out', linkLayer.emit s now out = ok (s', out') →
      linkLayer.emit (shadowLink s) now out = ok (shadowLink s', out') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due :=
  emit_shadow_comm_raw (s := s) inv.shadow.owed_start_lt inv.shadow.owed_len_le inv.nd_empty.own_len_zero
    inv.nd_empty.cache_empty inv.nd_empty.solicit_at_max inv.nd_empty.owed_no_nd now out

theorem unsent_shadow_comm {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : DisabledV6EthInv c s q) (now : U64)
    (why : fictionet_interface_datagrams.SendRefusal) :
    ∀ s', linkLayer.unsent s now why = ok s' →
      linkLayer.unsent (shadowLink s) now why = ok (shadowLink s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due := by
  intro s' h
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem s now why = _ at h
  dsimp only [linkLayer]
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent at h ⊢
  rw [advance_spec s now, Std.bind_ok] at h
  rw [advance_spec (shadowLink s) now, Std.bind_ok]
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hsh_s1 : { shadowLink s with now := if callNow now > (shadowLink s).now then callNow now else (shadowLink s).now } = shadowLink s1 := rfl
  rw [hsh_s1]
  by_cases h0 : s.owed_len = 0#usize
  · have h0_1 : s1.owed_len = 0#usize := h0
    have h0_sh : (shadowLink s1).owed_len = 0#usize := h0
    rw [ite_eq_left h0_1] at h
    rw [ite_eq_left h0_sh]
    have hne1 : NdEmpty s1 q := { inv.nd_empty with }
    have hne1_sh : NdEmpty (shadowLink s1) q :=
      { due_max := inv.nd_empty.due_max, own_len_zero := inv.nd_empty.own_len_zero,
        cache_empty := inv.nd_empty.cache_empty, routers_empty := inv.nd_empty.routers_empty,
        router_told_zero := inv.nd_empty.router_told_zero,
        router_next_zero := inv.nd_empty.router_next_zero,
        enabled_no := inv.nd_empty.enabled_no, solicit_at_max := inv.nd_empty.solicit_at_max,
        owed_no_nd := inv.nd_empty.owed_no_nd, q_own_nil := inv.nd_empty.q_own_nil,
        q_dups_nil := inv.nd_empty.q_dups_nil, q_cache_none := inv.nd_empty.q_cache_none,
        q_routers_none := inv.nd_empty.q_routers_none, q_owedNa_nil := inv.nd_empty.q_owedNa_nil,
        q_owedNs_nil := inv.nd_empty.q_owedNs_nil, q_enabled_none := inv.nd_empty.q_enabled_none,
        q_rs_nil := inv.nd_empty.q_rs_nil }
    have hdad : discovery.Link.ready_dad Mem s1 s1.now = ok 0#usize := ready_dad_zero hne1
    have hdad_sh : discovery.Link.ready_dad Mem (shadowLink s1) (shadowLink s1).now = ok 0#usize := ready_dad_zero hne1_sh
    rw [hdad, Std.bind_ok] at h
    rw [hdad_sh, Std.bind_ok]
    have hndad : ¬ (0#usize < s1.nd.own_len) := by rw [inv.nd_empty.own_len_zero]; decide
    have hndad_sh : ¬ (0#usize < (shadowLink s1).nd.own_len) := hndad
    rw [ite_eq_right hndad] at h
    rw [ite_eq_right hndad_sh]
    unfold Link.drop_unsent at h ⊢
    rw [ite_eq_left h0_1] at h
    rw [ite_eq_left h0_sh]
    have hnd0 : discovery.Link.nd_ready_len Mem s1 s1.now = ok 0#usize := nd_ready_len_zero hne1
    have hnd0_sh : discovery.Link.nd_ready_len Mem (shadowLink s1) (shadowLink s1).now = ok 0#usize := nd_ready_len_zero hne1_sh
    rw [hnd0, Std.bind_ok] at h
    rw [hnd0_sh, Std.bind_ok]
    simp only [show ¬ (0#usize > 0#usize) by decide, ↓reduceIte] at h ⊢
    obtain ⟨o_rh, s2, hrh, h⟩ := bind_pair_ok_elim h
    obtain ⟨hrh', hd2, hnd2, hdue2, ho2, hos2, hol2⟩ :=
      request_header_withMtu 1500#u32 s1 o_rh s2 hrh
    rw [hrh', Std.bind_ok]
    simp only [uncurry_apply_pair] at h ⊢
    cases o_rh with
    | none =>
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h ⊢
      subst h; exact ⟨rfl, hd2, hnd2, hdue2⟩
    | some hd =>
      simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, lift, Std.bind_ok] at h ⊢
      by_cases hle_buf : MIN_FRAME ≤ (Array.repeat 96#usize 0#u8).to_slice.len
      · simp only [hle_buf, ↓reduceIte] at h ⊢
        obtain ⟨⟨scr, bk⟩, hscr, h⟩ := bind_ok_elim h
        rw [hscr, Std.bind_ok]; simp only [uncurry_apply_pair] at h ⊢
        obtain ⟨s3, out3, hemit, h⟩ := bind_pair_ok_elim h
        simp only [ok.injEq] at h; subst h
        obtain ⟨hemit', hd3, hnd3, hdue3⟩ :=
          emit_shadow_comm_raw (s := s2)
            (by rw [hos2]; exact inv.shadow.owed_start_lt)
            (by rw [hol2]; exact inv.shadow.owed_len_le)
            (by rw [hnd2]; exact inv.nd_empty.own_len_zero)
            (by rw [hnd2]; exact inv.nd_empty.cache_empty)
            (by rw [hnd2]; exact inv.nd_empty.solicit_at_max)
            (by rw [ho2, hos2, hol2]; exact inv.nd_empty.owed_no_nd)
            s1.now scr s3 out3 hemit
        have hemit'' : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem (shadowLink s2) (shadowLink s1).now scr = ok (shadowLink s3, out3) := hemit'
        rw [hemit'', Std.bind_ok]
        exact ⟨rfl, hd3.trans hd2, hnd3.trans hnd2, hdue3.trans hdue2⟩
      · simp only [hle_buf, ↓reduceIte, ok.injEq] at h ⊢; subst h; exact ⟨rfl, hd2, hnd2, hdue2⟩
  · have h0_1 : ¬ (s1.owed_len = 0#usize) := h0
    have h0_sh : ¬ ((shadowLink s1).owed_len = 0#usize) := h0
    rw [ite_eq_right h0_1] at h
    rw [ite_eq_right h0_sh]
    unfold Link.drop_unsent at h ⊢
    rw [ite_eq_right h0_1] at h
    rw [ite_eq_right h0_sh]
    simp only [array_as_ref_eq, Std.bind_ok, lift] at h ⊢
    obtain ⟨it, hit, h⟩ := bind_ok_elim h
    rw [show (shadowLink s1).owed.to_slice.index_usize (shadowLink s1).owed_start = ok it from hit, Std.bind_ok]
    obtain ⟨len, hlen, h⟩ := bind_ok_elim h; rw [hlen, Std.bind_ok]
    by_cases hle_buf : len ≤ (Array.repeat 96#usize 0#u8).to_slice.len
    · simp only [hle_buf, ↓reduceIte] at h ⊢
      obtain ⟨⟨scr, bk⟩, hscr, h⟩ := bind_ok_elim h
      rw [hscr, Std.bind_ok]; simp only [uncurry_apply_pair] at h ⊢
      obtain ⟨s2, out2, hemit, h⟩ := bind_pair_ok_elim h
      simp only [ok.injEq] at h; subst h
      obtain ⟨hemit', hd2, hnd2, hdue2⟩ :=
        emit_shadow_comm_raw (s := s1)
          inv.shadow.owed_start_lt inv.shadow.owed_len_le inv.nd_empty.own_len_zero
          inv.nd_empty.cache_empty inv.nd_empty.solicit_at_max inv.nd_empty.owed_no_nd
          s1.now scr s2 out2 hemit
      have hemit'' : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem (shadowLink s1) (shadowLink s1).now scr = ok (shadowLink s2, out2) := hemit'
      rw [hemit'', Std.bind_ok]
      exact ⟨rfl, hd2, hnd2, hdue2⟩
    · simp only [hle_buf, ↓reduceIte, ok.injEq] at h ⊢; subst h
      exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Section 6: `MeetsRfc` obligations for `DisabledV6EthRel` -/

/-- The disabled invariant with the deferral mark set or cleared: only the
shadow's `deferred_le` reads it. -/
theorem DisabledV6EthInv.mark {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : DisabledV6EthInv c s q) (d : When)
    (sh : StateInv (shadowCfg c) (shadowLink { s with deferred := d }) (shadowState q)) :
    DisabledV6EthInv c { s with deferred := d } q where
  device_mtu_eq := inv.device_mtu_eq
  station_device_mtu_eq := inv.station_device_mtu_eq
  device_mtu_lt := inv.device_mtu_lt
  s_link_mtu := inv.s_link_mtu
  q_link_mtu := inv.q_link_mtu
  q_ipv6_disabled := inv.q_ipv6_disabled
  q_missed_false := inv.q_missed_false
  now_lt_max := inv.now_lt_max
  nd_empty := { inv.nd_empty with }
  shadow := sh
  cap := inv.cap
  fresh := inv.fresh

/-- Helper: rebuild `DisabledV6EthInv` after an ARP-only transition from `(s, q)` to `(s', q')`. -/
theorem mk_disabled_inv {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q q' : _root_.Link.Calls.State}
    (inv : DisabledV6EthInv c s q)
    (hd : s'.device_mtu = s.device_mtu) (hnd : s'.nd = s.nd) (hdue : s'.due = s.due)
    (hnow_lt : s'.now.val < U64.max)
    (hno_nd : ∀ out, Owed.Nd out ∉ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)
    (hq_mtu : q'.nd.vars.linkMtu = s.device_mtu.val)
    (hq_dis : q'.nd.ipv6Disabled = true) (hq_miss : q'.nd.missedDeadline = false)
    (hq_own : q'.nd.own = []) (hq_dups : q'.dups = [])
    (hq_cache : ∀ a, q'.nd.cache a = none) (hq_routers : ∀ a, q'.nd.routers a = none)
    (hq_ona : q'.nd.owedNa = []) (hq_ons : q'.nd.owedNs = [])
    (hq_en : q'.nd.enabled = none) (hq_rs : q'.nd.rs = [])
    (hsh : StateInv (shadowCfg c) (shadowLink s') (shadowState q'))
    (hcap : ResolutionCapacity (shadowLink s'))
    (hfresh : ∀ ea ∈ q'.arp.table, q'.arp.clock < ea.2 + c.station.timeout) :
    DisabledV6EthInv c s' q' :=
  { device_mtu_eq := by rw [hd]; exact inv.device_mtu_eq
    station_device_mtu_eq := by rw [hd]; exact inv.station_device_mtu_eq
    device_mtu_lt := by rw [hd]; exact inv.device_mtu_lt
    s_link_mtu := by rw [hd, hnd]; exact inv.s_link_mtu
    q_link_mtu := by rw [hd]; exact hq_mtu
    q_ipv6_disabled := hq_dis
    q_missed_false := hq_miss
    now_lt_max := hnow_lt
    nd_empty :=
      { due_max := by rw [hdue]; exact inv.nd_empty.due_max
        own_len_zero := by rw [hnd]; exact inv.nd_empty.own_len_zero
        cache_empty := by rw [hnd]; exact inv.nd_empty.cache_empty
        routers_empty := by rw [hnd]; exact inv.nd_empty.routers_empty
        router_told_zero := by rw [hnd]; exact inv.nd_empty.router_told_zero
        router_next_zero := by rw [hnd]; exact inv.nd_empty.router_next_zero
        enabled_no := by rw [hnd]; exact inv.nd_empty.enabled_no
        solicit_at_max := by rw [hnd]; exact inv.nd_empty.solicit_at_max
        owed_no_nd := hno_nd
        q_own_nil := hq_own
        q_dups_nil := hq_dups
        q_cache_none := hq_cache
        q_routers_none := hq_routers
        q_owedNa_nil := hq_ona
        q_owedNs_nil := hq_ons
        q_enabled_none := hq_en
        q_rs_nil := hq_rs }
    shadow := hsh
    cap := hcap
    fresh := hfresh }

theorem disabled_kept_extend {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {l es : List _root_.Link.Calls.Ev}
    {h xs : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)}
    (hrun : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c) (_root_.Link.Calls.Step c) l q)
    (hes : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hkept : Machines.Calls.Kept (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading l h)
    (hb : es.flatMap (_root_.Link.Calls.rfc c).below = Machines.Calls.tookBelow _root_.Link.Calls.linkReading h xs)
    (ha : es.flatMap (_root_.Link.Calls.rfc c).above = Machines.Calls.tookAbove _root_.Link.Calls.linkReading h xs)
    (hu : List.Forall₂ _root_.Link.Calls.linkReading.up (Machines.Calls.ups xs) (es.flatMap (_root_.Link.Calls.rfc c).up))
    (hd : List.Forall₂ _root_.Link.Calls.linkReading.down (Machines.Calls.downs xs) (es.flatMap (_root_.Link.Calls.rfc c).down)) :
    Machines.Calls.Kept (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading (l ++ es) (h ++ xs) := by
  rw [← linkReading_eq_core] at hkept hb ha hu hd ⊢
  exact kept_extend hrun hes hkept hb ha hu hd

theorem disabled_refused {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {l : List _root_.Link.Calls.Ev} {h} (now : U64) (why : fictionet_interface_packets.Taken)
    (hrel : DisabledV6EthRel c s l h) :
    ∃ s'' es', linkTakes.refused s now why = ok s'' ∧
      DisabledV6EthRel c s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es' ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es'
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
  obtain ⟨q, hrun, hkept, inv⟩ := hrel
  have hst : _root_.Link.Calls.Step c q (.station .taken) q :=
    LinkStep.station_iff.mpr ⟨q.arp, q.nd.missedDeadline,
      { station := rfl, missed := rfl, next := by cases q; rfl, ip_not_nd := fun _ _ _ hc => (by cases hc), medium := Or.inl rfl }⟩
  have hrun' := runs_append hrun (runs_single hst)
  have hkept' := disabled_kept_extend hrun (runs_single hst) hkept
    (xs := [.above (.refusal why)])
    (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
    (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
  exact ⟨s, [.station .taken], rfl, ⟨q, hrun', hkept', inv⟩,
    fun e he => by simp at he; subst he; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
    disabled_onTime hrun' inv _ _⟩

private theorem arpFailureScan_ring {now : U64} {idx : Nat} {s final : ArrayLink} {failed : List U32}
    (scan : ArpFailureScan now idx s final failed) :
    ringElems final.owed_up.val final.owed_up_start.val final.owed_up_len.val 32 =
      ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32 ++
        failed.map OwedUp.Unreachable4 := by
  induction scan with
  | done _ => simp
  | skip _ _ _ ih => exact ih
  | expire step _ ih =>
    rw [ih, step.queue, List.append_assoc]; rfl

/-- `MeetsRfc.pull` for `DisabledV6EthRel`. -/
theorem disabled_pull {c : _root_.Link.Calls.Config} {s l h} (now : U64)
    (hrel : DisabledV6EthRel c s l h) :
    ∃ p s' es, linkTakes.pull s now = ok (p, s') ∧
      DisabledV6EthRel c s' (l ++ es) (h ++ Machines.Calls.pulled p) ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
      ∀ x, p = .Up x → ∀ why, True → ∃ s'' es', linkTakes.refused s' now why = ok s'' ∧
        DisabledV6EthRel c s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
          ((_root_.Link.Calls.rfc c).clock (l ++ es) now) ((_root_.Link.Calls.rfc c).clock (l ++ es) now) := by
  obtain ⟨q, hrun, hkept, inv⟩ := hrel
  by_cases hfast : ((s.owed_up_len = 0#usize) && (now < s.due) && (now < s.arp_due)) = true
  · refine ⟨.Nothing, s, [], ?_, ⟨q, by simpa using hrun, by simpa [Machines.Calls.pulled] using hkept, inv⟩,
      by simp [Machines.Rfc.At], disabled_onTime (es := []) (by simpa using hrun) inv _ _,
      fun _ hc => by cases hc⟩
    change Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = _
    unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
    simp only [hfast, ↓reduceIte]
  · have hfast_f : ((s.owed_up_len = 0#usize) && (now < s.due) && (now < s.arp_due)) = false := Bool.eq_false_iff.mpr hfast
    obtain ⟨es_t, q1, hadv, hnow1_val, hle, hlt_max, hrun_t, hsil_t, hclk1, hnd1, hdups1, inv1⟩ :=
      disabled_tick inv now
    let now1 : U64 := if callNow now > s.now then callNow now else s.now
    let s1 : ArrayLink := { s with now := now1 }
    have hclk_eq := disabled_clock_eq_max hrun inv now
    have hnot_due : ¬ (now1 >= s1.due) := by
      change ¬ (now1 >= s.due)
      rw [inv.nd_empty.due_max]
      intro hge
      have hge' : (core.num.U64.MAX).val ≤ now1.val := hge
      have hlt' : now1.val < U64.max := hlt_max
      rw [u64_max_val] at hge'; omega
    -- Step 2: optional `fail_due_arp` scan
    obtain ⟨s2, es_a, q2, hscan_real, hrun_a, hsil_a, hd2, hnd2, hdue2, hnow2, ho2, hos2, hol2, inv2⟩ :
        ∃ s2 es_a q2,
          (if now1 >= s1.arp_due then Link.fail_due_arp Mem s1 now1 else ok s1) = ok s2 ∧
          Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step c) es_a q2 ∧
          (∀ e ∈ es_a, (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).above e = [] ∧
            (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
            ((_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some now1.val)) ∧
          s2.device_mtu = s1.device_mtu ∧ s2.nd = s1.nd ∧ s2.due = s1.due ∧ s2.now = now1 ∧
          s2.owed = s1.owed ∧ s2.owed_start = s1.owed_start ∧ s2.owed_len = s1.owed_len ∧
          DisabledV6EthInv c s2 q2 := by
      by_cases harp : now1 >= s1.arp_due
      · obtain ⟨s2, failed, hread, trace⟩ := fail_due_arp_read s1 now1 inv1.shadow.owed_up_start_lt inv1.shadow.owed_up_len_le
        obtain ⟨hread_sh, hd2, hnd2, hdue2, ho2, hos2, hol2⟩ :=
          fail_due_arp_withMtu 1500#u32 now1 8 0#usize s1 s2 (by decide) rfl hread
        obtain ⟨s2_sh, failed_sh, hread_sh2, trace_sh⟩ :=
          fail_due_arp_read (shadowLink s1) now1 inv1.shadow.owed_up_start_lt inv1.shadow.owed_up_len_le
        have hs2_sh_eq : s2_sh = shadowLink s2 := ok.injEq.mp (hread_sh2.symm.trans hread_sh)
        subst hs2_sh_eq
        obtain ⟨es_sh, q_sh2, post_a⟩ := arp_failure_scan_runs trace_sh inv1.shadow rfl
        have hring_sh := arpFailureScan_ring trace_sh
        have hou_v4 : ∀ u ∈ q_sh2.nd.owedUp.drop q1.nd.owedUp.length, ∃ nh, u = .unreachable nh ∧ nh.length = 4 := by
          intro u hu
          have hq1_ou : q1.nd.owedUp = (ringElems (shadowLink s1).owed_up.val (shadowLink s1).owed_up_start.val (shadowLink s1).owed_up_len.val 32).map readOwedUp :=
            inv1.shadow.owed_up_eq
          rw [post_a.inv.owed_up_eq, hring_sh, List.map_append, hq1_ou, List.drop_left] at hu
          rw [List.mem_map] at hu
          obtain ⟨item, hmem_i, rfl⟩ := hu
          rw [List.mem_map] at hmem_i
          obtain ⟨addr, -, rfl⟩ := hmem_i
          exact ⟨bytes4 addr, rfl, by simp [bytes4]⟩
        obtain ⟨es_a, hrun_a, hba, haa, hua, hda, hta⟩ :=
          project_arp_runs (c := c) inv1.shadow.bareIp_false inv1.q_ipv6_disabled inv1.q_missed_false
            (List.flatMap_eq_nil_iff.mpr fun e he => (post_a.silent e he).above_nil)
            (List.flatMap_eq_nil_iff.mpr fun e he => (post_a.silent e he).up_nil)
            (fun e he => Or.inl (post_a.silent e he).below_nil)
            (fun e he => Or.inl (post_a.silent e he).down_nil)
            hou_v4 post_a.runs
        let q2 : _root_.Link.Calls.State := { q_sh2 with nd := { q1.nd with owedUp := q_sh2.nd.owedUp } }
        have hnow2 : s2.now = now1 := by
          have := congrArg (·.now) post_a.frame; exact this
        have hsh2 : StateInv (shadowCfg c) (shadowLink s2) (shadowState q2) := by
          have hsh_eq : shadowState q2 = { q_sh2 with nd := { (shadowState q1).nd with owedUp := q_sh2.nd.owedUp } } := rfl
          rw [hsh_eq]
          exact stateInv_replace_nd inv1.shadow post_a.inv
            (by dsimp [shadowLink, withMtu]; rw [hnd2])
            (by dsimp [shadowLink, withMtu]; exact hnow2)
            (congrArg (·.resolution_serial) post_a.frame)
            (by dsimp [shadowLink, withMtu]; rw [ho2, hos2, hol2]; exact inv1.nd_empty.owed_no_nd)
            inv1.nd_empty.q_owedNa_nil
            (LinkLayerProgress.runs_keeps_deferrals post_a.runs
              (LinkLayerProgress.no_deferred_of_below_nil fun e he => (post_a.silent e he).below_nil))
        have hcap2 : ResolutionCapacity (shadowLink s2) :=
          trace_sh.preserves_capacity inv1.cap
        have hdups2 : q2.dups = [] := by
          cases hd : q_sh2.dups with
          | nil => rfl
          | cons x _ =>
            exfalso
            obtain ⟨o, ho, -⟩ := (post_a.inv.dups_mem x.1).mp ⟨x.2, by rw [hd]; exact List.mem_cons_self⟩
            have htake : (shadowLink s2).nd.own.val.take (shadowLink s2).nd.own_len.val = [] := by
              change s2.nd.own.val.take s2.nd.own_len.val = []
              rw [hnd2, inv1.nd_empty.own_len_zero]; rfl
            rw [htake] at ho; cases ho
        -- Flush any newly expired ARP entries (none exist since clock didn't move, so fresh follows from `post_a.inv`)
        obtain ⟨es_f, q2', hrun_f, hsil_f, hclk_f, hfresh_f, hsh2', hnd_f, hdups_f⟩ :=
          disabled_flush_arp hsh2 inv1.q_ipv6_disabled inv1.q_missed_false (by rw [hd2]; exact inv1.q_link_mtu)
            { inv1.nd_empty with
              due_max := by rw [hdue2]; exact inv1.nd_empty.due_max
              own_len_zero := by rw [hnd2]; exact inv1.nd_empty.own_len_zero
              cache_empty := by rw [hnd2]; exact inv1.nd_empty.cache_empty
              routers_empty := by rw [hnd2]; exact inv1.nd_empty.routers_empty
              router_told_zero := by rw [hnd2]; exact inv1.nd_empty.router_told_zero
              router_next_zero := by rw [hnd2]; exact inv1.nd_empty.router_next_zero
              enabled_no := by rw [hnd2]; exact inv1.nd_empty.enabled_no
              solicit_at_max := by rw [hnd2]; exact inv1.nd_empty.solicit_at_max
              owed_no_nd := by rw [ho2, hos2, hol2]; exact inv1.nd_empty.owed_no_nd
              q_dups_nil := hdups2 }
        have inv2 : DisabledV6EthInv c s2 q2' :=
          mk_disabled_inv inv1 hd2 hnd2 hdue2 (by rw [hnow2]; exact hlt_max)
            (by rw [ho2, hos2, hol2]; exact inv1.nd_empty.owed_no_nd)
            (by rw [hnd_f]; exact inv1.q_link_mtu)
            (by rw [hnd_f]; exact inv1.q_ipv6_disabled)
            (by rw [hnd_f]; exact inv1.q_missed_false)
            (by rw [hnd_f]; exact inv1.nd_empty.q_own_nil)
            (by rw [hdups_f]; exact hdups2)
            (by rw [hnd_f]; exact inv1.nd_empty.q_cache_none)
            (by rw [hnd_f]; exact inv1.nd_empty.q_routers_none)
            (by rw [hnd_f]; exact inv1.nd_empty.q_owedNa_nil)
            (by rw [hnd_f]; exact inv1.nd_empty.q_owedNs_nil)
            (by rw [hnd_f]; exact inv1.nd_empty.q_enabled_none)
            (by rw [hnd_f]; exact inv1.nd_empty.q_rs_nil)
            hsh2' hcap2 hfresh_f
        refine ⟨s2, es_a ++ es_f, q2', by rw [ite_eq_left harp]; exact hread, runs_append hrun_a hrun_f,
          fun e he => ?_, hd2, hnd2, hdue2, hnow2, ho2, hos2, hol2, inv2⟩
        rcases List.mem_append.mp he with h1 | h2
        · obtain ⟨e0, he0, hte0⟩ := hta e h1
          exact ⟨List.flatMap_eq_nil_iff.mp (hba.trans (List.flatMap_eq_nil_iff.mpr fun x hx => (post_a.silent x hx).below_nil)) e h1,
            List.flatMap_eq_nil_iff.mp haa e h1,
            List.flatMap_eq_nil_iff.mp hua e h1,
            List.flatMap_eq_nil_iff.mp (hda.trans (List.flatMap_eq_nil_iff.mpr fun x hx => (post_a.silent x hx).down_nil)) e h1,
            by rw [hte0]; exact (post_a.silent e0 he0).time_eq⟩
        · have hs := hsil_f e h2
          have hclk2 : q2.arp.clock = now1.val := by
            have hce2 : q2.arp.clock = s2.now.val := hsh2.clock_eq
            rw [hnow2] at hce2; exact hce2
          exact ⟨hs.below_nil, hs.above_nil, hs.up_nil, hs.down_nil, Or.inr (by rw [← hclk2]; exact hs.time_eq)⟩
      · exact ⟨s1, [], q1, ite_eq_right harp, .nil rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, inv1⟩
    let es_pre := es_t ++ es_a
    have hrun_pre := runs_append hrun_t hrun_a
    have hsil_pre : ∀ e ∈ es_pre, (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).above e = [] ∧
        (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
        ((_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some now1.val) := by
      intro e he
      rcases List.mem_append.mp he with h1 | h2
      · exact hsil_t e h1
      · exact hsil_a e h2
    have hb_pre : es_pre.flatMap (_root_.Link.Calls.rfc c).below = [] :=
      List.flatMap_eq_nil_iff.mpr fun e he => (hsil_pre e he).1
    have ha_pre : es_pre.flatMap (_root_.Link.Calls.rfc c).above = [] :=
      List.flatMap_eq_nil_iff.mpr fun e he => (hsil_pre e he).2.1
    have hu_pre : es_pre.flatMap (_root_.Link.Calls.rfc c).up = [] :=
      List.flatMap_eq_nil_iff.mpr fun e he => (hsil_pre e he).2.2.1
    have hd_pre : es_pre.flatMap (_root_.Link.Calls.rfc c).down = [] :=
      List.flatMap_eq_nil_iff.mpr fun e he => (hsil_pre e he).2.2.2.1
    have hpo_step : linkTakes.pull s now =
        (if s2.owed_up_len = 0#usize then ok (fictionet_core.layer.Pulled.Nothing, s2)
         else do
           let item ← Slice.index_usize s2.owed_up.to_slice s2.owed_up_start
           let cap ← Link.up_capacity Mem s2
           let i ← after s2.owed_up_start cap
           let i1 ← s2.owed_up_len - 1#usize
           let popped := { s2 with owed_up_start := i, owed_up_len := i1 }
           let out ← LinkEffect.retryAfterPop Mem s2 popped
           ok (fictionet_core.layer.Pulled.Up (queuedNotice item), out)) := by
      change Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = _
      unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      simp only [hfast_f, Bool.false_eq_true, ↓reduceIte]
      unfold Link.pull_owed
      rw [hadv, Std.bind_ok]
      have hnd' : ¬ (s1.now >= s1.due) := hnot_due
      rw [ite_eq_right hnd', Std.bind_ok]
      change (do let self3 ← (if now1 ≥ s1.arp_due then Link.fail_due_arp Mem s1 now1 else ok s1); _) = _
      rw [hscan_real, bind_tc_ok]
      split
      · rfl
      · rw [mem_owed_up_ref, Std.bind_ok]
        unfold LinkEffect.retryAfterPop
        congr 1
        funext item
        have packet : core.array.Array.index
            (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
            EMPTY_PACKET () = ok EMPTY_PACKET.to_slice := rfl
        cases media : s2.medium <;> cases item <;>
          simp [queuedNotice, lift, Std.bind_ok, packet]
    by_cases h0 : s2.owed_up_len = 0#usize
    · have hpull : linkTakes.pull s now = ok (.Nothing, s2) := by
        rw [hpo_step, ite_eq_left h0]
      have hrun2 := runs_append hrun hrun_pre
      have hkept2 := disabled_kept_extend hrun hrun_pre hkept (xs := Machines.Calls.pulled .Nothing)
        (by rw [hb_pre]; rfl)
        (by rw [ha_pre]; rfl)
        (by rw [hu_pre]; exact List.Forall₂.nil)
        (by rw [hd_pre]; exact List.Forall₂.nil)
      refine ⟨.Nothing, s2, es_pre, hpull, ⟨q2, hrun2, hkept2, inv2⟩,
        fun e he t' ht' => by
          rw [hclk_eq, ← hnow1_val]
          rcases (hsil_pre e he).2.2.2.2 with hnone | hsome
          · rw [hnone] at ht'; cases ht'
          · rw [hsome] at ht'; exact Option.some.inj ht'.symm,
        disabled_onTime hrun2 inv2 _ _, fun _ hc => by cases hc⟩
    · have hpos : 0 < s2.owed_up_len.val := by
        have : s2.owed_up_len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e); omega
      have hst_lt : s2.owed_up_start.val < 32 := inv2.shadow.owed_up_start_lt
      have hcap_32 : (32#usize).val = 32 := rfl
      obtain ⟨item, hitem, hitem_v⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s2.owed_up.to_slice s2.owed_up_start
          (by simp [Slice.length, Array.val_to_slice, s2.owed_up.property]; scalar_tac))
      simp only [Array.val_to_slice] at hitem_v
      obtain ⟨nxt, hnxt, hnxt_v⟩ := after_spec s2.owed_up_start 32#usize (by omega) (by scalar_tac)
      obtain ⟨len1, hlen1, hlen1_v⟩ := LinkStationSend.ok_of_spec
        (Usize.sub_spec (x := s2.owed_up_len) (y := 1#usize) (by scalar_tac))
      let s3 : ArrayLink := { s2 with owed_up_start := nxt, owed_up_len := len1 }
      have hring_pop :
          ringElems s2.owed_up.val s2.owed_up_start.val s2.owed_up_len.val 32 =
            item :: ringElems s3.owed_up.val s3.owed_up_start.val s3.owed_up_len.val 32 := by
        have hl_eq : s2.owed_up_len.val = len1.val + 1 := by scalar_tac
        have hst_mod : s2.owed_up_start.val % 32 = s2.owed_up_start.val := Nat.mod_eq_of_lt hst_lt
        have hnxt_eq : nxt.val = (s2.owed_up_start.val + 1) % 32 := by rw [hnxt_v, hcap_32]
        rw [hl_eq, ringElems_pop s2.owed_up.val s2.owed_up_start.val len1.val 32 (by omega)]
        simp only [s3, hnxt_eq, hst_mod]
        congr 1
        rw [LinkStationSend.getD_eq _ _ _ (by rw [s2.owed_up.property]; exact hst_lt)]
        exact hitem_v.symm
      have hq2_up : q2.nd.owedUp = readOwedUp item ::
          (ringElems s3.owed_up.val s3.owed_up_start.val s3.owed_up_len.val 32).map readOwedUp := by
        have h_ou : q2.nd.owedUp = (ringElems s2.owed_up.val s2.owed_up_start.val s2.owed_up_len.val 32).map readOwedUp :=
          inv2.shadow.owed_up_eq
        rw [h_ou, hring_pop, List.map_cons]
      let q3 : _root_.Link.Calls.State :=
        { q2 with nd := { q2.nd with owedUp :=
            (ringElems s3.owed_up.val s3.owed_up_start.val s3.owed_up_len.val 32).map readOwedUp } }
      have hstep3 : _root_.Link.Calls.Step c q2 (.up (readOwedUp item) none) q3 :=
        disabled_up_step inv2.nd_empty.q_routers_none inv2.router_told_none hq2_up
      have hsh3 : StateInv (shadowCfg c) (shadowLink s3) (shadowState q3) :=
        (LinkStateFrame.inv_frame inv2.shadow [.owedUpStart, .owedUpLen] [.ndOwedUp]
          (by frame_same)
          (by frame_same)
          (by
            state_frame_rest
            case owedUpStartLt =>
              simp [s3, shadowLink, withMtu, hnxt_v, hcap_32]; exact Nat.mod_lt _ (by decide)
            case owedUpLenLe =>
              have hle2 : s2.owed_up_len.val ≤ 32 := inv2.shadow.owed_up_len_le
              change len1.val ≤ 32; omega
            case owedUpEq => rfl))
      have hcap3 : ResolutionCapacity (shadowLink s3) :=
        inv2.cap.frame rfl rfl (by change len1.val ≤ s2.owed_up_len.val; omega)
      have inv3 : DisabledV6EthInv c s3 q3 :=
        mk_disabled_inv inv2 rfl rfl rfl (by change s2.now.val < U64.max; rw [hnow2]; exact hlt_max)
          inv2.nd_empty.owed_no_nd inv2.q_link_mtu inv2.q_ipv6_disabled inv2.q_missed_false
          inv2.nd_empty.q_own_nil inv2.nd_empty.q_dups_nil inv2.nd_empty.q_cache_none
          inv2.nd_empty.q_routers_none inv2.nd_empty.q_owedNa_nil inv2.nd_empty.q_owedNs_nil
          inv2.nd_empty.q_enabled_none inv2.nd_empty.q_rs_nil hsh3 hcap3 inv2.fresh
      have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
          (es_pre ++ [.up (readOwedUp item) none]) q3 :=
        .snoc hrun_pre hstep3
      have hrun3 := runs_append hrun hrun_es
      have hat3 : (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now)
          (es_pre ++ [.up (readOwedUp item) none]) := by
        intro e he t' ht'
        rw [hclk_eq, ← hnow1_val]
        rcases List.mem_append.mp he with h1 | h2
        · rcases (hsil_pre e h1).2.2.2.2 with hnone | hsome
          · rw [hnone] at ht'; cases ht'
          · rw [hsome] at ht'; exact Option.some.inj ht'.symm
        · simp at h2; subst h2; cases ht'
      have finish_up : ∀ (x : fictionet_interface_packets.ToIp (Slice U8)),
          linkTakes.pull s now = ok (.Up x, s3) →
          _root_.Link.Calls.linkReading.up (.record x) (readOwedUp item) →
          ∃ p s' es, linkTakes.pull s now = ok (p, s') ∧
            DisabledV6EthRel c s' (l ++ es) (h ++ Machines.Calls.pulled p) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
              ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
            ∀ x0, p = .Up x0 → ∀ why, True → ∃ s'' es', linkTakes.refused s' now why = ok s'' ∧
              DisabledV6EthRel c s'' (l ++ es ++ es') (h ++ [.up (.record x0), .above (.refusal why)]) ∧
              (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
              Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
                ((_root_.Link.Calls.rfc c).clock (l ++ es) now) ((_root_.Link.Calls.rfc c).clock (l ++ es) now) := by
        intro x hpull hrel_up
        have hkept3 := disabled_kept_extend hrun hrun_es hkept (xs := Machines.Calls.pulled (.Up x))
          (by rw [List.flatMap_append, hb_pre]; rfl)
          (by rw [List.flatMap_append, ha_pre]; rfl)
          (by
            rw [List.flatMap_append, hu_pre, List.nil_append]
            exact List.Forall₂.cons hrel_up .nil)
          (by rw [List.flatMap_append, hd_pre]; exact List.Forall₂.nil)
        exact ⟨.Up x, s3, es_pre ++ [.up (readOwedUp item) none], hpull, ⟨q3, hrun3, hkept3, inv3⟩,
          hat3, disabled_onTime hrun3 inv3 _ _,
          fun x0 hx0 why _ => by
            cases hx0
            simpa [Machines.Calls.pulled, List.append_assoc] using
              disabled_refused now why ⟨q3, hrun3, hkept3, inv3⟩⟩
      apply finish_up (queuedNotice item)
      · have retry : LinkEffect.retryAfterPop Mem s2 s3 = ok s3 :=
          retry_after_pop_no_router s2 nxt len1 inv2.nd_empty.routers_empty inv2.nd_empty.router_told_zero
            inv2.nd_empty.router_next_zero
        rw [hpo_step, ite_eq_right h0]
        simp only [hitem, up_capacity_spec, hnxt, hlen1, Std.bind_ok]
        change (do
          let out ← LinkEffect.retryAfterPop Mem s2 s3
          ok (fictionet_core.layer.Pulled.Up (queuedNotice item), out)) =
          ok (fictionet_core.layer.Pulled.Up (queuedNotice item), s3)
        rw [retry, Std.bind_ok]
      · cases item with
        | Address report => cases report <;> rfl
        | Parameters _ => rfl
        | Unreachable hop =>
          simp [queuedNotice, readOwedUp, _root_.Link.Calls.linkReading,
            _root_.Link.Calls.linkAddressOf, LinkLayerNdWire.to_be_bytes16_eq]
        | Unreachable4 hop =>
          simp [queuedNotice, readOwedUp, _root_.Link.Calls.linkReading,
            _root_.Link.Calls.linkAddressOf, LinkLayerArp.to_be_bytes4_eq]

/-- `MeetsRfc.want` for `DisabledV6EthRel`. -/
theorem disabled_want {c : _root_.Link.Calls.Config} {s l h} (now : U64)
    (rq : fictionet_interface_packets.Frame U32) (hrel : DisabledV6EthRel c s l h) :
    ∃ s' es, linkLayer.want s now rq = ok s' ∧
      DisabledV6EthRel c s' (l ++ es) h ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
  obtain ⟨q, hrun, hkept, inv⟩ := hrel
  obtain ⟨es_t, q1, hadv, hnow1_val, hle, hlt_max, hrun_t, hsil_t, hclk1, hnd1, hdups1, inv1⟩ :=
    disabled_tick inv now
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hclk_eq := disabled_clock_eq_max hrun inv now
  have hrun1 := runs_append hrun hrun_t
  have ht_b : es_t.flatMap (_root_.Link.Calls.rfc c).below = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).1
  have ht_a : es_t.flatMap (_root_.Link.Calls.rfc c).above = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.1
  have ht_u : es_t.flatMap (_root_.Link.Calls.rfc c).up = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.1
  have ht_d : es_t.flatMap (_root_.Link.Calls.rfc c).down = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.2.1
  have hkept1 : Machines.Calls.Kept (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading (l ++ es_t) h := by
    simpa using disabled_kept_extend hrun hrun_t hkept (xs := [])
      (by rw [ht_b]; rfl) (by rw [ht_a]; rfl) (by rw [ht_u]; exact List.Forall₂.nil) (by rw [ht_d]; exact List.Forall₂.nil)
  have hat1 : (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es_t := fun e he t' ht' => by
    rw [hclk_eq, ← hnow1_val]
    rcases (hsil_t e he).2.2.2.2 with hnone | hsome
    · rw [hnone] at ht'; cases ht'
    · rw [hsome] at ht'; exact Option.some.inj ht'.symm
  have hm_eth : s.medium = .Ethernet := inv.shadow.medium
  have hs_eth : { s with medium := Medium.Ethernet } = s := by
    cases s; simp only at hm_eth ⊢; rw [hm_eth]
  cases hhop : rq.next_hop with
  | V6 a =>
    have hwant : linkLayer.want s now rq = ok s1 := by
      change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem s now rq = _
      unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      rw [hm_eth]
      simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hs_eth, hadv, Std.bind_ok, hhop, lift]
      unfold discovery.Link.resolve6
      obtain ⟨hmcast, -⟩ := LinkLayerNdCore.is_multicast_spec (core.num.U128.from_be_bytes a)
      rw [inv1.ipv6_disabled_true, Std.bind_ok, hmcast, Std.bind_ok]
      simp only [Bool.true_or, ↓reduceIte]; rfl
    exact ⟨s1, es_t, hwant, ⟨q1, hrun1, hkept1, inv1⟩, hat1, disabled_onTime hrun1 inv1 _ _⟩
  | V4 a =>
    let addr := core.num.U32.from_be_bytes a
    obtain ⟨s2_sh, post_r4⟩ := resolve4_spec inv1.shadow addr
    let s2 : ArrayLink := withMtu s.device_mtu s2_sh
    obtain ⟨hr4_real, hd2, hnd2, hdue2, ho2, hos2, hol2⟩ :=
      resolve4_withMtu s.device_mtu (shadowLink s1) s1.now addr s2_sh post_r4.run
    have hs1_eq : withMtu s.device_mtu (shadowLink s1) = s1 := withMtu_self inv1.s_link_mtu
    rw [hs1_eq] at hr4_real
    have hwant : linkLayer.want s now rq = ok s2 := by
      change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem s now rq = _
      unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      rw [hm_eth]
      simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hs_eth, hadv, Std.bind_ok, hhop, lift]
      exact hr4_real
    have hsh_s2 : shadowLink s2 = s2_sh := by
      dsimp only [s2]; rw [shadowLink_withMtu]; dsimp only [shadowLink]
      have hdm : s2_sh.device_mtu = 1500#u32 := hd2
      rw [← hdm]; exact withMtu_self (by rw [hdm, hnd2]; rfl)
    have hnow2 : s2.now = s1.now := congrArg (·.now) post_r4.frame
    have hs2_nd : s2.nd = s1.nd := by
      have h1 : s2.nd = { s2_sh.nd with link_mtu := s.device_mtu } := rfl
      have h2 : (shadowLink s1).nd = { s.nd with link_mtu := 1500#u32 } := rfl
      rw [h1, hnd2, h2]
      have hlm : s.nd.link_mtu = s.device_mtu := inv.s_link_mtu
      dsimp only [s1]
      generalize s.nd = nd0 at hlm ⊢
      cases nd0; simp only at hlm ⊢; subst hlm; rfl
    have inv2 : DisabledV6EthInv c s2 q1 :=
      mk_disabled_inv inv1 rfl hs2_nd
        hdue2 (by rw [hnow2]; exact hlt_max)
        (by dsimp only [s2, withMtu]; rw [ho2, hos2, hol2]; exact inv1.nd_empty.owed_no_nd)
        inv1.q_link_mtu inv1.q_ipv6_disabled inv1.q_missed_false
        inv1.nd_empty.q_own_nil inv1.nd_empty.q_dups_nil inv1.nd_empty.q_cache_none
        inv1.nd_empty.q_routers_none inv1.nd_empty.q_owedNa_nil inv1.nd_empty.q_owedNs_nil
        inv1.nd_empty.q_enabled_none inv1.nd_empty.q_rs_nil
        (by rw [hsh_s2]; exact post_r4.inv)
        (by rw [hsh_s2]; exact LinkLayerResCap.resolve4_preserves_resolution_capacity inv1.cap post_r4.run)
        inv1.fresh
    exact ⟨s2, es_t, hwant, ⟨q1, hrun1, hkept1, inv2⟩, hat1, disabled_onTime hrun1 inv2 _ _⟩


end LinkLayerDisabledV6Eth
