import StackProofs.Top.Glue.PollEntryIpConfiguredExpire6

/-! Exact unified `Ip.expire` loop (`ipConfiguredSendInv_expire`) on
`IpConfiguredSendInv` with nonempty live static routes `r4`/`r6` and arbitrary
legacy IPv4 reassemblies. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open IpLayerExpire
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section ConfiguredExpire

variable {R MB : Usize}

private theorem activeSlots_eq_cfg
    (s : StackDriven.IpState R MB) (ss : Slice reasm.Slot)
    (hss : (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss) :
    activeSlots (ipMem R MB) s = (ss.val.take s.reasm.count.val).countP (fun sl => sl.phase.isActive) := by
  have hex : ∃ ss', (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss' := ⟨ss, hss⟩
  simp only [activeSlots, hex, ↓reduceDIte]
  have h1 := Classical.choose_spec hex
  have h2 : Classical.choose hex = ss := Result.ok_injective (h1.symm.trans hss)
  rw [h2]

private theorem countP_set_false_cfg {α : Type} (p : α → Bool) (x : α) (hx : p x = false) :
    ∀ (l : List α) (i : Nat) (hi : i < l.length), p (l[i]'hi) = true →
      (l.set i x).countP p + 1 = l.countP p
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | a :: xs, 0, _, hp => by
    simp only [List.set_cons_zero, List.countP_cons, hx, Bool.false_eq_true, ↓reduceIte,
      List.getElem_cons_zero] at hp ⊢
    simp only [hp, ↓reduceIte]
  | a :: xs, i + 1, hi, hp => by
    simp only [List.set_cons_succ, List.countP_cons]
    have ih := countP_set_false_cfg p x hx xs i (Nat.lt_of_succ_lt_succ hi) hp
    cases p a <;> simp <;> omega

private theorem take_set_of_lt_cfg {α : Type} (l : List α) (n i : Nat) (x : α) (h : i < n) :
    (l.set i x).take n = (l.take n).set i x := by
  induction l generalizing n i with
  | nil => simp
  | cons a xs ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.set_cons_succ, List.take_succ_cons, List.cons.injEq, true_and]
        exact ih n i (Nat.lt_of_succ_lt_succ h)

private theorem minWake_gt_of_all_cfg (slots : List reasm.Slot) (t : Nat)
    (ht : t < U64.max)
    (hall : ∀ sl ∈ slots, sl.phase.isActive = true → t < slotWake sl.deadline) :
    t < minWake slots U64.max := by
  have haux : ∀ (l : List reasm.Slot) (acc : Nat),
      t < acc → (∀ sl ∈ l, sl.phase.isActive = true → t < slotWake sl.deadline) →
      t < minWake l acc := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons sl rest ih =>
      intro acc hacc hmem
      unfold minWake; simp only [List.foldl_cons]
      apply ih
      · split_ifs with hc
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact hmem sl List.mem_cons_self hc.1
        · exact hacc
      · intro s hs; exact hmem s (List.mem_cons_of_mem _ hs)
  exact haux slots U64.max ht hall

private theorem minWake_exists_le_cfg (slots : List reasm.Slot) (t : Nat)
    (ht : t < U64.max) (hle : minWake slots U64.max ≤ t) :
    ∃ sl ∈ slots, sl.phase.isActive = true ∧ slotWake sl.deadline ≤ t := by
  by_contra hnone
  have hall : ∀ sl ∈ slots, sl.phase.isActive = true → t < slotWake sl.deadline := by
    intro sl hsl hact; by_contra hng; exact hnone ⟨sl, hsl, hact, Nat.le_of_not_lt hng⟩
  have hlt := minWake_gt_of_all_cfg slots t ht hall; omega

/-- Unified postcondition of `Ip.expire` on `IpConfiguredSendInv` with nonempty
live static routes `r4`/`r6` and arbitrary legacy IPv4 reassemblies. -/
structure ConfiguredExpirePost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (eff : U64)
    (s' : StackDriven.IpState R MB) (q' : Whole.State) (expiredCount : Nat) : Prop where
  run : Ip.expire (ipMem R MB) s eff = ok s'
  inv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s' q'
  inv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q'.reasm
  want_wake_eq : s'.host.want_wake = s.host.want_wake
  ident4_wake_eq : s'.host.ident4_wake = s.host.ident4_wake
  deferred_eq : s'.deferred_at = s.deferred_at
  retry_eq : s'.retry = s.retry
  icmp_count_eq : s'.host.icmp.count = s.host.icmp.count
  last6_eq : s'.host.last6 = s.host.last6
  last6_until_eq : s'.host.last6_until = s.host.last6_until
  none_expired : expiredCount = 0 → s' = s ∧ q' = q
  now_eq : expiredCount ≠ 0 → s'.host.now = eff
  active_slots : activeSlots (ipMem R MB) s' + expiredCount = activeSlots (ipMem R MB) s
  icmp_len_le : s'.host.icmp.len.val ≤ s.host.icmp.len.val + expiredCount
  reasm_sub : ∀ kr ∈ q'.reasm, kr ∈ q.reasm
  /-- What is not past its deadline stays. -/
  kept : ∀ kr ∈ q.reasm, eff.val < kr.2.deadline → kr ∈ q'.reasm
  earliest_after : eff.val < U64.max - 1 → eff.val < s'.reasm.earliest.val
  earliest_late : U64.max - 1 ≤ eff.val → U64.max - 1 ≤ s'.reasm.earliest.val
  progress : s.reasm.earliest.val ≤ eff.val → eff.val < U64.max →
    (s.reasm.earliest.val < U64.max - 1 ∨ ∀ kr ∈ q.reasm, kr.2.deadline < U64.max) →
    activeSlots (ipMem R MB) s' < activeSlots (ipMem R MB) s
  not_due : ∀ kr ∈ q'.reasm, eff.val < kr.2.deadline
  grows : Grows q q'
  linkMtu6_eq : q'.linkMtu6 = q.linkMtu6
  pmtu6Slots_eq : q'.pmtu6Slots = q.pmtu6Slots

private def ipTupleCfg (s : StackDriven.IpState R MB) :=
  (s.host, s.reasm.memory, s.reasm.slots, s.reasm.count, s.reasm.data_max, s.reasm.holding, s.reasm.earliest,
    s.deferred_at, s.retry, s.failed_v6)

private theorem ipConfiguredSendInv_expire_loop
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (eff : U64) :
    ∀ (fuel : Nat) (s : StackDriven.IpState R MB) (q : Whole.State) (atIdx : Usize),
      s.reasm.count.val - atIdx.val ≤ fuel → atIdx.val ≤ s.reasm.count.val →
      IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q →
      ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm →
      s.host.now.val ≤ eff.val → eff.val < U64.max →
      (∀ ss, (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss →
        ∀ j < atIdx.val, ∀ (hj : j < ss.val.length),
          (ss.val[j]'hj).phase.isActive = true →
          eff.val < (ss.val[j]'hj).first.val + (ss.val[j]'hj).timeout_ms.val) →
      ∃ s1 q1, ∃ k : Nat,
        Ip.expire_loop (ipMem R MB) s eff atIdx = ok (ipTupleCfg s1) ∧
        IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s1 q1 ∧
        ReasmV6Inv (hostOf c e4 e6 g4 g6) q1.reasm ∧
        s1.host.want_wake = s.host.want_wake ∧ s1.host.ident4_wake = s.host.ident4_wake ∧
        s1.deferred_at = s.deferred_at ∧ s1.retry = s.retry ∧
        s1.host.icmp.count = s.host.icmp.count ∧
        s1.host.last6 = s.host.last6 ∧ s1.host.last6_until = s.host.last6_until ∧
        (k = 0 → s1 = s ∧ q1 = q) ∧ (k ≠ 0 → s1.host.now = eff) ∧
        activeSlots (ipMem R MB) s1 + k = activeSlots (ipMem R MB) s ∧
        s1.host.icmp.len.val ≤ s.host.icmp.len.val + k ∧
        (∀ kr ∈ q1.reasm, kr ∈ q.reasm) ∧ (∀ kr ∈ q.reasm, eff.val < kr.2.deadline → kr ∈ q1.reasm) ∧
        (∀ ss1, (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s1.reasm.slots = ok ss1 →
          ∀ j < s1.reasm.count.val, ∀ (hj : j < ss1.val.length),
            (ss1.val[j]'hj).phase.isActive = true →
            eff.val < (ss1.val[j]'hj).first.val + (ss1.val[j]'hj).timeout_ms.val) ∧
        Grows q q1 ∧ q1.linkMtu6 = q.linkMtu6 ∧ q1.pmtu6Slots = q.pmtu6Slots
  | 0, s, q, atIdx, hfuel, hat_le, hinv, hinv6, _, _, hscan => by
    have hcond_f : ¬ (atIdx < s.reasm.count) := by scalar_tac
    exact ⟨s, q, 0, by rw [Ip.expire_loop]; simp only [hcond_f, ↓reduceIte]; rfl,
      hinv, hinv6, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h,
      by simp, by simp, fun _ hm => hm, fun _ hm _ => hm,
      fun ss1 hss1 j hj hjlen hact => hscan ss1 hss1 j (by omega) hjlen hact,
      grows_refl q, rfl, rfl⟩
  | fuel + 1, s, q, atIdx, hfuel, hat_le, hinv, hinv6, heff_ge, heff_lt, hscan => by
    by_cases hcond : atIdx < s.reasm.count
    · have hat_lt : atIdx.val < s.reasm.count.val := by scalar_tac
      obtain ⟨rcfg, hreasm⟩ := hinv.reasm
      obtain ⟨ss, bs, b, hexp_at⟩ := reasm_expired_at (ipMem R MB) rcfg s.reasm q.reasm atIdx eff hreasm hat_lt
      have hvl := hexp_at.idx_lt; have hexp_post := hexp_at.post
      have hss := hexp_post.slots_ref; have hbs := hexp_post.memory_ref
      have hexp_ok := hexp_post.ok_eq; have hb_iff := hexp_post.expired_iff
      obtain ⟨s1, q1, k1, hstep_ok, hinv1, hinv6_1, hcnt1, hww1, hid1, hdef1, hret1, hic1,
          hl61, hu61, hnow1_le, hnil1, hcons1, hact1, hlen1, hsub1, hkept1, hscan1, hgrow1, hlm1, hpm1⟩ :
          ∃ s1 q1, ∃ k1 : Nat,
            (do let b0 ← reasm.Reassembly.expired (ipMem R MB) s.reasm atIdx eff
                if b0 then Ip.end_slot (ipMem R MB) s atIdx eff else ok s) = ok s1 ∧
            IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s1 q1 ∧ ReasmV6Inv (hostOf c e4 e6 g4 g6) q1.reasm ∧
            s1.reasm.count = s.reasm.count ∧ s1.host.want_wake = s.host.want_wake ∧
            s1.host.ident4_wake = s.host.ident4_wake ∧ s1.deferred_at = s.deferred_at ∧ s1.retry = s.retry ∧
            s1.host.icmp.count = s.host.icmp.count ∧ s1.host.last6 = s.host.last6 ∧
            s1.host.last6_until = s.host.last6_until ∧ s1.host.now.val ≤ eff.val ∧
            (k1 = 0 → s1 = s ∧ q1 = q) ∧ (k1 ≠ 0 → s1.host.now = eff) ∧
            activeSlots (ipMem R MB) s1 + k1 = activeSlots (ipMem R MB) s ∧
            s1.host.icmp.len.val ≤ s.host.icmp.len.val + k1 ∧ (∀ kr ∈ q1.reasm, kr ∈ q.reasm) ∧
            (∀ kr ∈ q.reasm, eff.val < kr.2.deadline → kr ∈ q1.reasm) ∧
            (∀ ss1, (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s1.reasm.slots = ok ss1 →
              ∀ j < atIdx.val + 1, ∀ (hj : j < ss1.val.length),
                (ss1.val[j]'hj).phase.isActive = true →
                eff.val < (ss1.val[j]'hj).first.val + (ss1.val[j]'hj).timeout_ms.val) ∧
            Grows q q1 ∧ q1.linkMtu6 = q.linkMtu6 ∧ q1.pmtu6Slots = q.pmtu6Slots := by
        cases b with
        | false =>
          have hnot_exp : ¬ ((ss.val[atIdx.val]'hvl).phase.isActive = true ∧
              (ss.val[atIdx.val]'hvl).first.val + (ss.val[atIdx.val]'hvl).timeout_ms.val ≤ eff.val) := by
            intro h; have := hb_iff.mpr h; cases this
          refine ⟨s, q, 0, by rw [hexp_ok, bind_ok]; rfl, hinv, hinv6, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, heff_ge, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h, by simp, by simp,
            fun _ hm => hm, fun _ hm _ => hm, fun ss1 hss1 j hj hjlen hact => ?_, grows_refl q, rfl, rfl⟩
          rw [hss, Result.ok.injEq] at hss1; subst hss1
          by_cases hlt_j : j < atIdx.val
          · exact hscan ss hss j hlt_j hjlen hact
          · have : j = atIdx.val := by omega
            subst this; by_contra hng; exact hnot_exp ⟨hact, Nat.le_of_not_lt hng⟩
        | true =>
          obtain ⟨hsl_act, hdue⟩ := hb_iff.mp rfl
          obtain ⟨r_ent, hentry⟩ := hexp_post.on_expired rfl
          have hstay : ∀ kr ∈ q.reasm, eff.val < kr.2.deadline →
              kr ∈ q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)) := by
            rintro ⟨k', r'⟩ member later
            refine List.mem_filter.mpr ⟨member, decide_eq_true fun same => ?_⟩
            obtain rfl : k' = _ := same
            obtain rfl : r' = r_ent := pairwise_unique_val hreasm.pairwise member hentry.mem
            have hm := hentry.slot_matches
            rw [hm.firstEq, ← hm.timeoutEq] at hdue
            exact absurd later (Nat.not_lt.mpr hdue)
          have hscan_after : ∀ (s1 : StackDriven.IpState R MB),
              (∀ ss1, (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s1.reasm.slots = ok ss1 →
                ss1.val = ss.val.set atIdx.val { ss.val[atIdx.val]'hvl with phase := .Free }) →
              ∀ ss1, (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s1.reasm.slots = ok ss1 →
                ∀ j < atIdx.val + 1, ∀ (hj : j < ss1.val.length),
                  (ss1.val[j]'hj).phase.isActive = true →
                  eff.val < (ss1.val[j]'hj).first.val + (ss1.val[j]'hj).timeout_ms.val := by
            intro s1 hslots ss1 hss1 j hj hjlen hact
            have hv := hslots ss1 hss1
            by_cases hjeq : j = atIdx.val
            · subst hjeq; have hfr : (ss1.val[atIdx.val]'hjlen).phase = .Free := by simp only [hv, List.getElem_set_self]
              rw [hfr] at hact; cases hact
            · have hjlen0 : j < ss.val.length := by have := congrArg List.length hv; simp only [List.length_set] at this; omega
              have hsame : ss1.val[j]'hjlen = ss.val[j]'hjlen0 := by simp only [hv, List.getElem_set_ne (Ne.symm hjeq)]
              rw [hsame] at hact ⊢; exact hscan ss hss j (by omega) hjlen0 hact
          have hact_dec : ∀ (s1 : StackDriven.IpState R MB), s1.reasm.count = s.reasm.count →
              ReasmWf (ipMem R MB) s1.reasm →
              (∀ ss1, (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s1.reasm.slots = ok ss1 →
                ss1.val = ss.val.set atIdx.val { ss.val[atIdx.val]'hvl with phase := .Free }) →
              activeSlots (ipMem R MB) s1 + 1 = activeSlots (ipMem R MB) s := by
            intro s1 hcnt1 hwf1 hslots
            obtain ⟨ss1, _, hsl1⟩ := hwf1.memSlices
            obtain ⟨ss0, _, hsl0⟩ := hreasm.wf.memSlices
            have hss0_eq : ss0 = ss := Result.ok_injective (hsl0.slots_ref.symm.trans hss); subst ss0
            rw [activeSlots_eq_cfg s1 ss1 hsl1.slots_ref, activeSlots_eq_cfg s ss hss, hcnt1,
              hslots ss1 hsl1.slots_ref, take_set_of_lt_cfg _ _ _ _ hat_lt]
            have hlen_t : atIdx.val < (ss.val.take s.reasm.count.val).length := by
              rw [List.length_take]; have hcl := hsl0.count_le; simp only [Slice.length] at hcl; omega
            exact countP_set_false_cfg (fun x : reasm.Slot => x.phase.isActive)
              { ss.val[atIdx.val]'hvl with phase := .Free } rfl (ss.val.take s.reasm.count.val) atIdx.val hlen_t
              (by rw [List.getElem_take]; exact hsl_act)
          cases hv : (ss.val[atIdx.val]'hvl).key.version with
          | V4 =>
            obtain ⟨h1, r1, owe, hp⟩ := ipConfiguredSendInv_end_slot4 hinv atIdx eff heff_ge heff_lt
              hat_lt ss bs hss hbs hvl hsl_act hv r_ent hentry.mem hreasm hentry.slot_matches
            obtain ⟨_, hreasm1⟩ := hp.inv.reasm
            exact ⟨{ s with host := h1, reasm := r1 }, _, 1,
              by rw [hexp_ok, bind_ok, ite_eq_left rfl]; exact hp.run,
              hp.inv, reasmV6Inv_filter hinv6 _, hp.count, hp.want_wake, hp.ident4_wake, rfl, rfl,
              hp.icmp_count, hp.last6_eq, hp.last6_until_eq, by simp [hp.now_eq],
              fun h => (nomatch h), fun _ => hp.now_eq,
              hact_dec _ hp.count hreasm1.wf hp.slots_free, hp.icmp_len,
              fun kr hkr => (List.mem_filter.mp hkr).1, hstay, hscan_after _ hp.slots_free,
              ⟨⟨owe, rfl, hp.owe_size⟩, rfl⟩, rfl, rfl⟩
          | V6 =>
            obtain ⟨h1, r1, owe, hp⟩ := ipConfiguredSendInv_end_slot6 hinv hinv6 atIdx eff heff_ge heff_lt
              hat_lt ss bs hss hbs hvl hsl_act hv r_ent hentry.mem hreasm hentry.slot_matches
            obtain ⟨_, hreasm1⟩ := hp.inv.reasm
            exact ⟨{ s with host := h1, reasm := r1 }, _, 1,
              by rw [hexp_ok, bind_ok, ite_eq_left rfl]; exact hp.run,
              hp.inv, reasmV6Inv_filter hinv6 _, hp.count, hp.core.want_wake, hp.core.ident4_wake, rfl, rfl,
              hp.core.icmp_count, hp.core.last6, hp.last6_until_eq, by simp [hp.core.now],
              fun h => (nomatch h), fun _ => hp.core.now,
              hact_dec _ hp.count hreasm1.wf hp.slots_free, hp.icmp_len,
              fun kr hkr => (List.mem_filter.mp hkr).1, hstay, hscan_after _ hp.slots_free,
              ⟨⟨owe.toList, by simp [Whole.State.owe], fun f hf => hp.owe_size f (by cases owe <;> simp_all)⟩,
               by simp [Whole.State.owe]⟩,
              by simp [Whole.State.owe], by simp [Whole.State.owe]⟩
      obtain ⟨nextIdx, hadd, hnext_val⟩ := ok_of_spec (Usize.add_spec (x := atIdx) (y := 1#usize) (by scalar_tac))
      have hnext_v : nextIdx.val = atIdx.val + 1 := by simpa using hnext_val
      obtain ⟨s2, q2, k2, hloop2, hinv2, hinv6_2, hww2, hid2, hdef2, hret2, hic2, hl62, hu62,
          hnil2, hcons2, hact2, hlen2, hsub2, hkept2, hscan2, hgrow2, hlm2, hpm2⟩ :=
        ipConfiguredSendInv_expire_loop eff fuel s1 q1 nextIdx
          (by rw [hcnt1, hnext_v]; omega) (by rw [hcnt1, hnext_v]; omega) hinv1 hinv6_1 hnow1_le heff_lt
          (by rw [hnext_v]; exact hscan1)
      refine ⟨s2, q2, k1 + k2, ?_, hinv2, hinv6_2, hww2.trans hww1, hid2.trans hid1,
        hdef2.trans hdef1, hret2.trans hret1, hic2.trans hic1, hl62.trans hl61, hu62.trans hu61,
        ?_, ?_, by omega, by omega, fun kr hkr => hsub1 kr (hsub2 kr hkr),
        fun kr hkr later => hkept2 kr (hkept1 kr hkr later) later, hscan2,
        grows_trans hgrow1 hgrow2, hlm2.trans hlm1, hpm2.trans hpm1⟩
      · rw [Ip.expire_loop]
        simp only [hcond, ↓reduceIte, hexp_ok, bind_ok]
        rw [hexp_ok, bind_ok] at hstep_ok
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hstep_ok ⊢
          rw [Result.ok.injEq] at hstep_ok; subst hstep_ok
          rw [hadd, bind_ok]; exact hloop2
        | true =>
          simp only [↓reduceIte] at hstep_ok ⊢
          rw [hstep_ok, bind_ok, hadd, bind_ok]; exact hloop2
      · intro h0; have hk1 : k1 = 0 := by omega
        have hk2 : k2 = 0 := by omega
        obtain ⟨hs2, hq2⟩ := hnil2 hk2; obtain ⟨hs1, hq1⟩ := hnil1 hk1
        exact ⟨hs2.trans hs1, hq2.trans hq1⟩
      · intro hne; by_cases hk2 : k2 = 0
        · rw [(hnil2 hk2).1]; exact hcons1 (by omega)
        · exact hcons2 hk2
    · have hat_eq : atIdx.val = s.reasm.count.val := by scalar_tac
      exact ⟨s, q, 0, by rw [Ip.expire_loop]; simp only [hcond, ↓reduceIte]; rfl,
        hinv, hinv6, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h,
        by simp, by simp, fun _ hm => hm, fun _ hm _ => hm,
        fun ss1 hss1 j hj hjlen hact => hscan ss1 hss1 j (by omega) hjlen hact,
        grows_refl q, rfl, rfl⟩

/-- Exact `Ip.expire` specification on `IpConfiguredSendInv` with nonempty live
static routes `r4`/`r6` and arbitrary legacy IPv4 reassemblies. -/
theorem ipConfiguredSendInv_expire
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} (eff : U64)
    (hinv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max) :
    ∃ s' q' k, ConfiguredExpirePost c e4 e6 r4 r6 g4 g6 s q eff s' q' k := by
  obtain ⟨s', q', k, hloop, hinv', hinv6', hww', hid', hdef', hret', hic', hl6', hu6',
      hnil', hcons', hact', hlen', hsub', hkept', hscan', hgrow', hlm', hpm'⟩ :=
    ipConfiguredSendInv_expire_loop eff s.reasm.count.val s q 0#usize (by simp) (by simp)
      hinv hinv6 heff_ge heff_lt (fun _ _ _ hj => by simp at hj)
  have hexp_ok : Ip.expire (ipMem R MB) s eff = ok s' := by
    unfold Ip.expire
    rw [call_time_eq, bind_ok, callNow_of_lt heff_lt, hloop, bind_ok]
    rfl
  obtain ⟨rcfg', hreasm'⟩ := hinv'.reasm
  obtain ⟨ss', bs', hsl'⟩ := hreasm'.wf.memSlices
  obtain ⟨hearl', hact_q', hqr_act'⟩ := hreasm'.matchSlices ss' bs' hsl'.slots_ref hsl'.memory_ref
  have hnot_due : ∀ kr ∈ q'.reasm, eff.val < kr.2.deadline := by
    intro kr hkr
    obtain ⟨i, hs⟩ := hqr_act' kr.1 kr.2 hkr
    have hlt := hscan' ss' hsl'.slots_ref i hs.lt_count hs.lt_len hs.active
    have hm := hs.slot_matches
    rw [hm.firstEq, ← hm.timeoutEq] at hlt; exact hlt
  have hearl_after : eff.val < U64.max - 1 → eff.val < s'.reasm.earliest.val := by
    intro hlt_m
    rw [hearl']
    apply minWake_gt_of_all_cfg _ eff.val (by omega)
    intro sl hsl hact
    obtain ⟨j, hj_len, rfl⟩ := List.getElem_of_mem hsl
    rw [List.length_take] at hj_len
    have hj_cnt : j < s'.reasm.count.val := by omega
    have hj_s : j < ss'.val.length := by have := hsl'.count_le; simp only [Slice.length] at this; omega
    rw [List.getElem_take] at hact ⊢
    obtain ⟨r_ent, _, hm⟩ := hact_q' j hj_cnt hj_s hact
    have hlt := hscan' ss' hsl'.slots_ref j hj_cnt hj_s hact
    rw [hm.firstEq, ← hm.timeoutEq] at hlt
    have hdl := hm.deadlineEq
    unfold slotWake
    by_cases hdm : (ss'.val[j]'hj_s).deadline.val < U64.max
    · have hne : (ss'.val[j]'hj_s).deadline.val ≠ U64.max := by omega
      simp only [hne, ↓reduceIte]
      rw [hdl] at hdm ⊢
      have : min U64.max (r_ent.deadline) =
          r_ent.deadline := by
        rw [Nat.min_def]; split_ifs with h <;> omega
      rw [this]; omega
    · have hle : (ss'.val[j]'hj_s).deadline.val ≤ U64.max := by scalar_tac
      have heq : (ss'.val[j]'hj_s).deadline.val = U64.max := by omega
      simp only [heq, ↓reduceIte]; omega
  have hearl_late : U64.max - 1 ≤ eff.val → U64.max - 1 ≤ s'.reasm.earliest.val := by
    intro hle_m
    have h2max : 2 ≤ U64.max := by simp [U64.max, U64.numBits]
    suffices hgt : U64.max - 2 < s'.reasm.earliest.val by omega
    rw [hearl']
    apply minWake_gt_of_all_cfg _ (U64.max - 2) (by omega)
    intro sl hsl hact
    obtain ⟨j, hj_len, rfl⟩ := List.getElem_of_mem hsl
    rw [List.length_take] at hj_len
    have hj_cnt : j < s'.reasm.count.val := by omega
    have hj_s : j < ss'.val.length := by have := hsl'.count_le; simp only [Slice.length] at this; omega
    rw [List.getElem_take] at hact ⊢
    obtain ⟨r_ent, _, hm⟩ := hact_q' j hj_cnt hj_s hact
    have hlt := hscan' ss' hsl'.slots_ref j hj_cnt hj_s hact
    rw [hm.firstEq, ← hm.timeoutEq] at hlt
    have hdl := hm.deadlineEq
    unfold slotWake
    by_cases hdm : (ss'.val[j]'hj_s).deadline.val < U64.max
    · have hne : (ss'.val[j]'hj_s).deadline.val ≠ U64.max := by omega
      simp only [hne, ↓reduceIte]
      rw [hdl] at hdm ⊢
      have : min U64.max (r_ent.deadline) =
          r_ent.deadline := by
        rw [Nat.min_def]; split_ifs with h <;> omega
      rw [this]; omega
    · have hle : (ss'.val[j]'hj_s).deadline.val ≤ U64.max := by scalar_tac
      have heq : (ss'.val[j]'hj_s).deadline.val = U64.max := by omega
      simp only [heq, ↓reduceIte]; omega
  have hprog : s.reasm.earliest.val ≤ eff.val → eff.val < U64.max →
      (s.reasm.earliest.val < U64.max - 1 ∨ ∀ kr ∈ q.reasm, kr.2.deadline < U64.max) →
      activeSlots (ipMem R MB) s' < activeSlots (ipMem R MB) s := by
    intro hearl_le _ hdl_ok
    by_contra hnp
    have hk0 : k = 0 := by omega
    obtain ⟨hs_eq, hq_eq⟩ := hnil' hk0
    subst s'; subst q'
    obtain ⟨rcfg0, hreasm0⟩ := hinv.reasm
    obtain ⟨ss0, bs0, hsl0⟩ := hreasm0.wf.memSlices
    obtain ⟨hearl0, hact_q0, _⟩ := hreasm0.matchSlices ss0 bs0 hsl0.slots_ref hsl0.memory_ref
    rw [hearl0] at hearl_le
    obtain ⟨sl, hsl_mem, hsl_act, hsw_le⟩ := minWake_exists_le_cfg _ eff.val heff_lt hearl_le
    obtain ⟨j, hj_len, rfl⟩ := List.getElem_of_mem hsl_mem
    rw [List.length_take] at hj_len
    have hj_cnt : j < s.reasm.count.val := by omega
    have hj_s : j < ss0.val.length := by have := hsl0.count_le; simp only [Slice.length] at this; omega
    rw [List.getElem_take] at hsl_act hsw_le
    have hscan_j := hscan' ss0 hsl0.slots_ref j hj_cnt hj_s hsl_act
    obtain ⟨r_ent, hmem0, hm0⟩ := hact_q0 j hj_cnt hj_s hsl_act
    rw [hm0.firstEq, ← hm0.timeoutEq] at hscan_j
    have hdl := hm0.deadlineEq
    unfold slotWake at hsw_le
    by_cases hdm : (ss0.val[j]'hj_s).deadline.val < U64.max
    · have hne : (ss0.val[j]'hj_s).deadline.val ≠ U64.max := by omega
      simp only [hne, ↓reduceIte] at hsw_le
      rw [hdl] at hdm hsw_le
      have : min U64.max (r_ent.deadline) =
          r_ent.deadline := by
        rw [Nat.min_def]; split_ifs with h <;> omega
      rw [this] at hsw_le; omega
    · have hle : (ss0.val[j]'hj_s).deadline.val ≤ U64.max := by scalar_tac
      have heq : (ss0.val[j]'hj_s).deadline.val = U64.max := by omega
      simp only [heq, ↓reduceIte] at hsw_le
      rcases hdl_ok with hlt_m | hall_lt
      · omega
      · have hlt_u := hall_lt (keyOf (ss0.val[j]'hj_s).key, r_ent) hmem0
        dsimp only at hlt_u
        rw [hdl] at heq
        have : min U64.max (r_ent.deadline) =
            r_ent.deadline := by
          rw [Nat.min_def]; split_ifs with h <;> omega
        omega
  exact ⟨s', q', k, {
    run := hexp_ok, inv := hinv', inv6 := hinv6', want_wake_eq := hww', ident4_wake_eq := hid'
    deferred_eq := hdef', retry_eq := hret', icmp_count_eq := hic', last6_eq := hl6'
    last6_until_eq := hu6', none_expired := hnil', now_eq := hcons', active_slots := hact'
    icmp_len_le := hlen', reasm_sub := hsub', kept := hkept', earliest_after := hearl_after
    earliest_late := hearl_late, progress := hprog, not_due := hnot_due, grows := hgrow'
    linkMtu6_eq := hlm', pmtu6Slots_eq := hpm' }⟩

end ConfiguredExpire

#print axioms ipConfiguredSendInv_expire

end StackGlue.Poll
