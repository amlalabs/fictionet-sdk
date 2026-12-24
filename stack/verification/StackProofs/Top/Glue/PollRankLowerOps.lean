import LinkLayer.Effect.DestinationForSend
import LinkLayer.Top.LookupRows
import StackProofs.Top.Glue.PollRankLowerTimers

/-! Same-clock Link emission budget across ARP/ND resolution retries,
header queries, wrapping, preparation, and emission. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## ARP failure scan and `request_header` -/

theorem link_neighbours_len_eq (s : ArrayLink) : Link.neighbours_len Mem s = ok 8#usize := by
  unfold Link.neighbours_len
  simp only [array_as_ref_eq, Std.bind_ok, ok.injEq]
  apply UScalar.eq_of_val_eq
  simp [Slice.len, Array.val_to_slice, s.neighbours.property]

/-- A row can ask again when it was never used or its last request is a second old. -/
private theorem arpSlotCanAsk_iff {t : U64} {n : Neighbour} :
    arpSlotCanAsk t n = true ↔ n.kept = .Empty ∧ n.until.val = 0 ∨ LinkLearn.Spaced n t := by
  have zero : n.until = 0#u64 ↔ n.until.val = 0 := UScalar.eq_equiv ..
  unfold arpSlotCanAsk whenSpaced LinkLearn.Spaced
  rw [← zero]
  cases n.kept <;> cases n.asked <;> simp

private theorem countP_le_of_forall₂ {α : Type} {R : α → α → Prop} {p : α → Bool}
    (back : ∀ {x y}, R x y → p y = true → p x = true) {xs ys : List α} (all : List.Forall₂ R xs ys) :
    ys.countP p ≤ xs.countP p := by
  induction all with
  | nil => exact Nat.le_refl _
  | cons first _ ih =>
    have := back first
    simp only [List.countP_cons]
    split <;> split <;> simp_all
    omega

/-- A failed lookup leaves a free place, and its request was a second old. -/
theorem fail_due_arp_work_le (eff : U64) {s s' : ArrayLink}
    (h : Link.fail_due_arp Mem s eff = ok s') : LinkWorkLe eff s s' := by
  obtain ⟨frame, ended⟩ := LinkLayerTop.fail_due_arp_table h
  have arp : arpAtCount eff s' ≤ arpAtCount eff s := countP_le_of_forall₂ (fun {n new} row can => by
    rcases row with rfl | ⟨_, spaced, _⟩
    · exact can
    · exact arpSlotCanAsk_iff.mpr (.inr spaced)) ended
  rw [frame] at arp ⊢
  exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, arp, rfl, rfl⟩

theorem request_header_work_le (eff : U64) {s s' : ArrayLink}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (hNow : s.now = eff)
    (h : Link.request_header Mem s = ok (o, s')) :
    LinkWorkLe eff s s' ∧
    (∀ hd, o = some hd → ∃ idx, Link.wanted Mem s' eff = ok idx ∧ idx ≠ 8#usize) := by
  cases (LinkEffect.request_header_effect Mem s o s').mp h with
  | early _ => exact ⟨LinkWorkLe.refl eff s, fun _ hc => by cases hc⟩
  | @scanned s1 _ _ _ fail scan =>
    rw [hNow] at fail
    have hfail := fail_due_arp_work_le eff fail
    have hframe := scan.frame
    have hscanLe : LinkWorkLe eff s1 s' := by
      rw [hframe]
      exact LinkWorkLe.of_same_parts rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    refine ⟨hfail.trans hscanLe, ?_⟩
    intro hd ho
    subst ho
    obtain ⟨hs', _, idx, count, hwanted, hlen, hne⟩ := scan.ready_of_some
    rw [link_neighbours_len_eq, ok.injEq] at hlen
    subst hlen
    rw [hNow] at hwanted
    rw [hs']
    exact ⟨idx, hwanted, hne⟩

/-! ## `resolve4`, `resolve6`, `want`, `want_retry` -/

/-- A lookup's row can ask again no sooner than the row it was written over. -/
theorem resolve4_work_le (eff : U64) {s s' : ArrayLink} {address : U32}
    (h : Link.resolve4 Mem s eff address = ok s') : LinkWorkLe eff s s' := by
  obtain ⟨frame, table⟩ := LinkLayerTop.resolve4_table h
  have arp : arpAtCount eff s' ≤ arpAtCount eff s := by
    change (LinkLearn.rows s').countP _ ≤ (LinkLearn.rows s).countP _
    rcases table with same | ⟨i, n, new, here, rows, waits, asked⟩
    · rw [same]
    · rw [rows]
      refine countP_set_le _ _ here fun can => arpSlotCanAsk_iff.mpr ?_
      rcases arpSlotCanAsk_iff.mp can with ⟨empty, _⟩ | spaced
      · simp [LinkLearn.Waiting, empty] at waits
      · rcases asked with kept | (unused | ⟨late, _⟩) | late
        · exact .inr (by unfold LinkLearn.Spaced at spaced ⊢; rwa [kept] at spaced)
        · exact .inl unused
        all_goals exact .inr late
  rw [frame] at arp ⊢
  exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, arp, rfl, rfl⟩

theorem resolve6_now_work_le (eff : U64) {s s' : ArrayLink} {now : U64} {address : U128}
    (h : discovery.Link.resolve6_now Mem s now address = ok s') : LinkWorkLe eff s s' := by
  unfold discovery.Link.resolve6_now at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  split at h
  · cases Library.ok_inj h; exact LinkWorkLe.refl eff s
  · obtain ⟨pl, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    split at h
    · simp only [array_as_ref_eq, Std.bind_ok] at h
      obtain ⟨entry, hread, h⟩ := Library.bind_ok_inv h
      have hget : s.nd.cache.val[pl.val]? = some entry :=
        (LinkLayerResCap.slice_index_ok_bounds s.nd.cache pl entry hread).2
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        split at h
        · obtain ⟨s1, hnote, h⟩ := Library.bind_ok_inv h
          unfold discovery.Link.note_ns_evicted at hnote
          obtain ⟨w, hw, hnote⟩ := Library.bind_ok_inv hnote
          cases Library.ok_inj hnote
          simp only [array_as_mut_eq, Std.bind_ok, Std.uncurry_apply_pair] at h
          obtain ⟨sl3, hupd, h⟩ := Library.bind_ok_inv h
          obtain ⟨_, hc_val⟩ := LinkLayerResCap.slice_update_ok_bounds s.nd.cache pl nd.NO_NEIGHBOUR6 sl3 hupd
          have hwl := whenSpaced_latest (eff := eff) (dur := s.nd.retrans_ms.val) hw
          let sMid : ArrayLink := { s with nd := { s.nd with ns_unheld := w, cache := arrayMutBack s.nd.cache sl3 } }
          have hMid : LinkWorkLe eff s sMid := by
            refine ⟨Nat.le_refl _, Nat.le_refl _, ?_, Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩
            unfold nsAtCount
            change (arrayMutBack s.nd.cache sl3).val.countP
              (fun n => if n.address = 0#u128 then whenSpaced eff s.nd.retrans_ms.val w
                else whenSpaced eff s.nd.retrans_ms.val n.ns_spaced_from) ≤ nsAtCount eff s
            rw [hc_val]
            refine nsAtCount_evict_set_le eff s w pl.val entry nd.NO_NEIGHBOUR6 hget hwl.1 (fun hn => ?_)
            have hzero : nd.NO_NEIGHBOUR6.address = 0#u128 := by simp [nd.NO_NEIGHBOUR6]
            rw [ite_eq_left hzero] at hn
            unfold nsSlotCanSend
            split_ifs
            · exact hwl.1 hn
            · exact hwl.2 hn
          obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
          obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
          obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
          obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
          split at h
          · cases Library.ok_inj h; exact hMid
          · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
            obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
            split at h
            · cases Library.ok_inj h; exact hMid
            · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
              obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
              simp only [Std.uncurry_apply_pair] at h
              exact hMid.trans (apply6_work_le eff h)
        · cases Library.ok_inj h; exact LinkWorkLe.refl eff s
      · cases Library.ok_inj h; exact LinkWorkLe.refl eff s
    · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      split at h
      · cases Library.ok_inj h; exact LinkWorkLe.refl eff s
      · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        split at h
        · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
          obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
          obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
          split at h
          · cases Library.ok_inj h; exact LinkWorkLe.refl eff s
          · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
            obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
            split at h
            · cases Library.ok_inj h; exact LinkWorkLe.refl eff s
            · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
              obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
              simp only [Std.uncurry_apply_pair] at h
              exact apply6_work_le eff h
        · cases Library.ok_inj h; exact LinkWorkLe.refl eff s

theorem resolve6_work_le (eff : U64) {s s' : ArrayLink} {now : U64} {address : U128}
    (h : discovery.Link.resolve6 Mem s now address = ok s') : LinkWorkLe eff s s' := by
  unfold discovery.Link.resolve6 at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  split at h
  · cases Library.ok_inj h; exact LinkWorkLe.refl eff s
  · obtain ⟨s1, hs1, h⟩ := Library.bind_ok_inv h
    have h1 : LinkWorkLe eff s s1 := by
      split at hs1
      · exact timers_work_le eff hs1
      · cases Library.ok_inj hs1; exact LinkWorkLe.refl eff s
    exact h1.trans (resolve6_now_work_le eff h)

theorem link_want_work_le {s s' : ArrayLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32}
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem s now req = ok s') :
    let eff := lowerEffNow now s.now
    lowerLinkWork eff s' ≤ lowerLinkWork eff s ∧
    (s.medium = .Ethernet → s'.now = eff) ∧
    (s.medium = .Ip → s' = s) ∧
    s'.nd.retrans_ms = s.nd.retrans_ms := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at h
  cases hm : s.medium with
  | Ip =>
    simp only [hm, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte, ok.injEq] at h
    have hsEq : s' = s := by rw [← h]; cases s; cases hm; rfl
    subst hsEq
    exact ⟨Nat.le_refl _, (fun hc => by cases hc), fun _ => rfl, rfl⟩
  | Ethernet =>
    simp only [hm, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    rw [LinkEffect.advance_eq, Std.bind_ok] at h
    let s1 := LinkEffect.advancedLink { s with medium := .Ethernet } now
    have hs1Work : lowerLinkWork (lowerEffNow now s.now) s1 = lowerLinkWork (lowerEffNow now s.now) s := by
      rfl
    cases hhop : req.next_hop with
    | V4 a =>
      simp only [hhop, lift, Std.bind_ok] at h
      have hle := resolve4_work_le (lowerEffNow now s.now) h
      refine ⟨hle.work_le.trans (le_of_eq hs1Work), fun _ => hle.now, (fun hc => by cases hc), hle.retrans⟩
    | V6 a =>
      simp only [hhop, lift, Std.bind_ok] at h
      have hle := resolve6_work_le (lowerEffNow now s.now) h
      refine ⟨hle.work_le.trans (le_of_eq hs1Work), fun _ => hle.now, (fun hc => by cases hc), hle.retrans⟩

theorem link_want_retry_work_le {s s' : ArrayLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32}
    {retry : Option fictionet_core.layer.Retry}
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry Mem s now req =
      ok (retry, s')) :
    let eff := lowerEffNow now s.now
    lowerLinkWork eff s' ≤ lowerLinkWork eff s ∧
    lowerEffNow now s'.now = eff ∧
    s'.nd.retrans_ms = s.nd.retrans_ms := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry at h
  obtain ⟨s1, hwant, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  have hs1Eq : s' = s1 := by
    split_ifs at h <;> exact (Prod.mk.inj (Library.ok_inj h)).2.symm
  subst hs1Eq
  obtain ⟨hW, hEth, hIp, hRet⟩ := link_want_work_le hwant
  refine ⟨hW, ?_, hRet⟩
  cases hm : s.medium with
  | Ethernet => rw [hEth hm]; exact lowerEffNow_idem now s.now
  | Ip => rw [hIp hm]

/-! ## `header`, `sending6`, `wrap`, and `prepare` -/

theorem link_header_work_eq (eff : U64) {s s' : ArrayLink}
    {req : fictionet_interface_packets.Frame U32} {ans}
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem s req = ok (ans, s')) :
    LinkWorkLe eff s s' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header at h
  obtain ⟨⟨ans1, s1⟩, hprep, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  have hs1Eq : s' = s1 := by
    cases ans1 <;> exact (Prod.mk.inj (Library.ok_inj h)).2.symm
  subst hs1Eq
  rcases LinkEffect.prepare_header_frame Mem s s' req ans1 hprep with hEq | ⟨_, hrem⟩
  · cases hEq; exact LinkWorkLe.refl eff _
  · rw [hrem.frame]
    exact LinkWorkLe.of_same_parts rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem sending6_work_le (eff : U64) {s s' : ArrayLink} {now : U64} {address dest : U128}
    (h : discovery.Link.sending6 Mem s now address dest = ok s') : LinkWorkLe eff s s' := by
  unfold discovery.Link.sending6 at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  split at h
  · cases Library.ok_inj h; exact LinkWorkLe.refl eff s
  · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨s1, hs1, h⟩ := Library.bind_ok_inv h
    have h1 : LinkWorkLe eff s s1 := by
      split at hs1
      · obtain ⟨n1, hn1, hs1⟩ := Library.bind_ok_inv hs1
        cases Library.ok_inj hs1
        have hdest : n1.own = s.nd.own ∧ n1.own_len = s.nd.own_len ∧
            n1.cache = s.nd.cache ∧ n1.ns_unheld = s.nd.ns_unheld ∧
            n1.solicit_at = s.nd.solicit_at ∧ n1.solicitations = s.nd.solicitations ∧
            n1.retrans_ms = s.nd.retrans_ms := by
          unfold nd.Nd.set_dest at hn1
          simp only [array_as_ref_eq, Std.bind_ok] at hn1
          split_ifs at hn1
          · cases Library.ok_inj hn1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · cases Library.ok_inj hn1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · obtain ⟨_, -, hn1⟩ := Library.bind_ok_inv hn1
            obtain ⟨_, -, hn1⟩ := Library.bind_ok_inv hn1
            obtain ⟨⟨_, _⟩, -, hn1⟩ := Library.bind_ok_inv hn1
            simp only [Std.uncurry_apply_pair] at hn1
            obtain ⟨⟨_, _⟩, -, hn1⟩ := Library.bind_ok_inv hn1
            simp only [Std.uncurry_apply_pair] at hn1
            obtain ⟨_, -, hn1⟩ := Library.bind_ok_inv hn1
            cases Library.ok_inj hn1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact LinkWorkLe.of_same_parts rfl hdest.1 hdest.2.1 hdest.2.2.1 hdest.2.2.2.1
          hdest.2.2.2.2.1 hdest.2.2.2.2.2.1 rfl rfl hdest.2.2.2.2.2.2
      · cases Library.ok_inj hs1; exact LinkWorkLe.refl eff s
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    split at h
    · cases Library.ok_inj h; exact h1
    · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      obtain ⟨s2, hs2, h⟩ := Library.bind_ok_inv h
      have h2 : LinkWorkLe eff s1 s2 := by
        split at hs2
        · exact neighbour_timer_work_le eff hs2
        · cases Library.ok_inj hs2; exact LinkWorkLe.refl eff s1
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      split at h
      · obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        exact (h1.trans h2).trans (apply6_work_le eff h)
      · cases Library.ok_inj h; exact h1.trans h2

theorem link_wrap_work_le {s s' : ArrayLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32} {out out' : Slice U8}
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem s now req out =
      ok (s', out')) :
    let eff := lowerEffNow now s.now
    lowerLinkWork eff s' ≤ lowerLinkWork eff s ∧
    lowerEffNow now s'.now = eff ∧
    s'.nd.retrans_ms = s.nd.retrans_ms := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap at h
  cases hm : s.medium with
  | Ip =>
    simp only [hm, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    have hsEq : s' = s := by rw [← h.1]; cases s; cases hm; rfl
    subst hsEq
    exact ⟨Nat.le_refl _, rfl, rfl⟩
  | Ethernet =>
    simp only [hm, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨o, s1⟩, hdst, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    have hs1Le : LinkWorkLe (lowerEffNow now s.now) s s1 := by
      cases LinkEffect.destination_for_send_to_run Mem hdst with
      | kept _ _ => exact LinkWorkLe.of_same_parts rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      | remembered _ _ hrem =>
        have hfr := ((LinkEffect.remember_neighbour_effect Mem _ _ _).mp hrem).frame
        rw [hfr]
        exact LinkWorkLe.of_same_parts rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    cases o with
    | none =>
      cases (Prod.mk.inj (Library.ok_inj h)).1
      exact ⟨hs1Le.work_le, by rw [hs1Le.now], hs1Le.retrans⟩
    | some dst =>
      cases LinkEffect.wrap_resolved_to_run Mem h with
      | bare _ => exact ⟨hs1Le.work_le, by rw [hs1Le.now], hs1Le.retrans⟩
      | v4 _ _ _ _ => exact ⟨hs1Le.work_le, by rw [hs1Le.now], hs1Le.retrans⟩
      | v6 _ _ hwrap6 _ _ =>
        unfold Link.wrapping6 at hwrap6
        rw [LinkEffect.advance_eq, Std.bind_ok] at hwrap6
        obtain ⟨_, -, hwrap6⟩ := Library.bind_ok_inv hwrap6
        have hsend := sending6_work_le (lowerEffNow now s.now) hwrap6
        have hEffEq : lowerEffNow now (LinkEffect.advancedLink s1 (Machines.callNow now)).now =
            lowerEffNow now s.now := by
          apply UScalar.eq_of_val_eq
          unfold lowerEffNow LinkEffect.advancedLink
          rw [LinkEffect.advancedNow_val, LinkEffect.advancedNow_val, LinkEffect.advancedNow_val,
            Machines.callNow_val, hs1Le.now]
          omega
        have hWork : lowerLinkWork (lowerEffNow now s.now) s' ≤ lowerLinkWork (lowerEffNow now s.now) s := by
          exact hsend.work_le.trans hs1Le.work_le
        refine ⟨hWork, ?_, hsend.retrans.trans hs1Le.retrans⟩
        rw [hsend.now]
        exact hEffEq

theorem link_prepare_work_le {s s' : ArrayLink} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now =
      ok (o, s')) :
    let eff := lowerEffNow now s.now
    lowerLinkWork eff s' ≤ lowerLinkWork eff s ∧
    s'.now = eff ∧
    s'.nd.retrans_ms = s.nd.retrans_ms ∧
    (∀ hd, o = some hd → LinkReadyAt eff s') := by
  have hsettle : ∀ {s1 s2 s3 : ArrayLink},
      LinkEffect.PrepareSettle Mem s now s1 s2 s3 →
      LinkWorkLe (lowerEffNow now s.now) (LinkEffect.advancedLink s now) s3 := by
    intro s1 s2 s3 settle
    have hadv := settle.advance
    rw [LinkEffect.advance_eq, ok.injEq] at hadv
    subst hadv
    have htimers : LinkWorkLe (lowerEffNow now s.now) (LinkEffect.advancedLink s now) s2 := by
      cases settle.timers with
      | due _ ht => exact timers_work_le (lowerEffNow now s.now) ht
      | early _ => exact LinkWorkLe.refl _ _
    have hprune : LinkWorkLe (lowerEffNow now s.now) s2 s3 := by
      cases settle.prune with
      | owed _ hp => exact prune_owed_work_le (lowerEffNow now s.now) hp
      | empty _ => exact LinkWorkLe.refl _ _
    exact htimers.trans hprune
  cases LinkEffect.prepare_to_run Mem s now o s' h with
  | owed settle _ howed _ _ _ =>
    have hs3 := hsettle settle
    exact ⟨hs3.work_le, hs3.now, hs3.retrans, fun _ _ => Or.inl howed⟩
  | nd settle _ _ _ hnd hpos =>
    have hs3 := hsettle settle
    have hadv := settle.advance
    rw [LinkEffect.advance_eq, ok.injEq] at hadv
    subst hadv
    exact ⟨hs3.work_le, hs3.now, hs3.retrans, fun _ _ => Or.inr (Or.inl ⟨_, hnd, hpos⟩)⟩
  | @due _ _ s3 _ _ due _ settle _ _ _ _ _ _ harp =>
    have hs3 := hsettle settle
    have hadv := settle.advance
    rw [LinkEffect.advance_eq, ok.injEq] at hadv
    subst hadv
    have hdue : LinkWorkLe (lowerEffNow now s.now) s3 { s3 with due := due } :=
      LinkWorkLe.of_same_parts rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    cases harp with
    | quiet _ =>
      have htot := hs3.trans hdue
      exact ⟨htot.work_le, htot.now, htot.retrans, fun _ hc => by cases hc⟩
    | request _ hreq =>
      have htot := hs3.trans hdue
      obtain ⟨hreqLe, hreqReady⟩ := request_header_work_le (lowerEffNow now s.now) htot.now hreq
      have hall := htot.trans hreqLe
      exact ⟨hall.work_le, hall.now, hall.retrans, fun hd ho => Or.inr (Or.inr (hreqReady hd ho))⟩
  | idle settle _ _ _ harp =>
    have hs3 := hsettle settle
    have hadv := settle.advance
    rw [LinkEffect.advance_eq, ok.injEq] at hadv
    subst hadv
    cases harp with
    | quiet _ => exact ⟨hs3.work_le, hs3.now, hs3.retrans, fun _ hc => by cases hc⟩
    | request _ hreq =>
      obtain ⟨hreqLe, hreqReady⟩ := request_header_work_le (lowerEffNow now s.now) hs3.now hreq
      have hall := hs3.trans hreqLe
      exact ⟨hall.work_le, hall.now, hall.retrans, fun hd ho => Or.inr (Or.inr (hreqReady hd ho))⟩
  | @held _ _ s3 _ settle _ hheld =>
    have hs3 := hsettle settle
    have hheldLe : LinkWorkLe (lowerEffNow now s.now) s3 s' := by
      cases hheld <;> exact LinkWorkLe.of_same_parts rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hall := hs3.trans hheldLe
    exact ⟨hall.work_le, hall.now, hall.retrans, fun _ hc => by cases hc⟩

end StackGlue.Poll
