import LinkLayer.Inv.State.Builders
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.MeetsRfc
import LinkLayer.Top.Deps.TopDeps
import LinkLayer.Lemmas.WakeProgress.Apply6
import LinkLayer.Lemmas.WakeProgress.PruneOwed
import LinkLayer.Lemmas.WakeProgress.Rank
import LinkLayer.Lemmas.WakeProgress.Timers
import LinkLayer.Lemmas.WakeProgress.WakeStep
import LinkLayer.Step.Nd.Bridge.Ops.RequestTop
import LinkLayer.Step.Nd.Bridge.Ops.Resolve6Top
import LinkLayer.Step.Nd.Bridge.Arrive
import RfcFormLinkReading

/-! # The link layer's top theorem, unconditional

`LinkLayerTop` proves `MeetsRfc` for `Link<Arrays>` from a `TopDeps` bundle.
This module builds that bundle for every configuration from the proved
modules (`LinkLayerWakeProgress` for the wake rank and progress,
`LinkLayerNdBridgeOps` for request, confirm6, timers, prune_owed and
resolve6, `LinkLayerNdBridgeArrive` for `arrive`), and states the top theorem
with no `TopDeps` hypothesis: `link_meets_rfc`.

`LinkLayerNdBridge.CleanAt` (in `LinkLayerNdBridgeBase`) has the same body as
`LinkLayerTop.CleanAt`; the two unfold to the same term. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerWakeProgress

open LinkLayerArp LinkLayerNdCore LinkLayerProgress
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

/-- When `prepare Mem s now = ok (none, s')`, `q'.nd` is not overdue at `s'.now.val + 1`. -/
theorem prepare_none_not_overdue {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {now : U64} {s' : ArrayLink} {q' : _root_.Link.Calls.State}
    (inv : StateInv c s q) (cap : ResolutionCapacity s) (inv' : StateInv c s' q')
    (hprep : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now = ok (none, s'))
    (hnm : q'.nd.missedDeadline = false)
    (hno : ¬ q'.nd.Overdue c s'.now.val) :
    ¬ q'.nd.Overdue c (s'.now.val + 1) := by
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have hle1 : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hle1
  have capacity1 : ResolutionCapacity s1 := cap.frame rfl rfl (le_refl _)
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at hprep
  rw [advance_spec, Std.bind_ok] at hprep
  change (do
    let self2 ← if s1.now >= s1.due then discovery.Link.timers Mem s1 s1.now else ok s1
    let self3 ← if self2.owed_len > 0#usize then discovery.Link.prune_owed Mem self2 s1.now else ok self2
    let ready ← discovery.Link.ready_owed_offset Mem self3
    if ready = self3.owed_len then
      if s1.now >= self3.due then do
        let len ← discovery.Link.nd_ready_len Mem self3 s1.now
        if len > 0#usize then ok (some ({ len, requested := (), least := 0#usize } : fictionet_core.layer.Header fictionet_interface_frames.Device), self3)
        else do
          let i ← discovery.Link.next_due Mem self3
          if s1.now < self3.arp_due then ok (none, { self3 with due := i })
          else Link.request_header Mem { self3 with due := i }
      else if s1.now < self3.arp_due then ok (none, self3) else Link.request_header Mem self3
    else do
      let sl ← Mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self3.owed
      let idx ← ring_at self3.owed_start ready (Slice.len sl)
      let o ← Slice.index_usize sl idx
      let i1 ← Link.owed_len_of Mem o
      ok (some ({ len := i1, requested := (), least := 0#usize } : fictionet_core.layer.Header fictionet_interface_frames.Device), self3)) = ok (none, s') at hprep
  -- Step 1: `timers` on `s1`
  have hs2_ex : ∃ s2 q2,
      (if s1.now >= s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s2 ∧
      s2.now = s1.now ∧ s1.owed_up_len.val ≤ s2.owed_up_len.val ∧
      (s1.now.val < s1.due.val → s2 = s1) ∧
      (s1.due.val ≤ s1.now.val →
        (∀ i < s2.nd.own_len.val, ∀ o, s2.nd.own.val[i]? = some o → o.state = .Tentative →
          o.dad.sent.val = 0 ∨ s2.now.val < o.last.val + s2.nd.retrans_ms.val) ∧
        (∀ n ∈ s2.nd.cache.val, n.address ≠ 0#u128 → n.failed = false →
          (n.entry.reach = .Reachable → s2.now.val < n.since.val + s2.nd.reachable_ms.val) ∧
          (n.entry.reach = .Delay → s2.now.val < n.since.val + 5000) ∧
          ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
            s2.now.val < n.since.val + s2.nd.retrans_ms.val) ∧
          (n.want_ns ≠ .Nothing → ∃ asrc, nd.Nd.assigned_source Mem s2.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
        (∀ r ∈ s2.nd.routers.val, r.address ≠ 0#u128 → s2.now.val < r.since.val + r.lifetime_ms.val)) ∧
      StateInv c s2 q2 ∧ ResolutionCapacity s2 := by
    by_cases hge : s1.due ≤ s1.now
    · obtain ⟨s2, _, q2, timers_post⟩ := timers_spec inv1 hge
      have htm := timers_post.run
      have hinv2 := timers_post.inv
      obtain ⟨hnow2, -, -, -, -, -, hup2, -, -, -, qo2, qc2, qr2, -, -, -, -, capacity2⟩ := timers_rank_post inv1 hge htm
      exact ⟨s2, q2, by rw [ite_eq_left hge]; exact htm, hnow2, hup2,
        fun hlt => by have : s1.due.val ≤ s1.now.val := hge; omega,
        fun _ => ⟨qo2, fun n hn hnz => qc2 n hn hnz (Or.inr capacity1), qr2⟩, hinv2,
        capacity2 capacity1⟩
    · exact ⟨s1, q.at now1.val, by rw [ite_eq_right hge], rfl, le_refl _, fun _ => rfl,
        fun hle => by exfalso; exact hge hle, inv1, capacity1⟩
  obtain ⟨s2, q2, hs2_exec, hs2_now, hs2_up, hs2_lt, hs2_quiet, inv2, capacity2⟩ := hs2_ex
  rw [hs2_exec, Std.bind_ok] at hprep
  -- Step 2: `prune_owed` on `s2`
  have hs3_ex : ∃ s3 q3,
      (if s2.owed_len > 0#usize then discovery.Link.prune_owed Mem s2 s1.now else ok s2) = ok s3 ∧
      s3.now = s1.now ∧ s2.owed_up_len.val ≤ s3.owed_up_len.val ∧
      ((∀ i < s3.nd.own_len.val, ∀ o, s3.nd.own.val[i]? = some o → o.state = .Tentative →
          o.dad.sent.val = 0 ∨ s3.now.val < o.last.val + s3.nd.retrans_ms.val) ∧
        (∀ n ∈ s3.nd.cache.val, n.address ≠ 0#u128 → n.failed = false →
          (n.entry.reach = .Delay → s3.now.val < n.since.val + 5000) ∧
          ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
            s3.now.val < n.since.val + s3.nd.retrans_ms.val) ∧
          (n.want_ns ≠ .Nothing →
            (∃ asrc, nd.Nd.assigned_source Mem s3.nd = ok asrc ∧ asrc ≠ 0#u128) ∨
            s3.now.val < whenReady n.ns_spaced_from s3.nd.retrans_ms.val)) ∧
      (∀ r ∈ s3.nd.routers.val, r.address ≠ 0#u128 → s3.now.val < r.since.val + r.lifetime_ms.val)) ∧
      StateInv c s3 q3 := by
    by_cases hpos : s2.owed_len > 0#usize
    · obtain ⟨s3, _, q3, prune_owed_post⟩ := prune_owed_spec inv2
      have hpr := prune_owed_post.run
      have inv3 := prune_owed_post.inv
      obtain ⟨hnow3, -, -, -, -, -, hup3, -, -, -, hlt3, hge3, -, -⟩ := prune_owed_rank_post inv2 hpr
      refine ⟨s3, q3, by rw [ite_eq_left hpos, ← hs2_now]; exact hpr, hnow3.trans hs2_now, hup3, ?_, inv3⟩
      by_cases hd2 : s2.due.val ≤ s2.now.val
      · obtain ⟨qo, qc, qr, -⟩ := hge3 hd2
        exact ⟨qo, fun n hn hnz live => let ⟨_, c2, c3, c4⟩ := qc n hn hnz (Or.inr capacity2) live; ⟨c2, c3, fun hw => Or.inl (c4 hw)⟩, qr⟩
      · have hlt2 : s2.now.val < s2.due.val := by omega
        obtain ⟨ho3, hol3, hrt3, hret3, -, -, -, -, -, -, hcm3, hnsm3⟩ := hlt3 hlt2
        refine ⟨?_, ?_, ?_⟩
        · intro i hi o ho hst
          rw [hol3] at hi; rw [ho3] at ho; rw [hnow3, hret3]
          obtain ⟨hsle, -, -, -, hs1⟩ := inv2.own_dad_inv i hi o ho hst
          by_cases h0 : o.dad.sent.val = 0
          · exact Or.inl h0
          · right
            have h1 : o.dad.sent.val = 1 := by omega
            obtain ⟨-, -, hdl⟩ := hs1 h1
            have hdb := inv2.due_bound.2.1 i hi o ho hst
            have hmin : o.deadline.val ≤ o.last.val + s2.nd.retrans_ms.val := hdl ▸ Nat.min_le_left _ _
            omega
        · intro n hn hnz live
          rcases hcm3 n hn hnz with hn2 | ⟨hrc, hsn, hwn, asrc, hasrc, hne⟩
          · have hcf2 := inv2.cache_fields n hn2 hnz
            have hdb2 := inv2.due_bound.2.2.1 n hn2 hnz
            have hdl2 := hcf2.2.2.2.2.2.2.2.2.1 live
            rw [hnow3, hret3]
            refine ⟨fun hr => ?_, fun hr hwn => ?_, fun hwn => ?_⟩
            · simp only [cacheDeadline, hr] at hdl2
              have : n.deadline.val ≤ n.since.val + 5000 := hdl2 ▸ Nat.min_le_left _ _
              omega
            · rcases hr with hr | hr <;> simp only [cacheDeadline, hr, hwn] at hdl2 <;>
                have : n.deadline.val ≤ n.since.val + s2.nd.retrans_ms.val := hdl2 ▸ Nat.min_le_left _ _ <;> omega
            · right
              have hdb_ns := hdb2.2 hwn
              have hmin : activeAt (whenReady n.ns_spaced_from s2.nd.retrans_ms.val) ≤
                  whenReady n.ns_spaced_from s2.nd.retrans_ms.val := Nat.min_le_left _ _
              have hmono := hnsm3 n.ns_spaced_from
              rw [hret3] at hmono
              omega
          · refine ⟨(fun h => by rw [hrc] at h; cases h), (fun _ h => by rw [hwn] at h; cases h),
              (fun _ => Or.inl ⟨asrc, hasrc, hne⟩)⟩
        · intro r hr hnz
          rw [hrt3] at hr; rw [hnow3]
          have hdb := inv2.due_bound.2.2.2 r hr hnz
          have hdl := (inv2.routers_fields r hr hnz).2
          rw [hdl] at hdb; unfold activeAt at hdb; omega
    · refine ⟨s2, q2, by rw [ite_eq_right hpos], hs2_now, le_refl _, ?_, inv2⟩
      by_cases hd1 : s1.due.val ≤ s1.now.val
      · obtain ⟨qo, qc, qr⟩ := hs2_quiet hd1
        exact ⟨qo, fun n hn hnz live => let ⟨_, c2, c3, c4⟩ := qc n hn hnz live; ⟨c2, c3, fun hw => Or.inl (c4 hw)⟩, qr⟩
      · have hs2_s1 : s2 = s1 := hs2_lt (by omega)
        subst hs2_s1
        have hlt1 : s1.now.val < s1.due.val := by omega
        refine ⟨?_, ?_, ?_⟩
        · intro i hi o ho hst
          obtain ⟨hsle, -, -, -, hs1⟩ := inv2.own_dad_inv i hi o ho hst
          by_cases h0 : o.dad.sent.val = 0
          · exact Or.inl h0
          · right
            have h1 : o.dad.sent.val = 1 := by omega
            obtain ⟨-, -, hdl⟩ := hs1 h1
            have hdb := inv2.due_bound.2.1 i hi o ho hst
            have hmin : o.deadline.val ≤ o.last.val + s1.nd.retrans_ms.val := hdl ▸ Nat.min_le_left _ _
            omega
        · intro n hn hnz live
          have hcf := inv2.cache_fields n hn hnz
          have hdb := inv2.due_bound.2.2.1 n hn hnz
          have hdl := hcf.2.2.2.2.2.2.2.2.1 live
          refine ⟨fun hr => ?_, fun hr hwn => ?_, fun hwn => ?_⟩
          · simp only [cacheDeadline, hr] at hdl
            have : n.deadline.val ≤ n.since.val + 5000 := hdl ▸ Nat.min_le_left _ _
            omega
          · rcases hr with hr | hr <;> simp only [cacheDeadline, hr, hwn] at hdl <;>
              have : n.deadline.val ≤ n.since.val + s1.nd.retrans_ms.val := hdl ▸ Nat.min_le_left _ _ <;> omega
          · right
            have hdb_ns := hdb.2 hwn
            have hmin : activeAt (whenReady n.ns_spaced_from s1.nd.retrans_ms.val) ≤
                whenReady n.ns_spaced_from s1.nd.retrans_ms.val := Nat.min_le_left _ _
            omega
        · intro r hr hnz
          have hdb := inv2.due_bound.2.2.2 r hr hnz
          have hdl := (inv2.routers_fields r hr hnz).2
          rw [hdl] at hdb; unfold activeAt at hdb; omega
  obtain ⟨s3, q3, hs3_exec, hs3_now, hs3_up, hs3_quiet, inv3⟩ := hs3_ex
  rw [hs3_exec, Std.bind_ok] at hprep
  -- Step 3: `ready_owed_offset` on `s3`
  obtain ⟨ready, ready_owed_offset_post⟩ := LinkLayerNdCore.ready_owed_offset_spec s3 inv3.owed_start_lt inv3.owed_len_le
  have hready := ready_owed_offset_post.run
  have hready_le := ready_owed_offset_post.le
  have hready_res := ready_owed_offset_post.ready_all
  rw [hready, Std.bind_ok] at hprep
  by_cases hreq_len : ready = s3.owed_len
  · rw [ite_eq_left hreq_len] at hprep
    have howed_s3 : ∀ out, Owed.Nd out ∈ ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8 →
        out.target_link = .Resolve := by
      intro out hout
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hout
      have hlen_r : (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8).length = s3.owed_len.val := by simp [ringElems]
      obtain ⟨out', hout', htl'⟩ := hready_res i (by rw [hreq_len]; omega)
      rw [List.getElem?_eq_getElem hi, hget, Option.some.injEq, Owed.Nd.injEq] at hout'
      rw [hout']; exact htl'
    -- The ARP scan keeps the ND state and the already classified replies.
    have hfin : s' = { s3 with
        neighbours := s'.neighbours, owed_up := s'.owed_up, owed_up_len := s'.owed_up_len,
        due := s'.due, arp_due := s'.arp_due } ∧
        (s3.now.val < s3.due.val → s'.due = s3.due) ∧
        (s3.due.val ≤ s3.now.val → discovery.Link.nd_ready_len Mem s3 s1.now = ok 0#usize) := by
      have hreq_branch : ∀ (t : ArrayLink) (invt : StateInv c t q3),
          t = { s3 with due := t.due } →
          (if s1.now < s3.arp_due then ok (none, t) else Link.request_header Mem t) = ok (none, s') →
          s' = { s3 with
            neighbours := s'.neighbours, owed_up := s'.owed_up, owed_up_len := s'.owed_up_len,
            due := t.due, arp_due := s'.arp_due } := by
        intro t invt ht hbr
        by_cases ha : s1.now < s3.arp_due
        · rw [ite_eq_left ha, ok.injEq, Prod.mk.injEq] at hbr
          rw [← hbr.2, ht]
        · rw [ite_eq_right ha] at hbr
          have h1 := (request_header_none_exact invt hbr).fields
          rw [h1, ht]
      by_cases hge3 : s1.now >= s3.due
      · rw [ite_eq_left hge3] at hprep
        obtain ⟨len, _, _, _, _, nd_ready_len_post⟩ := LinkLayerNdWire.nd_ready_len_spec s3 s1.now inv3.own_len_le
        have hlen_ok := nd_ready_len_post.len_run
        rw [hlen_ok, Std.bind_ok] at hprep
        by_cases hpos_l : len > 0#usize
        · rw [ite_eq_left hpos_l, ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1
        · rw [ite_eq_right hpos_l] at hprep
          have hlen0 : len = 0#usize := UScalar.eq_of_val_eq (by have : ¬ (len.val > 0) := hpos_l; change len.val = 0; omega)
          obtain ⟨d, hd, hdb_d, -⟩ := next_due_spec s3 inv3.own_len_le
          rw [hd, Std.bind_ok] at hprep
          have inv3d : StateInv c { s3 with due := d } q3 := inv3.with_due hdb_d
          have hs'_d := hreq_branch { s3 with due := d } inv3d rfl hprep
          have hdue_eq : s'.due = d := by rw [hs'_d]
          exact ⟨by rw [← hdue_eq] at hs'_d; exact hs'_d,
            fun hlt => by exfalso; rw [hs3_now] at hlt; have : s3.due.val ≤ s1.now.val := hge3; omega,
            fun _ => hlen0 ▸ hlen_ok⟩
      · rw [ite_eq_right hge3] at hprep
        have hs'_d := hreq_branch s3 inv3 rfl hprep
        have hdue_eq : s'.due = s3.due := by rw [hs'_d]
        exact ⟨by rw [← hdue_eq] at hs'_d; exact hs'_d, fun _ => hdue_eq,
          fun hle => by exfalso; apply hge3; rw [← hs3_now]; exact hle⟩
    obtain ⟨hs'_eq3, hs'_due_lt, hndl0⟩ := hfin
    have hs'_now : s'.now = s1.now := by rw [hs'_eq3, hs3_now]
    have hs'_nd : s'.nd = s3.nd := by rw [hs'_eq3]
    have hs'_ow : s'.owed = s3.owed ∧ s'.owed_start = s3.owed_start ∧ s'.owed_len = s3.owed_len := by
      rw [hs'_eq3]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨live, hperm, hlive⟩ := clean_owedNa_of_not_overdue inv' hnm hno
    have howed' : ∀ out, Owed.Nd out ∈ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 →
        out.target_link = .Resolve := by
      rw [hs'_ow.1, hs'_ow.2.1, hs'_ow.2.2]; exact howed_s3
    by_cases hlt_d : s3.now.val < s3.due.val
    · have hlt_d' : s'.now.val < s'.due.val := by rw [hs'_due_lt hlt_d, hs'_now, ← hs3_now]; exact hlt_d
      exact LinkLayerProgress.not_overdue_next_of_lt_due inv' hperm hlive hlt_d' howed'
    · have hge_d : s3.due.val ≤ s3.now.val := by omega
      have hnd0 := hndl0 hge_d
      obtain ⟨len, dad, ns, src, rs, nd_ready_len_post⟩ :=
        LinkLayerNdWire.nd_ready_len_spec s3 s1.now inv3.own_len_le
      have hdad := nd_ready_len_post.dad_run
      have hns := nd_ready_len_post.ns_run
      have hsrc := nd_ready_len_post.assigned
      have hrs := nd_ready_len_post.rs_run
      have hlen_ok := nd_ready_len_post.len_run
      have hiff0 := nd_ready_len_post.len_zero_iff
      rw [hnd0, ok.injEq] at hlen_ok; subst hlen_ok
      obtain ⟨hdad_eq, hns_eq, -⟩ := hiff0.mp rfl
      obtain ⟨dad', ready_dad_post⟩ := LinkLayerNdWire.ready_dad_spec s3 s1.now inv3.own_len_le
      have hdad' := ready_dad_post.run
      have hdad_prev := ready_dad_post.before
      rw [hdad, ok.injEq] at hdad'; subst hdad'
      obtain ⟨ns', src', ready_ns_post⟩ := LinkLayerNdWire.ready_ns_spec s3 s1.now inv3.own_len_le
      have hsrc' := ready_ns_post.assigned
      have hns' := ready_ns_post.run
      have hns_none := ready_ns_post.none
      rw [hns, ok.injEq] at hns'; subst hns'
      rw [hsrc, ok.injEq] at hsrc'; subst hsrc'
      obtain ⟨qo, qc, qr⟩ := hs3_quiet
      refine not_overdue_next_of_raw_quiet inv' hperm hlive ?_ ?_ ?_ ?_ howed'
      · intro i hi o ho hst
        rw [hs'_nd] at hi ho ⊢; rw [hs'_now]
        have hdad_not := hdad_prev i (by omega) o ho
        have htr1 : s3.nd.dad_transmits.val = 1 := by rw [inv3.dad_one]; rfl
        have hsent_le : o.dad.sent.val ≤ 1 := (inv3.own_dad_inv i hi o ho hst).1
        by_cases h0 : o.dad.sent.val = 0
        · right
          refine ⟨h0, ?_⟩
          have hnp : ¬ LinkLayerNdWire.dadRefusedPassed s3.nd.retrans_ms s1.now o :=
            fun hp => hdad_not ⟨hst, by omega, Or.inl h0, hp⟩
          unfold LinkLayerNdWire.dadRefusedPassed at hnp
          push Not at hnp
          obtain ⟨t, ht, hlt⟩ := hnp
          have hn : s3.now.val = s1.now.val := by rw [hs3_now]
          simp only [ownRetryAt, ht]; omega
        · left
          have hs1 : o.dad.sent.val = 1 := by omega
          rcases qo i hi o ho hst with h0' | hlt
          · exact absurd h0' h0
          · exact ⟨hs1, by rw [← hs3_now]; exact hlt⟩
      · intro n hn hnz live
        rw [hs'_nd] at hn ⊢; rw [hs'_now, ← hs3_now]
        obtain ⟨c2, c3, -⟩ := qc n hn hnz live
        exact ⟨c2, c3⟩
      · intro n hn hnz hwn
        rw [hs'_nd] at hn ⊢; rw [hs'_now]
        obtain ⟨-, -, c4⟩ := qc n hn hnz (live_of_want inv3 hn hnz hwn)
        rcases c4 hwn with ⟨asrc, hasrc, hasrc_ne⟩ | hlt_ns
        · rw [hsrc, ok.injEq] at hasrc; subst hasrc
          rcases hns_none hns_eq with h0 | hnone_ns
          · exact absurd h0 hasrc_ne
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
            have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
            have hnotp := hnone_ns j hj8 _ (List.getElem?_eq_getElem hj)
            unfold LinkLayerNdWire.nsReadyPred at hnotp
            cases hwm : (s3.nd.cache.val[j]'hj).ns_spaced_from with
            | Never => exact hnotp ⟨hnz, hwn, by rw [hwm]; trivial⟩
            | At t =>
              by_contra hle_t
              exact hnotp ⟨hnz, hwn, by rw [hwm]; omega⟩
        · rw [← hs3_now]
          cases hwm : n.ns_spaced_from with
          | Never => rw [hwm] at hlt_ns; simp [whenReady] at hlt_ns
          | At t => rw [hwm] at hlt_ns; simp only [whenReady] at hlt_ns; omega
      · intro r hr hnz
        rw [hs'_nd] at hr; rw [hs'_now, ← hs3_now]
        exact qr r hr hnz
  · -- `ready ≠ s3.owed_len`: `prepare` returns `some _`, contradicting `none`!
    exfalso
    rw [ite_eq_right hreq_len] at hprep
    have hlen8 : s3.owed.to_slice.len = 8#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Array.val_to_slice]
    have hready_lt : ready.val < s3.owed_len.val := by
      have : ready.val ≠ s3.owed_len.val := fun e => hreq_len (UScalar.eq_of_val_eq e)
      omega
    have hready8 : ready.val < 8 := by have := inv3.owed_len_le; omega
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s3.owed_start ready 8#usize inv3.owed_start_lt hready8 (by decide)
    have hidx8 : idx.val < 8 := by
      have : idx.val = (s3.owed_start.val + ready.val) % 8 := by simpa using hidxv
      omega
    obtain ⟨o, ho, -⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s3.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice]; exact hidx8))
    obtain ⟨olen, holen, -⟩ := LinkLayerNdWire.owed_len_of_spec o
    simp only [array_as_ref_eq, hlen8, hidx, ho, holen, Std.bind_ok, ok.injEq, Prod.mk.injEq] at hprep
    cases hprep.1

end LinkLayerWakeProgress

namespace LinkLayerNdBridge

/-! The `#rfc_acceptance`-clean macros of `LinkLayerTop` (local there), so the
statements below name only translation and spec constants. -/

local macro "memInst!" : term =>
  `(fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayOwed8)

local macro "arrayLink!" : term =>
  `(fictionet_layer_link.Link fictionet_layer_link.memory.Arrays
      (Std.Array Std.U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize))

local macro "arrayArenas!" : term =>
  `(fictionet_layer_link.memory.Arenas fictionet_layer_link.memory.Arrays
      (Std.Array Std.U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize))

local macro "linkTakes!" : term =>
  `(fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple memInst!)

local macro "linkApi!" : term =>
  `(Machines.Calls.Api.mk
      (S := arrayLink!)
      (Q := fictionet_interface_packets.LinkCall)
      (A := fictionet_interface_packets.LinkAnswer)
      (fun s now q => fictionet_layer_link.Link.call memInst! s now q)
      (fun _ _ => True))

/-- Every `TopDeps` field, from the proved modules. -/
def topDeps (c : _root_.Link.Calls.Config) : LinkLayerTop.TopDeps c where
  rank := LinkLayerWakeProgress.wakeRank
  rank_advance_le := LinkLayerWakeProgress.wakeRank_advance_le
  rank_next_due_le := fun hown hd => LinkLayerWakeProgress.wakeRank_next_due_le hown hd
  rank_request_header_none_le := fun inv hreq =>
    LinkLayerWakeProgress.wakeRank_request_header_none_le inv hreq
  prepare_none_not_overdue := fun now inv cap inv' hprep hclean =>
    ⟨hclean.1,
      LinkLayerWakeProgress.prepare_none_not_overdue inv cap inv' hprep hclean.1 hclean.2.1,
      hclean.2.2⟩
  wake_step_progress := fun now s' s'' w inv hsol hprep hpull hwake hw_ne hhalf =>
    LinkLayerWakeProgress.wake_step_progress now s' s'' w inv hsol hprep hpull hwake hw_ne hhalf
  request_spec := fun inv rq => request_top_spec inv rq
  confirm6_spec := fun inv cf => confirm6_top_spec inv cf
  timers_spec := fun {s q} inv hdue => by
    obtain ⟨s', es, q', timers_top_post⟩ :=
      timers_top_spec inv hdue
    have htm := timers_top_post.run
    have h1 := timers_top_post.runs
    have h2 := timers_top_post.below_nil
    have h3 := timers_top_post.above_nil
    have h4 := timers_top_post.up_nil
    have h5 := timers_top_post.down_nil
    have h6 := timers_top_post.time_ok
    have h7 := timers_top_post.inv
    have h8 := timers_top_post.clean
    have h9 := timers_top_post.now_eq
    have h10 := timers_top_post.addresses_len_eq
    have h11 := timers_top_post.neighbours_eq
    have h12 := timers_top_post.unheld_since_eq
    have h13 := timers_top_post.keep_ms_eq
    have h14 := timers_top_post.arp_due_eq
    have h15 := timers_top_post.owed_up_len_le
    exact ⟨s', es, q', htm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      LinkLayerWakeProgress.timers_rank_le inv hdue htm⟩
  prune_owed_spec := fun {s q} inv => by
    obtain ⟨s', es, q', prune_owed_top_post⟩ := prune_owed_top_spec inv
    have hpr := prune_owed_top_post.run
    have h1 := prune_owed_top_post.runs
    have h2 := prune_owed_top_post.below_nil
    have h3 := prune_owed_top_post.above_nil
    have h4 := prune_owed_top_post.up_nil
    have h5 := prune_owed_top_post.down_nil
    have h6 := prune_owed_top_post.time_ok
    have h7 := prune_owed_top_post.inv
    have h8 := prune_owed_top_post.clean
    have h9 := prune_owed_top_post.now_eq
    have h10 := prune_owed_top_post.addresses_len_eq
    have h11 := prune_owed_top_post.neighbours_eq
    have h12 := prune_owed_top_post.unheld_since_eq
    have h13 := prune_owed_top_post.keep_ms_eq
    have h14 := prune_owed_top_post.arp_due_eq
    have h15 := prune_owed_top_post.owed_up_len_le
    have hpost := prune_owed_top_post.owed_post
    exact ⟨s', es, q', hpr, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      fun _ => LinkLayerWakeProgress.prune_owed_rank_le inv hpr, hpost⟩
  resolve6_spec := fun inv addr => resolve6_top_spec inv addr
  arrive_dispatch_spec := fun inv now below => arrive_dispatch_top_spec inv now below

/-- The link layer meets its RFC specification (`Link.Calls.rfc`) from
`Link.new`, for every medium (`Medium.Ethernet` and `Medium.Ip`) and every
configuration that `Link.new` constructs. -/
theorem link_meets_rfc
    (config : fictionet_layer_link.memory.Config)
    (arenas : arrayArenas!)
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array Std.U8 6#usize)
    (source : fictionet_core.entropy.NdSource)
    (s₀ : arrayLink!)
    (start : fictionet_layer_link.Link.new memInst! config arenas medium address source = ok (some s₀)) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      Machines.Calls.MeetsRfc linkTakes! linkApi!
        (_root_.Link.Calls.rfc
          (_root_.Link.Calls.linkLayerConfig address source
            (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
            fictionet_layer_link.nd.sample_from
            fictionet_layer_link.KEEP_MS
            fictionet_layer_link.nd.REACHABLE_TIME_MS))
        _root_.Link.Calls.linkReading
        _root_.Link.Calls.linkMaxFrame
        (fun _ _ => True) (fun _ _ => True) Rel
        _root_.Link.Calls.linkSized _root_.Link.Calls.linkSizedDown :=
  LinkLayerTop.link_meets_rfc_of_deps config arenas medium address source s₀ start (fun _ => topDeps _)

end LinkLayerNdBridge
