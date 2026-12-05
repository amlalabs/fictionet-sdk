import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Emit
import LinkLayer.Lemmas.Arp.Request
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.PruneOwed
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.Nd.Wire.Write
import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Lemmas.Progress.OnTime
import LinkLayer.Lemmas.Progress.Weight
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.WakeProgress.Apply6
import LinkLayer.Lemmas.WakeProgress.PruneOwed
import LinkLayer.Lemmas.WakeProgress.Rank
import LinkLayer.Lemmas.WakeProgress.Timers

/-! # Progress rank, quiet non-overdue, and wake-step progress for `Link<Arrays>`

This file: `wakeRank_next_due_le`, `due_le_pureNextDue`, `lt_pureNextDue_of_quiet_and_zero_ready`, `prepare_exec_exists`, `wake_step_progress`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerProgress
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerWakeProgress

/-! ## Section 5: `wakeRank_next_due_le` and `wake_step_progress` -/

/-- Setting `due` to `discovery.Link.next_due Mem s` never increases `wakeRank`. -/
theorem wakeRank_next_due_le {s : ArrayLink} {d : U64}
    (hown : s.nd.own_len.val ≤ 4) (hd : discovery.Link.next_due Mem s = ok d) :
    wakeRank { s with due := d } ≤ wakeRank s := by
  have hd_eq : d.val = pureNextDue s := next_due_eq_pureNextDue s hown hd
  rw [wakeRank_eq_core, wakeRank_eq_core]
  have hcore : coreWakeRank { s with due := d } = coreWakeRank s := rfl
  have huz : unheldZeroLive { s with due := d } = unheldZeroLive s := rfl
  have hnd : pureNextDue { s with due := d } = pureNextDue s := rfl
  have harp : pureExactArpDue { s with due := d } = pureExactArpDue s := rfl
  rw [hcore, huz, hnd, harp]
  dsimp only
  rw [hd_eq]
  have h0 : (if pureNextDue s < pureNextDue s then 1 else 0) = 0 := by simp
  rw [h0]; omega

/-- Under `StateInv`, `s.due.val ≤ pureNextDue s`. -/
theorem due_le_pureNextDue {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    s.due.val ≤ pureNextDue s := by
  obtain ⟨d, hd, -, hwit⟩ := next_due_spec s inv.own_len_le
  have hd_eq : d.val = pureNextDue s := next_due_eq_pureNextDue s inv.own_len_le hd
  rw [← hd_eq]
  rcases hwit with rfl | ⟨i, hi, o, ho, hst, rfl⟩ | ⟨n, hn, hnz, rfl | ⟨hwn, hdv⟩⟩ | ⟨r, hr, hnz, rfl⟩
  · exact inv.due_bound.1
  · exact inv.due_bound.2.1 i hi o ho hst
  · exact (inv.due_bound.2.2.1 n hn hnz).1
  · rw [hdv]; exact (inv.due_bound.2.2.1 n hn hnz).2 hwn
  · exact inv.due_bound.2.2.2 r hr hnz

/-- When `s` is post-timers quiet at `s.now < U64.max / 2` and `nd_ready_len Mem s s.now = ok 0#usize`,
`s.now.val < pureNextDue s`. -/
theorem lt_pureNextDue_of_quiet_and_zero_ready {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (hsol : SolicitAtInv s)
    (hhalf : s.now.val < U64.max / 2)
    (hnd0 : discovery.Link.nd_ready_len Mem s s.now = ok 0#usize)
    (hown : ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → o.state = .Tentative →
      o.dad.sent.val = 0 ∨ s.now.val < o.last.val + s.nd.retrans_ms.val)
    (hcache : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.failed = false →
      (n.entry.reach = .Reachable → s.now.val < n.since.val + s.nd.reachable_ms.val) ∧
      (n.entry.reach = .Delay → s.now.val < n.since.val + 5000) ∧
      ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
        s.now.val < n.since.val + s.nd.retrans_ms.val) ∧
      (n.want_ns ≠ .Nothing →
        (∃ asrc, nd.Nd.assigned_source Mem s.nd = ok asrc ∧ asrc ≠ 0#u128) ∨
        s.now.val < whenReady n.ns_spaced_from s.nd.retrans_ms.val))
    (hc : CooldownFuture s)
    (hrtr : ∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 →
      s.now.val < r.since.val + r.lifetime_ms.val)
    (hrs : s.nd.solicit_at ≠ core.num.U64.MAX → s.nd.solicitations = 0#u8 →
      s.nd.solicit_at.val ≤ s.now.val → s.now.val < s.nd.enabled_at.val + 1001) :
    s.now.val < pureNextDue s := by
  have hmax_nat := u64_max_nat
  have hlt_m1 : s.now.val < U64.max - 1 := by omega
  obtain ⟨len, dad, ns, src, rs, nd_ready_len_post⟩ :=
    LinkLayerNdWire.nd_ready_len_spec s s.now inv.own_len_le
  have hdad := nd_ready_len_post.dad_run
  have hns := nd_ready_len_post.ns_run
  have hsrc := nd_ready_len_post.assigned
  have hrs_ok := nd_ready_len_post.rs_run
  have hlen_ok := nd_ready_len_post.len_run
  have hiff0 := nd_ready_len_post.len_zero_iff
  rw [hnd0, ok.injEq] at hlen_ok; subst hlen_ok
  obtain ⟨hdad_eq, hns_eq, hrs_eq⟩ := hiff0.mp rfl
  obtain ⟨dad', ready_dad_post⟩ := LinkLayerNdWire.ready_dad_spec s s.now inv.own_len_le
  have hdad' := ready_dad_post.run
  have hdad_prev := ready_dad_post.before
  rw [hdad, ok.injEq] at hdad'; subst hdad'
  obtain ⟨ns', src', ready_ns_post⟩ := LinkLayerNdWire.ready_ns_spec s s.now inv.own_len_le
  have hsrc' := ready_ns_post.assigned
  have hns' := ready_ns_post.run
  have hns_none := ready_ns_post.none
  rw [hns, ok.injEq] at hns'; subst hns'
  rw [hsrc, ok.injEq] at hsrc'; subst hsrc'
  obtain ⟨rs', hrs', hrs_iff⟩ := LinkLayerNdWire.ready_rs_spec s s.now
  rw [hrs_ok, ok.injEq] at hrs'; subst hrs'
  obtain ⟨d, hd, -, hwit⟩ := next_due_spec s inv.own_len_le
  have hd_eq : d.val = pureNextDue s := next_due_eq_pureNextDue s inv.own_len_le hd
  rw [← hd_eq]
  rcases hwit with rfl | ⟨i, hi, o, ho, hst, rfl⟩ | ⟨n, hn, hnz, rfl | ⟨hwn, hdv⟩⟩ | ⟨r, hr, hnz, rfl⟩
  · -- Witness 1: `d = s.nd.solicit_at`
    by_cases hmax : s.nd.solicit_at = core.num.U64.MAX
    · have : s.nd.solicit_at.val = U64.max := by rw [hmax]; exact u64_max_val
      omega
    · by_contra hle
      have hle' : s.nd.solicit_at.val ≤ s.now.val := by omega
      have hpred : LinkLayerNdWire.rsReadyPred s s.now := by
        rcases hsol hmax with ⟨hs0, hsa⟩ | ⟨hpos, hlt3, l, hl, hsa⟩
        · have hs0_val : s.nd.solicitations.val = 0 := by rw [hs0]; rfl
          have hlt1001 := hrs hmax hs0 hle'
          unfold activeAt at hsa
          exact ⟨hmax, by omega, Or.inl ⟨hs0, by omega, by omega⟩⟩
        · have hsne : s.nd.solicitations ≠ 0#u8 := fun h0 => by
            have : s.nd.solicitations.val = 0 := by rw [h0]; rfl
            omega
          unfold activeAt at hsa
          exact ⟨hmax, hlt3, Or.inr ⟨hsne, by rw [hl]; omega⟩⟩
      have htrue := hrs_iff.mpr hpred
      rw [hrs_eq] at htrue; cases htrue
  · -- Witness 2: tentative own address `o.deadline`
    have hdad_not := hdad_prev i (by rw [hdad_eq]; exact hi) o ho
    have htr1 : s.nd.dad_transmits.val = 1 := by rw [inv.dad_one]; rfl
    obtain ⟨hsent_le, -, -, hsent0, hsent1⟩ := inv.own_dad_inv i hi o ho hst
    by_cases h0 : o.dad.sent.val = 0
    · have hnp : ¬ LinkLayerNdWire.dadRefusedPassed s.nd.retrans_ms s.now o :=
        fun hp => hdad_not ⟨hst, by omega, Or.inl h0, hp⟩
      unfold LinkLayerNdWire.dadRefusedPassed at hnp
      push Not at hnp
      obtain ⟨t, ht, hlt⟩ := hnp
      obtain ⟨-, hdl⟩ := hsent0 h0
      rw [hdl]; simp only [activeAt, ownRetryAt, ht]; omega
    · have hs1 : o.dad.sent.val = 1 := by omega
      obtain ⟨-, -, hdl⟩ := hsent1 hs1
      rcases hown i hi o ho hst with h0' | hlt
      · exact absurd h0' h0
      · rw [hdl]; unfold activeAt; omega
  · -- Witness 3a: cache entry `n.deadline`
    cases failed : n.failed with
    | true => exact hc n hn hnz failed hhalf
    | false =>
      have hdl := (inv.cache_fields n hn hnz).2.2.2.2.2.2.2.2.1 failed
      obtain ⟨c1, c2, c3, -⟩ := hcache n hn hnz failed
      rw [hdl]
      cases hrc : n.entry.reach with
      | Stale => simp only [cacheDeadline, hrc]; omega
      | Reachable =>
        simp only [cacheDeadline, hrc]; unfold activeAt
        have := c1 hrc; omega
      | Delay =>
        simp only [cacheDeadline, hrc]; unfold activeAt
        have := c2 hrc; omega
      | Incomplete =>
        cases hwn : n.want_ns with
        | Nothing =>
          simp only [cacheDeadline, hrc, hwn]; unfold activeAt
          have := c3 (Or.inl hrc) hwn; omega
        | Multicast | Unicast => simp only [cacheDeadline, hrc, hwn]; omega
      | Probe =>
        cases hwn : n.want_ns with
        | Nothing =>
          simp only [cacheDeadline, hrc, hwn]; unfold activeAt
          have := c3 (Or.inr hrc) hwn; omega
        | Multicast | Unicast => simp only [cacheDeadline, hrc, hwn]; omega
  · -- Witness 3b: NS pacing deadline for `n` with `n.want_ns ≠ .Nothing`
    rw [hdv]; unfold activeAt
    obtain ⟨-, -, -, c4⟩ := hcache n hn hnz (live_of_want inv hn hnz hwn)
    rcases c4 hwn with ⟨asrc, hasrc, hasrc_ne⟩ | hlt_ns
    · rw [hsrc, ok.injEq] at hasrc; subst hasrc
      rcases hns_none hns_eq with h0 | hnone_ns
      · exact absurd h0 hasrc_ne
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
        have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
        have hnotp := hnone_ns j hj8 _ (List.getElem?_eq_getElem hj)
        unfold LinkLayerNdWire.nsReadyPred at hnotp
        cases hwm : (s.nd.cache.val[j]'hj).ns_spaced_from with
        | Never => exfalso; exact hnotp ⟨hnz, hwn, by rw [hwm]; trivial⟩
        | At t =>
          simp only [whenReady]
          by_contra hle_t
          exact hnotp ⟨hnz, hwn, by rw [hwm]; omega⟩
    · omega
  · -- Witness 4: router `r.until`
    have hrf := (inv.routers_fields r hr hnz).2
    have hlt_r := hrtr r hr hnz
    rw [hrf]; unfold activeAt; omega

/-- `prepare Mem s now` always succeeds from a `StateInv` state. -/
theorem prepare_exec_exists {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (now : U64) :
    ∃ o s', Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now = ok (o, s') := by
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hle1 : s.now.val ≤ now1.val := le_of_le_of_eq (le_max_left _ _) (advance_now_val s now).symm
  have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hle1
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
  rw [advance_spec, Std.bind_ok]
  change ∃ o s', (do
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
      ok (some ({ len := i1, requested := (), least := 0#usize } : fictionet_core.layer.Header fictionet_interface_frames.Device), self3)) = ok (o, s')
  have hs2 : ∃ s2 q2,
      (if s1.now >= s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s2 ∧
      s2.now = s1.now ∧ StateInv c s2 q2 := by
    by_cases hge : s1.due ≤ s1.now
    · obtain ⟨s2, _, q2, timers_post⟩ := timers_spec inv1 hge
      have htm := timers_post.run
      have hnow2 := timers_post.now_eq
      have hinv2 := timers_post.inv
      exact ⟨s2, q2, by rw [ite_eq_left hge]; exact htm, hnow2, hinv2⟩
    · exact ⟨s1, q.at now1.val, by rw [ite_eq_right hge], rfl, inv1⟩
  obtain ⟨s2, q2, hs2_exec, hs2_now, inv2⟩ := hs2
  rw [hs2_exec, Std.bind_ok]
  have hs3 : ∃ s3 q3,
      (if s2.owed_len > 0#usize then discovery.Link.prune_owed Mem s2 s1.now else ok s2) = ok s3 ∧
      StateInv c s3 q3 := by
    by_cases hpos : s2.owed_len > 0#usize
    · obtain ⟨s3, _, q3, prune_owed_post⟩ := prune_owed_spec inv2
      have hpr := prune_owed_post.run
      have inv3 := prune_owed_post.inv
      exact ⟨s3, q3, by rw [ite_eq_left hpos, ← hs2_now]; exact hpr, inv3⟩
    · exact ⟨s2, q2, by rw [ite_eq_right hpos], inv2⟩
  obtain ⟨s3, q3, hs3_exec, inv3⟩ := hs3
  rw [hs3_exec, Std.bind_ok]
  obtain ⟨ready, ready_owed_offset_post⟩ := LinkLayerNdCore.ready_owed_offset_spec s3 inv3.owed_start_lt inv3.owed_len_le
  have hready := ready_owed_offset_post.run
  have hready_le := ready_owed_offset_post.le
  rw [hready, Std.bind_ok]
  by_cases hreq_len : ready = s3.owed_len
  · rw [ite_eq_left hreq_len]
    by_cases hge3 : s1.now >= s3.due
    · rw [ite_eq_left hge3]
      obtain ⟨len, _, _, _, _, nd_ready_len_post⟩ := LinkLayerNdWire.nd_ready_len_spec s3 s1.now inv3.own_len_le
      have hlen_ok := nd_ready_len_post.len_run
      rw [hlen_ok, Std.bind_ok]
      by_cases hpos_l : len > 0#usize
      · rw [ite_eq_left hpos_l]; exact ⟨_, _, rfl⟩
      · rw [ite_eq_right hpos_l]
        obtain ⟨d, hd, hdb_d, -⟩ := next_due_spec s3 inv3.own_len_le
        rw [hd, Std.bind_ok]
        by_cases ha : s1.now < s3.arp_due
        · rw [ite_eq_left ha]; exact ⟨_, _, rfl⟩
        · rw [ite_eq_right ha]
          have inv3d : StateInv c { s3 with due := d } q3 := { inv3 with due_bound := hdb_d }
          obtain ⟨o, s', _, _, request_header_post⟩ := request_header_spec inv3d
          have hreq := request_header_post.run
          exact ⟨o, s', hreq⟩
    · rw [ite_eq_right hge3]
      by_cases ha : s1.now < s3.arp_due
      · rw [ite_eq_left ha]; exact ⟨_, _, rfl⟩
      · rw [ite_eq_right ha]
        obtain ⟨o, s', _, _, request_header_post⟩ := request_header_spec inv3
        have hreq := request_header_post.run
        exact ⟨o, s', hreq⟩
  · rw [ite_eq_right hreq_len]
    have hlen8 : s3.owed.to_slice.len = 8#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
    have hready_lt : ready.val < s3.owed_len.val := by
      have : ready.val ≠ s3.owed_len.val := fun e => hreq_len (UScalar.eq_of_val_eq e)
      omega
    have hready8 : ready.val < 8 := by have := inv3.owed_len_le; omega
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s3.owed_start ready 8#usize inv3.owed_start_lt hready8 (by decide)
    have hidx8 : idx.val < 8 := by
      have : idx.val = (s3.owed_start.val + ready.val) % 8 := by simpa using hidxv
      omega
    obtain ⟨o, ho, -⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s3.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, owed_len_8]; exact hidx8))
    obtain ⟨olen, holen, -⟩ := LinkLayerNdWire.owed_len_of_spec o
    simp only [mem_owed_ref, array_as_ref_eq, hlen8, hidx, ho, holen, Std.bind_ok]
    exact ⟨_, _, rfl⟩

/-- `pureNextDue` is unchanged when all `nd` fields that contribute to `next_due` are equal. -/
private theorem pureNextDue_eq_of_nd_fields {s1 s2 : ArrayLink}
    (h1 : s1.nd.own = s2.nd.own) (h2 : s1.nd.own_len = s2.nd.own_len)
    (h3 : s1.nd.cache = s2.nd.cache) (h4 : s1.nd.routers = s2.nd.routers)
    (h6 : s1.nd.retrans_ms = s2.nd.retrans_ms)
    (h7 : s1.nd.solicit_at = s2.nd.solicit_at) :
    pureNextDue s1 = pureNextDue s2 := by
  unfold pureNextDue
  rw [h1, h2, h3, h4, h6, h7]

/-- Progress across a finite wake step: after `prepare Mem s now = ok (none, s')` and
`pull Mem s' now = ok (.Nothing, s'')` with `wake Mem s' = ok w`, `w.val ≠ U64.max`, and
`max s.now.val (min now.val (U64.max - 1)) < U64.max / 2`, we have `max s.now.val (min now.val (U64.max - 1)) < w.val` and stepping
`prepare Mem s' w = ok (o'', s3)` either produces a header, queues an up-event, or strictly
decreases `wakeRank`. -/
theorem wake_step_progress {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (now : U64) (s' s'' : ArrayLink) (w : U64)
    (inv : StateInv c s q) (hsol : SolicitAtInv s)
    (hprep : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now = ok (none, s'))
    (hpull : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s' now = ok (.Nothing, s''))
    (hwake : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake Mem s' = ok w)
    (hw_ne : w.val ≠ U64.max)
    (hhalf : max s.now.val (min now.val (U64.max - 1)) < U64.max / 2) :
    max s.now.val (min now.val (U64.max - 1)) < w.val ∧
      ∃ o'' s3, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s' w = ok (o'', s3) ∧
        (o''.isSome = true ∨
          (∃ x s4, Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s3 w = ok (.Up x, s4)) ∨
          (∃ w'' s4, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake Mem s3 = ok w'' ∧
            w''.val = U64.max ∧
            Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s3 w = ok (.Nothing, s4)) ∨
          wakeRank s3 < wakeRank s') := by
  -- Phase A: Analyze `prepare Mem s now = ok (none, s')` to get `StateInv c s' q'`, `SolicitAtInv s'`,
  -- `s'.now.val = max s.now.val (min now.val (U64.max - 1))`, `s'.now.val < s'.due.val`, `s'.now.val < s'.arp_due.val`,
  -- `s'.owed_up_len = 0#usize`, and `ready_owed_offset s' = ok s'.owed_len`.
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have hle1 : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hle1
  have hsol1 : SolicitAtInv s1 := hsol
  have hhalf1 : s1.now.val < U64.max / 2 := by change now1.val < _; rw [hnow1_val]; exact hhalf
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
  -- Step A1: `timers` on `s1`
  have hs2_ex : ∃ s2 q2,
      (if s1.now >= s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s2 ∧
      s2.now = s1.now ∧ s1.owed_up_len.val ≤ s2.owed_up_len.val ∧
      SolicitAtInv s2 ∧
      (s1.now.val < s1.due.val → s2 = s1) ∧
      (s1.due.val ≤ s1.now.val →
        (∀ i < s2.nd.own_len.val, ∀ o, s2.nd.own.val[i]? = some o → o.state = .Tentative →
          o.dad.sent.val = 0 ∨ s2.now.val < o.last.val + s2.nd.retrans_ms.val) ∧
        (∀ n ∈ s2.nd.cache.val, n.address ≠ 0#u128 →
          s2.owed_up_len.val = 0 → n.failed = false →
          (n.entry.reach = .Reachable → s2.now.val < n.since.val + s2.nd.reachable_ms.val) ∧
          (n.entry.reach = .Delay → s2.now.val < n.since.val + 5000) ∧
          ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
            s2.now.val < n.since.val + s2.nd.retrans_ms.val) ∧
          (n.want_ns ≠ .Nothing → ∃ asrc, nd.Nd.assigned_source Mem s2.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
        (∀ r ∈ s2.nd.routers.val, r.address ≠ 0#u128 → s2.now.val < r.since.val + r.lifetime_ms.val) ∧
        (s2.nd.solicit_at ≠ core.num.U64.MAX → s2.nd.solicitations = 0#u8 →
          s2.nd.solicit_at.val ≤ s2.now.val → s2.now.val < s2.nd.enabled_at.val + 1001)) ∧
      StateInv c s2 q2 ∧ CooldownFuture s2 := by
    by_cases hge : s1.due ≤ s1.now
    · obtain ⟨s2, _, q2, timers_post⟩ := timers_spec inv1 hge
      have htm := timers_post.run
      have hinv2 := timers_post.inv
      obtain ⟨hnow2, -, -, -, -, -, hup2, -, -, hsol2, qo2, qc2, qr2, qrs2, -, -, hc2, -⟩ := timers_rank_post inv1 hge htm
      exact ⟨s2, q2, by rw [ite_eq_left hge]; exact htm, hnow2, hup2, hsol2 hsol1,
        fun hlt => by have : s1.due.val ≤ s1.now.val := hge; omega, fun _ => ⟨qo2, fun n hn hnz empty => qc2 n hn hnz (Or.inl empty), qr2, qrs2⟩, hinv2, hc2⟩
    · exact ⟨s1, q.at now1.val, by rw [ite_eq_right hge], rfl, le_refl _, hsol1, fun _ => rfl,
        fun hle => by exfalso; exact hge hle, inv1,
        cooldownFuture_of_due_future inv1 (Nat.lt_of_not_ge hge)⟩
  obtain ⟨s2, q2, hs2_exec, hs2_now, hs2_up, hsol2, hs2_lt, hs2_quiet, inv2, hc2⟩ := hs2_ex
  rw [hs2_exec, Std.bind_ok] at hprep
  -- Step A2: `prune_owed` on `s2`
  have hs3_ex : ∃ s3 q3,
      (if s2.owed_len > 0#usize then discovery.Link.prune_owed Mem s2 s1.now else ok s2) = ok s3 ∧
      s3.now = s1.now ∧ s2.owed_up_len.val ≤ s3.owed_up_len.val ∧
      SolicitAtInv s3 ∧
      ((∀ i < s3.nd.own_len.val, ∀ o, s3.nd.own.val[i]? = some o → o.state = .Tentative →
          o.dad.sent.val = 0 ∨ s3.now.val < o.last.val + s3.nd.retrans_ms.val) ∧
        (∀ n ∈ s3.nd.cache.val, n.address ≠ 0#u128 →
          s3.owed_up_len.val = 0 → n.failed = false →
          (n.entry.reach = .Reachable → s3.now.val < n.since.val + s3.nd.reachable_ms.val) ∧
          (n.entry.reach = .Delay → s3.now.val < n.since.val + 5000) ∧
          ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
            s3.now.val < n.since.val + s3.nd.retrans_ms.val) ∧
          (n.want_ns ≠ .Nothing →
            (∃ asrc, nd.Nd.assigned_source Mem s3.nd = ok asrc ∧ asrc ≠ 0#u128) ∨
            s3.now.val < whenReady n.ns_spaced_from s3.nd.retrans_ms.val)) ∧
        (∀ r ∈ s3.nd.routers.val, r.address ≠ 0#u128 → s3.now.val < r.since.val + r.lifetime_ms.val) ∧
        (s3.nd.solicit_at ≠ core.num.U64.MAX → s3.nd.solicitations = 0#u8 →
          s3.nd.solicit_at.val ≤ s3.now.val → s3.now.val < s3.nd.enabled_at.val + 1001)) ∧
      StateInv c s3 q3 ∧ CooldownFuture s3 := by
    by_cases hpos : s2.owed_len > 0#usize
    · obtain ⟨s3, _, q3, prune_owed_post⟩ := prune_owed_spec inv2
      have hpr := prune_owed_post.run
      have inv3 := prune_owed_post.inv
      obtain ⟨hnow3, -, -, -, -, -, hup3, -, hsol3, -, hlt3, hge3, hc3, -⟩ := prune_owed_rank_post inv2 hpr
      refine ⟨s3, q3, by rw [ite_eq_left hpos, ← hs2_now]; exact hpr, hnow3.trans hs2_now, hup3, hsol3 hsol2, ?_, inv3, hc3⟩
      by_cases hd2 : s2.due.val ≤ s2.now.val
      · obtain ⟨qo, qc, qr, qrs⟩ := hge3 hd2
        exact ⟨qo, fun n hn hnz empty live => let ⟨c1, c2, c3, c4⟩ := qc n hn hnz (Or.inl empty) live; ⟨c1, c2, c3, fun hw => Or.inl (c4 hw)⟩, qr, qrs⟩
      · have hlt2 : s2.now.val < s2.due.val := by omega
        obtain ⟨ho3, hol3, hrtr3, hret3, hrch3, hsa3, hsols3, hea3, -, -, hcm3, hnsm3⟩ := hlt3 hlt2
        refine ⟨?_, ?_, ?_, ?_⟩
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
        · intro n hn hnz _ live
          rcases hcm3 n hn hnz with hn2 | ⟨hrc, hsn, hwn, asrc, hasrc, hne⟩
          · have hcf2 := inv2.cache_fields n hn2 hnz
            have hdb2 := inv2.due_bound.2.2.1 n hn2 hnz
            have hdl2 := hcf2.2.2.2.2.2.2.2.2.1 live
            rw [hnow3, hret3, hrch3]
            refine ⟨fun hr => ?_, fun hr => ?_, fun hr hwn => ?_, fun hwn => ?_⟩
            · simp only [cacheDeadline, hr] at hdl2
              have : n.deadline.val ≤ n.since.val + s2.nd.reachable_ms.val := hdl2 ▸ Nat.min_le_left _ _
              omega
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
          · refine ⟨(fun h => by rw [hrc] at h; cases h), (fun h => by rw [hrc] at h; cases h),
              (fun _ h => by rw [hwn] at h; cases h), (fun _ => Or.inl ⟨asrc, hasrc, hne⟩)⟩
        · intro r hr hnz
          rw [hrtr3] at hr; rw [hnow3]
          have hrf := (inv2.routers_fields r hr hnz).2
          have hdb := inv2.due_bound.2.2.2 r hr hnz
          have hmin : r.until.val ≤ r.since.val + r.lifetime_ms.val := hrf ▸ Nat.min_le_left _ _
          omega
        · intro _ _ hle
          rw [hsa3, hnow3] at hle
          have hdb := inv2.due_bound.1
          omega
    · refine ⟨s2, q2, by rw [ite_eq_right hpos], hs2_now, le_refl _, hsol2, ?_, inv2, hc2⟩
      by_cases hd1 : s1.due.val ≤ s1.now.val
      · obtain ⟨qo, qc, qr, qrs⟩ := hs2_quiet hd1
        exact ⟨qo, fun n hn hnz empty live => let ⟨c1, c2, c3, c4⟩ := qc n hn hnz empty live; ⟨c1, c2, c3, fun hw => Or.inl (c4 hw)⟩, qr, qrs⟩
      · have hs2_s1 : s2 = s1 := hs2_lt (by omega)
        subst hs2_s1
        have hlt1 : s1.now.val < s1.due.val := by omega
        refine ⟨?_, ?_, ?_, ?_⟩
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
        · intro n hn hnz _ live
          have hcf := inv2.cache_fields n hn hnz
          have hdb := inv2.due_bound.2.2.1 n hn hnz
          have hdl := hcf.2.2.2.2.2.2.2.2.1 live
          refine ⟨fun hr => ?_, fun hr => ?_, fun hr hwn => ?_, fun hwn => ?_⟩
          · simp only [cacheDeadline, hr] at hdl
            have : n.deadline.val ≤ n.since.val + s1.nd.reachable_ms.val := hdl ▸ Nat.min_le_left _ _
            omega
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
          have hrf := (inv2.routers_fields r hr hnz).2
          have hdb := inv2.due_bound.2.2.2 r hr hnz
          have hmin : r.until.val ≤ r.since.val + r.lifetime_ms.val := hrf ▸ Nat.min_le_left _ _
          omega
        · intro _ _ hle
          have hdb := inv2.due_bound.1; omega
  obtain ⟨s3, q3, hs3_exec, hs3_now, hs3_up, hsol3, hs3_quiet, inv3, hc3⟩ := hs3_ex
  rw [hs3_exec, Std.bind_ok] at hprep
  -- Step A3: `ready_owed_offset` on `s3`
  obtain ⟨ready, ready_owed_offset_post⟩ := LinkLayerNdCore.ready_owed_offset_spec s3 inv3.owed_start_lt inv3.owed_len_le
  have hready := ready_owed_offset_post.run
  have hready_le := ready_owed_offset_post.le
  rw [hready, Std.bind_ok] at hprep
  have hreq_len : ready = s3.owed_len := by
    by_contra hne
    rw [ite_eq_right hne] at hprep
    have hlen8 : s3.owed.to_slice.len = 8#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
    have hready_lt : ready.val < s3.owed_len.val := by
      have : ready.val ≠ s3.owed_len.val := fun e => hne (UScalar.eq_of_val_eq e)
      omega
    have hready8 : ready.val < 8 := by have := inv3.owed_len_le; omega
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s3.owed_start ready 8#usize inv3.owed_start_lt hready8 (by decide)
    have hidx8 : idx.val < 8 := by
      have : idx.val = (s3.owed_start.val + ready.val) % 8 := by simpa using hidxv
      omega
    obtain ⟨o, ho, -⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s3.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, owed_len_8]; exact hidx8))
    obtain ⟨olen, holen, -⟩ := LinkLayerNdWire.owed_len_of_spec o
    simp only [mem_owed_ref, array_as_ref_eq, hlen8, hidx, ho, holen, Std.bind_ok, ok.injEq, Prod.mk.injEq] at hprep
    cases hprep.1
  rw [ite_eq_left hreq_len] at hprep
  -- Step A4: Finish `prepare Mem s now` to get `inv'`, `hsol'`, `s'.now < s'.arp_due`, `s'.now < s'.due`
  have hfin_a : ∃ qPrepared, StateInv c s' qPrepared ∧
      s' = { s3 with
        neighbours := s'.neighbours
        owed_up := s'.owed_up
        owed_up_len := s'.owed_up_len
        due := s'.due
        arp_due := s'.arp_due } ∧
      (s'.owed_up_len.val = 0 → s'.now.val < s'.arp_due.val ∧ s3.owed_up_len.val = 0) ∧
      (s3.now.val < s3.due.val → s'.due = s3.due) ∧
      (s3.due.val ≤ s3.now.val → discovery.Link.nd_ready_len Mem s3 s1.now = ok 0#usize ∧ s'.due.val = pureNextDue s3) := by
    have hreq_branch : ∀ (t : ArrayLink) (invt : StateInv c t q3),
        t = { s3 with due := t.due } →
        (if s1.now < s3.arp_due then ok (none, t) else Link.request_header Mem t) = ok (none, s') →
        ∃ qPrepared, StateInv c s' qPrepared ∧
          s' = { s3 with
            neighbours := s'.neighbours
            owed_up := s'.owed_up
            owed_up_len := s'.owed_up_len
            due := t.due
            arp_due := s'.arp_due } ∧
          (s'.owed_up_len.val = 0 → s'.now.val < s'.arp_due.val ∧ s3.owed_up_len.val = 0) := by
      intro t invt ht hbr
      have ht_now : t.now = s1.now := by rw [ht, hs3_now]
      by_cases ha : s1.now < s3.arp_due
      · rw [ite_eq_left ha, ok.injEq, Prod.mk.injEq] at hbr
        have hs'_t : s' = t := hbr.2.symm
        subst hs'_t
        refine ⟨q3, invt, by rw [ht], ?_⟩
        intro empty
        have arpDue : s'.arp_due = s3.arp_due := congrArg (·.arp_due) ht
        exact ⟨by rw [ht_now, arpDue]; exact ha, by rw [ht] at empty; exact empty⟩
      · rw [ite_eq_right ha] at hbr
        obtain ⟨o, s_r, _, qPrepared, request_header_post⟩ := request_header_spec invt
        have run := request_header_post.run
        have fields := request_header_post.frame
        have valid := request_header_post.inv
        rw [run, ok.injEq, Prod.mk.injEq] at hbr
        have hs'_r : s' = s_r := hbr.2.symm
        rw [hs'_r]
        have noneRun : Link.request_header Mem t = ok (none, s_r) := by
          simpa only [hbr.1] using run
        have dueNow : t.arp_due.val ≤ t.now.val := by
          rw [ht_now, congrArg (·.arp_due) ht]
          exact Nat.le_of_not_lt ha
        have clock : s_r.now = t.now := congrArg (·.now) fields
        have half : t.now.val < U64.max / 2 := by rw [ht_now]; exact hhalf1
        refine ⟨qPrepared, valid, by rw [fields, ht], ?_⟩
        intro empty
        have future := lt_pureExactArpDue_of_request_header_none invt noneRun dueNow half empty
        have actual := (linkRank_request_header_none_strict invt noneRun half dueNow empty).1
        have quiet := (request_header_none_exact invt noneRun).quiet empty
        exact ⟨by rw [clock, actual]; exact future, by rw [quiet, ht] at empty; exact empty⟩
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
        have inv3d : StateInv c { s3 with due := d } q3 := { inv3 with due_bound := hdb_d }
        obtain ⟨qPrepared, inv', hs'_eq, hlt_a⟩ := hreq_branch { s3 with due := d } inv3d rfl hprep
        have hdue_d : s'.due = d := by rw [hs'_eq]
        refine ⟨qPrepared, inv', by rw [← hdue_d] at hs'_eq; exact hs'_eq, hlt_a,
          fun hlt => by exfalso; rw [hs3_now] at hlt; have : s3.due.val ≤ s1.now.val := hge3; omega,
          fun _ => ⟨hlen0 ▸ hlen_ok, by rw [hdue_d]; exact next_due_eq_pureNextDue s3 inv3.own_len_le hd⟩⟩
    · rw [ite_eq_right hge3] at hprep
      obtain ⟨qPrepared, inv', hs'_eq, hlt_a⟩ := hreq_branch s3 inv3 rfl hprep
      have hdue_3 : s'.due = s3.due := by rw [hs'_eq]
      exact ⟨qPrepared, inv', by rw [← hdue_3] at hs'_eq; exact hs'_eq, hlt_a, fun _ => hdue_3,
        fun hle => by exfalso; apply hge3; rw [← hs3_now]; exact hle⟩
  obtain ⟨qPrepared, inv', hs'_eq3, hquietArp, hs'_due_lt, hs'_due_ge⟩ := hfin_a
  have hs'_now : s'.now = s1.now := by rw [hs'_eq3, hs3_now]
  have hs'_now_val : s'.now.val = max s.now.val (min now.val (U64.max - 1)) := by rw [hs'_now]; exact hnow1_val
  have hsol' : SolicitAtInv s' := by unfold SolicitAtInv; rw [hs'_eq3]; exact hsol3
  have hnow_le' : min now.val (U64.max - 1) ≤ s'.now.val := by rw [hs'_now_val]; exact le_max_right _ _
  have hup0' : s'.owed_up_len = 0#usize := owed_up_zero_of_pull_nothing inv' hnow_le' hpull
  obtain ⟨hs'_lt_arp, quiet_s3⟩ := hquietArp (by rw [hup0']; rfl)
  have hs'_lt_due : s'.now.val < s'.due.val := by
    by_cases hlt3 : s3.now.val < s3.due.val
    · rw [hs'_due_lt hlt3, hs'_now, ← hs3_now]; exact hlt3
    · obtain ⟨hnd0, hdue_eq⟩ := hs'_due_ge (by omega)
      obtain ⟨qo, qc, qr, qrs⟩ := hs3_quiet
      rw [hdue_eq, hs'_now, ← hs3_now]
      exact lt_pureNextDue_of_quiet_and_zero_ready inv3 hsol3 (by rw [hs3_now]; exact hhalf1)
        (by rw [hs3_now]; exact hnd0) qo (fun n hn hnz live => qc n hn hnz quiet_s3 live) hc3 qr qrs
  -- Evaluate `wake Mem s' = ok w`
  obtain ⟨off', w', wake_eval_post⟩ := wake_eval s' inv'.owed_start_lt inv'.owed_len_le
  have hoff' := wake_eval_post.off_run
  have hwake' := wake_eval_post.wake_run
  have hw'_eq := wake_eval_post.wake_eq
  change linkLayer.wake s' = ok w at hwake
  rw [hwake, ok.injEq] at hwake'; subst hwake'
  have hoff'_eq : off' = s'.owed_len := by
    have hsame : discovery.Link.ready_owed_offset Mem s' = discovery.Link.ready_owed_offset Mem s3 := by
      unfold discovery.Link.ready_owed_offset
      have h1 : s'.owed = s3.owed := by rw [hs'_eq3]
      have h2 : s'.owed_start = s3.owed_start := by rw [hs'_eq3]
      have h3 : s'.owed_len = s3.owed_len := by rw [hs'_eq3]
      rw [h1, h2, h3]
    rw [hsame, hready, ok.injEq] at hoff'
    have h3 : s'.owed_len = s3.owed_len := by rw [hs'_eq3]
    rw [h3, ← hoff', hreq_len]
  have hw_min : w = (if s'.arp_due < s'.due then s'.arp_due else s'.due) := by
    rw [hw'_eq, hoff'_eq, hup0']
    have hf1 : ¬ (s'.owed_len < s'.owed_len) := fun h => by have : s'.owed_len.val < s'.owed_len.val := h; omega
    have hf2 : ¬ (0#usize > 0#usize) := fun h => by have : 0 < 0 := h; omega
    simp [hf1, hf2]
  have hlt_w : max s.now.val (min now.val (U64.max - 1)) < w.val := by
    rw [← hs'_now_val, hw_min]
    split_ifs <;> assumption
  refine ⟨hlt_w, ?_⟩
  -- Phase B: Run `prepare Mem s' w = ok (o'', s_fin)`
  obtain ⟨o'', s_fin, hprep_w⟩ := prepare_exec_exists inv' w
  refine ⟨o'', s_fin, hprep_w, ?_⟩
  cases ho'' : o'' with
  | some _ => exact Or.inl rfl
  | none =>
    rw [ho''] at hprep_w
    -- Analyze `prepare Mem s' w = ok (none, s_fin)` step by step
    let t1 : ArrayLink := { s' with now := w }
    have hlt_s'_w : s'.now.val < w.val := by rw [hs'_now_val]; exact hlt_w
    have hgt_w : w > s'.now := hlt_s'_w
    have inv_t1 : StateInv c t1 (qPrepared.at w.val) := inv'.tick w (le_of_lt hlt_s'_w)
    have hsol_t1 : SolicitAtInv t1 := hsol'
    have hrk_t1 : wakeRank t1 ≤ wakeRank s' := wakeRank_advance_le s' w (le_of_lt hlt_s'_w)
    have hprep_w' := hprep_w
    unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at hprep_w'
    have hw_lt : w.val < U64.max := by clear * - hw_ne; scalar_tac
    rw [advance_spec, callNow_of_lt hw_lt, Std.bind_ok, ite_eq_left hgt_w] at hprep_w'
    change (do
      let self2 ← if t1.now >= t1.due then discovery.Link.timers Mem t1 t1.now else ok t1
      let self3 ← if self2.owed_len > 0#usize then discovery.Link.prune_owed Mem self2 t1.now else ok self2
      let ready ← discovery.Link.ready_owed_offset Mem self3
      if ready = self3.owed_len then
        if t1.now >= self3.due then do
          let len ← discovery.Link.nd_ready_len Mem self3 t1.now
          if len > 0#usize then ok (some ({ len, requested := (), least := 0#usize } : fictionet_core.layer.Header fictionet_interface_frames.Device), self3)
          else do
            let i ← discovery.Link.next_due Mem self3
            if t1.now < self3.arp_due then ok (none, { self3 with due := i })
            else Link.request_header Mem { self3 with due := i }
        else if t1.now < self3.arp_due then ok (none, self3) else Link.request_header Mem self3
      else do
        let sl ← Mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self3.owed
        let idx ← ring_at self3.owed_start ready (Slice.len sl)
        let o ← Slice.index_usize sl idx
        let i1 ← Link.owed_len_of Mem o
        ok (some ({ len := i1, requested := (), least := 0#usize } : fictionet_core.layer.Header fictionet_interface_frames.Device), self3)) = ok (none, s_fin) at hprep_w'
    -- Step B1: `timers` on `t1`
    have ht2_ex : ∃ t2 qt2,
        (if t1.now >= t1.due then discovery.Link.timers Mem t1 t1.now else ok t1) = ok t2 ∧
        t2.now = w ∧ wakeRank t2 ≤ wakeRank t1 ∧ SolicitAtInv t2 ∧
        t2.addresses_len = t1.addresses_len ∧ t2.neighbours = t1.neighbours ∧
        t2.keep_ms = t1.keep_ms ∧ t2.unheld_since = t1.unheld_since ∧
        t2.arp_due = t1.arp_due ∧
        (t1.due.val ≤ w.val → t2.due.val = pureNextDue t2) ∧
        (t1.due.val ≤ w.val → t1.due.val < pureNextDue t1 → t2.owed_up_len.val = 0 → wakeRank t2 < wakeRank t1) ∧
        (t1.due.val ≤ w.val → wakeRank t2 = wakeRank t1 →
          t2.nd.own = t1.nd.own ∧ t2.nd.own_len = t1.nd.own_len ∧
          t2.nd.cache = t1.nd.cache ∧ t2.nd.routers = t1.nd.routers ∧
          t2.nd.ns_unheld = t1.nd.ns_unheld ∧ t2.nd.retrans_ms = t1.nd.retrans_ms ∧
          t2.nd.solicit_at = t1.nd.solicit_at) ∧
        (t1.due.val ≤ w.val →
          (∀ i < t2.nd.own_len.val, ∀ o, t2.nd.own.val[i]? = some o → o.state = .Tentative →
            o.dad.sent.val = 0 ∨ t2.now.val < o.last.val + t2.nd.retrans_ms.val) ∧
          (∀ n ∈ t2.nd.cache.val, n.address ≠ 0#u128 →
            t2.owed_up_len.val = 0 → n.failed = false →
            (n.entry.reach = .Reachable → t2.now.val < n.since.val + t2.nd.reachable_ms.val) ∧
            (n.entry.reach = .Delay → t2.now.val < n.since.val + 5000) ∧
            ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
              t2.now.val < n.since.val + t2.nd.retrans_ms.val) ∧
            (n.want_ns ≠ .Nothing → ∃ asrc, nd.Nd.assigned_source Mem t2.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
          (∀ r ∈ t2.nd.routers.val, r.address ≠ 0#u128 → t2.now.val < r.since.val + r.lifetime_ms.val) ∧
          (t2.nd.solicit_at ≠ core.num.U64.MAX → t2.nd.solicitations = 0#u8 →
            t2.nd.solicit_at.val ≤ t2.now.val → t2.now.val < t2.nd.enabled_at.val + 1001)) ∧
        StateInv c t2 qt2 ∧ CooldownFuture t2 := by
      by_cases hge : t1.due ≤ t1.now
      · obtain ⟨t2, _, qt2, timers_post⟩ := timers_spec inv_t1 hge
        have htm := timers_post.run
        have inv_t2 := timers_post.inv
        obtain ⟨hnow2, ha2, hnb2, hkm2, huh2, had2, -, hdue2, hrk2, hsol2, qo2, qc2, qr2, qrs2, hstr2, heq2, hc2, -⟩ :=
          timers_rank_post inv_t1 hge htm
        refine ⟨t2, qt2, by rw [ite_eq_left hge]; exact htm, hnow2, hrk2, hsol2 hsol_t1,
          ha2, hnb2, hkm2, huh2, had2, fun _ => hdue2, fun _ hlt empty => hstr2 empty (Or.inl hlt),
          fun _ hwk => let ⟨f1, f2, f3, f4, f5, f6, _, f8, _, _, _, _⟩ := heq2 hwk; ⟨f1, f2, f3, f4, f5, f6, f8⟩,
          fun _ => ⟨qo2, fun n hn hnz empty => qc2 n hn hnz (Or.inl empty), qr2, qrs2⟩, inv_t2, hc2⟩
      · exact ⟨t1, qPrepared.at w.val, by rw [ite_eq_right hge], rfl, le_refl _, hsol_t1,
          rfl, rfl, rfl, rfl, rfl,
          fun hle => by exfalso; exact hge hle,
          fun hle => by exfalso; exact hge hle,
          fun hle => by exfalso; exact hge hle,
          fun hle => by exfalso; exact hge hle, inv_t1,
          cooldownFuture_of_due_future inv_t1 (Nat.lt_of_not_ge hge)⟩
    obtain ⟨t2, qt2, ht2_exec, ht2_now, hrk_t2, hsol_t2, ha_t2, hnb_t2, hkm_t2, huh_t2, had_t2,
      hdue_t2, hstr_t2, heq_t2, hq_t2, inv_t2, hc2⟩ := ht2_ex
    rw [ht2_exec, Std.bind_ok] at hprep_w'
    -- Step B2: `prune_owed` on `t2`
    have ht3_ex : ∃ t3 qt3,
        (if t2.owed_len > 0#usize then discovery.Link.prune_owed Mem t2 t1.now else ok t2) = ok t3 ∧
        t3.now = w ∧ wakeRank t3 ≤ wakeRank t2 ∧ SolicitAtInv t3 ∧
        t3.addresses_len = t2.addresses_len ∧ t3.neighbours = t2.neighbours ∧
        t3.keep_ms = t2.keep_ms ∧ t3.unheld_since = t2.unheld_since ∧
        t3.arp_due = t2.arp_due ∧
        t2.owed_up_len.val ≤ t3.owed_up_len.val ∧
        (wakeRank t3 = wakeRank t2 →
          t3.nd.own = t2.nd.own ∧ t3.nd.own_len = t2.nd.own_len ∧
          t3.nd.cache = t2.nd.cache ∧ t3.nd.routers = t2.nd.routers ∧
          t3.nd.ns_unheld = t2.nd.ns_unheld ∧ t3.nd.retrans_ms = t2.nd.retrans_ms ∧
          t3.nd.solicit_at = t2.nd.solicit_at) ∧
        (t2.due.val ≤ w.val →
          (∀ i < t3.nd.own_len.val, ∀ o, t3.nd.own.val[i]? = some o → o.state = .Tentative →
            o.dad.sent.val = 0 ∨ t3.now.val < o.last.val + t3.nd.retrans_ms.val) ∧
          (∀ n ∈ t3.nd.cache.val, n.address ≠ 0#u128 →
            t3.owed_up_len.val = 0 → n.failed = false →
            (n.entry.reach = .Reachable → t3.now.val < n.since.val + t3.nd.reachable_ms.val) ∧
            (n.entry.reach = .Delay → t3.now.val < n.since.val + 5000) ∧
            ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
              t3.now.val < n.since.val + t3.nd.retrans_ms.val) ∧
            (n.want_ns ≠ .Nothing → ∃ asrc, nd.Nd.assigned_source Mem t3.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
          (∀ r ∈ t3.nd.routers.val, r.address ≠ 0#u128 → t3.now.val < r.since.val + r.lifetime_ms.val) ∧
          (t3.nd.solicit_at ≠ core.num.U64.MAX → t3.nd.solicitations = 0#u8 →
            t3.nd.solicit_at.val ≤ t3.now.val → t3.now.val < t3.nd.enabled_at.val + 1001)) ∧
        StateInv c t3 qt3 ∧ CooldownFuture t3 := by
      by_cases hpos : t2.owed_len > 0#usize
      · obtain ⟨t3, _, qt3, prune_owed_post⟩ := prune_owed_spec inv_t2
        have hpr := prune_owed_post.run
        have inv_t3 := prune_owed_post.inv
        obtain ⟨hnow3, ha3, hnb3, hkm3, huh3, had3, hup3, hrk3, hsol3, heq3, -, hq3, hc3, -⟩ :=
          prune_owed_rank_post inv_t2 hpr
        refine ⟨t3, qt3, by rw [ite_eq_left hpos]; change discovery.Link.prune_owed Mem t2 w = _; rw [← ht2_now]; exact hpr,
          hnow3.trans ht2_now, hrk3, hsol3 hsol_t2, ha3, hnb3, hkm3, huh3, had3, hup3,
          fun hwk => let ⟨f1, f2, f3, f4, f5, f6, _, f8, _, _, _, _, _⟩ := heq3 hwk; ⟨f1, f2, f3, f4, f5, f6, f8⟩,
          fun hle => by
            obtain ⟨qo, qc, qr, qrs⟩ := hq3 (by rw [ht2_now]; exact hle)
            exact ⟨qo, fun n hn hnz empty => qc n hn hnz (Or.inl empty), qr, qrs⟩,
          inv_t3, hc3⟩
      · exact ⟨t2, qt2, by rw [ite_eq_right hpos], ht2_now, le_refl _, hsol_t2,
          rfl, rfl, rfl, rfl, rfl, le_refl _, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          fun hle2 => by
            by_cases hle1 : t1.due.val ≤ w.val
            · exact hq_t2 hle1
            · exfalso
              have ht2_t1 : t2 = t1 := by
                have hng : ¬ (t1.now >= t1.due) := fun h => hle1 h
                rw [ite_eq_right hng, ok.injEq] at ht2_exec; exact ht2_exec.symm
              rw [ht2_t1] at hle2
              omega, inv_t2, hc2⟩
    obtain ⟨t3, qt3, ht3_exec, ht3_now, hrk_t3, hsol_t3, ha_t3, hnb_t3, hkm_t3, huh_t3, had_t3, hup_t3,
      heq_t3, hq_t3, inv_t3, hc3⟩ := ht3_ex
    rw [ht3_exec, Std.bind_ok] at hprep_w'
    -- Step B3: `ready_owed_offset` on `t3`
    obtain ⟨rdy3, ready_owed_offset_post⟩ := LinkLayerNdCore.ready_owed_offset_spec t3 inv_t3.owed_start_lt inv_t3.owed_len_le
    have hrdy3 := ready_owed_offset_post.run
    have hrdy3_le := ready_owed_offset_post.le
    rw [hrdy3, Std.bind_ok] at hprep_w'
    have hrdy3_eq : rdy3 = t3.owed_len := by
      by_contra hne
      rw [ite_eq_right hne] at hprep_w'
      have hlen8 : t3.owed.to_slice.len = 8#usize := by
        apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
      have hready_lt : rdy3.val < t3.owed_len.val := by
        have : rdy3.val ≠ t3.owed_len.val := fun e => hne (UScalar.eq_of_val_eq e)
        omega
      have hready8 : rdy3.val < 8 := by have := inv_t3.owed_len_le; omega
      obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec t3.owed_start rdy3 8#usize inv_t3.owed_start_lt hready8 (by decide)
      have hidx8 : idx.val < 8 := by
        have : idx.val = (t3.owed_start.val + rdy3.val) % 8 := by simpa using hidxv
        omega
      obtain ⟨o, ho, -⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec t3.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, owed_len_8]; exact hidx8))
      obtain ⟨olen, holen, -⟩ := LinkLayerNdWire.owed_len_of_spec o
      simp only [mem_owed_ref, array_as_ref_eq, hlen8, hidx, ho, holen, Std.bind_ok, ok.injEq, Prod.mk.injEq] at hprep_w'
      cases hprep_w'.1
    rw [ite_eq_left hrdy3_eq] at hprep_w'
    -- Step B4: Finish `prepare Mem s' w` -> `t3'` (optional `next_due`) and `s_fin` (optional `request_header`)
    have hfin_b : ∃ t3' qFin,
        t3' = { t3 with due := t3'.due } ∧
        StateInv c t3' qt3 ∧
        wakeRank t3' ≤ wakeRank t3 ∧
        (t3.due.val ≤ w.val → discovery.Link.nd_ready_len Mem t3 w = ok 0#usize) ∧
        StateInv c s_fin qFin ∧
        s_fin.now = t3'.now ∧
        (s_fin.owed_up_len.val = 0 → s_fin = { t3' with arp_due := s_fin.arp_due }) ∧
        wakeRank s_fin ≤ wakeRank t3' ∧
        (t3'.arp_due.val ≤ w.val → Link.request_header Mem t3' = ok (none, s_fin)) := by
      have hreq_b : ∀ (u : ArrayLink) (invu : StateInv c u qt3),
          u = { t3 with due := u.due } →
          (if t1.now < t3.arp_due then ok (none, u) else Link.request_header Mem u) = ok (none, s_fin) →
          ∃ qFin, StateInv c s_fin qFin ∧ s_fin.now = u.now ∧
            (s_fin.owed_up_len.val = 0 → s_fin = { u with arp_due := s_fin.arp_due }) ∧
            wakeRank s_fin ≤ wakeRank u ∧
            (u.arp_due.val ≤ w.val → Link.request_header Mem u = ok (none, s_fin)) := by
        intro u invu hu hbr
        have hu_arp : u.arp_due = t3.arp_due := by rw [hu]
        by_cases ha : t1.now < t3.arp_due
        · rw [ite_eq_left ha, ok.injEq, Prod.mk.injEq] at hbr
          have hs_u : s_fin = u := hbr.2.symm
          subst hs_u
          refine ⟨qt3, invu, rfl, fun _ => rfl, le_refl _, fun hle => ?_⟩
          exfalso; have : w.val < t3.arp_due.val := ha; rw [hu_arp] at hle; omega
        · rw [ite_eq_right ha] at hbr
          obtain ⟨o, s_r, _, qFin, request_header_post⟩ := request_header_spec invu
          have run := request_header_post.run
          have fields := request_header_post.frame
          have valid := request_header_post.inv
          rw [run, ok.injEq, Prod.mk.injEq] at hbr
          have hs_r : s_fin = s_r := hbr.2.symm
          rw [hs_r]
          have noneRun : Link.request_header Mem u = ok (none, s_r) := by
            simpa only [hbr.1] using run
          exact ⟨qFin, valid, congrArg (·.now) fields,
            (request_header_none_exact invu noneRun).quiet,
            wakeRank_request_header_none_le invu noneRun, fun _ => noneRun⟩
      by_cases hge3 : t1.now >= t3.due
      · rw [ite_eq_left hge3] at hprep_w'
        obtain ⟨len, _, _, _, _, nd_ready_len_post⟩ := LinkLayerNdWire.nd_ready_len_spec t3 t1.now inv_t3.own_len_le
        have hlen_ok := nd_ready_len_post.len_run
        rw [hlen_ok, Std.bind_ok] at hprep_w'
        by_cases hpos_l : len > 0#usize
        · rw [ite_eq_left hpos_l, ok.injEq, Prod.mk.injEq] at hprep_w'; cases hprep_w'.1
        · rw [ite_eq_right hpos_l] at hprep_w'
          have hlen0 : len = 0#usize := UScalar.eq_of_val_eq (by have : ¬ (len.val > 0) := hpos_l; change len.val = 0; omega)
          obtain ⟨d, hd, hdb_d, -⟩ := next_due_spec t3 inv_t3.own_len_le
          rw [hd, Std.bind_ok] at hprep_w'
          have inv_t3d : StateInv c { t3 with due := d } qt3 := { inv_t3 with due_bound := hdb_d }
          obtain ⟨qFin, inv_fin, hfin_clock, quiet, hrk_fin, hreq_fin⟩ := hreq_b { t3 with due := d } inv_t3d rfl hprep_w'
          exact ⟨{ t3 with due := d }, qFin, rfl, inv_t3d, wakeRank_next_due_le inv_t3.own_len_le hd,
            fun _ => hlen0 ▸ hlen_ok, inv_fin, hfin_clock, quiet, hrk_fin, hreq_fin⟩
      · rw [ite_eq_right hge3] at hprep_w'
        obtain ⟨qFin, inv_fin, hfin_clock, quiet, hrk_fin, hreq_fin⟩ := hreq_b t3 inv_t3 rfl hprep_w'
        exact ⟨t3, qFin, rfl, inv_t3, le_refl _, fun hle => by exfalso; exact hge3 hle,
          inv_fin, hfin_clock, quiet, hrk_fin, hreq_fin⟩
    obtain ⟨t3', qFin, ht3'_eq, inv_t3', hrk_t3', hnd0_t3, inv_fin, hfin_clock, quiet, hrk_fin, hreq_fin⟩ := hfin_b
    have hfin_now : s_fin.now = w := by rw [hfin_clock, ht3'_eq, ht3_now]
    -- Check if `s_fin.owed_up_len > 0` → `pull` returns `.Up`!
    by_cases hup_pos : 0 < s_fin.owed_up_len.val
    · exact Or.inr (Or.inl (pull_up_of_owed_up_pos inv_fin (by rw [hfin_now]; exact Nat.min_le_left _ _) hup_pos))
    · -- Otherwise `s_fin.owed_up_len = 0`, prove `wakeRank s_fin < wakeRank s'`!
      right; right; right
      have hup_fin0 : s_fin.owed_up_len.val = 0 := by omega
      have empty_t3 : t3.owed_up_len.val = 0 := by
        have h : t3.owed_up_len = s_fin.owed_up_len := by rw [quiet hup_fin0, ht3'_eq]
        rw [h]; omega
      -- Case 1: `U64.max / 2 ≤ w.val` -> `wakeRank t1 < wakeRank s'` immediately!
      by_cases hhalf_w : w.val < U64.max / 2
      · -- Case 2: `w.val < U64.max / 2`
        by_cases harpd : s'.arp_due < s'.due
        · -- Subcase 2a: `w = s'.arp_due`
          have hw_arp : w = s'.arp_due := by rw [hw_min, ite_eq_left harpd]
          have ht3'_now : t3'.now = w := by rw [ht3'_eq, ht3_now]
          have ht3'_arp : t3'.arp_due = w := by rw [ht3'_eq, had_t3, had_t2]; exact hw_arp.symm
          have hreq_ok := hreq_fin (by rw [ht3'_arp])
          have hlt_pa := lt_pureExactArpDue_of_request_header_none inv_t3' hreq_ok
            (by rw [ht3'_arp, ht3'_now]) (by rw [ht3'_now]; exact hhalf_w) hup_fin0
          have hstr_a := (wakeRank_request_header_none_strict inv_t3' hreq_ok
            (by rw [ht3'_now]; exact hhalf_w) (by rw [ht3'_arp, ht3'_now]) hup_fin0).2 hlt_pa
          omega
        · -- Subcase 2b: `w = s'.due`
          have hw_due : w = s'.due := by rw [hw_min, ite_eq_right harpd]
          have ht1_due : t1.due = w := hw_due.symm
          by_contra hnot_lt
          have hrk_eq_t2 : wakeRank t2 = wakeRank t1 := by omega
          have hrk_eq_t3 : wakeRank t3 = wakeRank t2 := by omega
          have ht1_due_eq : t1.due.val = pureNextDue t1 := by
            have hle_nd := due_le_pureNextDue inv_t1
            by_contra hne
            have hstr := hstr_t2 (by rw [ht1_due]) (by omega) (by omega)
            omega
          obtain ⟨f1, f2, f3, f4, -, f6, f7⟩ := heq_t2 (by rw [ht1_due]) hrk_eq_t2
          obtain ⟨g1, g2, g3, g4, -, g6, g7⟩ := heq_t3 hrk_eq_t3
          have hpnd2 : pureNextDue t2 = w.val := by
            rw [pureNextDue_eq_of_nd_fields f1 f2 f3 f4 f6 f7, ← ht1_due_eq, ht1_due]
          have hpnd3 : pureNextDue t3 = w.val := by
            rw [pureNextDue_eq_of_nd_fields g1 g2 g3 g4 g6 g7, hpnd2]
          have ht2_due_le : t2.due.val ≤ w.val := by rw [hdue_t2 (by rw [ht1_due]), hpnd2]
          have ht3_due_le : t3.due.val ≤ w.val := by
            have := due_le_pureNextDue inv_t3; omega
          have hnd0 := hnd0_t3 ht3_due_le
          obtain ⟨qo, qc, qr, qrs⟩ := hq_t3 ht2_due_le
          have hlt_nd3 := lt_pureNextDue_of_quiet_and_zero_ready inv_t3 hsol_t3
            (by rw [ht3_now]; exact hhalf_w) (by rw [ht3_now]; exact hnd0)
            qo (fun n hn hnz live =>
              let ⟨c1, c2, c3, c4⟩ := qc n hn hnz empty_t3 live
              ⟨c1, c2, c3, fun hw => Or.inl (c4 hw)⟩) hc3 qr qrs
          rw [ht3_now, hpnd3] at hlt_nd3
          omega
      · have hstr_half : wakeRank t1 < wakeRank s' := wakeRank_advance_strict_half s' w
          (by rw [hs'_now_val]; exact hhalf) (by omega)
        omega

end LinkLayerWakeProgress
