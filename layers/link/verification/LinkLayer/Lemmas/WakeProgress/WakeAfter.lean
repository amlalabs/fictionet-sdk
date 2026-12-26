import LinkLayer.Lemmas.Deferred.Settle
import LinkLayer.Effect.Prepare
import LinkLayer.Inv.State.Builders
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
import LinkLayer.Lemmas.WakeProgress.ExpireHeld

/-! # Progress at a wake for `Link<Arrays>`

This file: `wakeRank_next_due_le`, `due_le_pureNextDue`, `next_due_ahead`, `prepare_exec_exists`, `wake_prepare_progress`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdBridge LinkLayerNdCore LinkLayerNdWire LinkLayerProgress
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerWakeProgress

/-! ## Section 5: `wakeRank_next_due_le` and `wake_step_progress` -/

/-- Setting `due` to `discovery.Link.next_due Mem s` never increases `wakeRank`. -/
theorem wakeRank_next_due_le {s : ArrayLink} {d : U64}
    (hown : s.nd.own_len.val ≤ 4) (hd : discovery.Link.next_due Mem s = ok d) :
    wakeRank { s with due := d } ≤ wakeRank s := by
  have hd_eq : d.val = pureNextDue s := next_due_eq_pureNextDue s hown hd
  rw [wakeRank_eq_core, wakeRank_eq_core]
  have hcore : coreWakeRank { s with due := d } = coreWakeRank s := rfl
  have hnd : pureNextDue { s with due := d } = pureNextDue s := rfl
  have harp : pureExactArpDue { s with due := d } = pureExactArpDue s := rfl
  rw [hcore, hnd, harp]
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

/-- Once the timers have run and no frame of Neighbor Discovery is ready, the next deadline is after the link's
time, or at the last time a timer can have. -/
theorem next_due_ahead {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (asks : SolicitAtInv s) (settled : Settled s)
    (room : ∀ n ∈ s.nd.cache.val, isPendingNd n = true → s.owed_up_len.val < 32)
    (idle : discovery.Link.nd_ready_len Mem s s.now = ok 0#usize) :
    min (s.now.val + 1) (U64.max - 1) ≤ pureNextDue s := by
  have rows := settled.rowsQuiet inv room idle
  obtain ⟨due, next, -, which⟩ := next_due_spec s inv.own_len_le
  rw [← next_due_eq_pureNextDue s inv.own_len_le next]
  rcases which with rfl | ⟨i, inside, o, read, tested, rfl⟩ | ⟨n, member, used, rfl | ⟨wants, value⟩⟩ | ⟨r, member, used, rfl⟩
  · by_contra early
    have asked : s.nd.solicit_at ≠ core.num.U64.MAX := fun never => by
      rw [never, u64_max_val] at early
      omega
    obtain ⟨_, _, _, _, _, ready⟩ := nd_ready_len_spec s s.now inv.own_len_le
    obtain rfl := Library.ok_inj (idle.symm.trans ready.len_run)
    obtain ⟨-, -, rfl⟩ := ready.len_zero_iff.mp rfl
    obtain ⟨_, run, solicits⟩ := ready_rs_spec s s.now
    obtain rfl := Library.ok_inj (ready.rs_run.symm.trans run)
    refine absurd (solicits.mpr ⟨asked, ?_⟩) (by simp)
    rcases asks asked with ⟨first, at_⟩ | ⟨later, few, last, was, at_⟩ <;> unfold activeAt at at_
    · exact ⟨by simp [first], .inl ⟨first, by omega⟩⟩
    · exact ⟨few, .inr ⟨fun first => by simp [first] at later, by rw [was]; dsimp only; omega⟩⟩
  · have facts := inv.own_dad_inv i inside o read tested
    rcases rows.tests i inside o read tested with ⟨once, waits⟩ | ⟨unsent, waits⟩
    · have := (facts.sent_once once).2.2
      unfold activeAt at this
      omega
    · have := (facts.unsent unsent).2
      unfold activeAt at this
      omega
  · cases failed : n.failed with
    | true =>
      have passed := settled.neighbors n member used
      by_cases ending : U64.max ≤ s.now.val + 1
      · have := passed.failed_end failed ending
        omega
      · have := passed.failed failed (by omega)
        omega
    | false =>
      have deadline := (inv.cache_fields n member used).deadline_eq failed
      have waits := rows.neighbors n member used failed
      have quiet := (settled.neighbors n member used).quiet failed
      have sent := (inv.cache_fields n member used).want_ns_sent
      cases reach : n.entry.reach <;> cases wants : n.want_ns <;>
        simp_all [cacheDeadline, activeAt, LiveRowQuiet] <;> omega
  · rw [value]
    by_cases waits : awaitsTest s.nd
    · rw [nsDueAt, ite_eq_left waits]
      omega
    · have := rows.solicitations waits n member used wants
      rw [nsDueAt_sends waits]
      cases spaced : n.ns_spaced_from <;> simp only [spaced, whenReady, activeAt] at this ⊢
      omega
  · have := rows.routers r member used
    have until_ := (inv.routers_fields r member used).2
    unfold activeAt at until_
    omega

/-- `prepare Mem s now` always succeeds from a `StateInv` state. -/
theorem prepare_exec_exists {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (now : U64) :
    ∃ o s', Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now = ok (o, s') := by
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hle1 : s.now.val ≤ now1.val := le_of_le_of_eq (le_max_left _ _) (advance_now_val s now).symm
  have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hle1
  have hs2 : ∃ s2 q2,
      LinkEffect.PrepareTimers Mem s1 s2 ∧ s2.now = s1.now ∧ StateInv c s2 q2 := by
    by_cases hge : s1.due ≤ s1.now
    · obtain ⟨s2, _, q2, timers_post⟩ := timers_spec inv1
      have htm := timers_post.run
      have hnow2 := timers_post.now_eq
      have hinv2 := timers_post.inv
      exact ⟨s2, q2, .due hge htm, hnow2, hinv2⟩
    · exact ⟨s1, q.at now1.val, .early hge, rfl, inv1⟩
  obtain ⟨s2, q2, hs2_exec, hs2_now, inv2⟩ := hs2
  have hs3 : ∃ s3 q3, LinkEffect.PreparePrune Mem s2 s1.now s3 ∧ StateInv c s3 q3 := by
    by_cases hpos : s2.owed_len > 0#usize
    · obtain ⟨s3, _, q3, prune_owed_post⟩ := prune_owed_spec inv2
      have hpr := prune_owed_post.run
      have inv3 := prune_owed_post.inv
      exact ⟨s3, q3, .owed hpos (by rw [← hs2_now]; exact hpr), inv3⟩
    · exact ⟨s2, q2, .empty hpos, inv2⟩
  obtain ⟨s3, q3, hs3_exec, inv3⟩ := hs3
  have settle : LinkEffect.PrepareSettle Mem s now s1 s2 s3 :=
    { advance := advance_spec s now, timers := hs2_exec, prune := hs3_exec }
  suffices h : ∃ o s', LinkEffect.PrepareRun Mem s now o s' by
    obtain ⟨o, s', run⟩ := h
    exact ⟨o, s', (LinkEffect.prepare_effect Mem s now o s').mpr run⟩
  by_cases hheld : LinkEffect.deferredAt s3.deferred s3.now = true
  · by_cases hl : s3.owed_len = 0#usize
    · by_cases hge : s1.now >= s3.due
      · obtain ⟨len, _, _, _, _, nd_ready_len_post⟩ := LinkLayerNdWire.nd_ready_len_spec s3 s1.now inv3.own_len_le
        have hlen_ok := nd_ready_len_post.len_run
        by_cases hpos : len > 0#usize
        · exact ⟨_, _, .held settle hheld (.nd hl hge hlen_ok hpos)⟩
        · obtain ⟨d, hd, -, -⟩ := next_due_spec s3 inv3.own_len_le
          exact ⟨_, _, .held settle hheld (.due hl hge hlen_ok hpos hd)⟩
      · exact ⟨_, _, .held settle hheld (.idle hl hge)⟩
    · exact ⟨_, _, .held settle hheld (.owed hl)⟩
  have hdef : LinkEffect.deferredAt s3.deferred s3.now = false := by simpa using hheld
  by_cases hreq_len : s3.owed_len = 0#usize
  · by_cases hge3 : s1.now >= s3.due
    · obtain ⟨len, _, _, _, _, nd_ready_len_post⟩ := LinkLayerNdWire.nd_ready_len_spec s3 s1.now inv3.own_len_le
      have hlen_ok := nd_ready_len_post.len_run
      by_cases hpos_l : len > 0#usize
      · exact ⟨_, _, .nd settle hdef hreq_len hge3 hlen_ok hpos_l⟩
      · obtain ⟨d, hd, hdb_d, -⟩ := next_due_spec s3 inv3.own_len_le
        by_cases ha : s1.now < s3.arp_due
        · exact ⟨_, _, .due settle hdef hreq_len hge3 hlen_ok hpos_l hd (.quiet ha)⟩
        · have inv3d : StateInv c { s3 with due := d } q3 := inv3.with_due hdb_d
          obtain ⟨o, s', _, _, request_header_post⟩ := request_header_spec inv3d
          have hreq := request_header_post.run
          exact ⟨o, s', .due settle hdef hreq_len hge3 hlen_ok hpos_l hd (.request ha hreq)⟩
    · by_cases ha : s1.now < s3.arp_due
      · exact ⟨_, _, .idle settle hdef hreq_len hge3 (.quiet ha)⟩
      · obtain ⟨o, s', _, _, request_header_post⟩ := request_header_spec inv3
        have hreq := request_header_post.run
        exact ⟨o, s', .idle settle hdef hreq_len hge3 (.request ha hreq)⟩
  · obtain ⟨o, ho, -⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s3.owed.to_slice s3.owed_start
        (by simp [Slice.length, Array.val_to_slice]; exact inv3.owed_start_lt))
    obtain ⟨olen, holen, -⟩ := LinkLayerNdWire.owed_len_of_spec o
    exact ⟨_, _, .owed settle hdef hreq_len (mem_owed_ref s3.owed) ho holen⟩

/-- `pureNextDue` is unchanged when all `nd` fields that contribute to `next_due` are equal. -/
private theorem pureNextDue_eq_of_nd_fields {s1 s2 : ArrayLink}
    (h1 : s1.nd.own = s2.nd.own) (h2 : s1.nd.own_len = s2.nd.own_len)
    (h3 : s1.nd.cache = s2.nd.cache) (h4 : s1.nd.routers = s2.nd.routers)
    (h6 : s1.nd.retrans_ms = s2.nd.retrans_ms)
    (h7 : s1.nd.solicit_at = s2.nd.solicit_at) :
    pureNextDue s1 = pureNextDue s2 := by
  unfold pureNextDue
  rw [h1, h2, h3, h4, h6, h7]

/-- Progress at a wake `w` past the link's time: `prepare Mem s' w` offers a
frame, or `pull` then hands a record up, or the link is quiet, or `wakeRank`
drops. It needs a reason for the wake: the ARP timer or the ND timers were
due at `w`, or a frame was owed and the layer below answered "later" the time
before `w` (`deferredBefore`), so pruning at `w` keeps it. -/
theorem wake_prepare_progress {c : _root_.Link.Calls.Config} {s' : ArrayLink}
    {qPrepared : _root_.Link.Calls.State} (w : U64)
    (inv' : StateInv c s' qPrepared) (hsol' : SolicitAtInv s')
    (hhalf : s'.now.val < U64.max / 2) (hlt_s'_w : s'.now.val < w.val)
    (hw_ne : w.val ≠ U64.max)
    (hcase : s'.arp_due.val ≤ w.val ∨ s'.due.val ≤ w.val ∨
      (0 < s'.owed_len.val ∧ LinkEffect.deferredBefore s' w = true)) :
    ∃ o'' s3, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s' w = ok (o'', s3) ∧
      (o''.isSome = true ∨
        (∃ x s4, Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s3 w = ok (.Up x, s4)) ∨
        (∃ w'' s4, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake Mem s3 = ok w'' ∧
          w''.val = U64.max ∧
          Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s3 w = ok (.Nothing, s4)) ∨
        wakeRank s3 < wakeRank s') := by
  -- Phase B: Run `prepare Mem s' w = ok (o'', s_fin)`
  obtain ⟨o'', s_fin, hprep_w⟩ := prepare_exec_exists inv' w
  refine ⟨o'', s_fin, hprep_w, ?_⟩
  cases ho'' : o'' with
  | some _ => exact Or.inl rfl
  | none =>
    rw [ho''] at hprep_w
    -- Analyze `prepare Mem s' w = ok (none, s_fin)` step by step
    let t1 : ArrayLink := { s' with now := w }
    have hgt_w : w > s'.now := hlt_s'_w
    have inv_t1 : StateInv c t1 (qPrepared.at w.val) := inv'.tick w (le_of_lt hlt_s'_w)
    have hsol_t1 : SolicitAtInv t1 := hsol'
    have hrk_t1 : wakeRank t1 ≤ wakeRank s' := wakeRank_advance_le s' w (le_of_lt hlt_s'_w)
    have run_w := (LinkEffect.prepare_effect Mem s' w none s_fin).mp hprep_w
    have hw_lt : w.val < U64.max := by clear * - hw_ne; scalar_tac
    have hadv_w : Link.advance Mem s' w = ok t1 := by
      rw [advance_spec, callNow_of_lt hw_lt, ite_eq_left hgt_w]
    -- Step B1: `timers` on `t1`
    have ht2_ex : ∃ t2 qt2,
        LinkEffect.PrepareTimers Mem t1 t2 ∧
        t2.now = w ∧ wakeRank t2 ≤ wakeRank t1 ∧ SolicitAtInv t2 ∧
        t2.addresses_len = t1.addresses_len ∧ t2.neighbours = t1.neighbours ∧
        t2.keep_ms = t1.keep_ms ∧ t2.arp_due = t1.arp_due ∧
        (t1.due.val ≤ w.val → t1.due.val < pureNextDue t1 → wakeRank t2 < wakeRank t1) ∧
        (t1.due.val ≤ w.val → wakeRank t2 = wakeRank t1 →
          t2.nd.own = t1.nd.own ∧ t2.nd.own_len = t1.nd.own_len ∧
          t2.nd.cache = t1.nd.cache ∧ t2.nd.routers = t1.nd.routers ∧
          t2.nd.ns_unheld = t1.nd.ns_unheld ∧ t2.nd.retrans_ms = t1.nd.retrans_ms ∧
          t2.nd.solicit_at = t1.nd.solicit_at) ∧
        StateInv c t2 qt2 := by
      by_cases hge : t1.due ≤ t1.now
      · obtain ⟨t2, _, qt2, timers_post⟩ := timers_spec inv_t1
        have htm := timers_post.run
        have inv_t2 := timers_post.inv
        have rank := timers_rank_post inv_t1 hge htm
        refine ⟨t2, qt2, .due hge htm, rank.now, rank.wake_rank_le, rank.solicit_at_inv hsol_t1,
          rank.addresses_len, rank.neighbours, rank.keep_ms, rank.arp_due, fun _ => rank.strict_decrease,
          fun _ hwk => let ⟨f1, f2, f3, f4, f5, f6, _, f8, _, _, _, _⟩ := rank.same_rank_fields hwk; ⟨f1, f2, f3, f4, f5, f6, f8⟩,
          inv_t2⟩
      · exact ⟨t1, qPrepared.at w.val, .early hge, rfl, le_refl _, hsol_t1,
          rfl, rfl, rfl, rfl, fun hle => absurd hle hge, fun hle => absurd hle hge, inv_t1⟩
    obtain ⟨t2, qt2, ht2_exec, ht2_now, hrk_t2, hsol_t2, ha_t2, hnb_t2, hkm_t2, had_t2,
      hstr_t2, heq_t2, inv_t2⟩ := ht2_ex
    -- Step B2: `prune_owed` on `t2`
    have ht3_ex : ∃ t3 qt3,
        LinkEffect.PreparePrune Mem t2 t1.now t3 ∧
        t3.now = w ∧ wakeRank t3 ≤ wakeRank t2 ∧ SolicitAtInv t3 ∧
        t3.addresses_len = t2.addresses_len ∧ t3.neighbours = t2.neighbours ∧
        t3.keep_ms = t2.keep_ms ∧ t3.arp_due = t2.arp_due ∧
        t2.owed_up_len.val ≤ t3.owed_up_len.val ∧
        (wakeRank t3 = wakeRank t2 →
          t3.nd.own = t2.nd.own ∧ t3.nd.own_len = t2.nd.own_len ∧
          t3.nd.cache = t2.nd.cache ∧ t3.nd.routers = t2.nd.routers ∧
          t3.nd.ns_unheld = t2.nd.ns_unheld ∧ t3.nd.retrans_ms = t2.nd.retrans_ms ∧
          t3.nd.solicit_at = t2.nd.solicit_at) ∧
        StateInv c t3 qt3 ∧ Settled t3 := by
      by_cases hpos : t2.owed_len > 0#usize
      · obtain ⟨t3, _, qt3, prune_owed_post⟩ := prune_owed_spec inv_t2
        have hpr := prune_owed_post.run
        have inv_t3 := prune_owed_post.inv
        obtain ⟨hnow3, ha3, hnb3, hkm3, had3, hup3, hrk3, hsol3, heq3, -, hq3, hc3, -⟩ :=
          prune_owed_rank_post inv_t2 hpr
        refine ⟨t3, qt3, .owed hpos (by change discovery.Link.prune_owed Mem t2 w = _; rw [← ht2_now]; exact hpr),
          hnow3.trans ht2_now, hrk3, hsol3 hsol_t2, ha3, hnb3, hkm3, had3, hup3,
          fun hwk => let ⟨f1, f2, f3, f4, f5, f6, _, f8, _, _, _, _, _⟩ := heq3 hwk; ⟨f1, f2, f3, f4, f5, f6, f8⟩,
          fun hle => by
            obtain ⟨qo, qc, qr⟩ := hq3 (by rw [ht2_now]; exact hle)
            exact ⟨qo, fun n hn hnz empty => qc n hn hnz (Or.inl empty), qr⟩,
          inv_t3, hc3⟩
      · exact ⟨t2, qt2, .empty hpos, ht2_now, le_refl _, hsol_t2,
          rfl, rfl, rfl, rfl, le_refl _, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          fun hle2 => by
            by_cases hle1 : t1.due.val ≤ w.val
            · exact hq_t2 hle1
            · exfalso
              have ht2_t1 : t2 = t1 := by
                have hng : ¬ (t1.now >= t1.due) := fun h => hle1 h
                cases ht2_exec with
                | due hdue _ => exact absurd hdue hng
                | early _ => rfl
              rw [ht2_t1] at hle2
              omega, inv_t2, hc2⟩
    obtain ⟨t3, qt3, ht3_exec, ht3_now, hrk_t3, hsol_t3, ha_t3, hnb_t3, hkm_t3, had_t3, hup_t3,
      heq_t3, hq_t3, inv_t3, hc3⟩ := ht3_ex
    -- Step B3: `t3.owed_len = 0`
    have settle_w : LinkEffect.PrepareSettle Mem s' w t1 t2 t3 :=
      { advance := hadv_w, timers := ht2_exec, prune := ht3_exec }
    have hdef_w : LinkEffect.deferredAt t3.deferred t3.now = false := by
      have k := LinkLayerDeferred.settle_keeps inv' settle_w
      cases hd : LinkEffect.deferredAt t3.deferred t3.now
      · rfl
      · rw [LinkEffect.deferredAt_true, k.deferred_eq, k.now_eq] at hd
        have hle := inv'.deferred_le _ hd
        change w.val ≤ s'.now.val at hle
        omega
    have hrdy3_eq : t3.owed_len = 0#usize := by
      by_contra hne
      obtain ⟨o, ho, -⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec t3.owed.to_slice t3.owed_start
          (by simp [Slice.length, Array.val_to_slice]; exact inv_t3.owed_start_lt))
      obtain ⟨olen, holen, -⟩ := LinkLayerNdWire.owed_len_of_spec o
      cases (run_w.owed_of settle_w hdef_w hne (mem_owed_ref t3.owed) ho holen).1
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
          LinkEffect.PrepareArp Mem t1.now u none s_fin →
          ∃ qFin, StateInv c s_fin qFin ∧ s_fin.now = u.now ∧
            (s_fin.owed_up_len.val = 0 → s_fin = { u with arp_due := s_fin.arp_due }) ∧
            wakeRank s_fin ≤ wakeRank u ∧
            (u.arp_due.val ≤ w.val → Link.request_header Mem u = ok (none, s_fin)) := by
        intro u invu hu tail
        have hu_arp : u.arp_due = t3.arp_due := by rw [hu]
        by_cases ha : t1.now < t3.arp_due
        · have hs_u : s_fin = u := (tail.quiet_of (by rw [hu_arp]; exact ha)).2.symm
          subst hs_u
          refine ⟨qt3, invu, rfl, fun _ => rfl, le_refl _, fun hle => ?_⟩
          exfalso; have : w.val < t3.arp_due.val := ha; rw [hu_arp] at hle; omega
        · have hbr := tail.request_of (by rw [hu_arp]; exact ha)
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
      · obtain ⟨len, _, _, _, _, nd_ready_len_post⟩ := LinkLayerNdWire.nd_ready_len_spec t3 t1.now inv_t3.own_len_le
        have hlen_ok := nd_ready_len_post.len_run
        by_cases hpos_l : len > 0#usize
        · cases (run_w.nd_of settle_w hdef_w hrdy3_eq hge3 hlen_ok hpos_l).1
        · have hlen0 : len = 0#usize := UScalar.eq_of_val_eq (by have : ¬ (len.val > 0) := hpos_l; change len.val = 0; omega)
          obtain ⟨d, hd, hdb_d, -⟩ := next_due_spec t3 inv_t3.own_len_le
          have inv_t3d : StateInv c { t3 with due := d } qt3 := inv_t3.with_due hdb_d
          obtain ⟨qFin, inv_fin, hfin_clock, quiet, hrk_fin, hreq_fin⟩ := hreq_b { t3 with due := d } inv_t3d rfl
            (run_w.due_of settle_w hdef_w hrdy3_eq hge3 hlen_ok hpos_l hd)
          exact ⟨{ t3 with due := d }, qFin, rfl, inv_t3d, wakeRank_next_due_le inv_t3.own_len_le hd,
            fun _ => hlen0 ▸ hlen_ok, inv_fin, hfin_clock, quiet, hrk_fin, hreq_fin⟩
      · obtain ⟨qFin, inv_fin, hfin_clock, quiet, hrk_fin, hreq_fin⟩ := hreq_b t3 inv_t3 rfl
          (run_w.idle_of settle_w hdef_w hrdy3_eq hge3)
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
      by_cases hhalf_w : w.val < U64.max / 2
      · have ht3'_now : t3'.now = w := by rw [ht3'_eq, ht3_now]
        have ht3'_arp : t3'.arp_due = s'.arp_due := by rw [ht3'_eq, had_t3, had_t2]
        by_cases harpw : s'.arp_due.val ≤ w.val
        · -- An ARP request was due at `w` and `request_header` answered none.
          have hreq_ok := hreq_fin (by rw [ht3'_arp]; exact harpw)
          have hlt_pa := lt_pureExactArpDue_of_request_header_none inv_t3' hreq_ok
            (by rw [ht3'_arp, ht3'_now]; exact harpw) (by rw [ht3'_now]; exact hhalf_w) hup_fin0
          have hstr_a := (wakeRank_request_header_none_strict inv_t3' hreq_ok
            (by rw [ht3'_now]; exact hhalf_w) (by rw [ht3'_arp, ht3'_now]; exact harpw) hup_fin0).2 hlt_pa
          omega
        · by_cases hduew : s'.due.val ≤ w.val
          · -- The ND timers were due at `w` and ND had no frame.
            have ht1_le : t1.due.val ≤ w.val := hduew
            by_contra hnot_lt
            have hrk_eq_t2 : wakeRank t2 = wakeRank t1 := by omega
            have hrk_eq_t3 : wakeRank t3 = wakeRank t2 := by omega
            have ht1_due_eq : t1.due.val = pureNextDue t1 := by
              have hle_nd := due_le_pureNextDue inv_t1
              by_contra hne
              have hstr := hstr_t2 ht1_le (by omega) (by omega)
              omega
            obtain ⟨f1, f2, f3, f4, -, f6, f7⟩ := heq_t2 ht1_le hrk_eq_t2
            obtain ⟨g1, g2, g3, g4, -, g6, g7⟩ := heq_t3 hrk_eq_t3
            have hpnd2 : pureNextDue t2 = t1.due.val := by
              rw [pureNextDue_eq_of_nd_fields f1 f2 f3 f4 f6 f7, ← ht1_due_eq]
            have hpnd3 : pureNextDue t3 = t1.due.val := by
              rw [pureNextDue_eq_of_nd_fields g1 g2 g3 g4 g6 g7, hpnd2]
            have ht2_due_le : t2.due.val ≤ w.val := by rw [hdue_t2 ht1_le, hpnd2]; exact ht1_le
            have ht3_due_le : t3.due.val ≤ w.val := by
              have := due_le_pureNextDue inv_t3; omega
            have hnd0 := hnd0_t3 ht3_due_le
            obtain ⟨qo, qc, qr⟩ := hq_t3 ht2_due_le
            have hlt_nd3 := next_due_ahead inv_t3 hsol_t3
              (by rw [ht3_now]; exact hhalf_w) (by rw [ht3_now]; exact hnd0)
              qo (fun n hn hnz live =>
                let ⟨c1, c2, c3, c4⟩ := qc n hn hnz empty_t3 live
                ⟨c1, c2, c3, fun hw => Or.inl (c4 hw)⟩) hc3 qr
            rw [ht3_now, hpnd3] at hlt_nd3
            omega
          · -- Neither timer was due at `w`: a frame was owed and the layer below
            -- answered "later" the time before `w`, so pruning kept the ring.
            exfalso
            obtain ⟨hpos, hdb⟩ : 0 < s'.owed_len.val ∧ LinkEffect.deferredBefore s' w = true := by
              rcases hcase with h | h | h
              · exact absurd h harpw
              · exact absurd h hduew
              · exact h
            have hnd1 : ¬ (t1.now >= t1.due) := fun h => hduew h
            have ht2_t1 : t1 = t2 := ht2_exec.eq_of hnd1
            subst ht2_t1
            have hpr := ht3_exec.run_of hpos
            rw [LinkEffect.prune_owed_eq] at hpr
            simp only [ite_eq_right hnd1, Std.bind_ok] at hpr
            have ht3_t1 := expire_anycast_owed_held inv_t2.owed_start_lt inv_t2.owed_len_le hdb hpr
            have hlen3 : t3.owed_len.val = s'.owed_len.val := by rw [ht3_t1]
            rw [hrdy3_eq] at hlen3
            simp at hlen3
            omega
      · have hstr_half : wakeRank t1 < wakeRank s' := wakeRank_advance_strict_half s' w hhalf (by omega)
        omega

end LinkLayerWakeProgress
