import LinkLayer.Effect.Prepare
import LinkLayer.Inv.State.Builders
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Request
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.DropOldest
import LinkLayer.Lemmas.Nd.Core.ExpireAnycastOwed
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.PruneOwed
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.Sending6
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.Progress.Agree
import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Lemmas.Progress.OnTime
import LinkLayer.Lemmas.Progress.Weight
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.WakeProgress.Apply6
import LinkLayer.Lemmas.WakeProgress.Rank
import LinkLayer.Lemmas.WakeProgress.Timers
import LinkLayer.Lemmas.Progress.NdBuild

/-! # Progress rank, quiet non-overdue, and wake-step progress for `Link<Arrays>`

This file: `prune_owed_rank_post`, `prune_owed_preserves_resolution_capacity`, `prune_owed_rank_le`, `prepare_preserves_resolution_capacity`, `call_preserves_resolution_capacity`, `pull_preserves_resolution_capacity`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerProgress
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerWakeProgress

/-- Full rank, field-preservation, and quiescence postcondition for `discovery.Link.prune_owed`. -/
structure PruneOwedRankPost (s s' : ArrayLink) : Prop where
  now : s'.now = s.now
  addresses_len : s'.addresses_len = s.addresses_len
  neighbours : s'.neighbours = s.neighbours
  keep_ms : s'.keep_ms = s.keep_ms
  arp_due : s'.arp_due = s.arp_due
  owed_up_len_le : s.owed_up_len.val ≤ s'.owed_up_len.val
  wake_rank_le : wakeRank s' ≤ wakeRank s
  solicit_at_inv : SolicitAtInv s → SolicitAtInv s'
  same_rank_fields : wakeRank s' = wakeRank s →
    s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
    s'.nd.cache = s.nd.cache ∧ s'.nd.routers = s.nd.routers ∧
    s'.nd.ns_unheld = s.nd.ns_unheld ∧
    s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.nd.reachable_ms = s.nd.reachable_ms ∧
    s'.nd.solicit_at = s.nd.solicit_at ∧ s'.nd.solicitations = s.nd.solicitations ∧
    s'.nd.enabled_at = s.nd.enabled_at ∧ s'.nd.rs_delay = s.nd.rs_delay ∧
    s'.nd.last_rs = s.nd.last_rs ∧
    (s.now.val < s.due.val → s'.due = s.due)
  before_due_fields : s.now.val < s.due.val →
    s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
    s'.nd.routers = s.nd.routers ∧
    s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.nd.reachable_ms = s.nd.reachable_ms ∧
    s'.nd.solicit_at = s.nd.solicit_at ∧ s'.nd.solicitations = s.nd.solicitations ∧
    s'.nd.enabled_at = s.nd.enabled_at ∧ s'.nd.rs_delay = s.nd.rs_delay ∧ s'.nd.last_rs = s.nd.last_rs ∧
    (∀ nb ∈ s'.nd.cache.val, nb.address ≠ 0#u128 →
      nb ∈ s.nd.cache.val ∨
      (nb.entry.reach = .Incomplete ∧ nb.since = s.now ∧ nb.want_ns = .Multicast ∧
        ∃ asrc, nd.Nd.assigned_source Mem s'.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
    (∀ l, whenReady l s.nd.retrans_ms.val ≤
      whenReady l s'.nd.retrans_ms.val)
  at_due_quiescent : s.due.val ≤ s.now.val →
    (∀ i < s'.nd.own_len.val, ∀ o, s'.nd.own.val[i]? = some o → o.state = .Tentative →
      o.dad.sent.val = 0 ∨ s'.now.val < o.last.val + s'.nd.retrans_ms.val) ∧
    (∀ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 →
      (s'.owed_up_len.val = 0 ∨ ResolutionCapacity s) → n.failed = false →
      (n.entry.reach = .Reachable → s'.now.val < n.since.val + s'.nd.reachable_ms.val) ∧
      (n.entry.reach = .Delay → s'.now.val < n.since.val + 5000) ∧
      ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
        s'.now.val < n.since.val + s'.nd.retrans_ms.val) ∧
      (n.want_ns ≠ .Nothing → ∃ asrc, nd.Nd.assigned_source Mem s'.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
    (∀ r ∈ s'.nd.routers.val, r.address ≠ 0#u128 → s'.now.val < r.since.val + r.lifetime_ms.val) ∧
    (s'.nd.solicit_at ≠ core.num.U64.MAX → s'.nd.solicitations = 0#u8 →
      s'.nd.solicit_at.val ≤ s'.now.val → s'.now.val < s'.nd.enabled_at.val + 1001)
  cooldown_future : CooldownFuture s'
  res_cap : ResolutionCapacity s → ResolutionCapacity s'

/-- Full rank, field-preservation, and quiescence postcondition for `discovery.Link.prune_owed`. -/
theorem prune_owed_rank_post {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {s' : ArrayLink}
    (inv : StateInv c s q)
    (hpr : discovery.Link.prune_owed Mem s s.now = ok s') :
    PruneOwedRankPost s s' := by
  -- Stage 0: optional `timers`
  have hst0 : ∃ s1 q1,
      (if s.now ≥ s.due then discovery.Link.timers Mem s s.now else ok s) = ok s1 ∧
      s1.now = s.now ∧
      s1.addresses_len = s.addresses_len ∧ s1.neighbours = s.neighbours ∧
      s1.keep_ms = s.keep_ms ∧ s1.arp_due = s.arp_due ∧
      s.owed_up_len.val ≤ s1.owed_up_len.val ∧
      wakeRank s1 ≤ wakeRank s ∧
      (SolicitAtInv s → SolicitAtInv s1) ∧
      (s.now.val < s.due.val → s1 = s) ∧
      (wakeRank s1 = wakeRank s →
        s1.nd.own = s.nd.own ∧ s1.nd.own_len = s.nd.own_len ∧
        s1.nd.cache = s.nd.cache ∧ s1.nd.routers = s.nd.routers ∧
        s1.nd.ns_unheld = s.nd.ns_unheld ∧
        s1.nd.retrans_ms = s.nd.retrans_ms ∧ s1.nd.reachable_ms = s.nd.reachable_ms ∧
        s1.nd.solicit_at = s.nd.solicit_at ∧ s1.nd.solicitations = s.nd.solicitations ∧
        s1.nd.enabled_at = s.nd.enabled_at ∧ s1.nd.rs_delay = s.nd.rs_delay ∧
        s1.nd.last_rs = s.nd.last_rs) ∧
      (s.due.val ≤ s.now.val →
        (∀ i < s1.nd.own_len.val, ∀ o, s1.nd.own.val[i]? = some o → o.state = .Tentative →
          o.dad.sent.val = 0 ∨ s1.now.val < o.last.val + s1.nd.retrans_ms.val) ∧
        (∀ n ∈ s1.nd.cache.val, n.address ≠ 0#u128 →
        (s1.owed_up_len.val = 0 ∨ ResolutionCapacity s) → n.failed = false →
          (n.entry.reach = .Reachable → s1.now.val < n.since.val + s1.nd.reachable_ms.val) ∧
          (n.entry.reach = .Delay → s1.now.val < n.since.val + 5000) ∧
          ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
            s1.now.val < n.since.val + s1.nd.retrans_ms.val) ∧
          (n.want_ns ≠ .Nothing → ∃ asrc, nd.Nd.assigned_source Mem s1.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
        (∀ r ∈ s1.nd.routers.val, r.address ≠ 0#u128 → s1.now.val < r.since.val + r.lifetime_ms.val) ∧
        (s1.nd.solicit_at ≠ core.num.U64.MAX → s1.nd.solicitations = 0#u8 →
          s1.nd.solicit_at.val ≤ s1.now.val → s1.now.val < s1.nd.enabled_at.val + 1001)) ∧
      StateInv c s1 q1 ∧ CooldownFuture s1 ∧ (ResolutionCapacity s → ResolutionCapacity s1) := by
    by_cases hdue : s.due ≤ s.now
    · obtain ⟨s1, _, q1, timers_spec_post⟩ := timers_spec inv hdue
      have htm := timers_spec_post.run
      have hinv1 := timers_spec_post.inv
      have timers_rank_res :=
        timers_rank_post inv hdue htm
      have hnow1 := timers_rank_res.now
      have ha1 := timers_rank_res.addresses_len
      have hnb1 := timers_rank_res.neighbours
      have hkm1 := timers_rank_res.keep_ms
      have had1 := timers_rank_res.arp_due
      have hup1 := timers_rank_res.owed_up_len_le
      have hrk1 := timers_rank_res.wake_rank_le
      have hsol1 := timers_rank_res.solicit_at_inv
      have qo1 := timers_rank_res.own_quiescent
      have qc1 := timers_rank_res.cache_quiescent
      have qr1 := timers_rank_res.routers_quiescent
      have qrs1 := timers_rank_res.rs_quiescent
      have heq1 := timers_rank_res.same_rank_fields
      have hc1 := timers_rank_res.cooldown_future
      have cap1 := timers_rank_res.res_cap
      exact ⟨s1, q1, by rw [ite_eq_left hdue]; exact htm, hnow1, ha1, hnb1, hkm1, had1, hup1,
        hrk1, hsol1, fun hlt => by have : s.due.val ≤ s.now.val := hdue; omega, heq1, fun _ => ⟨qo1, qc1, qr1, qrs1⟩, hinv1, hc1, cap1⟩
    · exact ⟨s, q, by rw [ite_eq_right hdue], rfl, rfl, rfl, rfl, rfl, le_refl _, le_refl _,
        id, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun hle => by exfalso; exact hdue hle, inv,
        cooldownFuture_of_due_future inv (Nat.lt_of_not_ge hdue), id⟩
  obtain ⟨s1, q1, hs1_exec, hnow1, ha1, hnb1, hkm1, had1, hup1, hrk1, hsol1, hs1_lt, hs1_eq_wk, hs1_quiet, hinv1, hc1, cap1⟩ := hst0
  -- Stage 1: `expire_anycast_owed`
  obtain ⟨s2, _, q2, expire_anycast_owed_spec_post⟩ := expire_anycast_owed_spec hinv1
  have hexp := expire_anycast_owed_spec_post.run
  have hs2_eq_s := expire_anycast_owed_spec_post.frame
  have hinv2 := expire_anycast_owed_spec_post.inv
  obtain ⟨hs2_eq, hcore2_le, hwake2_le⟩ := expire_anycast_owed_rank_post s1 hinv1.owed_start_lt hinv1.owed_len_le hexp
  have hs2_now : s2.now = s1.now := by rw [hs2_eq]
  have hs2_nd : s2.nd = s1.nd := by rw [hs2_eq]
  have hs2_due : s2.due = s1.due := by rw [hs2_eq]
  have hpr_exec : discovery.Link.prune_owed Mem s s.now = ok s2 := by
    rw [LinkEffect.prune_owed_eq]
    rw [hs1_exec, Std.bind_ok, ← hnow1, hexp]
  rw [hpr_exec, ok.injEq] at hpr
  subst hpr
  have hsol_all : SolicitAtInv s → SolicitAtInv s2 := by
    intro hsol hne
    have hs := hsol1 hsol
    rw [hs2_nd] at hne ⊢
    exact hs hne
  have hu4_eq : s2.owed_up_len = s1.owed_up_len := by
    rw [hs2_eq]
  refine
      { now := hs2_now.trans hnow1,
        addresses_len := by rw [hs2_eq]; exact ha1,
        neighbours := by rw [hs2_eq]; exact hnb1,
        keep_ms := by rw [hs2_eq]; exact hkm1,
        arp_due := by rw [hs2_eq]; exact had1,
        owed_up_len_le := by rw [hu4_eq]; exact hup1,
        wake_rank_le := Nat.le_trans hwake2_le hrk1,
        solicit_at_inv := hsol_all,
        same_rank_fields := ?_,
        before_due_fields := ?_,
        at_due_quiescent := ?_,
        cooldown_future := ?_,
        res_cap := ?_ }
  · -- Field preservation when `wakeRank s2 = wakeRank s`
    intro hwk_eq
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := hs1_eq_wk (by omega)
    rw [hs2_nd]
    exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, fun hlt => by rw [hs2_due, hs1_lt hlt]⟩
  · -- `s.now < s.due`: `s1 = s`
    intro hlt
    have hs1_s : s1 = s := hs1_lt hlt
    rw [hs2_nd, hs1_s]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun nb hnb _ => Or.inl hnb, fun _ => le_refl _⟩
  · -- `s.due ≤ s.now`: post-timers quiescence survives `expire_anycast_owed`
    intro hdue
    obtain ⟨q_own, q_cache, q_rtr, q_rs⟩ := hs1_quiet hdue
    rw [hs2_nd, hs2_now]
    exact ⟨q_own,
      fun n hn hnz allowed live => q_cache n hn hnz (allowed.imp (fun empty => by rw [← hu4_eq]; exact empty) id) live,
      q_rtr, q_rs⟩
  · intro row mem nonzero failed half
    rw [hs2_nd] at mem
    rw [hs2_now] at half ⊢
    exact hc1 row mem nonzero failed half
  · intro cap
    exact (cap1 cap).frame (by change s2.neighbours = s1.neighbours; rw [hs2_eq])
      (by rw [hs2_nd]) (by rw [hu4_eq])

/-- Pruning preserves reservations, including those allocated during a cache miss. -/
theorem prune_owed_preserves_resolution_capacity {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (run : discovery.Link.prune_owed Mem s s.now = ok s') (cap : ResolutionCapacity s) :
    ResolutionCapacity s' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, preserves⟩ := prune_owed_rank_post inv run
  exact preserves cap

/-- `discovery.Link.prune_owed` never increases `wakeRank`. -/
theorem prune_owed_rank_le {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {s' : ArrayLink}
    (inv : StateInv c s q)
    (hpr : discovery.Link.prune_owed Mem s s.now = ok s') :
    wakeRank s' ≤ wakeRank s :=
  (prune_owed_rank_post inv hpr).wake_rank_le

/-- Native preparation keeps a terminal notice reserved for every live resolution. -/
theorem prepare_preserves_resolution_capacity {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} {now : U64} {output}
    (inv : StateInv c s q) (cap : ResolutionCapacity s)
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now =
      ok (output, s')) : ResolutionCapacity s' := by
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have clock : s.now.val ≤ now1.val := by
    dsimp only [now1]
    split_ifs with later
    · exact Nat.le_of_lt later
    · rfl
  have inv1 := inv.tick now1 clock
  have capacity1 : ResolutionCapacity s1 := cap.frame rfl rfl (le_refl _)
  have prep := (LinkEffect.prepare_effect Mem s now output s').mp run
  obtain ⟨s2, q2, timerRun, clock2, inv2, capacity2⟩ :
      ∃ s2 q2, LinkEffect.PrepareTimers Mem s1 s2 ∧
        s2.now = s1.now ∧ StateInv c s2 q2 ∧ ResolutionCapacity s2 := by
    by_cases due : s1.due ≤ s1.now
    · obtain ⟨s2, _, q2, timers_post⟩ := timers_spec inv1 due
      have timers := timers_post.run
      have clock2 := timers_post.now_eq
      have inv2 := timers_post.inv
      exact ⟨s2, q2, .due due timers, clock2, inv2,
        timers_preserves_resolution_capacity inv1 due timers capacity1⟩
    · exact ⟨s1, q.at now1.val, .early due, rfl, inv1, capacity1⟩
  obtain ⟨s3, q3, pruneRun, inv3, capacity3⟩ :
      ∃ s3 q3, LinkEffect.PreparePrune Mem s2 s1.now s3 ∧
        StateInv c s3 q3 ∧ ResolutionCapacity s3 := by
    by_cases work : s2.owed_len > 0#usize
    · obtain ⟨s3, _, q3, prune_owed_post⟩ := prune_owed_spec inv2
      have prune := prune_owed_post.run
      have inv3 := prune_owed_post.inv
      exact ⟨s3, q3, .owed work (by rw [← clock2]; exact prune), inv3,
        prune_owed_preserves_resolution_capacity inv2 prune capacity2⟩
    · exact ⟨s2, q2, .empty work, inv2, capacity2⟩
  have finishHeader (candidate : ArrayLink) (valid : StateInv c candidate q3)
      (frame : candidate = { s3 with due := candidate.due })
      (result : LinkEffect.PrepareArp Mem s1.now candidate output s') : ResolutionCapacity s' := by
    have available : ResolutionCapacity candidate := capacity3.frame (by rw [frame]) (by rw [frame]) (by rw [frame])
    cases result with
    | quiet _ => exact available
    | request _ result => exact request_header_preserves_resolution_capacity valid result available
  have settle : LinkEffect.PrepareSettle Mem s now s1 s2 s3 :=
    { advance := advance_spec s now, timers := timerRun, prune := pruneRun }
  by_cases hheld : LinkEffect.deferredAt s3.deferred s3.now = true
  · cases (prep.held_of settle hheld).2 with
    | due _ _ _ _ _ => exact capacity3.frame rfl rfl (le_refl _)
    | _ => exact capacity3
  have hdef : LinkEffect.deferredAt s3.deferred s3.now = false := by simpa using hheld
  by_cases allWaiting : s3.owed_len = 0#usize
  · by_cases due : s3.due ≤ s1.now
    · obtain ⟨len, _, _, _, _, nd_ready_len_post⟩ :=
        LinkLayerNdWire.nd_ready_len_spec s3 s1.now inv3.own_len_le
      have lengthRead := nd_ready_len_post.len_run
      by_cases readyNd : len > 0#usize
      · rw [← (prep.nd_of settle hdef allWaiting due lengthRead readyNd).2]
        exact capacity3
      · obtain ⟨deadline, next, bounded, _⟩ := next_due_spec s3 inv3.own_len_le
        exact finishHeader { s3 with due := deadline } (inv3.with_due bounded) rfl
          (prep.due_of settle hdef allWaiting due lengthRead readyNd next)
    · exact finishHeader s3 inv3 rfl (prep.idle_of settle hdef allWaiting due)
  · obtain ⟨item, readItem, _⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s3.owed.to_slice s3.owed_start
        (by simp [Slice.length, Array.val_to_slice]; exact inv3.owed_start_lt))
    obtain ⟨_, readLength, _⟩ := LinkLayerNdWire.owed_len_of_spec item
    rw [← (prep.owed_of settle hdef allWaiting (mem_owed_ref s3.owed) readItem readLength).2]
    exact capacity3

/-- Native Link commands preserve the resolution reservation carried by the driver. -/
theorem call_preserves_resolution_capacity {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} {now : U64} {call : fictionet_interface_packets.LinkCall} {answer}
    (inv : StateInv c s q) (cap : ResolutionCapacity s)
    (run : fictionet_layer_link.Link.call Mem s now call = ok (answer, s')) : ResolutionCapacity s' := by
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have clock : s.now.val ≤ now1.val := by
    dsimp only [now1]
    split_ifs with later
    · exact Nat.le_of_lt later
    · rfl
  have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 clock
  have capacity1 : ResolutionCapacity s1 := cap.frame rfl rfl (le_refl _)
  unfold fictionet_layer_link.Link.call at run
  rw [advance_spec, Std.bind_ok] at run
  cases call with
  | Address4 request =>
    obtain ⟨next, _, address4_spec_with_frame_post⟩ := address4_spec_with_frame inv1 request
    have native := address4_spec_with_frame_post.run
    have frame := address4_spec_with_frame_post.frame
    change (do
      let next ← fictionet_layer_link.Link.address4 Mem s1 request
      ok (fictionet_interface_packets.LinkAnswer.Done, next)) = ok (answer, s') at run
    simp only [native, Std.bind_ok, ok.injEq, Prod.mk.injEq] at run
    rw [← run.2, frame]
    exact capacity1.frame rfl rfl (le_refl _)
  | Address request =>
    obtain ⟨next, _, _, _, request_spec_with_capacity_post⟩ :=
      LinkLayerNdCore.request_spec_with_capacity inv1 request
    have native := request_spec_with_capacity_post.run
    have keepsCapacity := request_spec_with_capacity_post.capacity
    change (do
      let next ← discovery.Link.request Mem s1 s1.now request
      ok (fictionet_interface_packets.LinkAnswer.Done, next)) = ok (answer, s') at run
    simp only [native, Std.bind_ok, ok.injEq, Prod.mk.injEq] at run
    rw [← run.2]
    exact keepsCapacity capacity1
  | Confirm confirm =>
    obtain ⟨next, _, _, confirm6_spec_with_capacity_post⟩ :=
      LinkLayerNdCore.confirm6_spec_with_capacity inv1 confirm
    have native := confirm6_spec_with_capacity_post.run
    have keepsCapacity := confirm6_spec_with_capacity_post.capacity
    change (do
      let next ← discovery.Link.confirm6 Mem s1 s1.now confirm
      ok (fictionet_interface_packets.LinkAnswer.Done, next)) = ok (answer, s') at run
    simp only [native, Std.bind_ok, ok.injEq, Prod.mk.injEq] at run
    rw [← run.2]
    exact keepsCapacity capacity1
  | Report address =>
    obtain ⟨report, native, _⟩ := LinkLayerNdCore.report_spec inv1 address
    change (do
      let report ← discovery.Link.report Mem s1 address
      match report with
      | none => ok (fictionet_interface_packets.LinkAnswer.Unreported, s1)
      | some value => ok (fictionet_interface_packets.LinkAnswer.Reported value, s1)) = ok (answer, s') at run
    cases report <;> simp only [native, Std.bind_ok, ok.injEq, Prod.mk.injEq] at run <;>
      rw [← run.2] <;> exact capacity1
  | Parameters =>
    obtain ⟨parameters, native, _⟩ := LinkLayerNdCore.parameters_spec inv1
    change (do
      let parameters ← discovery.Link.parameters Mem s1
      ok (fictionet_interface_packets.LinkAnswer.Parameters parameters, s1)) = ok (answer, s') at run
    simp only [native, Std.bind_ok, ok.injEq, Prod.mk.injEq] at run
    rw [← run.2]
    exact capacity1

/-- Timers spend their reservations and a successful upward pull frees its queue slot. -/
theorem pull_preserves_resolution_capacity {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} {now : U64} {output}
    (inv : StateInv c s q) (cap : ResolutionCapacity s)
    (run : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      Mem s now = ok (output, s')) : ResolutionCapacity s' := by
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at run
  by_cases fast : (s.owed_up_len = 0#usize) && (now < s.due) && (now < s.arp_due)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true fast), ok.injEq, Prod.mk.injEq] at run
    rw [← run.2]
    exact cap
  rw [ite_eq_right_of_eq_false _ _ (eq_false fast)] at run
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have clock : s.now.val ≤ now1.val := by
    dsimp only [now1]
    split_ifs with later
    · exact Nat.le_of_lt later
    · rfl
  have inv1 := inv.tick now1 clock
  have capacity1 : ResolutionCapacity s1 := cap.frame rfl rfl (le_refl _)
  unfold Link.pull_owed at run
  rw [advance_spec, Std.bind_ok] at run
  change (do
    let swept ← if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1
    let scanned ← if s1.now ≥ swept.arp_due then Link.fail_due_arp Mem swept s1.now else ok swept
    if scanned.owed_up_len = 0#usize then ok (.Nothing, scanned) else do
      let s_owed ← Mem.coreconvertAsRefSelf_OwedUpSliceOwedUpInst.as_ref scanned.owed_up
      let item ← Slice.index_usize s_owed scanned.owed_up_start
      let width ← Link.up_capacity Mem scanned
      let next ← after scanned.owed_up_start width
      let remaining ← scanned.owed_up_len - 1#usize
      let final := { scanned with owed_up_start := next, owed_up_len := remaining }
      match item with
      | .Address report => ok (.Up (.Address report), final)
      | .Parameters params => ok (.Up (.Parameters params), final)
      | .Unreachable hop =>
        let address ← lift (core.num.U128.to_be_bytes hop)
        let packet ← core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice U8)) EMPTY_PACKET ()
        ok (.Up (.Unreachable { next_hop := .V6 address, packet }), final)
      | .Unreachable4 hop =>
        let address ← lift (core.num.U32.to_be_bytes hop)
        let packet ← core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice U8)) EMPTY_PACKET ()
        ok (.Up (.Unreachable { next_hop := .V4 address, packet }), final)) = ok (output, s') at run
  obtain ⟨s2, q2, timerRun, inv2, capacity2⟩ :
      ∃ s2 q2, (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s2 ∧
        StateInv c s2 q2 ∧ ResolutionCapacity s2 := by
    by_cases due : s1.due ≤ s1.now
    · obtain ⟨s2, _, q2, timers_post⟩ := timers_spec inv1 due
      have timers := timers_post.run
      have inv2 := timers_post.inv
      exact ⟨s2, q2, by rw [ite_eq_left due]; exact timers, inv2,
        timers_preserves_resolution_capacity inv1 due timers capacity1⟩
    · exact ⟨s1, q.at now1.val, by rw [ite_eq_right due], inv1, capacity1⟩
  rw [timerRun, Std.bind_ok] at run
  obtain ⟨s3, scanRun, head, capacity3⟩ :
      ∃ s3, (if s1.now ≥ s2.arp_due then Link.fail_due_arp Mem s2 s1.now else ok s2) = ok s3 ∧
        s3.owed_up_start.val < 32 ∧ ResolutionCapacity s3 := by
    by_cases due : s2.arp_due ≤ s1.now
    · obtain ⟨s3, _, scanned, trace⟩ := fail_due_arp_read s2 s1.now inv2.owed_up_start_lt inv2.owed_up_len_le
      have sameHead := (arp_scan_keeps_upper_queue trace).2.1
      exact ⟨s3, by rw [ite_eq_left due]; exact scanned,
        by rw [sameHead]; exact inv2.owed_up_start_lt, trace.preserves_capacity capacity2⟩
    · exact ⟨s2, by rw [ite_eq_right due], inv2.owed_up_start_lt, capacity2⟩
  rw [scanRun, Std.bind_ok] at run
  by_cases empty : s3.owed_up_len = 0#usize
  · rw [ite_eq_left empty, ok.injEq, Prod.mk.injEq] at run
    rw [← run.2]
    exact capacity3
  rw [ite_eq_right empty] at run
  obtain ⟨item, itemRead, _⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s3.owed_up.to_slice s3.owed_up_start
      (by simpa [Slice.length, Array.val_to_slice, s3.owed_up.property] using head))
  obtain ⟨next, headRead, _⟩ := after_spec s3.owed_up_start 32#usize head (by scalar_tac)
  have positive : 0 < s3.owed_up_len.val := Nat.pos_of_ne_zero (fun zero => empty (UScalar.eq_of_val_eq zero))
  obtain ⟨remaining, lengthRead, length⟩ := LinkStationSend.ok_of_spec
    (Usize.sub_spec (x := s3.owed_up_len) (y := 1#usize) (by scalar_tac))
  rw [mem_owed_up_ref, Std.bind_ok, itemRead, Std.bind_ok, up_capacity_spec, Std.bind_ok, headRead, Std.bind_ok, lengthRead, Std.bind_ok] at run
  have available : ResolutionCapacity { s3 with owed_up_start := next, owed_up_len := remaining } :=
    capacity3.frame rfl rfl (by change remaining.val ≤ s3.owed_up_len.val; omega)
  have packet :
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice U8)) EMPTY_PACKET () = ok EMPTY_PACKET.to_slice := rfl
  cases item <;> simp only [lift, Std.bind_ok, packet, ok.injEq, Prod.mk.injEq] at run <;>
    rw [← run.2] <;> exact available

/-! ## Section 4: Quiet, pull, and ARP helpers -/

export LinkLayerNdCore (arp_scan_keeps_upper_queue owed_up_zero_of_pull_nothing pull_up_of_owed_up_pos)

/-- Unclamped quietness implies `¬ q.nd.Overdue c (s.now.val + 1)` at EVERY `s.now : U64`
(even when `s.now ≥ U64.max - 1` and `activeAt` clamps). -/
theorem not_overdue_next_of_raw_quiet {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {live : List _root_.Link.Calls.Solicited}
    (hperm : q.nd.owedNa.Perm live)
    (hlive : List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live)
    (hown : ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → o.state = .Tentative →
      (o.dad.sent.val = 1 ∧ s.now.val < o.last.val + s.nd.retrans_ms.val) ∨
      (o.dad.sent.val = 0 ∧ s.now.val < ownRetryAt o s.nd.retrans_ms))
    (hcache : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.failed = false →
      (n.entry.reach = .Delay → s.now.val < n.since.val + 5000) ∧
      ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
        s.now.val < n.since.val + s.nd.retrans_ms.val))
    (hns : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.want_ns ≠ .Nothing →
      match n.ns_spaced_from with
      | .Never => False
      | .At t => s.now.val < t.val + s.nd.retrans_ms.val)
    (hrouters : ∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val)
    (howed : s.owed_len.val = 0) :
    ¬ q.nd.Overdue c (s.now.val + 1) := by
  have hvars := inv.vars_eq
  have hret_eq : q.nd.vars.retransTimer = s.nd.retrans_ms.val := by rw [hvars]
  have htr1 : c.transmits = 1 := by rw [inv.transmits_eq, inv.dad_one]; rfl
  rintro ⟨-, ⟨a, d, htest, hcase⟩ | ⟨a, en, hc, hcase⟩ | ⟨a, act, hmem, hlt⟩ | ⟨sol, hsol, hany, hready, hlt⟩ | ⟨a, d, hrt, hlt⟩⟩
  · -- Case 1: tentative address DAD timer
    unfold _root_.Link.Calls.NdState.test at htest
    rw [List.findSome?_eq_some_iff] at htest
    obtain ⟨l₁, ox, l₂, hown_eq, hox, -⟩ := htest
    have hox_mem : ox ∈ q.nd.own := by rw [hown_eq]; simp
    rw [inv.own_eq, List.mem_filterMap] at hox_mem
    obtain ⟨o, ho_take, ho_eq⟩ := hox_mem
    obtain ⟨i, hi_len, ho_get⟩ : ∃ i < s.nd.own_len.val, s.nd.own.val[i]? = some o := by
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ho_take
      have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
      have hown_le := inv.own_len_le
      have hi1 : i < s.nd.own_len.val := by simp only [List.length_take] at hi; omega
      have hi2 : i < s.nd.own.val.length := by omega
      refine ⟨i, hi1, ?_⟩
      rw [List.getElem?_eq_getElem hi2]
      rw [List.getElem_take] at hget
      exact congrArg some hget
    cases hst : o.state with
    | Tentative =>
      simp only [hst, Option.some.injEq] at ho_eq; subst ho_eq
      simp only at hox
      split at hox
      · rename_i haeq
        simp only [Option.some.injEq] at hox; subst hox
        have hsent1 := (inv.own_dad_inv i hi_len o ho_get hst).sent_once
        rcases hown i hi_len o ho_get hst with ⟨hs1, hlt_last⟩ | ⟨hs0, hlt_retry⟩
        · obtain ⟨hdt, -, -⟩ := hsent1 hs1
          rcases hcase with ⟨hlt1, -⟩ | ⟨-, hlt2⟩
          · dsimp only at hlt1; omega
          · rw [← haeq, hdt] at hlt2
            simp only [List.getLast?_singleton, Option.getD_some] at hlt2
            rw [hret_eq] at hlt2; omega
        · rcases hcase with ⟨-, hlt2⟩ | ⟨heq1, -⟩
          · rw [← haeq, inv.dadRetryAt_eq hi_len ho_get hst] at hlt2
            omega
          · dsimp only at heq1; omega
      · cases hox
    | Assigned =>
      simp only [hst, Option.some.injEq] at ho_eq; subst ho_eq
      simp only at hox; split at hox <;> cases hox
    | Duplicate => simp [hst] at ho_eq
  · -- Case 2: Neighbor Cache entry timer
    rw [inv.cache_eq] at hc
    cases hfind : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a)) with
    | none => rw [hfind] at hc; cases hc
    | some n =>
      rw [hfind] at hc
      have hlive : n.failed = false := by
        cases hfl : n.failed
        · rfl
        · simp [hfl] at hc
      simp only [Option.bind_some, hlive, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hc; subst hc
      have hn_mem := List.mem_of_find?_eq_some hfind
      have hn_pred := List.find?_some hfind
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hn_pred
      obtain ⟨hnz, haeq⟩ := hn_pred
      have n_cf := inv.cache_fields n hn_mem hnz
      have hsince := n_cf.since_eq
      have hwn_reach := n_cf.want_ns_sent
      replace hsince := hsince hlive
      obtain ⟨hc_del, hc_ip⟩ := hcache n hn_mem hnz hlive
      rcases hcase with ⟨hr, hlt⟩ | ⟨hr, hnotM, hnotU, hlt⟩
      · cases hnr : n.entry.reach <;> simp [readEntry, readReach, hnr] at hr
        have hlt_d := hc_del hnr
        have hdp : delayFirstProbeTime = 5000 := rfl
        rw [← haeq, ← hsince, hdp] at hlt; omega
      · have hwn : n.want_ns = .Nothing := by
          have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
          cases hwn' : n.want_ns with
          | Nothing => rfl
          | Multicast =>
            have hmem_f : (a, Action.multicastNs) ∈
                s.nd.cache.val.filterMap (fun n =>
                  if n.address == 0#u128 then none
                  else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
              rw [List.mem_filterMap]; exact ⟨n, hn_mem, by simp [hbz, hwn', readSolicit, haeq]⟩
            exact absurd (inv.owedNs_perm.mem_iff.mpr hmem_f) hnotM
          | Unicast =>
            have hmem_f : (a, Action.unicastNs) ∈
                s.nd.cache.val.filterMap (fun n =>
                  if n.address == 0#u128 then none
                  else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
              rw [List.mem_filterMap]; exact ⟨n, hn_mem, by simp [hbz, hwn', readSolicit, haeq]⟩
            exact absurd (inv.owedNs_perm.mem_iff.mpr hmem_f) hnotU
        cases hnr : n.entry.reach <;> simp [readEntry, readReach, hnr] at hr
        · have hlt_r := hc_ip (Or.inl hnr) hwn
          rw [← haeq, ← hsince, hret_eq] at hlt; omega
        · have hlt_r := hc_ip (Or.inr hnr) hwn
          rw [← haeq, ← hsince, hret_eq] at hlt; omega
  · -- Case 3: owedNs
    have hmem_f := inv.owedNs_perm.mem_iff.mp hmem
    rw [List.mem_filterMap] at hmem_f
    obtain ⟨n, hn_mem, hn_eq⟩ := hmem_f
    by_cases hnz : n.address = 0#u128
    · simp [hnz] at hn_eq
    · have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
      simp only [hbz, Bool.false_eq_true, ↓reduceIte] at hn_eq
      have hwn : n.want_ns ≠ .Nothing := fun h => by rw [h] at hn_eq; cases hn_eq
      have hns_gt := hns n hn_mem hnz hwn
      have haeq : ip6Of n.address = a := by
        cases h : n.want_ns <;> rw [h] at hn_eq <;> simp [readSolicit] at hn_eq
        · exact hn_eq.1
        · exact hn_eq.1
      have hsn : n.since.val = q.nd.since a :=
        haeq ▸ (inv.cache_fields n hn_mem hnz).since_eq (live_of_want inv hn_mem hnz hwn)
      have hwr_le : s.now.val < q.nd.since a + s.nd.retrans_ms.val := by
        cases hl : n.ns_spaced_from with
        | Never => rw [hl] at hns_gt; exact False.elim hns_gt
        | At l =>
          have hll := inv.cache_spaced_le_since n hn_mem hnz l hl
          rw [hl] at hns_gt; dsimp only at hns_gt; omega
      rw [hret_eq] at hlt
      have hmax1 : q.nd.since a ≤ max ((q.nd.nsTimes a).getLast?.getD 0) (q.nd.since a) :=
        le_max_right _ _
      have hmax2 : max ((q.nd.nsTimes a).getLast?.getD 0) (q.nd.since a) + s.nd.retrans_ms.val ≤
          max (max ((q.nd.nsTimes a).getLast?.getD 0) (q.nd.since a) + s.nd.retrans_ms.val)
            q.nd.retransChangedAt :=
        le_max_left _ _
      omega
  · -- Case 4: ready anycast owedNa (impossible when `s.owed_len = 0`)
    obtain ⟨out, hout_mem, -⟩ := forall₂_mem_right hlive (hperm.mem_iff.mp hsol)
    have hmem := list_mem_owedNds_iff.mp hout_mem
    simp [ringElems, howed] at hmem
  · -- Case 5: a default router, alive at `s.now`
    rw [inv.routers_eq] at hrt
    cases hf : s.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a)) with
    | none => rw [hf] at hrt; cases hrt
    | some r =>
      rw [hf] at hrt; simp only [Option.map_some, Option.some.injEq] at hrt
      have hr_mem := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
      have hal := hrouters r hr_mem hp.1
      omega

export LinkLayerProgress (lt_pureExactArpDue_of_request_header_none)

end LinkLayerWakeProgress
