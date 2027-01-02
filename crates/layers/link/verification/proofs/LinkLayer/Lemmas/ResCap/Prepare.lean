import LinkLayer.Effect.Discovery.ArpKeptCore
import LinkLayer.Lemmas.ResCap.Preserve
import LinkLayer.Effect.Unsent
import LinkLayer.Lemmas.ResCap.Nd
import LinkLayer.Lemmas.WakeProgress.PruneOwed

/-! # A slot for the end of every lookup, through `prepare`, `pull` and `call`

The timers and the prune keep the slots reserved for the ends of lookups (`timers_preserves_resCapInv`,
`prune_owed_preserves_resCapInv`), and so does each public call that runs them. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerProgress LinkLayerResCap

set_option autoImplicit false

namespace LinkLayerWakeProgress

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Native preparation keeps a terminal notice reserved for every live resolution. -/
theorem prepare_preserves_resolution_capacity {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q : _root_.Link.Calls.State} {now : U64} {output}
    (inv : StateInv c s q) (cap : ResolutionCapacity s)
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare lm.mem s now =
      ok (output, s')) : ResolutionCapacity s' := by
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : lm.State := { s with now := now1 }
  have clock : s.now.val ≤ now1.val := by
    dsimp only [now1]
    split_ifs with later
    · exact Nat.le_of_lt later
    · rfl
  have inv1 := inv.tick now1 clock
  have capacity1 : ResolutionCapacity s1 := cap.frame rfl rfl (le_refl _)
  obtain ⟨s2, q2, timerRun, clock2, inv2, capacity2⟩ :
      ∃ s2 q2, LinkEffect.PrepareTimers lm.mem s1 s2 ∧
        s2.now = s1.now ∧ StateInv c s2 q2 ∧ ResolutionCapacity s2 := by
    by_cases due : s1.due ≤ s1.now
    · obtain ⟨s2, _, q2, timers_post⟩ := timers_spec inv1
      have timers := timers_post.run
      have clock2 := timers_post.now_eq
      have inv2 := timers_post.inv
      exact ⟨s2, q2, .due due timers, clock2, inv2,
        (timers_preserves_resCapInv ⟨capacity1, inv1.cache_nodup, inv1.notice_places.room⟩ timers).1⟩
    · exact ⟨s1, q.at now1.val, .early due, rfl, inv1, capacity1⟩
  obtain ⟨s3, q3, pruneRun, inv3, capacity3⟩ :
      ∃ s3 q3, LinkEffect.PreparePrune lm.mem s2 s1.now s3 ∧
        StateInv c s3 q3 ∧ ResolutionCapacity s3 := by
    by_cases work : s2.owed_len > 0#usize
    · obtain ⟨s3, _, q3, prune_owed_post⟩ := prune_owed_spec inv2
      have prune := prune_owed_post.run
      have inv3 := prune_owed_post.inv
      exact ⟨s3, q3, .owed work (by rw [← clock2]; exact prune), inv3,
        (prune_owed_preserves_resCapInv ⟨capacity2, inv2.cache_nodup, inv2.notice_places.room⟩ prune).1⟩
    · exact ⟨s2, q2, .empty work, inv2, capacity2⟩
  have arp {t : lm.State} {hd} (valid : StateInv c t q3) (room : ResolutionCapacity t)
      (tail : LinkEffect.PrepareArp lm.mem s3.now t hd s') : ResolutionCapacity s' := by
    cases tail with
    | quiet _ => exact room
    | request _ run => exact request_header_preserves_resolution_capacity valid run room
  have asked {hd} (ask : LinkEffect.PrepareAsk lm.mem s3 hd s') : ResolutionCapacity s' := by
    cases ask with
    | nd => exact capacity3
    | due _ _ _ next tail =>
      obtain ⟨_, is, bounded, _⟩ := next_due_spec s3 inv3.own_len_le
      cases Library.ok_inj (is.symm.trans next)
      exact arp (inv3.with_due bounded) (capacity3.frame rfl rfl (le_refl _)) tail
    | idle _ tail => exact arp inv3 capacity3 tail
  have settle : LinkEffect.PrepareSettle lm.mem s now s1 s2 s3 :=
    { advance := advance_spec s now, timers := timerRun, prune := pruneRun }
  cases (LinkEffect.prepare_effect lm.mem s now output s').mp run with
  | asks settle' _ ask | owed settle' _ ask | rest settle' _ ask =>
    obtain ⟨rfl, rfl, rfl⟩ := settle.unique lm.mem settle'
    exact asked ask
  | held settle' _ held =>
    obtain ⟨rfl, rfl, rfl⟩ := settle.unique lm.mem settle'
    rw [held.with_due]
    exact capacity3.frame rfl rfl (le_refl _)

/-- A frame that did not go leaves a notice reserved for every live resolution. -/
theorem unsent_preserves_resolution_capacity {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q : _root_.Link.Calls.State} {now : U64} {why : fictionet_interface_datagrams.SendRefusal}
    (inv : StateInv c s q) (cap : ResolutionCapacity s) (run : lm.layer.unsent s now why = ok s') :
    ResolutionCapacity s' := by
  have cap1 : ResolutionCapacity (LinkEffect.advancedLink s now) := cap.frame rfl rfl (le_refl _)
  cases LinkEffect.unsent_effect.mp run with
  | tested _ _ _ run =>
    unfold discovery.Link.dad_refused at run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    rw [← Library.ok_inj run]
    exact cap1.frame rfl rfl (le_refl _)
  | dropped _ run =>
    have inv1 := inv.tick (LinkEffect.advancedLink s now).now (LinkEffect.le_advancedNow s.now now)
    cases LinkEffect.drop_unsent_run run with
    | kept prepared => exact prepare_preserves_resolution_capacity inv1 cap1 prepared
    | written prepared _ emitted =>
      exact emit_preserves_resolution_capacity (prepare_preserves_resolution_capacity inv1 cap1 prepared) emitted

/-- Native Link commands preserve the resolution reservation carried by the driver. -/
theorem call_preserves_resolution_capacity {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q : _root_.Link.Calls.State} {now : U64} {call : fictionet_interface_packets.LinkCall} {answer}
    (inv : StateInv c s q) (cap : ResolutionCapacity s)
    (run : fictionet_layer_link.Link.call lm.mem s now call = ok (answer, s')) : ResolutionCapacity s' := by
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : lm.State := { s with now := now1 }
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
      let next ← fictionet_layer_link.Link.address4 lm.mem s1 request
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
      let next ← discovery.Link.request lm.mem s1 s1.now request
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
      let next ← discovery.Link.confirm6 lm.mem s1 s1.now confirm
      ok (fictionet_interface_packets.LinkAnswer.Done, next)) = ok (answer, s') at run
    simp only [native, Std.bind_ok, ok.injEq, Prod.mk.injEq] at run
    rw [← run.2]
    exact keepsCapacity capacity1
  | Report address =>
    obtain ⟨report, native, _⟩ := LinkLayerNdCore.report_spec inv1 address
    change (do
      let report ← discovery.Link.report lm.mem s1 address
      match report with
      | none => ok (fictionet_interface_packets.LinkAnswer.Unreported, s1)
      | some value => ok (fictionet_interface_packets.LinkAnswer.Reported value, s1)) = ok (answer, s') at run
    cases report <;> simp only [native, Std.bind_ok, ok.injEq, Prod.mk.injEq] at run <;>
      rw [← run.2] <;> exact capacity1
  | Parameters =>
    obtain ⟨parameters, native, _⟩ := LinkLayerNdCore.parameters_spec inv1
    change (do
      let parameters ← discovery.Link.parameters lm.mem s1
      ok (fictionet_interface_packets.LinkAnswer.Parameters parameters, s1)) = ok (answer, s') at run
    simp only [native, Std.bind_ok, ok.injEq, Prod.mk.injEq] at run
    rw [← run.2]
    exact capacity1

/-- Timers spend their reservations and a successful upward pull frees its queue slot. -/
theorem pull_preserves_resolution_capacity {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q : _root_.Link.Calls.State} {now : U64} {output}
    (inv : StateInv c s q) (cap : ResolutionCapacity s)
    (run : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      lm.mem s now = ok (output, s')) : ResolutionCapacity s' := by
  by_cases quiet : LinkEffect.Quiet s now
  · rw [LinkEffect.pull_quiet lm.mem quiet, ok.injEq, Prod.mk.injEq] at run
    rw [← run.2]
    exact cap
  rw [LinkEffect.pull_busy lm.mem quiet] at run
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : lm.State := { s with now := now1 }
  have clock : s.now.val ≤ now1.val := by
    dsimp only [now1]
    split_ifs with later
    · exact Nat.le_of_lt later
    · rfl
  have inv1 := inv.tick now1 clock
  have capacity1 : ResolutionCapacity s1 := cap.frame rfl rfl (le_refl _)
  have passed {timed swept : lm.State} (passes : LinkEffect.Swept lm.mem s now timed swept) :
      swept.owed_up_start.val < swept.owed_up.val.length ∧ ResolutionCapacity swept ∧ swept.upward_notices.val ≤ swept.owed_up.val.length ∧
        swept.nd.router_next.val < 2 := by
    obtain ⟨s2, q2, timerRun, inv2, capacity2⟩ :
        ∃ s2 q2, (if s1.now ≥ s1.due then discovery.Link.timers lm.mem s1 s1.now else ok s1) = ok s2 ∧
          StateInv c s2 q2 ∧ ResolutionCapacity s2 := by
      by_cases due : s1.due ≤ s1.now
      · obtain ⟨s2, _, q2, timers_post⟩ := timers_spec inv1
        have timers := timers_post.run
        have inv2 := timers_post.inv
        exact ⟨s2, q2, by rw [ite_eq_left due]; exact timers, inv2,
          (timers_preserves_resCapInv ⟨capacity1, inv1.cache_nodup, inv1.notice_places.room⟩ timers).1⟩
      · exact ⟨s1, q.at now1.val, by rw [ite_eq_right due], inv1, capacity1⟩
    obtain rfl := Library.ok_inj (timerRun.symm.trans passes.timers)
    obtain ⟨s3, scanRun, head, capacity3, limit, routerNext⟩ :
        ∃ s3, (if s1.now ≥ s2.arp_due then Link.fail_due_arp lm.mem s2 s1.now else ok s2) = ok s3 ∧
          s3.owed_up_start.val < s3.owed_up.val.length ∧ ResolutionCapacity s3 ∧ s3.upward_notices.val ≤ s3.owed_up.val.length ∧
          s3.nd.router_next.val < 2 := by
      by_cases due : s2.arp_due ≤ s1.now
      · obtain ⟨s3, _, scanned, trace⟩ := fail_due_arp_read s2 s1.now inv2.owed_up_start_lt inv2.owed_up_len_le
        have sameHead := (arp_scan_keeps_upper_queue trace).2.1
        exact ⟨s3, by rw [ite_eq_left due]; exact scanned,
          by rw [sameHead, trace.up_places]; exact inv2.owed_up_start_lt, trace.preserves_capacity capacity2,
          by rw [trace.up_places, trace.frame]; exact inv2.notice_places.room.notices,
          by rw [trace.frame]; exact inv2.router_next.2⟩
      · exact ⟨s2, by rw [ite_eq_right due], inv2.owed_up_start_lt, capacity2,
          inv2.notice_places.room.notices, inv2.router_next.2⟩
    obtain rfl := Library.ok_inj (scanRun.symm.trans passes.arp)
    exact ⟨head, capacity3, limit, routerNext⟩
  cases (LinkEffect.pull_owed_effect lm.mem _ _ _ _).mp run with
  | nothing passes => exact (passed passes).2.1
  | @up _ s3 _ _ _ _ next remaining passes _ _ places headRead length retry =>
    obtain ⟨head, capacity3, limit, routerNext⟩ := passed passes
    have nextHead : next.val < s3.owed_up.val.length := by
      cases Library.ok_inj ((up_capacity_spec s3).symm.trans places)
      obtain ⟨_, read, -, inside⟩ := up_next_spec s3 head
      cases Library.ok_inj (read.symm.trans headRead)
      exact inside
    obtain ⟨frame, consumed⟩ :=
      LinkLayerNdCore.retryAfterPop_frame rfl length nextHead limit routerNext retry
    exact capacity3.frame (by rw [frame]) (by rw [frame]) (by
      have queued : s'.owed_up_len.val ≤ LinkLayerNdCore.noticesLeft s' := by
        unfold LinkLayerNdCore.noticesLeft
        omega
      have pending : LinkLayerNdCore.noticesLeft s3 ≤ s3.owed_up_len.val + 1 := by
        unfold LinkLayerNdCore.noticesLeft
        split <;> omega
      omega) (tablePlaces_eq.mp (LinkLayerArp.pop_owed_up_step_kept places headRead retry).places).2.2

end LinkLayerWakeProgress
