import LinkLayer.Effect.Prepare
import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.DadTimer
import LinkLayer.Lemmas.Nd.Core.DropOwed
import LinkLayer.Lemmas.Nd.Core.ExpireAnycastOwed
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.Query.Routers
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Step.Driven.Plan.ArpRest
import LinkLayer.Lemmas.StationSend
import LinkLayer.Inv.State.DeferredNowFresh

/-! # Neighbor Discovery core proofs for `Link<Arrays>`

This file: `prune_owed_with_up_spec`, `prune_owed_spec`, `prune_owed_up_eq_before_due`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqConfirmed_linkLayer

/-- What `prune_owed_with_up_spec` gives about `s'`, `es`, `q'`. -/
structure PruneOwedWithUpSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.prune_owed Mem s s.now = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  now_eq : s'.now = s.now
  anycast_fresh : (∀ out ∈ owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8),
      ∀ t0 : U64, out.anycast_at = .At t0 →
        s'.now.val < t0.val + 1001 ∨ LinkEffect.deferredBefore s' s'.now = true)
  cache_agree : (∀ out, Owed.Nd out ∈ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 →
      _root_.Link.Nd.isMulticast (ip6Of out.destination) = false →
      ∀ en mac, q'.nd.cache (ip6Of out.destination) = some en → en.reach ≠ .incomplete →
        en.linkAddr = some mac → macOf out.to = mac)
  fields_kept : (s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧
      s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
      s.owed_up_len.val ≤ s'.owed_up_len.val ∧
      s'.nd.own_len = s.nd.own_len ∧
      (s.now.val < s.due.val → s'.nd.own = s.nd.own) ∧
      RsFieldsUnchangedOrCleared s s')
  inv : StateInv c s' q'
  owed_up_len_eq : (s.now.val < s.due.val → s'.owed_up_len = s.owed_up_len)
  deferred_eq : s'.deferred = s.deferred

/-- Pruning runs due timers and expires anycast advertisements. The cached
link of each queued advertisement agrees with the final state invariant. -/
theorem prune_owed_with_up_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    ∃ s' es q', PruneOwedWithUpSpecPost c s q s' es q' := by
  have htm : ∃ s1 es1 q1,
      (if s.now ≥ s.due then discovery.Link.timers Mem s s.now else ok s) = ok s1 ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 ∧
      (∀ e ∈ es1, SilentAt c s.now.val e) ∧
      s1.now = s.now ∧
      (s1.addresses_len = s.addresses_len ∧ s1.neighbours = s.neighbours ∧
       s1.keep_ms = s.keep_ms ∧
       s1.arp_due = s.arp_due ∧ s1.nd.own_len = s.nd.own_len ∧
       (s.now.val < s.due.val → s1.nd.own = s.nd.own) ∧
       (s.now.val < s.due.val → s1 = s) ∧
       RsFieldsUnchangedOrCleared s s1) ∧
      StateInv c s1 q1 ∧ s1.deferred = s.deferred := by
    by_cases hdue : s.due ≤ s.now
    · obtain ⟨s1, es1, q1, timers_post⟩ := timers_spec inv hdue
      have ht := timers_post.run
      have hr := timers_post.runs
      have hs := timers_post.silent
      have hnow1 := timers_post.now_eq
      obtain ⟨ha1, hnb1, hkm1, had1, hownl1, _, hrs1⟩ := timers_post.fields_kept
      have hinv1 := timers_post.inv
      exact ⟨s1, es1, q1, by rw [ite_eq_left hdue]; exact ht, hr, hs, hnow1,
        ⟨ha1, hnb1, hkm1, had1, hownl1,
         fun hlt => by have : s.due.val ≤ s.now.val := hdue; omega,
         fun hlt => by have : s.due.val ≤ s.now.val := hdue; omega, hrs1⟩,
        hinv1, timers_post.deferred_eq⟩
    · exact ⟨s, [], q, by rw [ite_eq_right hdue], .nil rfl, by simp, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, rsFieldsUnchangedOrCleared_refl s⟩, inv, rfl⟩
  obtain ⟨s1, es1, q1, hs1_exec, hruns1, hsil1, hs1_now,
    ⟨ha1, hnb1, hkm1, had1, hownl1, hown1, hident1, hrs1⟩, hinv1, hdef1⟩ := htm
  obtain ⟨s2, es2, q2, expire_anycast_owed_post⟩ :=
    expire_anycast_owed_spec hinv1
  have hexp_exec := expire_anycast_owed_post.run
  have hruns2 := expire_anycast_owed_post.runs
  have hsil2 := expire_anycast_owed_post.silent
  have hs2_eq := expire_anycast_owed_post.frame
  have hnoexp2 := expire_anycast_owed_post.anycast_fresh
  have hinv2 := expire_anycast_owed_post.inv
  have hs2_now : s2.now = s1.now := by rw [hs2_eq]
  have runs := runs_append hruns1 hruns2
  have silent : ∀ e ∈ es1 ++ es2, SilentAt c s.now.val e := fun e he =>
    (List.mem_append.mp he).elim (hsil1 e) (fun h => hs1_now ▸ hsil2 e h)
  refine ⟨s2, es1 ++ es2, q2, {
    run := ?_, runs := runs, silent := silent, now_eq := hs2_now.trans hs1_now,
    anycast_fresh := by
      rw [deferredBefore_congr hs2_now (by rw [hs2_eq]) (by rw [hs2_eq]), hs2_now]
      exact hnoexp2
    cache_agree := fun _ queued => hinv2.owed_cache_agree queued
    fields_kept := ?_, inv := hinv2, owed_up_len_eq := ?_,
    deferred_eq := by rw [hs2_eq]; exact hdef1 }⟩
  · rw [LinkEffect.prune_owed_eq]
    rw [hs1_exec, Std.bind_ok, ← hs1_now, hexp_exec]
  · have upper := owed_up_len_le_of_silent_runs inv hinv2 runs silent
    refine ⟨?_, ?_, ?_, ?_, upper, ?_, ?_, ?_⟩
    · rw [hs2_eq]; exact ha1
    · rw [hs2_eq]; exact hnb1
    · rw [hs2_eq]; exact hkm1
    · rw [hs2_eq]; exact had1
    · rw [hs2_eq]; exact hownl1
    · intro early
      rw [hs2_eq]
      exact hown1 early
    · rw [hs2_eq]
      exact rsFieldsUnchangedOrCleared_trans hrs1 (rsFieldsUnchangedOrCleared_refl s1)
  · intro early
    rw [hs2_eq, hident1 early]

/-- What `prune_owed_spec` gives about `s'`, `es`, `q'`. -/
structure PruneOwedSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.prune_owed Mem s s.now = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  now_eq : s'.now = s.now
  anycast_fresh : (∀ out ∈ owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8),
      ∀ t0 : U64, out.anycast_at = .At t0 →
        s'.now.val < t0.val + 1001 ∨ LinkEffect.deferredBefore s' s'.now = true)
  cache_agree : (∀ out, Owed.Nd out ∈ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 →
      _root_.Link.Nd.isMulticast (ip6Of out.destination) = false →
      ∀ en mac, q'.nd.cache (ip6Of out.destination) = some en → en.reach ≠ .incomplete →
        en.linkAddr = some mac → macOf out.to = mac)
  fields_kept : (s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧
      s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
      s.owed_up_len.val ≤ s'.owed_up_len.val ∧
      s'.nd.own_len = s.nd.own_len ∧
      (s.now.val < s.due.val → s'.nd.own = s.nd.own) ∧
      RsFieldsUnchangedOrCleared s s')
  inv : StateInv c s' q'
  deferred_eq : s'.deferred = s.deferred

theorem prune_owed_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    ∃ s' es q', PruneOwedSpecPost c s q s' es q' := by
  obtain ⟨s', es, q', prune_owed_with_up_post⟩ :=
    prune_owed_with_up_spec inv
  have run := prune_owed_with_up_post.run
  have steps := prune_owed_with_up_post.runs
  have silent := prune_owed_with_up_post.silent
  have clock := prune_owed_with_up_post.now_eq
  have expiry := prune_owed_with_up_post.anycast_fresh
  have agree := prune_owed_with_up_post.cache_agree
  have fields := prune_owed_with_up_post.fields_kept
  have valid := prune_owed_with_up_post.inv
  exact ⟨s', es, q', { run := run,
                       runs := steps,
                       silent := silent,
                       now_eq := clock,
                       anycast_fresh := expiry,
                       cache_agree := agree,
                       fields_kept := fields,
                       inv := valid,
                       deferred_eq := prune_owed_with_up_post.deferred_eq }⟩

/-- Before its effective deadline, pruning does not enqueue upward notices. -/
theorem prune_owed_up_eq_before_due {c : _root_.Link.Calls.Config}
    {s next : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (early : s.now.val < s.due.val)
    (run : discovery.Link.prune_owed Mem s s.now = ok next) :
    next.owed_up_len = s.owed_up_len := by
  obtain ⟨actual, es, q', prune_owed_with_up_post⟩ := prune_owed_with_up_spec inv
  have source := prune_owed_with_up_post.run
  have frame := prune_owed_with_up_post.owed_up_len_eq
  rw [run, ok.injEq] at source
  subst actual
  exact frame early

/-- Before the effective ND and ARP deadlines, actual Link preparation retains
its upward notice count even when it prunes queued frames. -/
theorem prepare_before_due_frame_spec {c : _root_.Link.Calls.Config}
    {s next : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (now : U64) (early : max (min now.val (U64.max - 1)) s.now.val < s.due.val)
    (arpEarly : max (min now.val (U64.max - 1)) s.now.val < s.arp_due.val)
    (result : Option (fictionet_core.layer.Header fictionet_interface_frames.Device))
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      Mem s now = ok (result, next)) : next.owed_up_len = s.owed_up_len ∧
      (result = none → next.owed_len = 0#usize ∨ ∃ s1 s2 s3, LinkEffect.PrepareSettle Mem s now s1 s2 s3 ∧
        LinkEffect.deferredAt s3.deferred s3.now = true) := by
  let clock : U64 := if callNow now > s.now then callNow now else s.now
  let advanced : ArrayLink := { s with now := clock }
  have clockVal : clock.val = max (min now.val (U64.max - 1)) s.now.val := by
    dsimp only [clock]; rw [advance_now_val]; omega
  have advances : s.now.val ≤ clock.val := by rw [clockVal]; exact Nat.le_max_right _ _
  have advancedInv : StateInv c advanced (q.at clock.val) := inv.tick clock advances
  have notDue : ¬ advanced.now >= advanced.due := by
    change ¬ clock.val ≥ s.due.val
    rw [clockVal]
    omega
  have prep := (LinkEffect.prepare_effect Mem s now result next).mp run
  -- The prefix every answer shares: the clock step, no timers (not due), maybe a prune.
  have settled : ∀ {s1 s2 s3 : ArrayLink},
      LinkEffect.PrepareSettle Mem s now s1 s2 s3 →
      s1 = advanced ∧ s3.owed_up_len = s.owed_up_len ∧ s3.arp_due = s.arp_due := by
    intro s1 s2 s3 settle
    have clockStep : s1 = advanced := Result.ok_injective (settle.advance.symm.trans (advance_spec s now))
    have timers := settle.timers
    have prune := settle.prune
    rw [clockStep] at timers prune
    refine ⟨clockStep, ?_⟩
    cases timers with
    | due due _ => exact absurd due notDue
    | early _ =>
      cases prune with
      | owed _ prune =>
        have retained : s3.owed_up_len = advanced.owed_up_len :=
          prune_owed_up_eq_before_due advancedInv (by
            change clock.val < s.due.val
            rwa [clockVal]) prune
        obtain ⟨s', _, _, prune_owed_post⟩ := prune_owed_spec advancedInv
        have hpr := prune_owed_post.run
        obtain ⟨-, -, -, had, -⟩ := prune_owed_post.fields_kept
        rw [hpr] at prune
        obtain rfl := Result.ok_injective prune
        exact ⟨retained, had⟩
      | empty _ => exact ⟨rfl, rfl⟩
  have arpQuiet : ∀ (base : ArrayLink), base.arp_due = s.arp_due → advanced.now < base.arp_due := by
    intro base same
    change clock.val < base.arp_due.val
    rw [same, clockVal]; exact arpEarly
  cases prep with
  | owed settle =>
    obtain ⟨-, retained, -⟩ := settled settle
    exact ⟨retained, fun h => by cases h⟩
  | nd settle =>
    obtain ⟨-, retained, -⟩ := settled settle
    exact ⟨retained, fun h => by cases h⟩
  | due settle _ empty _ _ _ _ tail =>
    obtain ⟨clockStep, retained, prunedArp⟩ := settled settle
    rw [clockStep] at tail
    obtain ⟨rfl, rfl⟩ := tail.quiet_of (arpQuiet _ prunedArp)
    exact ⟨retained, fun _ => Or.inl empty⟩
  | idle settle _ empty _ tail =>
    obtain ⟨clockStep, retained, prunedArp⟩ := settled settle
    rw [clockStep] at tail
    obtain ⟨rfl, rfl⟩ := tail.quiet_of (arpQuiet _ prunedArp)
    exact ⟨retained, fun _ => Or.inl empty⟩
  | held settle hdef held =>
    obtain ⟨-, retained, -⟩ := settled settle
    cases held <;> exact ⟨retained, fun _ => Or.inr ⟨_, _, _, settle, hdef⟩⟩

theorem prepare_owed_up_eq_before_due {c : _root_.Link.Calls.Config}
    {s next : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (now : U64) (early : max (min now.val (U64.max - 1)) s.now.val < s.due.val)
    (arpEarly : max (min now.val (U64.max - 1)) s.now.val < s.arp_due.val)
    (result : Option (fictionet_core.layer.Header fictionet_interface_frames.Device))
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      Mem s now = ok (result, next)) : next.owed_up_len = s.owed_up_len :=
  (prepare_before_due_frame_spec inv now early arpEarly result run).1

/-- The ordered ARP scan appends notices, preserving the head and any existing work. -/
theorem arp_scan_keeps_upper_queue {now : U64} {index : Nat} {s final : ArrayLink}
    {failed : List U32} (scan : ArpFailureScan now index s final failed) :
    s.owed_up_len.val ≤ final.owed_up_len.val ∧ final.owed_up_start = s.owed_up_start ∧
      (final.owed_up_len.val = 0 → final = s) := by
  induction scan with
  | done _ => exact ⟨le_refl _, rfl, fun _ => rfl⟩
  | skip _ _ _ ih => exact ih
  | expire update _ ih =>
    refine ⟨?_, ?_, ?_⟩
    · have grew := update.length
      have kept := ih.1
      omega
    · rw [ih.2.1, update.fields]
    · intro empty
      have grew := update.length
      have kept := ih.1
      omega

private theorem pull_nothing_after_timers {s swept result : ArrayLink} {now : U64}
    (heldClock : min now.val (U64.max - 1) ≤ s.now.val)
    (timers : (if s.now ≥ s.due then discovery.Link.timers Mem s s.now else ok s) = ok swept)
    (start : swept.owed_up_start.val < 32) (capacity : swept.owed_up_len.val ≤ 32)
    (pull : Link.pull_owed Mem s now = ok (.Nothing, result)) :
    swept.owed_up_len.val = 0 := by
  unfold Link.pull_owed at pull
  rw [advance_spec, Std.bind_ok] at pull
  have clock : ¬ (callNow now > s.now) := not_callNow_gt heldClock
  rw [ite_eq_right clock, timers, Std.bind_ok] at pull
  obtain ⟨scanned, read, queue, offset⟩ :
      ∃ scanned,
        (if s.now ≥ swept.arp_due then Link.fail_due_arp Mem swept s.now else ok swept) = ok scanned ∧
        swept.owed_up_len.val ≤ scanned.owed_up_len.val ∧
        scanned.owed_up_start = swept.owed_up_start := by
    by_cases due : s.now ≥ swept.arp_due
    · obtain ⟨scanned, _, read, trace⟩ := fail_due_arp_read swept s.now start capacity
      rw [ite_eq_left due]
      have kept := arp_scan_keeps_upper_queue trace
      exact ⟨scanned, read, kept.1, kept.2.1⟩
    · exact ⟨swept, by rw [ite_eq_right due], le_refl _, rfl⟩
  rw [read, Std.bind_ok] at pull
  by_cases empty : scanned.owed_up_len = 0#usize
  · rw [empty] at queue
    exact Nat.eq_zero_of_le_zero queue
  · exfalso
    rw [ite_eq_right empty] at pull
    have inside : scanned.owed_up_start.val < 32 := by rw [offset]; exact start
    obtain ⟨item, itemRead, -⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec scanned.owed_up.to_slice scanned.owed_up_start
        (by simpa [Slice.length, Array.val_to_slice, scanned.owed_up.property] using inside))
    obtain ⟨next, nextRead, -⟩ := after_spec scanned.owed_up_start 32#usize
      inside (by scalar_tac)
    have positive : 0 < scanned.owed_up_len.val := Nat.pos_of_ne_zero (fun zero =>
      empty (UScalar.eq_of_val_eq zero))
    obtain ⟨remaining, remainingRead, -⟩ := LinkStationSend.ok_of_spec
      (Usize.sub_spec (x := scanned.owed_up_len) (y := 1#usize) (by scalar_tac))
    rw [mem_owed_up_ref, Std.bind_ok, itemRead, Std.bind_ok, up_capacity_spec, Std.bind_ok, nextRead, Std.bind_ok, remainingRead, Std.bind_ok] at pull
    obtain ⟨_, _, pull⟩ := Library.bind_ok_inv pull
    cases item with
    | Address _ | Parameters _ => simp at pull
    | Unreachable _ | Unreachable4 _ =>
      have packet :
          core.array.Array.index
            (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
            EMPTY_PACKET () = ok EMPTY_PACKET.to_slice := rfl
      simp only [lift, Std.bind_ok, packet, ok.injEq, Prod.mk.injEq] at pull
      cases pull.1

/-- The timer pass a pull runs first reads `s` into a state whose upper queue is in range and no shorter. -/
private theorem pull_timers_read {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    ∃ swept,
      (if s.now ≥ s.due then discovery.Link.timers Mem s s.now else ok s) = ok swept ∧
      swept.owed_up_start.val < 32 ∧ swept.owed_up_len.val ≤ 32 ∧
      s.owed_up_len.val ≤ swept.owed_up_len.val ∧ swept.upward_notices.val ≤ 32 ∧
      swept.medium = .Ethernet ∧ swept.nd.router_next.val < 2 := by
  by_cases due : s.due ≤ s.now
  · obtain ⟨swept, es, q', timers_post⟩ := timers_spec inv due
    have read := timers_post.run
    have runs := timers_post.runs
    have silent := timers_post.silent
    have clock := timers_post.now_eq
    have routers := timers_post.routers_live
    obtain ⟨-, -, -, -, -, keptOwnLen, -⟩ := timers_post.fields_kept
    have valid := timers_post.inv
    rw [ite_eq_left due]
    exact ⟨swept, read, valid.owed_up_start_lt, valid.owed_up_len_le, keptOwnLen,
      valid.upward_notices_le.trans (by decide), valid.medium, valid.router_next.2⟩
  · exact ⟨s, by rw [ite_eq_right due], inv.owed_up_start_lt, inv.owed_up_len_le, le_refl _,
      inv.upward_notices_le.trans (by decide), inv.medium, inv.router_next.2⟩

/-- If `pull Mem s now = ok (.Nothing, s')` at `now ≤ s.now`, then `s.owed_up_len = 0#usize`. -/
theorem owed_up_zero_of_pull_nothing {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {now : U64} {s' : ArrayLink}
    (inv : StateInv c s q) (hle : min now.val (U64.max - 1) ≤ s.now.val)
    (hpull : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = ok (.Nothing, s')) :
    s.owed_up_len = 0#usize := by
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at hpull
  by_cases fast : (s.owed_up_len = 0#usize) && (now < s.due) && (now < s.arp_due)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at fast; exact fast.1.1
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fast)] at hpull
    obtain ⟨swept, read, start, capacity, queue, _, _⟩ := pull_timers_read inv
    have empty := pull_nothing_after_timers hle read start capacity hpull
    exact UScalar.eq_of_val_eq (Nat.eq_zero_of_le_zero (empty ▸ queue))

/-- If `s.owed_up_len > 0` and `now ≤ s.now`, then `pull Mem s now` returns `ok (.Up x, s')`. -/
theorem pull_up_of_owed_up_pos {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {now : U64}
    (inv : StateInv c s q) (hle : min now.val (U64.max - 1) ≤ s.now.val) (hpos : 0 < s.owed_up_len.val) :
    ∃ x s', Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = ok (.Up x, s') := by
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
  have hne : s.owed_up_len ≠ 0#usize := fun h => by rw [h] at hpos; simp at hpos
  have fast : ((s.owed_up_len = 0#usize) && (now < s.due) && (now < s.arp_due)) = false := by simp [hne]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (Bool.eq_false_iff.mp fast))]
  unfold Link.pull_owed
  rw [advance_spec, Std.bind_ok]
  have clock : ¬ (callNow now > s.now) := not_callNow_gt hle
  rw [ite_eq_right clock]
  obtain ⟨swept, read, start, capacity, queue, limit, medium, sweptNext⟩ := pull_timers_read inv
  rw [read, Std.bind_ok]
  obtain ⟨scanned, read2, queue2, offset, scanLimit, scanMedium, scanNext⟩ :
      ∃ scanned,
        (if s.now ≥ swept.arp_due then Link.fail_due_arp Mem swept s.now else ok swept) = ok scanned ∧
        swept.owed_up_len.val ≤ scanned.owed_up_len.val ∧
        scanned.owed_up_start = swept.owed_up_start ∧ scanned.upward_notices.val ≤ 32 ∧
        scanned.medium = .Ethernet ∧ scanned.nd.router_next.val < 2 := by
    by_cases due : s.now ≥ swept.arp_due
    · obtain ⟨scanned, _, read, trace⟩ := fail_due_arp_read swept s.now start capacity
      rw [ite_eq_left due]
      have kept := arp_scan_keeps_upper_queue trace
      exact ⟨scanned, read, kept.1, kept.2.1, by rw [trace.frame]; exact limit, by rw [trace.frame]; exact medium,
        by rw [trace.frame]; exact sweptNext⟩
    · exact ⟨swept, by rw [ite_eq_right due], le_refl _, rfl, limit, medium, sweptNext⟩
  rw [read2, Std.bind_ok]
  have hne3 : scanned.owed_up_len ≠ 0#usize := fun h => by
    have : scanned.owed_up_len.val = 0 := by rw [h]; rfl
    omega
  rw [ite_eq_right hne3]
  have inside : scanned.owed_up_start.val < 32 := by rw [offset]; exact start
  obtain ⟨item, itemRead, -⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec scanned.owed_up.to_slice scanned.owed_up_start
      (by simpa [Slice.length, Array.val_to_slice, scanned.owed_up.property] using inside))
  obtain ⟨next, nextRead, nextVal⟩ := after_spec scanned.owed_up_start 32#usize
    inside (by scalar_tac)
  have positive : 0 < scanned.owed_up_len.val := by omega
  obtain ⟨remaining, remainingRead, remainingVal⟩ := LinkStationSend.ok_of_spec
    (Usize.sub_spec (x := scanned.owed_up_len) (y := 1#usize) (by scalar_tac))
  rw [mem_owed_up_ref, Std.bind_ok, itemRead, Std.bind_ok, up_capacity_spec, Std.bind_ok, nextRead, Std.bind_ok, remainingRead, Std.bind_ok]
  let popped := { scanned with owed_up_start := next, owed_up_len := remaining }
  obtain ⟨final, retry⟩ : ∃ final,
      LinkEffect.retryAfterPop Mem scanned popped = ok final := by
    rw [LinkEffect.retryAfterPop_ethernet Mem (popped := popped) scanMedium rfl]
    by_cases full : scanned.owed_up_len = scanned.upward_notices
    · rw [ite_eq_left full, default_router_eq _ scanNext, Std.bind_ok]
      by_cases changed : selectedRouter scanned.nd ≠ scanned.nd.router_told
      · have nextBound : next.val < 32 := by
          rw [nextVal]
          exact Nat.mod_lt _ (by decide)
        have room : popped.owed_up_len.val < popped.upward_notices.val := by
          change remaining.val < scanned.upward_notices.val
          rw [← full]
          scalar_tac
        obtain ⟨out, run, _, _⟩ := owe_parameters_with_room popped nextBound scanLimit room scanNext
        exact ⟨out, by simpa [changed] using run⟩
      · exact ⟨popped, by simp [Classical.not_not.mp changed]⟩
    · exact ⟨popped, by rw [ite_eq_right full]⟩
  simp only [LinkEffect.retryAfterPop, scanMedium, Std.bind_ok, uncurry_apply_pair, ↓reduceIte, popped] at retry ⊢
  rw [retry, Std.bind_ok]
  have packet :
      core.array.Array.index
        (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
        EMPTY_PACKET () = ok EMPTY_PACKET.to_slice := rfl
  cases item with
  | Address r => exact ⟨_, _, rfl⟩
  | Parameters p => exact ⟨_, _, rfl⟩
  | Unreachable hop => simp only [lift, Std.bind_ok, packet]; exact ⟨_, _, rfl⟩
  | Unreachable4 hop => simp only [lift, Std.bind_ok, packet]; exact ⟨_, _, rfl⟩

end LinkLayerNdCore
