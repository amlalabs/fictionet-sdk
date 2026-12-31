import LinkLayer.Step.Driven.Notices.Kept

/-! # Entries the sending side writes in the Neighbor Cache leave no more notices

Every entry the timers and the sends write restarts its timer. In its own place it counts no more than
the entry it was (`update_kept`). An emptied place counts two (`forget_kept`). A lookup that
fails counted four for its timer: its notice, the report of another router and the empty place are paid
(`fail_kept`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore LinkLayerResCap LinkLayerReady LinkEffect

set_option autoImplicit false

namespace LinkDriven

variable {lm : _root_.Link.Calls.LinkMemory}

theorem takenLeft_le (n : lm.NdState) (row : nd.Neighbour6) : takenLeft n row ≤ 2 := by
  unfold takenLeft
  split_ifs <;> omega

attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer in
theorem takenLeft_congr {a b : lm.NdState} {old new : nd.Neighbour6} (routers : b.routers = a.routers)
    (named : new.address = old.address) (looks : new.entry.reach = .Incomplete ↔ old.entry.reach = .Incomplete) :
    takenLeft b new = takenLeft a old := by
  have listed : Listed b new.address ↔ Listed a old.address := by unfold Listed; rw [routers, named]
  simp only [takenLeft, listed, looks]

theorem takenLeft_le_placeLeft {n : lm.NdState} {now : U64} {row : nd.Neighbour6}
    (live : ¬ (row.address = 0#u128 ∨ row.failed = true)) : takenLeft n row ≤ placeLeft n now row := by
  unfold placeLeft
  rw [ite_eq_right live]
  exact Nat.le_add_left _ _

/-- An entry whose timer starts now has not run out, and counts `takenLeft` when it has no unsendable solicitation. -/
theorem placeLeft_restarted {s : lm.State} {now : U64} {row : nd.Neighbour6} (counted : CacheCounted s)
    (held : row.address ≠ 0#u128) (live : row.failed = false) (restarted : row.since = now)
    (sendable : wantsNs row = false ∨ noSource s.nd = false) :
    placeLeft s.nd now row = takenLeft s.nd row := by
  have fits : ranOut s.nd now row = false := by
    have retrans := counted.ready.retrans
    have reachable := counted.reachable
    have delay : 0 < nd.DELAY_FIRST_PROBE_TIME_MS.val := by simp [LinkEffect.delay_first_probe_time_ms_eq]
    unfold ranOut lasts
    rw [restarted]
    cases row.entry.reach <;> simp <;> omega
  have clear : (wantsNs row && noSource s.nd) = false := by
    rcases sendable with h | h <;> simp [h]
  unfold placeLeft
  rw [ite_eq_right (by simp [held, live]), fits, clear]
  simp

theorem placeLeft_empty {n : lm.NdState} {now : U64} {row : nd.Neighbour6}
    (idle : row.address = 0#u128 ∨ row.failed = true) : placeLeft n now row = 2 :=
  ite_eq_left idle

/-- What the write of the entry `en` for `address` over `before` leaves, when it restarts the entry's timer,
recording the solicitation field of the written row and, in the entry's own place, what its solicitations are spaced from. -/
theorem placed_ns {s s2 s' : lm.State} {now : U64} {address : U128} {en : nd.Entry} {actions : nd.Actions}
    {fresh same : Bool} {slot : Usize} {sl : Slice nd.Neighbour6} {before : nd.Neighbour6}
    {since deadline : U64} {sent : U8} {spaced : When}
    (place : Apply6Place lm.mem s now address en actions .No fresh slot sl before s2 same since deadline sent
      spaced s')
    (cache : s2.nd.cache = s.nd.cache)
    (restarts : apply6Restamp (apply6Moved fresh before same) .No en.reach actions.solicit = true) :
    ∃ new, RowWritten s2 s' slot.val before new ∧ new.address = address ∧ new.entry = en ∧ new.failed = false ∧
      new.since = now ∧ new.want_ns = apply6WantNs actions.solicit (apply6Moved fresh before same) before.want_ns ∧
        (fresh = false → new.ns_spaced_from = before.ns_spaced_from) ∧
        new.sent = if apply6Moved fresh before same = true then 0#u8 else before.sent := by
  obtain ⟨kept, _, _, written⟩ := finish_apply6_cache_update place.finish
  have ⟨clock, sent_eq⟩ : since = now ∧ sent = (if apply6Moved fresh before same = true then 0#u8 else before.sent) := by
    cases place.stamp with
    | stamp => exact ⟨rfl, rfl⟩
    | keep no => rw [restarts] at no; cases no
  obtain rfl := Library.ok_inj ((mem_cache_ref _).symm.trans place.slice)
  obtain ⟨_, read⟩ := cache_index_bounds s.nd.cache slot before place.row
  exact ⟨_, ⟨by rw [cache]; exact read, written, kept.mono⟩, rfl, rfl, rfl,
    clock, rfl, by rintro rfl; exact (Library.ok_inj place.spacing).symm, sent_eq⟩

/-- What the write of the entry `en` for `address` over `before` leaves, when it restarts the entry's timer. -/
theorem placed {s s2 s' : lm.State} {now : U64} {address : U128} {en : nd.Entry} {actions : nd.Actions}
    {fresh same : Bool} {slot : Usize} {sl : Slice nd.Neighbour6} {before : nd.Neighbour6}
    {since deadline : U64} {sent : U8} {spaced : When}
    (place : Apply6Place lm.mem s now address en actions .No fresh slot sl before s2 same since deadline sent
      spaced s')
    (cache : s2.nd.cache = s.nd.cache)
    (restarts : apply6Restamp (apply6Moved fresh before same) .No en.reach actions.solicit = true) :
    ∃ new, RowWritten s2 s' slot.val before new ∧ new.address = address ∧ new.entry = en ∧ new.failed = false ∧
      new.since = now := by
  obtain ⟨new, w, named, entry, live, clock, _⟩ := placed_ns place cache restarts
  exact ⟨new, w, named, entry, live, clock⟩

/-- An entry written in its own place evicts none. -/
theorem update_evicts_none {s s2 s' : lm.State} {now : U64} {address : U128} {en : nd.Entry} {actions : nd.Actions}
    {same : Bool} {slot : Usize} {sl : Slice nd.Neighbour6} {before : nd.Neighbour6}
    {since deadline : U64} {sent : U8} {spaced : When}
    (place : Apply6Place lm.mem s now address en actions .No false slot sl before s2 same since deadline sent
      spaced s') : s = s2 := by
  cases place.evict with
  | keep => rfl
  | note isFresh => cases isFresh

/-- An entry written in its own place, its timer restarted. -/
theorem update_kept {s s' : lm.State} {slot : Nat} {before new : nd.Neighbour6} (w : RowWritten s s' slot before new)
    (ready : LinkReady s → LinkReady s') (held : before.address ≠ 0#u128) (same : new.address = before.address)
    (live : new.failed = false) (restarted : new.since = s.now)
    (known : before.entry.reach = .Incomplete ↔ new.entry.reach = .Incomplete)
    (solicits : wantsNs new = true → before.failed = false ∧ ranOut s.nd s.now before = true) : CountKept s s' := by
  have distinct (counted : CacheCounted s) : CacheNodup s' :=
    cacheNodup_set_same_addr counted.distinct w.read w.write same
  have after (counted : CacheCounted s) : CacheCounted s' :=
    counted.written w (ready counted.ready) (distinct counted) fun _ failed => by rw [live] at failed; cases failed
  refine ⟨fun _ => w.kept.now, after, fun counted => ?_⟩
  have member := List.mem_of_getElem? w.read
  have due := w.due_same_router counted.distinct (distinct counted) fun router _ => by
    unfold Known
    rw [same, live]
    exact ⟨fun is => ⟨⟨is.1.1, rfl, is.1.2.2 ∘ known.mpr⟩, is.2⟩, fun is => ⟨⟨is.1.1, Bool.eq_false_iff.mpr
      fun failed => is.1.2.2 (known.mp (counted.failed before member is.1.1 failed)), is.1.2.2 ∘ known.mp⟩, is.2⟩⟩
  have le : placeLeft s'.nd s'.now new ≤ placeLeft s.nd s.now before := by
    cases wants : wantsNs new with
    | false =>
      rw [placeLeft_restarted (after counted) (by rw [same]; exact held) live (restarted.trans w.kept.now.symm)
        (.inl wants)]
      by_cases failed : before.failed = true
      · rw [placeLeft_empty (.inr failed)]
        exact takenLeft_le _ _
      · rw [takenLeft_congr w.kept.nd_routers same known.symm]
        exact takenLeft_le_placeLeft (by simp [held, failed])
    | true =>
      obtain ⟨beforeLive, out⟩ := solicits wants
      have beforeCost : placeLeft s.nd s.now before = 4 + takenLeft s.nd before := by
        unfold placeLeft
        rw [ite_eq_right (by simp [held, beforeLive])]
        simp only [out, Bool.true_or, ↓reduceIte]
      have newCost : placeLeft s'.nd s'.now new ≤ 4 + takenLeft s'.nd new := by
        unfold placeLeft
        rw [ite_eq_right (by simp [same, held, live])]
        split_ifs <;> omega
      rw [takenLeft_congr w.kept.nd_routers same known.symm] at newCost
      omega
  omega

/-- A failed entry's place, or that of an entry whose timer ran out, emptied. -/
theorem forget_kept {s s' : lm.State} {slot : Nat} {old : nd.Neighbour6}
    (w : RowWritten s s' slot old nd.NO_NEIGHBOUR6) (ready : LinkReady s → LinkReady s')
    (over : old.failed = true ∨ (old.address ≠ 0#u128 ∧ ranOut s.nd s.now old = true)) : CountKept s s' := by
  have empty : nd.NO_NEIGHBOUR6.address = 0#u128 := by rw [no_neighbour6_eq]
  have distinct (counted : CacheCounted s) : CacheNodup s' :=
    cacheNodup_set_zero counted.distinct w.write
  refine ⟨fun _ => w.kept.now, fun counted => counted.written w (ready counted.ready) (distinct counted)
    fun held => absurd empty held, fun counted => ?_⟩
  by_cases failed : old.failed = true
  · have due := w.due_same_router counted.distinct (distinct counted) fun router _ => by
      unfold Known
      simp [failed, empty]
    rw [placeLeft_empty (.inl empty), placeLeft_empty (.inr failed)] at due
    omega
  · obtain ⟨held, out⟩ := over.resolve_left failed
    have due := w.due
    rw [placeLeft_empty (.inl empty)] at due
    unfold placeLeft at due
    rw [ite_eq_right (by simp [held, failed])] at due
    simp only [out, Bool.true_or, ↓reduceIte] at due
    omega

/-- The lookup of `row`'s address failed at the end of its timer. -/
theorem fail_kept {s s' : lm.State} {slot : Nat} {row : nd.Neighbour6}
    (read : s.nd.cache.val[slot]? = some row) (held : row.address ≠ 0#u128) (live : row.failed = false)
    (waits : row.entry.reach = .Incomplete) (out : ranOut s.nd s.now row = true)
    (run : discovery.Link.fail_resolution6 lm.mem s s.now row.address = ok s') : CountKept s s' := by
  have slotInside : slot < s.nd.cache.val.length := by simpa using (List.getElem?_eq_some_iff.mp read).1
  suffices steps : CacheCounted s → s'.now = s.now ∧ CacheCounted s' ∧ noticesDue s' ≤ noticesDue s from
    ⟨fun counted => (steps counted).1, fun counted => (steps counted).2.1,
      fun counted => (steps counted).2.2⟩
  intro counted
  rcases fail_resolution6_steps counted.distinct slotInside read rfl held run with
    rfl | ⟨s1, s2, mid, deadline, queue, drop, marked, write, pass⟩
  · exact ⟨rfl, counted, le_refl _⟩
  have queued := queue_up_told queue (up_slice_len _).le
  have queuedNd := (queue_up_keeps_parts lm.mem queue).nd
  have dropped : CountKept s1 s2 :=
    .unread (drop_owed_na_to_keeps_parts lm.mem drop).mono (LinkLayerArp.drop_owed_na_to_step_kept drop).ready
  have sameNd : s2.nd = s.nd := (drop_owed_na_to_keeps_parts lm.mem drop).nd.trans queuedNd
  have sameNow : s2.now = s.now := (dropped.now (queued.counted counted)).trans queued.kept.now
  have counted2 := dropped.counted (queued.counted counted)
  have w : RowWritten s2 mid slot row (failedRow row deadline) :=
    ⟨by rw [sameNd]; exact read, write, marked.mono⟩
  have distinct : CacheNodup mid := cacheNodup_set_same_addr counted2.distinct w.read w.write rfl
  have countedMid : CacheCounted mid := counted2.written w
    (counted2.ready.unread (by simp only [readyParts, marked.nd_own, marked.nd_own_len, marked.nd_dad_transmits,
      marked.owed_start, marked.owed_len, marked.owed_up_start, marked.owed_up_len, marked.upward_notices,
      marked.nd_random, marked.nd_nonces, marked.nd_retrans_ms, tablePlaces, marked.neighbours, write,
      List.length_set, marked.owed_up]))
    distinct fun _ _ => waits
  have passed := pass_router_told pass
  refine ⟨passed.kept.now.trans (marked.now.trans sameNow), passed.counted countedMid, ?_⟩
  have notice := queued.due counted
  have dropDue := dropped.due (queued.counted counted)
  have mark := w.due_same_router counted2.distinct distinct fun router _ =>
    iff_of_false (fun is => is.1.2.2 waits) fun is => Bool.false_ne_true (is.1.2.1.symm)
  have report := passed.due countedMid
  rw [placeLeft_empty (row := failedRow row deadline) (.inr rfl), sameNd, sameNow] at mark
  have cost : placeLeft s.nd s.now row = 4 + takenLeft s.nd row := by
    unfold placeLeft
    rw [ite_eq_right (by simp [held, live])]
    simp only [out, Bool.true_or, ↓reduceIte]
  have order : (if Listed mid.nd row.address then 1 else 0) ≤ 1 := by split_ifs <;> omega
  rw [ite_eq_left rfl] at notice
  omega

end LinkDriven
