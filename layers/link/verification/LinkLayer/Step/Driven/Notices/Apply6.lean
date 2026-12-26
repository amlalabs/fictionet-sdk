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

theorem takenLeft_le (n : ArrayNd) (row : nd.Neighbour6) : takenLeft n row ≤ 2 := by
  unfold takenLeft
  split_ifs <;> omega

attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer in
theorem takenLeft_congr {a b : ArrayNd} {old new : nd.Neighbour6} (routers : b.routers = a.routers)
    (named : new.address = old.address) (looks : new.entry.reach = .Incomplete ↔ old.entry.reach = .Incomplete) :
    takenLeft b new = takenLeft a old := by
  have listed : Listed b new.address ↔ Listed a old.address := by unfold Listed; rw [routers, named]
  simp only [takenLeft, listed, looks]

theorem takenLeft_le_placeLeft {n : ArrayNd} {now : U64} {row : nd.Neighbour6}
    (live : ¬ (row.address = 0#u128 ∨ row.failed = true)) : takenLeft n row ≤ placeLeft n now row := by
  unfold placeLeft
  rw [ite_eq_right live]
  exact Nat.le_add_left _ _

/-- An entry whose timer starts now has not run out. -/
theorem placeLeft_restarted {s : ArrayLink} {now : U64} {row : nd.Neighbour6} (counted : CacheCounted s)
    (held : row.address ≠ 0#u128) (live : row.failed = false) (restarted : row.since = now) :
    placeLeft s.nd now row = takenLeft s.nd row := by
  have fits : ranOut s.nd now row = false := by
    have retrans := counted.retrans
    have reachable := counted.reachable
    have delay : 0 < nd.DELAY_FIRST_PROBE_TIME_MS.val := by simp [LinkEffect.delay_first_probe_time_ms_eq]
    unfold ranOut lasts
    rw [restarted]
    cases row.entry.reach <;> simp <;> omega
  unfold placeLeft
  rw [ite_eq_right (by simp [held, live]), fits]
  simp

theorem placeLeft_empty {n : ArrayNd} {now : U64} {row : nd.Neighbour6}
    (idle : row.address = 0#u128 ∨ row.failed = true) : placeLeft n now row = 2 :=
  ite_eq_left idle

/-- What the write of the entry `en` for `address` over `before` leaves, when it restarts the entry's timer. -/
theorem placed {s s2 resolved s' : ArrayLink} {address : U128} {en : nd.Entry} {actions : nd.Actions}
    {fresh same : Bool} {slot : Usize} {sl : Slice nd.Neighbour6} {before : nd.Neighbour6}
    {since deadline token : U64} {sent : U8} {spaced : When}
    (place : Apply6Place Mem s s.now address en actions .No fresh slot sl before s2 same since deadline sent token
      spaced resolved s')
    (cache : s2.nd.cache = s.nd.cache)
    (restarts : apply6Restamp (apply6Moved fresh before same) .No en.reach actions.solicit = true) :
    ∃ new, RowWritten s2 s' slot.val before new ∧ new.address = address ∧ new.entry = en ∧ new.failed = false ∧
      new.since = s.now := by
  obtain ⟨kept, _, _, new, written, named, entry, live, start⟩ := finish_apply6_cache_update place.finish
  have serial : LinkRecord.Keeps [.resolutionSerial] s2 resolved := by
    frame_same [resolution_for_state Mem place.allocation]
  have clock : since = s.now := by
    cases place.stamp with
    | stamp => rfl
    | keep no => rw [restarts] at no; cases no
  obtain rfl : s.nd.cache.to_slice = sl := Library.ok_inj place.slice
  obtain ⟨_, read⟩ := slice_index_ok_bounds s.nd.cache slot before place.row
  exact ⟨new, ⟨by rw [cache]; exact read, by rw [written, serial.nd_cache], (serial.trans kept).mono⟩, named, entry,
    live, start.elim (·.trans clock) id⟩

/-- An entry written in its own place evicts none. -/
theorem update_evicts_none {s s2 resolved s' : ArrayLink} {address : U128} {en : nd.Entry} {actions : nd.Actions}
    {same : Bool} {slot : Usize} {sl : Slice nd.Neighbour6} {before : nd.Neighbour6}
    {since deadline token : U64} {sent : U8} {spaced : When}
    (place : Apply6Place Mem s s.now address en actions .No false slot sl before s2 same since deadline sent token
      spaced resolved s') : s = s2 := by
  cases place.evict with
  | keep => rfl
  | note isFresh => cases isFresh

/-- An entry written in its own place, its timer restarted. -/
theorem update_kept {s resolved s' : ArrayLink} {address : U128} {en : nd.Entry} {actions : nd.Actions}
    {same : Bool} {slot : Usize} {sl : Slice nd.Neighbour6} {before : nd.Neighbour6}
    {s2 : ArrayLink} {since deadline token : U64} {sent : U8} {spaced : When}
    (place : Apply6Place Mem s s.now address en actions .No false slot sl before s2 same since deadline sent token
      spaced resolved s')
    (ready : LinkReady s → LinkReady s')
    (restarts : apply6Restamp (apply6Moved false before same) .No en.reach actions.solicit = true)
    (held : address ≠ 0#u128) (here : before.address = address)
    (known : before.entry.reach = .Incomplete ↔ en.reach = .Incomplete) : CountKept s s' := by
  obtain rfl := update_evicts_none place
  obtain ⟨new, w, named, entry, live, restarted⟩ := placed place rfl restarts
  have same : new.address = before.address := named.trans here.symm
  have eight : slot.val < 8 := by simpa using (List.getElem?_eq_some_iff.mp w.read).1
  have distinct (counted : CacheCounted s) : CacheNodup s' :=
    cacheNodup_set_same_addr counted.distinct w.read w.write same
  have after (counted : CacheCounted s) : CacheCounted s' :=
    counted.written w (ready counted.ready) (distinct counted) fun _ failed => by rw [live] at failed; cases failed
  refine ⟨fun _ => w.kept.now, after, fun counted => ?_⟩
  have member := List.mem_of_getElem? w.read
  have due := w.due_same_router counted.distinct (distinct counted) fun router _ => by
    unfold Known
    rw [same, entry, live]
    exact ⟨fun is => ⟨⟨is.1.1, rfl, is.1.2.2 ∘ known.mpr⟩, is.2⟩, fun is => ⟨⟨is.1.1, Bool.eq_false_iff.mpr
      fun failed => is.1.2.2 (known.mp (counted.failed before member is.1.1 failed)), is.1.2.2 ∘ known.mp⟩, is.2⟩⟩
  rw [placeLeft_restarted (after counted) (by rw [named]; exact held) live (restarted.trans w.kept.now.symm)] at due
  have le : takenLeft s'.nd new ≤ placeLeft s.nd s.now before := by
    by_cases failed : before.failed = true
    · rw [placeLeft_empty (.inr failed)]
      exact takenLeft_le _ _
    · rw [takenLeft_congr w.kept.nd_routers same (by rw [entry]; exact known.symm)]
      exact takenLeft_le_placeLeft (by simp [here, held, failed])
  omega

/-- A failed entry's place, or that of an entry whose timer ran out, emptied. -/
theorem forget_kept {s s' : ArrayLink} {slot : Nat} {old : nd.Neighbour6}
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
    rw [ite_eq_right (by simp [held, failed]), ite_eq_left out] at due
    omega

/-- The lookup of `row`'s address failed at the end of its timer. -/
theorem fail_kept {s s' : ArrayLink} {slot : Nat} {row : nd.Neighbour6}
    (read : s.nd.cache.val[slot]? = some row) (held : row.address ≠ 0#u128) (live : row.failed = false)
    (waits : row.entry.reach = .Incomplete) (out : ranOut s.nd s.now row = true)
    (run : discovery.Link.fail_resolution6 Mem s s.now row.address = ok s') : CountKept s s' := by
  have eight : slot < 8 := by simpa using (List.getElem?_eq_some_iff.mp read).1
  suffices steps : CacheCounted s → s'.now = s.now ∧ CacheCounted s' ∧ noticesDue s' ≤ noticesDue s from
    ⟨fun counted => (steps counted).1, fun counted => (steps counted).2.1,
      fun counted => (steps counted).2.2⟩
  intro counted
  rcases fail_resolution6_steps counted.distinct eight read rfl held run with
    rfl | ⟨s1, s2, mid, deadline, queue, drop, marked, write, pass⟩
  · exact ⟨rfl, counted, le_refl _⟩
  have queued := queue_up_told queue (by decide)
  have queuedNd := (queue_up_keeps_parts Mem queue).nd
  have dropped : CountKept s1 s2 :=
    .unread (drop_owed_na_to_keeps_parts Mem drop).mono (LinkLayerArp.drop_owed_na_to_step_kept drop).ready
  have sameNd : s2.nd = s.nd := (drop_owed_na_to_keeps_parts Mem drop).nd.trans queuedNd
  have sameNow : s2.now = s.now := (dropped.now (queued.counted counted)).trans queued.kept.now
  have counted2 := dropped.counted (queued.counted counted)
  have w : RowWritten s2 mid slot row (failedRow row deadline) :=
    ⟨by rw [sameNd]; exact read, write, marked.mono⟩
  have distinct : CacheNodup mid := cacheNodup_set_same_addr counted2.distinct w.read w.write rfl
  have countedMid : CacheCounted mid := counted2.written w
    (counted2.ready.unread (by simp only [readyParts, marked.nd_own, marked.nd_own_len, marked.nd_dad_transmits,
      marked.owed_start, marked.owed_len, marked.owed_up_start, marked.owed_up_len, marked.upward_notices,
      marked.nd_random, marked.nd_nonces]))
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
    unfold placeLeft; rw [ite_eq_right (by simp [held, live]), ite_eq_left out]
  have order : (if Listed mid.nd row.address then 1 else 0) ≤ 1 := by split_ifs <;> omega
  rw [ite_eq_left rfl] at notice
  omega

end LinkDriven
