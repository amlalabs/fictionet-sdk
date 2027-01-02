import LinkLayer.Effect.Discovery.Emit
import LinkLayer.Effect.Discovery.NeighbourTimer
import LinkLayer.Effect.Entry.Sending
import LinkLayer.Step.FramesLeft.Count
import LinkLayer.Top.LookupOwed
import LinkLayer.Top.LookupRows
import LinkLayer.Top.Resolve6

/-! # The steps that write no frame leave no more to send

Neighbor Discovery's steps, by the rows they write; then ARP's. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkRecord LinkEffect LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerResCap LinkLearn

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {t now : U64} {s s' : lm.State}

private theorem spacedAt_early {apart : Nat} {v w : When} (le : whenRank v ≤ whenRank w)
    (spaced : spacedAt t apart w = true) : spacedAt t apart v = true := by
  cases v <;> cases w <;> simp_all [spacedAt, whenRank]
  omega

private theorem give_up_place_frames {row : nd.Neighbour6} {told : Bool}
    (run : discovery.Link.give_up_place lm.mem s row = ok (told, s')) : FramesLe t s s' := by
  cases (give_up_place_effect lm.mem s row told s').mp run with
  | resolving _ _ _ queue => exact frames_kept (queue_up_keeps_parts lm.mem queue)
  | idle => exact .refl t s

private theorem no_source_place_frames {row : nd.Neighbour6} {told : Bool}
    (run : discovery.Link.no_source_place lm.mem s row = ok (told, s')) : FramesLe t s s' := by
  cases (no_source_place_effect lm.mem s row told s').mp run with
  | resolving _ _ _ queue => exact frames_kept (queue_up_keeps_parts lm.mem queue)
  | idle => exact .refl t s

/-- A row that loses its neighbor. -/
private theorem forget6_frames {place : Usize} (run : discovery.Link.forget6 lm.mem s place = ok s') : FramesLe t s s' := by
  obtain ⟨row, read, -, keeps⟩ := forget6_fields run
  obtain ⟨cache, emptied, same⟩ := forget6_spec s place read
  obtain rfl := Library.ok_inj (same.symm.trans run)
  refine frames_cache keeps (Nat.le_refl _) ?_
  unfold solicitsLeft
  dsimp only
  rw [emptied]
  exact asksLeft_lost spacedAt_early read (by simp [nd.NO_NEIGHBOUR6])

/-- A row written where the neighbors without one are those of `s`, or one more. -/
private theorem finish_apply6_frames {row : lm.State} {place : Usize} {p : nd.Neighbour6}
    (run : discovery.Link.finish_apply6 lm.mem row now place p = ok s') (state : Keeps [.ndNsUnheld] s row)
    (asks : asksLeft (spacedAt t s.nd.retrans_ms.val) (s.nd.cache.val.set place.val p) row.nd.ns_unheld ≤ solicitsLeft t s) :
    FramesLe t s s' := by
  have written := finish_apply6_cache_update run
  refine frames_cache (state.trans written.keeps) (by rw [← state.owed_len]; exact written.owed_len_le) ?_
  unfold solicitsLeft
  rw [written.keeps.nd_retrans_ms, state.nd_retrans_ms, written.cache_set, state.nd_cache, written.keeps.nd_ns_unheld]
  exact asks

private theorem fail_resolution6_frames {address : U128}
    (run : discovery.Link.fail_resolution6 lm.mem s now address = ok s') : FramesLe t s s' := by
  rcases fail_resolution6_run run with rfl | ⟨place, s1, s2, mid, -, queue, drop, keeps, marked, pass⟩
  · exact .refl t _
  obtain ⟨_, -, sweep⟩ := (drop_owed_na_to_effect lm.mem _ _ _).mp drop
  have before : FramesLe t s s2 := (frames_kept (queue_up_keeps_parts lm.mem queue)).trans
    (frames_owed (sweep_keeps_parts sweep) (sweep_no_more sweep))
  refine (before.trans (frames_cache keeps (congrArg (·.val) keeps.owed_len).le ?_)).trans
    (frames_kept (pass_router_keeps_parts lm.mem pass))
  unfold solicitsLeft
  rw [keeps.nd_retrans_ms, keeps.nd_ns_unheld, (sweep_keeps_parts sweep).nd, (queue_up_keeps_parts lm.mem queue).nd]
  rcases marked with ⟨-, same⟩ | ⟨row, deadline, read, write⟩
  · rw [same]
  · rw [write]
    exact asksLeft_same read rfl id

/-- `apply6` drops a row, writes the one of its neighbor, or gives the neighbor a free one or that of another. -/
theorem apply6_frames {address : U128} {after : Option nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (run : discovery.Link.apply6 lm.mem s now address after actions confirmed = ok s') : FramesLe t s s' := by
  have routed {s1 : lm.State} (routers : Apply6Routers lm.mem s address actions.routers s1) : FramesLe t s s1 := by
    cases routers with
    | keep => exact .refl t s
    | remove _ run => exact frames_kept (remove_router_keeps_parts lm.mem run)
  cases (apply6_effect lm.mem s now address after actions confirmed s').mp run with
  | unreachable routers _ fail => exact (routed routers).trans (fail_resolution6_frames fail)
  | @kept s1 place _ settle rest =>
    refine (routed settle.routers).trans ?_
    obtain ⟨_, spec⟩ := place_spec s1.nd address
    obtain rfl := Library.ok_inj (settle.place.symm.trans spec.run)
    obtain rfl := Library.ok_inj ((cache_len_eq s1.nd).symm.trans settle.size)
    cases rest with
    | absent _ | full _ _ _ => exact .refl t _
    | evictRefused _ _ _ _ _ _ _ _ giveUp => exact give_up_place_frames giveUp
    | forget _ forgotten => exact forget6_frames forgotten
    | @fresh _ _ taken _ before _ _ _ _ _ _ _ missing _ _ _ placed =>
      have rowless : address ≠ 0#u128 → ∀ n ∈ s1.nd.cache.val, n.address ≠ address := fun used n member => by
        obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
        exact spec.no_dup used j (by simpa [missing] using inside) _ (List.getElem?_eq_getElem inside)
      obtain rfl := Library.ok_inj ((mem_cache_ref _).symm.trans placed.slice)
      have read := (cache_index_bounds s1.nd.cache taken before placed.row).2
      have spacing := placed.spacing
      rw [ite_eq_left rfl, unheld_asked_eq, ok.injEq] at spacing
      cases placed.evict with
      | keep spare =>
        have free : before.address = 0#u128 := Classical.not_not.mp fun used => spare ⟨rfl, used⟩
        refine finish_apply6_frames placed.finish (.refl _ _) ?_
        exact asksLeft_new read free rowless spacing.symm
      | @note told _ _ held giveUp note =>
        rw [note_ns_evicted_spec, ok.injEq] at note
        subst note
        have cache := (give_up_place_fields giveUp).2.1
        rw [← cache] at read rowless
        refine (give_up_place_frames giveUp).trans (finish_apply6_frames placed.finish (by frame_same) ?_)
        rw [← List.set_set (a := nd.NO_NEIGHBOUR6)]
        have zero : nd.NO_NEIGHBOUR6.address = 0#u128 := by simp [nd.NO_NEIGHBOUR6]
        refine (asksLeft_new (List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1) zero (fun used n member => ?_)
          spacing.symm).trans (asksLeft_lost spacedAt_early read zero)
        rcases List.mem_or_eq_of_mem_set member with old | rfl
        · exact rowless used n old
        · exact zero ▸ used.symm
    | @update _ _ before _ _ _ _ _ _ _ found placed =>
      obtain rfl := Library.ok_inj ((mem_cache_ref _).symm.trans placed.slice)
      have read := (cache_index_bounds s1.nd.cache place before placed.row).2
      have spacing := placed.spacing
      rw [ite_eq_right Bool.false_ne_true, ok.injEq] at spacing
      obtain ⟨_, _, read', own⟩ := spec.found (lt_of_le_of_ne spec.idx_le fun isEnd => found (UScalar.eq_of_val_eq (by rw [cache_slice_len]; exact isEnd)))
      obtain rfl := Option.some.inj (read.symm.trans read')
      cases placed.evict with
      | note fresh => cases fresh
      | keep _ =>
        refine finish_apply6_frames placed.finish (.refl _ _) ?_
        exact asksLeft_same read own.symm (by rw [← spacing]; exact id)

private theorem neighbour_timer_frames {row : nd.Neighbour6}
    (run : discovery.Link.neighbour_timer lm.mem s now row = ok s') : FramesLe t s s' := by
  rcases neighbour_timer_applies run with rfl | ⟨-, _, -, run⟩ | ⟨-, _, _, run⟩
  · exact .refl t _
  · exact forget6_frames run
  · exact apply6_frames run

private theorem unsendable6_frames {place : Usize} (run : discovery.Link.unsendable6 lm.mem s now place = ok s') :
    FramesLe t s s' := by
  obtain ⟨_, -, run⟩ := unsendable6_run run
  cases run with
  | stays | full => exact .refl t s
  | ends _ giveUp forget => exact (no_source_place_frames giveUp).trans (forget6_frames forget)

private theorem dad_timer_frames {at_ : Usize} (run : discovery.Link.dad_timer lm.mem s now at_ = ok s') : FramesLe t s s' := by
  obtain ⟨own, read, run⟩ := dad_timer_run run
  cases run with
  | waits => exact .refl t s
  | ends _ owe =>
    refine .trans (frames_tests (b := assignOwn s at_ own) (by unfold assignOwn; frame_same) ?_)
      (frames_kept (queue_up_keeps_parts lm.mem ((owe_up_run lm.mem).mp owe)))
    unfold testsLeft assignOwn
    dsimp only
    rw [Array.set_val_eq]
    exact countP_take_set_le read (by simp [dadMayAsk, assignedRow])

private theorem timers_frames (run : discovery.Link.timers lm.mem s now = ok s') : FramesLe t s s' := by
  have walk := timers_walk run
  clear run
  induction walk with
  | refl => exact .refl t s
  | tail _ step before =>
    refine before.trans ?_
    cases step with
    | dad _ _ _ run => exact dad_timer_frames run
    | neighbour _ _ timer run =>
      refine .trans ?_ (unsendable6_frames run)
      rcases timer with rfl | ⟨-, timer⟩
      · exact .refl t _
      · exact neighbour_timer_frames timer
    | router _ _ _ _ drop run =>
      exact .trans (frames_kept (changed := [.ndRouters, .ndDests]) (by rw [drop_router_frame lm.mem drop]; frame_same))
        (frames_kept (routers_changed_keeps_parts lm.mem run))
    | due => exact frames_kept (changed := [.due]) (by frame_same)

private theorem timed_frames {timed : lm.State} {at_ : U64}
    (run : (if at_ ≥ s.due then discovery.Link.timers lm.mem s at_ else ok s) = ok timed) : FramesLe t s timed := by
  split at run
  · exact timers_frames run
  · obtain rfl := Library.ok_inj run
    exact .refl t _

private theorem prune_owed_frames (run : discovery.Link.prune_owed lm.mem s now = ok s') : FramesLe t s s' := by
  rw [prune_owed_eq] at run
  obtain ⟨_, timed, expire⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, sweep⟩ := (expire_anycast_owed_effect lm.mem _ _ _).mp expire
  exact (timed_frames timed).trans (frames_owed (sweep_keeps_parts sweep) (sweep_no_more sweep))

private theorem sending6_frames {hop destination : U128} (run : discovery.Link.sending6 lm.mem s now hop destination = ok s') :
    FramesLe t s s' := by
  obtain ⟨s1, dest, run⟩ := sending6_steps run
  have remembered : FramesLe t s s1 := by
    cases dest with
    | remembered set => exact frames_kept (changed := [.ndDests, .ndDestNext]) (by rw [set_dest_frame lm.mem set]; frame_same)
    | passed => exact .refl t s
  refine remembered.trans ?_
  cases run with
  | unheld => exact .refl t _
  | @held _ _ _ s2 _ _ _ timer _ use =>
    have timed : FramesLe t s1 s2 := by
      cases timer with
      | reachable _ _ run => exact neighbour_timer_frames run
      | passed => exact .refl t _
    refine timed.trans ?_
    cases use with
    | stale _ _ run => exact apply6_frames run
    | passed => exact .refl t _

private theorem resolve6_frames {hop : U128} (run : discovery.Link.resolve6 lm.mem s now hop = ok s') : FramesLe t s s' := by
  rcases resolve6_steps run with rfl | ⟨_, timed, look⟩
  · exact .refl t _
  refine (timed_frames timed).trans ?_
  rcases resolve6_now_applied look with rfl | ⟨_, _, run⟩
  · exact .refl t _
  · exact apply6_frames run

private theorem dad_refused_frames {at_ : Usize} (run : discovery.Link.dad_refused lm.mem s now at_ = ok s') :
    FramesLe t s s' := by
  obtain ⟨own, deadline, read, write, keeps⟩ := dad_refused_row run
  refine frames_tests keeps.mono ?_
  unfold testsLeft
  rw [write, keeps.nd_own_len, keeps.nd_retrans_ms]
  exact countP_take_set_le read id

/-- A frame owed goes, or is dropped. -/
theorem pop_owed_frames {offset : Usize} {item : Owed} (run : Link.pop_owed lm.mem s offset = ok (item, s')) :
    framesAt t s' < framesAt t s ∧ s'.now = s.now := by
  have keeps := pop_owed_keeps_parts lm.mem run
  have one := pop_owed_len lm.mem run
  have tests := testsLeft_same (t := t) keeps
  have solicits := solicitsLeft_same (t := t) keeps
  have routers := rsBurst_same keeps
  have requests := requestsLeft_same (t := t) keeps
  exact ⟨by unfold framesAt; omega, keeps.now⟩

/-! ## ARP -/

private theorem countP_forall₂ {α : Type} {R : α → α → Prop} {p : α → Bool}
    (back : ∀ {x y}, R x y → p y = true → p x = true) {xs ys : List α} (all : List.Forall₂ R xs ys) :
    ys.countP p ≤ xs.countP p := by
  induction all with
  | nil => exact Nat.le_refl _
  | cons first _ ih =>
    have := back first
    grind

private theorem spaced_later {row : Neighbour} (spaced : Spaced row now) (le : now.val ≤ t.val) : Spaced row t := by
  grind [LinkLearn.Spaced]

/-- A failed lookup leaves a free place, and its request was a second old. -/
private theorem fail_due_arp_frames (clock : now.val ≤ t.val) (run : Link.fail_due_arp lm.mem s now = ok s') :
    FramesLe t s s' := by
  obtain ⟨frame, ended⟩ := fail_due_arp_table run
  refine frames_requests (by rw [frame]; frame_same) (countP_forall₂ (fun {row new} change may => ?_) ended)
  rcases change with rfl | ⟨_, spaced, _⟩
  · exact may
  · exact arpMayAsk_iff.mpr (.inr (spaced_later spaced clock))

/-- The row of a lookup may ask no sooner than the row it is written over. -/
private theorem resolve4_frames {address : U32} (run : Link.resolve4 lm.mem s t address = ok s') : FramesLe t s s' := by
  rcases resolve4_table run with rfl | ⟨s1, due, frame, table⟩
  · exact .refl t _
  · have h1 : FramesLe t s s1 := by
      cases due with
      | skip => exact .refl t s
      | fail _ r => exact fail_due_arp_frames (Nat.le_refl _) r
    refine h1.trans (frames_requests (by rw [frame]; frame_same) ?_)
    unfold requestsLeft
    rcases table with same | ⟨i, row, new, read, write, waits, asked⟩
    · rw [same]
    · rw [write]
      refine countP_set_le read fun may => arpMayAsk_iff.mpr ?_
      rcases arpMayAsk_iff.mp may with empty | spaced
      · simp [LinkLearn.Waiting, empty] at waits
      rcases asked with kept | (unused | late) | late
      · exact .inr (by unfold LinkLearn.Spaced at spaced ⊢; rwa [kept] at spaced)
      · exact .inl unused
      · exact .inr late.1
      · exact .inr late

/-- `request_header` ends the lookups that failed, and sets when it looks again. -/
private theorem request_header_frames {header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (run : Link.request_header lm.mem s = ok (header, s')) : FramesLe s.now s s' := by
  cases (request_header_effect lm.mem _ _ _).mp run with
  | early _ => exact .refl _ s
  | scanned _ fail scan =>
    exact (fail_due_arp_frames (Nat.le_refl _) fail).trans
      (frames_kept (changed := [.arpDue]) (by rw [scan.frame]; frame_same))

/-! ## The sending side -/

/-- The steps of the sending side that write no frame. -/
theorem quiet_frames (step : QuietStep s s') (writes : ∀ {out out' : Slice U8} {sent : Bool},
      discovery.Link.write_nd_ready lm.mem s s.now out = ok (sent, s', out') → FramesLe s.now s s') : FramesLe s.now s s' := by
  cases step with
  | due => exact frames_kept (changed := [.due]) (by frame_same)
  | timers run => exact timers_frames run
  | prune run => exact prune_owed_frames run
  | sending6 run => exact sending6_frames run
  | resolve6 run => exact resolve6_frames run
  | writeNd run => exact writes run
  | popOwed run => exact ⟨(pop_owed_frames run).1.le, (pop_owed_frames (t := s.now) run).2⟩
  | dadRefused run => exact dad_refused_frames run

/-- Every step of the sending side, given that a frame written takes one away. -/
theorem send_frames (step : SendStep s s') (writes : ∀ {out out' : Slice U8} {sent : Bool},
      discovery.Link.write_nd_ready lm.mem s s.now out = ok (sent, s', out') → FramesLe s.now s s')
    (asks : ∀ {out out' : Slice U8}, Link.write_request lm.mem s out = ok (true, s', out') → FramesLe s.now s s') :
    FramesLe s.now s s' := by
  cases step with
  | quiet step => exact quiet_frames step writes
  | resolve4 run => exact resolve4_frames run
  | requestHeader run => exact request_header_frames run
  | writeRequest run => exact asks run
  | failDueArp clock _ run => exact fail_due_arp_frames clock run

end LinkLayerTop
