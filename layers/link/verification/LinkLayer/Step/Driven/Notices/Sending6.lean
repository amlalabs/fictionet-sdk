import LinkLayer.Step.Driven.Notices.Timers
import LinkLayer.Effect.Discovery.Sending6

/-! # Looking up and using an IPv6 next hop leaves no more notices -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore LinkLayerResCap LinkLayerReady LinkEffect

set_option autoImplicit false

namespace LinkDriven

theorem Told.none {a b : ArrayLink} (told : Told a b 0) : CountKept a b := ⟨fun _ => told.kept.now, told.counted, told.due⟩

/-- `apply6` for a lookup of an address without an entry: it takes a place, or changes nothing. -/
theorem lookup_steps {s s' : ArrayLink} {address : U128} {listed : Bool} (absent : nd.Nd.place Mem s.nd address = ok 8#usize)
    (run : discovery.Link.apply6 Mem s s.now address (some (lookupEntry listed)) lookupActions .No = ok s') :
    Apply6Rest Mem s s.now address lookupActions .No 8#usize 8#usize (some (lookupEntry listed)) s' := by
  have acts : lookupActions.routers = .Keep ∧ lookupActions.queued ≠ .Unreachable := by
    simp [lookupActions, no_actions_eq]
  cases (apply6_effect Mem _ _ _ _ _ _ _).mp run with
  | unreachable _ givenUp => exact absurd givenUp acts.2
  | kept settle rest =>
    obtain ⟨routers, _, place, size⟩ := settle
    cases routers with
    | remove removed => rw [acts.1] at removed; cases removed
    | keep =>
      obtain rfl := Library.ok_inj (absent.symm.trans place)
      obtain rfl := Library.ok_inj ((cache_len_eq _).symm.trans size)
      exact rest

theorem absent_of_place {n : ArrayNd} {address : U128} (held : address ≠ 0#u128)
    (place : nd.Nd.place Mem n address = ok 8#usize) : ∀ row ∈ n.cache.val, row.address ≠ address := by
  intro row member
  obtain ⟨i, post⟩ := place_spec n address
  obtain rfl := Library.ok_inj (place.symm.trans post.run)
  obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
  exact post.no_dup held j (by simpa using inside) _ (List.getElem?_eq_getElem inside)

/-- A lookup starts for an address without an entry. -/
theorem lookup_kept {s s' : ArrayLink} {address : U128} (held : address ≠ 0#u128)
    (absent : nd.Nd.place Mem s.nd address = ok 8#usize) (look : Lookup6 s s.now address s') : CountKept s s' := by
  cases look with
  | active | full => exact .refl s
  | starts run =>
    have ready := (LinkLayerArp.apply6_step_kept run).ready
    cases lookup_steps absent run with
    | full | exhaustedFresh => exact .refl _
    | exhaustedUpdate found | update found => exact absurd rfl found
    | evictRefused _ _ _ _ _ _ _ _ _ giveUp =>
      have told := (give_up_told giveUp).2
      rw [ite_eq_right (by simp)] at told
      exact told.none
    | fresh _ claimed victim _ new =>
      exact fresh_kept claimed victim new ready (absent_of_place held absent) held (by simp [lookupActions]) rfl

/-- The place of a STALE entry is emptied, and the address looked up anew: the lookup finds that place, or another
empty one. -/
theorem lookup_anew_kept {s s1 s2 s' : ArrayLink} {address : U128} {at_ : Usize} {row : nd.Neighbour6}
    (held : address ≠ 0#u128) (serial : s.resolution_serial ≠ core.num.U64.MAX)
    (place : nd.Nd.place Mem s.nd address = ok at_) (read : s.nd.cache.val[at_.val]? = some row)
    (state : row.entry.reach = .Stale) (note : discovery.Link.note_ns_evicted Mem s row.ns_spaced_from = ok s1)
    (write : s2.nd.cache.val = s1.nd.cache.val.set at_.val nd.NO_NEIGHBOUR6) (kept : LinkRecord.Keeps [.ndCache] s1 s2)
    (look : Lookup6 s2 s.now address s') : CountKept s s' := by
  obtain ⟨spaced, _⟩ := note_ns_evicted_kept note
  have both := spaced.trans kept
  have w : RowWritten s s2 at_.val row nd.NO_NEIGHBOUR6 := ⟨read, by rw [write, spaced.nd_cache], both.mono⟩
  have empty : nd.NO_NEIGHBOUR6.address = 0#u128 := by rw [no_neighbour6_eq]
  have inside : at_.val < 8 := by simpa using (List.getElem?_eq_some_iff.mp read).1
  have here : row.address = address := by
    obtain ⟨i, post⟩ := place_spec s.nd address
    obtain rfl := Library.ok_inj (post.run.symm.trans place)
    obtain ⟨_, row', read', here⟩ := post.found inside
    exact Option.some.inj (read'.symm.trans read) ▸ here
  refine .of fun counted => ?_
  have distinct : CacheNodup s2 := cacheNodup_set_zero counted.distinct w.write
  have after : CacheCounted s2 := counted.written w
    ((LinkLayerArp.StepKept.of_cache kept).ready ((LinkLayerArp.note_ns_evicted_step_kept note).ready counted.ready))
    distinct fun held => absurd empty held
  -- The empty place counts two; a listed router's entry counted one, and the router may be reported.
  have emptied : noticesDue s2 ≤ noticesDue s + if Listed s2.nd address then 2 else 0 := by
    have least := takenLeft_le_placeLeft (n := s.nd) (now := s.now) (row := row) (by
      rintro (none_ | failed)
      · exact held (here.symm.trans none_)
      · simpa [state] using counted.failed row (List.mem_of_getElem? read) (here ▸ held) failed)
    have listed : Listed s2.nd address ↔ Listed s.nd address := by unfold Listed; rw [both.nd_routers]
    unfold takenLeft at least
    rw [ite_eq_right (by simp [state]), here] at least
    simp only [listed]
    by_cases known : Listed s.nd address
    · have due := w.due
      rw [placeLeft_empty (.inl empty)] at due
      rw [ite_eq_left known] at least ⊢
      omega
    · have due := w.due_same_router counted.distinct distinct fun router is =>
        iff_of_false (fun same => known (here ▸ same.2 ▸ is)) fun same => same.1.1 empty
      rw [placeLeft_empty (.inl empty)] at due
      rw [ite_eq_right known] at least ⊢
      omega
  have spare : nd.NO_NEIGHBOUR6 ∈ s2.nd.cache.val := by rw [w.write]; exact List.mem_set (by simpa using inside) _
  have vacant {claim : nd.Claim} {slot : Usize} (victim : nd.Nd.victim Mem s2.nd claim = ok slot) :
      ∃ found, s2.nd.cache.val[slot.val]? = some found ∧ found.address = 0#u128 := by
    obtain ⟨i, post⟩ := victim_spec s2.nd claim
    obtain rfl := Library.ok_inj (post.run.symm.trans victim)
    obtain ⟨found, read, _⟩ := post.found (Nat.lt_of_le_of_ne post.idx_le fun full => (post.full full _ spare).1 empty)
    exact ⟨found, read, post.empty ⟨_, spare, empty⟩ found read⟩
  have finds {claim : nd.Claim} (victim : nd.Nd.victim Mem s2.nd claim = ok 8#usize) : False := by
    obtain ⟨_, read, _⟩ := vacant victim
    simpa using (List.getElem?_eq_some_iff.mp read).1
  have absent : ∀ other ∈ s2.nd.cache.val, other.address ≠ address := by
    intro other member same
    obtain ⟨j, inJ, rfl⟩ := List.getElem_of_mem member
    by_cases slot : j = at_.val
    · subst slot
      simp only [w.write, List.getElem_set_self] at same
      exact held (same.symm.trans empty)
    · simp only [w.write, List.getElem_set_ne (Ne.symm slot)] at same
      exact counted.distinct j at_.val (by simpa using inJ) inside slot _ row
        (List.getElem?_eq_getElem (by simpa using inJ)) read (same ▸ held) (here ▸ held) (same.trans here.symm)
  have missing : nd.Nd.place Mem s2.nd address = ok 8#usize := by
    obtain ⟨i, post⟩ := place_spec s2.nd address
    rw [post.run]
    refine congrArg ok (UScalar.eq_of_val_eq (Nat.le_antisymm post.idx_le (Nat.le_of_not_lt fun small => ?_)))
    obtain ⟨_, other, read, same⟩ := post.found small
    exact absent other (List.mem_of_getElem? read) same
  cases look with
  | active unlisted =>
    rw [is_router_spec, ok.injEq, decide_eq_false_iff_not] at unlisted
    refine ⟨fun _ => both.now, fun _ => after, fun _ => ?_⟩
    rwa [ite_eq_right (show ¬ Listed s2.nd address from unlisted)] at emptied
  | full victim => exact (finds victim).elim
  | starts run =>
    rw [← both.now] at run
    have ready := (LinkLayerArp.apply6_step_kept run).ready
    cases lookup_steps missing run with
    | full _ _ victim => exact (finds victim).elim
    | exhaustedFresh _ _ _ _ _ _ _ exhausted =>
      rw [(apply6Exhausted_eq_false _ _ _).mpr fun _ _ => (both .resolutionSerial (by decide)).symm ▸ serial] at exhausted
      cases exhausted
    | exhaustedUpdate found | update found => exact absurd rfl found
    | evictRefused _ _ victim _ slice index _ _ lives =>
      obtain rfl := Library.ok_inj slice
      obtain ⟨_, read, none_⟩ := vacant victim
      exact absurd (Option.some.inj (read.symm.trans (slice_index_ok_bounds _ _ _ index).2) ▸ none_) lives
    | fresh _ _ victim _ new =>
      have slice := new.slice
      obtain rfl := Library.ok_inj slice
      obtain ⟨_, read, none_⟩ := vacant victim
      obtain rfl := Option.some.inj (read.symm.trans (slice_index_ok_bounds _ _ _ new.row).2)
      obtain ⟨now, counted', row', named, entry, due⟩ := fresh_due new ready absent held rfl (.inl none_) after
      refine ⟨fun _ => now.trans both.now, fun _ => counted', fun _ => ?_⟩
      unfold takenLeft at due
      rw [placeLeft_empty (.inl none_), ite_eq_right (show ¬ (_ ≠ 0#u128 ∧ LooksUp _) from fun is => is.1 none_), named, entry,
        ite_eq_left (show (lookupEntry _).reach = .Incomplete from rfl)] at due
      split_ifs at due emptied <;> omega

theorem resolve6_kept {s s' : ArrayLink} {address : U128}
    (run : discovery.Link.resolve6 Mem s s.now address = ok s') : CountKept s s' := by
  rcases resolve6_steps run with rfl | ⟨timed, timers, look⟩
  · exact .refl _
  have first : CountKept s timed := by
    split at timers
    · exact timers_kept timers
    · obtain rfl := Library.ok_inj timers
      exact .refl _
  refine .of fun counted => first.trans ?_
  rw [← first.now counted] at look
  cases resolve6_now_steps look with
  | stays => exact .refl _
  | unheld held place missing look =>
    obtain ⟨i, post⟩ := place_spec timed.nd address
    obtain rfl := Library.ok_inj (post.run.symm.trans place)
    have full : i = 8#usize := UScalar.eq_of_val_eq (by have := post.idx_le; scalar_tac)
    exact lookup_kept held (full ▸ place) look
  | stale held serial place read state note write kept look =>
    exact lookup_anew_kept held serial place read state note write kept look

theorem sending6_kept {s s' : ArrayLink} {address destination : U128}
    (run : discovery.Link.sending6 Mem s s.now address destination = ok s') : CountKept s s' := by
  obtain ⟨s1, dest, steps⟩ := sending6_steps run
  have first : LinkRecord.Keeps [.ndDests, .ndDestNext] s s1 ∧ CountKept s s1 := by
    cases dest with
    | @remembered n set =>
      have frame := set_dest_frame Mem set
      have kept : LinkRecord.Keeps [.ndDests, .ndDestNext] s { s with nd := n } := by frame_same [frame]
      exact ⟨kept, .unread kept.mono (·.unread (by rw [frame]; rfl))⟩
    | passed => exact ⟨.refl _ _, .refl s⟩
  refine .of fun counted => first.2.trans ?_
  have counted := first.2.counted counted
  rw [← first.1.now] at steps
  cases steps with
  | unheld => exact .refl _
  | @held at_ _ _ s2 _ place read timer reread use =>
    obtain ⟨i, post⟩ := place_spec s1.nd address
    obtain rfl := Library.ok_inj (place.symm.trans post.run)
    obtain ⟨live, row, read', here⟩ := post.found (by simpa using (List.getElem?_eq_some_iff.mp read).1)
    obtain rfl := Option.some.inj (read'.symm.trans read)
    subst here
    obtain ⟨second, new, read2, named⟩ : CountKept s1 s2 ∧
        ∃ new, s2.nd.cache.val[at_.val]? = some new ∧ new.address = row.address := by
      cases timer with
      | reachable state idle run =>
        refine ⟨neighbour_timer_kept (want := .Nothing) read live ?_, neighbour_timer_named counted read live state run⟩
        rwa [← idle]
      | passed => exact ⟨.refl s1, row, read, rfl⟩
    obtain rfl := Option.some.inj (read2.symm.trans reread)
    refine second.trans ?_
    rw [← second.now counted, ← named] at use
    cases use with
    | passed => exact .refl _
    | stale state step run =>
      rw [LinkEffect.nud_step_send_stale _ state, ok.injEq, Prod.mk.injEq] at step
      obtain ⟨rfl, rfl⟩ := step
      refine apply6_held_kept reread (named ▸ live) ?_ run
      refine ⟨by rw [no_actions_eq], fun no => (nomatch no), ?_, ?_⟩
      · intro no; simp [no_actions_eq] at no
      · rintro _ ⟨⟩; exact ⟨by simp [state], .inl (by rw [state]; rfl)⟩

end LinkDriven
