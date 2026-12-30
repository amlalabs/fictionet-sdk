import LinkLayer.Step.Driven.Notices.Apply6
import LinkLayer.Effect.Discovery.ClaimOf

/-! # A new lookup in another entry's place leaves no more notices

It counts no more than what it takes the place of, with the notice of the lookup given up there: only a
listed router's lookup takes the place of another lookup, and it counts nothing itself. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore LinkLayerResCap LinkLayerReady LinkEffect

set_option autoImplicit false

namespace LinkDriven

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `row` is a lookup under way. -/
def LooksUp (row : nd.Neighbour6) : Prop := row.entry.reach = .Incomplete ∧ row.failed = false

attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer in
instance (row : nd.Neighbour6) : Decidable (LooksUp row) := inferInstanceAs (Decidable (_ ∧ _))

/-- Giving up a place queues a notice when its lookup is still under way. -/
theorem give_up_told {s s1 : lm.State} {row : nd.Neighbour6} {given : Bool}
    (giveUp : discovery.Link.give_up_place lm.mem s row = ok (given, s1)) :
    LinkRecord.Keeps [.owedUp, .owedUpLen] s s1 ∧ Told s s1 (if given ∧ LooksUp row then 1 else 0) := by
  cases (give_up_place_effect lm.mem s row given s1).mp giveUp with
  | resolving waits live capacity queue =>
    refine ⟨queue_up_keeps_parts lm.mem queue, ?_⟩
    have told := queue_up_told queue (LinkLayerArp.up_capacity_places capacity)
    simpa only [show LooksUp row from ⟨waits, live⟩, and_true] using told
  | idle not =>
    refine ⟨.refl _ _, .refl _ _, id, fun _ => Nat.le_add_right _ _⟩

/-- Ending an unsendable lookup queues a notice when its lookup is still under way. -/
theorem no_source_told {s s1 : lm.State} {row : nd.Neighbour6} {given : Bool}
    (giveUp : discovery.Link.no_source_place lm.mem s row = ok (given, s1)) :
    LinkRecord.Keeps [.owedUp, .owedUpLen] s s1 ∧ Told s s1 (if given ∧ LooksUp row then 1 else 0) := by
  cases (no_source_place_effect lm.mem s row given s1).mp giveUp with
  | resolving waits live capacity queue =>
    refine ⟨queue_up_keeps_parts lm.mem queue, ?_⟩
    have told := queue_up_told queue (LinkLayerArp.up_capacity_places capacity)
    simpa only [show LooksUp row from ⟨waits, live⟩, and_true] using told
  | idle not =>
    refine ⟨.refl _ _, .refl _ _, id, fun _ => Nat.le_add_right _ _⟩

theorem note_ns_evicted_kept {a b : lm.State} {row : nd.Neighbour6}
    (run : discovery.Link.note_ns_evicted lm.mem a row = ok b) :
    LinkRecord.Keeps [.ndNsUnheld] a b ∧ CountKept a b := by
  rw [note_ns_evicted_spec, ok.injEq] at run
  subst run
  exact ⟨by frame_same, .unread (by frame_same) (·.unread)⟩

/-- The entry a new lookup takes the place of, by the claim of the lookup's address. -/
theorem taken_covers {s : lm.State} {address : U128} {claim : nd.Claim} {solicit : nd.Solicit}
    {before new : nd.Neighbour6} (claimed : ClaimOfRun lm.mem s address solicit claim) (asks : solicit ≠ .Nothing)
    (named : new.address = address) (looks : new.entry.reach = .Incomplete) (live : before.failed = false)
    (unlisted : ¬ Listed s.nd before.address)
    (may : mayTake claim (placeRankValue before) = true) :
    takenLeft s.nd new + (if LooksUp before then 1 else 0) ≤ takenLeft s.nd before := by
  unfold takenLeft
  rw [ite_eq_left looks, ite_eq_right unlisted]
  cases claimed with
  | router listed =>
    rw [is_router_spec, ok.injEq, decide_eq_true_eq] at listed
    rw [ite_eq_left (show Listed s.nd new.address by rw [named]; exact listed)]
    split_ifs <;> omega
  | peer _ idle => exact absurd idle asks
  | send =>
    have waits : before.entry.reach ≠ .Incomplete := fun waits => by
      simp [placeRankValue, mayTake, live, waits] at may
    rw [ite_eq_right waits, ite_eq_right (show ¬ LooksUp before from fun looks => waits looks.1)]
    split_ifs <;> omega

/-- A new lookup in the place `slot` counts for its own entry, no longer for the old one, with the notice of the
lookup given up there. -/
theorem fresh_due {s s2 s' : lm.State} {address : U128} {en : nd.Entry} {actions : nd.Actions}
    {slot : Usize} {sl : Slice nd.Neighbour6} {before : nd.Neighbour6} {same : Bool} {since deadline : U64} {sent : U8} {spaced : When}
    (place : Apply6Place lm.mem s s.now address en actions .No true slot sl before s2 same since deadline sent
      spaced s')
    (ready : LinkReady s → LinkReady s') (absent : ∀ row ∈ s.nd.cache.val, row.address ≠ address) (held : address ≠ 0#u128)
    (looks : en.reach = .Incomplete) (free : before.address = 0#u128 ∨ ¬ Listed s.nd before.address ∨ before.failed = true)
    (source : noSource s.nd = false) (counted : CacheCounted s) :
    s'.now = s.now ∧ CacheCounted s' ∧ ∃ new : nd.Neighbour6, new.address = address ∧ new.entry = en ∧
      noticesDue s' + placeLeft s.nd s.now before ≤
        noticesDue s + takenLeft s.nd new + (if before.address ≠ 0#u128 ∧ LooksUp before then 1 else 0) := by
  have told : s2.nd.cache = s.nd.cache ∧ s2.nd.routers = s.nd.routers ∧
      Told s s2 (if before.address ≠ 0#u128 ∧ LooksUp before then 1 else 0) := by
    cases place.evict with
    | keep empty =>
      exact ⟨rfl, rfl, .refl _ _, id, fun _ => Nat.le_add_right _ _⟩
    | note _ lives giveUp note =>
      obtain ⟨kept, gave⟩ := give_up_told giveUp
      obtain ⟨spaced, noted⟩ := note_ns_evicted_kept note
      refine ⟨spaced.nd_cache.trans kept.nd_cache, spaced.nd_routers.trans kept.nd_routers,
        (gave.kept.trans spaced).mono, noted.counted ∘ gave.counted, fun counted => ?_⟩
      have first := gave.due counted
      have second := noted.due (gave.counted counted)
      simp only [true_and, lives, ne_eq, not_false_eq_true] at first ⊢
      omega
  obtain ⟨cache, routers, told⟩ := told
  obtain ⟨new, w, named, entry, live, restarted⟩ := placed place cache (by simp [apply6Restamp, apply6Moved])
  have distinct : CacheNodup s' :=
    cacheNodup_set_fresh counted.distinct (w.write.trans (by rw [cache])) fun _ _ _ row read =>
      named ▸ absent row (List.mem_of_getElem? read)
  have after : CacheCounted s' := (told.counted counted).written w (ready counted.ready) distinct
    fun _ failed => by rw [live] at failed; cases failed
  have now := w.kept.now.trans told.kept.now
  refine ⟨now, after, new, named, entry, ?_⟩
  have due := w.due_same_router (told.counted counted).distinct distinct fun router listed =>
    iff_of_false (fun is => free.elim is.1.1 fun free => free.resolve_right (by simp [is.1.2.1])
      (by unfold Listed at listed ⊢; rw [routers] at listed; rw [is.2]; exact listed)) fun is => is.1.2.2 (entry ▸ looks)
  have src2 : noSource s2.nd = noSource s.nd := by
    unfold noSource; rw [told.kept.nd_own, told.kept.nd_own_len]
  have src' : noSource s'.nd = false := by
    unfold noSource; rw [w.kept.nd_own, w.kept.nd_own_len]; exact src2.trans source
  have gave := told.due counted
  rw [placeLeft_restarted after (by rw [named]; exact held) live (restarted.trans now.symm) (.inr src'),
    takenLeft_congr (a := s.nd) (w.kept.nd_routers.trans routers) rfl .rfl,
    placeLeft_congr routers told.kept.nd_retrans_ms told.kept.nd_reachable_ms src2, told.kept.now] at due
  omega

/-- A new lookup in the place the search for `claim` found. -/
theorem fresh_kept {s s2 s' : lm.State} {address : U128} {en : nd.Entry} {actions : nd.Actions}
    {claim : nd.Claim} {slot : Usize} {sl : Slice nd.Neighbour6} {before : nd.Neighbour6} {same : Bool}
    {since deadline : U64} {sent : U8} {spaced : When}
    (claimed : discovery.Link.claim_of lm.mem s address actions.solicit = ok claim)
    (victim : nd.Nd.victim lm.mem s.nd claim = ok slot)
    (place : Apply6Place lm.mem s s.now address en actions .No true slot sl before s2 same since deadline sent
      spaced s')
    (ready : LinkReady s → LinkReady s') (absent : ∀ row ∈ s.nd.cache.val, row.address ≠ address) (held : address ≠ 0#u128)
    (asks : actions.solicit ≠ .Nothing) (looks : en.reach = .Incomplete) (source : noSource s.nd = false) : CountKept s s' := by
  obtain ⟨found, post⟩ := victim_spec s.nd claim
  obtain rfl := Library.ok_inj (post.run.symm.trans victim)
  obtain rfl := Library.ok_inj ((mem_cache_ref _).symm.trans place.slice)
  obtain ⟨inside, read⟩ := cache_index_bounds _ _ _ place.row
  obtain ⟨row, read', free⟩ := post.found (by simpa using inside)
  obtain rfl := Option.some.inj (read'.symm.trans read)
  rw [is_router_spec, ok.injEq, decide_eq_false_iff_not] at free
  have steps := fresh_due place ready absent held looks (free.imp_right (·.1)) source
  refine ⟨fun counted => (steps counted).1, fun counted => (steps counted).2.1, fun counted => ?_⟩
  obtain ⟨-, -, new, named, entry, due⟩ := steps counted
  by_cases idle : row.address = 0#u128 ∨ row.failed = true
  · rw [placeLeft_empty idle,
      ite_eq_right (by rintro ⟨lives, _, live⟩; exact idle.elim lives (by simp [live]))] at due
    have := takenLeft_le s.nd new
    omega
  · obtain ⟨lives, live⟩ := not_or.mp idle
    obtain ⟨unlisted, may⟩ := free.resolve_left lives
    have covers := taken_covers ((claim_of_effect lm.mem _ _ _ _).mp claimed) asks named (by rw [entry]; exact looks)
      (Bool.eq_false_iff.mpr live) (unlisted.resolve_right live) may
    have least := takenLeft_le_placeLeft (n := s.nd) (now := s.now) idle
    simp only [ne_eq, lives, not_false_eq_true, true_and] at due
    omega

end LinkDriven
