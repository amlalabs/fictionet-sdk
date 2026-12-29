import LinkLayer.Inv.State.NewTick.Step
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Broadcasts.Loop
import LinkLayer.Lemmas.Broadcasts.Rows

/-! # A new list of IPv4 broadcasts, on any link

What `Link::set_ipv4_broadcasts` does, whether calls lead to the link or not. A row whose address became
a broadcast is emptied, unless its last ARP request is less than a second old at the link's clock
(RFC 1122 section 2.3.2.1): then it stays until the second is over, out of date. A failure of
such an address is forgotten at once. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkEffect

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {s s' : lm.State} {broadcasts : Slice U32}

/-- **The rows.** `row` is what the table held at `place` before the call and `new` what it holds after.
The failure a place remembers goes when its address became a broadcast, and stays else. -/
theorem set_ipv4_broadcasts_row (ran : Link.set_ipv4_broadcasts lm.mem s broadcasts = ok s')
    (place : Nat) (row new : Neighbour) (old : s.neighbours.val[place]? = some row)
    (now_ : s'.neighbours.val[place]? = some new) :
    (place < s.neighbours_used.val →
      (Link.broadcast_hop4 lm.mem s' row.failed.address = ok true ∧ new.failed = NO_NEIGHBOUR.failed ∨
        Link.broadcast_hop4 lm.mem s' row.failed.address ≠ ok true ∧ new.failed = row.failed) ∧
      (Link.broadcast_hop4 lm.mem s' row.address ≠ ok true ∧ new = { row with failed := new.failed } ∨
        Link.broadcast_hop4 lm.mem s' row.address = ok true ∧
          (∀ asked : U64, row.asked = .At asked → asked.val + 1000 ≤ s.now.val) ∧
          new = emptiedRow { row with failed := new.failed } ∨
        Link.broadcast_hop4 lm.mem s' row.address = ok true ∧
          (∃ asked : U64, row.asked = .At asked ∧ s.now.val < asked.val + 1000) ∧
          new = { row with kept := .Resolved, «until» := s.now, want := .No, failed := new.failed })) ∧
    (¬ place < s.neighbours_used.val → new = row) := by
  classical
  obtain ⟨w, steps⟩ := (set_ipv4_broadcasts_effect lm.mem s broadcasts s').mp ran
  obtain ⟨list, count, rows⟩ := LinkLayerBroadcasts.loop_rows steps.loopRun
  have trimmed := (trim_neighbours_effect lm.mem w.afterLoop w.afterTrim).mp steps.trimCall
  have out := steps.outEq
  generalize w.afterTrim = afterTrim at trimmed out
  cases trimmed
  have test : ∀ address, Link.broadcast_hop4 lm.mem s' address = Link.broadcast_hop4 lm.mem
      { s with ipv4_broadcasts := w.placesBack w.places1, broadcasts_len := w.broadcastsLen } address := by
    intro address
    rw [out]
    unfold Link.broadcast_hop4 Link.broadcast4
    dsimp only
    rw [list, count]
  have is : new = LinkLayerBroadcasts.left
      { s with ipv4_broadcasts := w.placesBack w.places1, broadcasts_len := w.broadcastsLen } 0 place row := by
    refine Option.some.inj (now_.symm.trans ?_)
    rw [out]
    exact rows place row old
  simp only [test]
  refine ⟨fun used => ?_, fun past => ?_⟩
  · rw [LinkLayerBroadcasts.left, ite_eq_left ⟨Nat.zero_le _, used⟩] at is
    subst is
    exact ⟨LinkLayerBroadcasts.visited_failed _ row, LinkLayerBroadcasts.visited_cases _ row⟩
  · rw [is, LinkLayerBroadcasts.left, ite_eq_right fun h => past h.2]

/-- **The hint.** A hint still live after the call is the hint of before, and the row it names is as
it was, but for the failure it remembers: the call takes the hint of a row whose address it strikes. -/
theorem set_ipv4_broadcasts_hint (ran : Link.set_ipv4_broadcasts lm.mem s broadcasts = ok s')
    (live : s'.neighbour_hint.«until» ≠ 0#u64) :
    s'.neighbour_hint = s.neighbour_hint ∧
      ∀ row, s.neighbours.val[s.neighbour_hint.at.val]? = some row →
        ∃ new, s'.neighbours.val[s.neighbour_hint.at.val]? = some new ∧ new = { row with failed := new.failed } := by
  obtain ⟨w, run⟩ := (set_ipv4_broadcasts_effect lm.mem s broadcasts s').mp ran
  have trimmed := (trim_neighbours_effect lm.mem w.afterLoop w.afterTrim).mp run.trimCall
  have out := run.outEq
  generalize w.afterTrim = afterTrim at trimmed out
  cases trimmed
  subst out
  have kept := LinkLayerBroadcasts.loop_hint run.loopRun live
  exact kept

/-- **The places.** The table has as many rows as before. -/
theorem set_ipv4_broadcasts_places (ran : Link.set_ipv4_broadcasts lm.mem s broadcasts = ok s') :
    s'.neighbours.val.length = s.neighbours.val.length := by
  obtain ⟨w, run⟩ := (set_ipv4_broadcasts_effect lm.mem s broadcasts s').mp ran
  have trimmed := (trim_neighbours_effect lm.mem w.afterLoop w.afterTrim).mp run.trimCall
  have out := run.outEq
  generalize w.afterTrim = afterTrim at trimmed out
  cases trimmed
  rw [out]
  exact (LinkLayerBroadcasts.loop_places run.loopRun :)

/-- **The list.** The first broadcasts are taken, as many as there is room for. The places past them
hold what they held. -/
theorem set_ipv4_broadcasts_list (ran : Link.set_ipv4_broadcasts lm.mem s broadcasts = ok s') :
    s'.broadcasts_len.val = min broadcasts.val.length (min s.broadcasts_capacity.val 4) ∧
    (∀ place < s'.broadcasts_len.val, s'.ipv4_broadcasts.val[place]? = broadcasts.val[place]?) ∧
    (∀ place, s'.broadcasts_len.val ≤ place → s'.ipv4_broadcasts.val[place]? = s.ipv4_broadcasts.val[place]?) := by
  obtain ⟨w, run⟩ := (set_ipv4_broadcasts_effect lm.mem s broadcasts s').mp ran
  obtain ⟨places, count, copy, length, taken, _, fresh, rest⟩ :=
    set_ipv4_broadcasts_loop0_spec s.broadcasts_capacity broadcasts w.places 0#usize
  have copied := run.copyRun.symm.trans copy
  rw [ok.injEq, Prod.mk.injEq] at copied
  obtain ⟨rfl, rfl⟩ := copied
  have asMut : ok (s.ipv4_broadcasts.to_slice, arrayMutBack s.ipv4_broadcasts) = ok (w.places, w.placesBack) :=
    run.bcastMut
  rw [ok.injEq, Prod.mk.injEq] at asMut
  have before : w.places.val = s.ipv4_broadcasts.val := by rw [← asMut.1, Array.val_to_slice]
  have four : w.places.val.length = 4 := by rw [before, s.ipv4_broadcasts.property]; rfl
  have written : (w.placesBack w.places1).val = w.places1.val := by
    rw [← asMut.2]
    exact arrayMutBack_val _ _ (by rw [length, four]; rfl)
  have trimmed := (trim_neighbours_effect lm.mem w.afterLoop w.afterTrim).mp run.trimCall
  have out := run.outEq
  generalize w.afterTrim = afterTrim at trimmed out
  cases trimmed
  rw [LinkLayerBroadcasts.loop_frame run.loopRun] at out
  have list : s'.ipv4_broadcasts.val = w.places1.val := by rw [out]; exact written
  have size : s'.broadcasts_len = w.broadcastsLen := by rw [out]
  rw [list, size, ← before]
  rw [four] at taken
  exact ⟨by simpa using taken, fun place inside => fresh place (Nat.zero_le _) inside, rest⟩

/-- **The rest of the link** stays as it was. -/
theorem set_ipv4_broadcasts_frame (ran : Link.set_ipv4_broadcasts lm.mem s broadcasts = ok s') :
    s' = { s with
      ipv4_broadcasts := s'.ipv4_broadcasts
      broadcasts_len := s'.broadcasts_len
      neighbours := s'.neighbours
      neighbours_used := s'.neighbours_used
      neighbour_hint := s'.neighbour_hint
      arp_due := s'.arp_due } := by
  obtain ⟨w, run⟩ := (set_ipv4_broadcasts_effect lm.mem s broadcasts s').mp ran
  have trimmed := (trim_neighbours_effect lm.mem w.afterLoop w.afterTrim).mp run.trimCall
  have out := run.outEq
  generalize w.afterTrim = afterTrim at trimmed out
  cases trimmed
  rw [LinkLayerBroadcasts.loop_frame run.loopRun] at out
  rw [out]

/-- **The used rows.** The empty rows that remember no failure are cut at the end of the table, and no others. -/
theorem set_ipv4_broadcasts_used (ran : Link.set_ipv4_broadcasts lm.mem s broadcasts = ok s') :
    s'.neighbours_used.val ≤ s.neighbours_used.val ∧
    (∀ (place : Nat) (row : Neighbour), s'.neighbours_used.val ≤ place → place < s.neighbours_used.val →
      s'.neighbours.val[place]? = some row → row.kept = .Empty ∧ row.failed.«until» = 0#u64) ∧
    (∀ (place : Nat) (row : Neighbour), s'.neighbours_used.val = place + 1 →
      s'.neighbours.val[place]? = some row → row.kept ≠ .Empty ∨ row.failed.«until» ≠ 0#u64) := by
  obtain ⟨w, run⟩ := (set_ipv4_broadcasts_effect lm.mem s broadcasts s').mp ran
  have used : w.afterLoop.neighbours_used = s.neighbours_used :=
    congrArg (·.neighbours_used) (LinkLayerBroadcasts.loop_frame run.loopRun)
  have trimmed := (trim_neighbours_effect lm.mem w.afterLoop w.afterTrim).mp run.trimCall
  have out := run.outEq
  generalize w.afterTrim = afterTrim at trimmed out
  cases trimmed with
  | ok asRef loop =>
    subst out
    rw [mem_nb_ref, ok.injEq] at asRef
    subst asRef
    rw [used] at loop
    simpa only [nb_slice_val] using LinkLayerBroadcasts.trim_loop loop

/-- **The call returns.** -/
theorem set_ipv4_broadcasts_returns (s : lm.State) (broadcasts : Slice U32) (small : s.neighbours_used.val ≤ s.neighbours.val.length) :
    ∃ s', Link.set_ipv4_broadcasts lm.mem s broadcasts = ok s' := by
  obtain ⟨places, count, copy, _, _, _, _, _⟩ :=
    set_ipv4_broadcasts_loop0_spec s.broadcasts_capacity broadcasts s.ipv4_broadcasts.to_slice 0#usize
  obtain ⟨afterLoop, loop⟩ := LinkLayerBroadcasts.loop_returns s.neighbours.val.length
    { s with ipv4_broadcasts := arrayMutBack s.ipv4_broadcasts places, broadcasts_len := count } 0#usize small
    (Nat.le_trans (Nat.sub_le _ _) small)
  have used : afterLoop.neighbours_used.val ≤ afterLoop.neighbours.val.length := by
    rw [LinkLayerBroadcasts.loop_places loop, LinkLayerBroadcasts.loop_frame loop]; exact small
  obtain ⟨final, trim⟩ := LinkLayerBroadcasts.trim_returns afterLoop.neighbours.to_slice
    _ afterLoop.neighbours_used (by rw [nb_slice_val]; exact used) (Nat.le_refl _)
  obtain ⟨due, rearm, _⟩ := LinkLayerArp.rearm_arp_spec { afterLoop with neighbours_used := final }
  exact ⟨_, set_ipv4_broadcasts_of_run lm.mem s broadcasts _
    (w :=
      { places := s.ipv4_broadcasts.to_slice
        placesBack := arrayMutBack s.ipv4_broadcasts
        places1 := places
        broadcastsLen := count
        afterLoop := afterLoop
        afterTrim := { afterLoop with neighbours_used := final }
        arpDue := due })
    ⟨rfl, copy, loop, (trim_neighbours_effect lm.mem afterLoop _).mpr (.ok (mem_nb_ref _) trim), rearm, rfl⟩⟩

/-- The literal broadcast write keeps the request time of each retained address. -/
theorem set_ipv4_broadcasts_keeps_requests {q : _root_.Link.Calls.State}
    (ran : Link.set_ipv4_broadcasts lm.mem s broadcasts = ok s')
    (recorded : ArpRequestsRecorded s q) : ArpRequestsRecorded s' q := by
  intro row member time asked
  obtain ⟨i, within, rfl⟩ := List.getElem_of_mem member
  have prior : i < s.neighbours.val.length := set_ipv4_broadcasts_places ran ▸ within
  obtain ⟨cleared, retained⟩ := set_ipv4_broadcasts_row ran i _ _
    (List.getElem?_eq_getElem prior) (List.getElem?_eq_getElem within)
  by_cases used : i < s.neighbours_used.val
  · rcases (cleared used).2 with ⟨_, kept⟩ | ⟨_, _, empty⟩ | ⟨_, _, recent⟩
    · rw [kept] at asked ⊢
      exact recorded _ (List.getElem_mem prior) time asked
    · rw [empty] at asked
      cases asked
    · rw [recent] at asked ⊢
      exact recorded _ (List.getElem_mem prior) time asked
  · rw [retained used] at asked ⊢
    exact recorded _ (List.getElem_mem prior) time asked

end LinkLayerTop
