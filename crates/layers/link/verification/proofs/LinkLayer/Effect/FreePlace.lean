import LinkLayer.Effect.Pending
import LinkLayer.Inv.State.Memory

/-! # `Link::free_place`, the one place proofs read it

The place a new neighbour takes in the ARP table: the first one never used, or the
first whose row may go (`free_arp_place_read`). It reads the ARP table alone
(`free_place_same`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

open LinkMarkFree (bind_congr')

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

private theorem first_free_loop_same {s t : Link M A N O N6 R6 D6 Ow OU} (rows : t.neighbours = s.neighbours)
    (now : U64) (count : Usize) : ∀ (n : Nat) (k : Usize), count.val - k.val ≤ n →
      Link.first_free_loop mem t now count k = Link.first_free_loop mem s now count k := by
  have free : ∀ k, Link.free mem t k now = Link.free mem s k now := fun k => by
    unfold Link.free Link.held
    rw [rows]
  intro n
  induction n with
  | zero =>
    intro k room
    have last : ¬ k < count := by scalar_tac
    rw [Link.first_free_loop.eq_1, Link.first_free_loop.eq_1, ite_eq_right last, ite_eq_right last]
  | succ n ih =>
    intro k room
    rw [Link.first_free_loop.eq_1, Link.first_free_loop.eq_1, free]
    by_cases more : k < count
    · rw [ite_eq_left more, ite_eq_left more]
      refine bind_congr' fun goes => ?_
      cases goes with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have inside : k.val < count.val := more
        have one : (1#usize).val = 1 := rfl
        obtain ⟨next, step, nextVal⟩ := Library.usize_add_ok k 1#usize (by scalar_tac)
        simp only [step, Std.bind_ok]
        exact ih next (by omega)
    · rw [ite_eq_right more, ite_eq_right more]

/-- It reads the ARP table alone. -/
theorem free_place_same {s t : Link M A N O N6 R6 D6 Ow OU} (rows : t.neighbours = s.neighbours) (now : U64) :
    Link.free_place mem t now = Link.free_place mem s now := by
  unfold Link.free_place Link.first_empty Link.first_free
  rw [rows, neighbours_len_same mem rows]
  refine bind_congr' fun empty => bind_congr' fun count => ?_
  split
  · rfl
  · exact bind_congr' fun count => first_free_loop_same mem rows now count _ 0#usize (le_refl _)

end LinkEffect

namespace LinkLayerState

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The native conditions for giving the place of `row` to another address: it is empty, or its link
address is out of date and no request for it went within the last second. -/
abbrev ArpSlotReusable (row : Neighbour) (now : U64) : Prop :=
  row.kept = .Empty ∨ row.kept = .Resolved ∧ row.until.val ≤ now.val ∧
    (match row.asked with
      | .Never => True
      | .At asked => asked.val + RETRY_MS.val ≤ now.val)

theorem ArpSlotReusable.not_pending {row : Neighbour} {now : U64} (reusable : ArpSlotReusable row now) :
    LinkEffect.isPending row.kept = false := by
  rcases reusable with empty | ⟨resolved, -⟩
  · rw [empty]; rfl
  · rw [resolved]; rfl

/-- A place with a lookup or a live link address cannot be reused. -/
theorem free_arp_neighbour_read (s : lm.State) (index : Usize) (now : U64) (row : Neighbour)
    (entry : s.neighbours.val[index.val]? = some row) :
    ∃ free, fictionet_layer_link.Link.free lm.mem s index now = ok free ∧
      (free = true ↔ ArpSlotReusable row now) := by
  obtain ⟨bound, rowValue⟩ := List.getElem?_eq_some_iff.mp entry
  have sliceBound : index.val < s.neighbours.to_slice.length := by
    simpa [Slice.length, nb_slice_val] using bound
  obtain ⟨item, read, itemValue⟩ :=
    LinkStationSend.ok_of_spec (Slice.index_usize_spec s.neighbours.to_slice index sliceBound)
  have suchRow : item = row := by
    exact (by simpa only [nb_slice_val] using itemValue : item = _).trans rowValue
  rw [suchRow] at read
  have within : ¬ (index ≥ Slice.len s.neighbours.to_slice) := by
    have length : (Slice.len s.neighbours.to_slice).val = s.neighbours.to_slice.length := rfl
    scalar_tac
  let isSpaced := match row.asked with
    | .Never => true
    | .At asked => decide (asked.val + RETRY_MS.val ≤ now.val)
  have elapsed : spaced row.asked now = ok isSpaced := by
    rw [LinkLayerArp.spaced_spec]
    cases asked : row.asked <;> simp [isSpaced, asked, LinkEffect.retry_ms_eq]
  have held : fictionet_layer_link.Link.held lm.mem s index now =
      ok (match row.kept with
        | .Resolved => decide (now.val < row.until.val)
        | _ => false) := by
    unfold fictionet_layer_link.Link.held
    rw [mem_nb_ref, Std.bind_ok, ite_eq_right within, read, Std.bind_ok]
    cases row.kept <;> simp [Std.bind_ok]
  unfold fictionet_layer_link.Link.free
  rw [held, Std.bind_ok]
  cases kept : row.kept with
  | Wanted | Unresolved => exact ⟨false, by simp [read, kept], by simp [ArpSlotReusable, kept]⟩
  | Empty => exact ⟨true, by simp [read, kept], by simp [ArpSlotReusable, kept]⟩
  | Resolved =>
    by_cases past : row.until.val ≤ now.val
    · refine ⟨isSpaced, by simp [read, kept, elapsed, show ¬ now.val < row.until.val by omega], ?_⟩
      cases when : row.asked <;> simp [ArpSlotReusable, kept, isSpaced, when, past]
    · exact ⟨false, by simp [show now.val < row.until.val by omega], by simp [ArpSlotReusable, kept, past]⟩

/-- What `first_fresh_arp_neighbour_read` gives about `index`. -/
structure FirstFreshArpNeighbourReadPost (s : lm.State) (index : Aeneas.Std.Usize) : Prop where
  run : fictionet_layer_link.Link.first_empty lm.mem s = ok index
  le : index.val ≤ s.neighbours.val.length
  found : (index.val < s.neighbours.val.length → ∃ row, s.neighbours.val[index.val]? = some row ∧
      row.kept = .Empty)
  before : (∀ prior, prior < index.val → ∀ row, s.neighbours.val[prior]? = some row →
      row.kept ≠ .Empty)

/-- The first scan answers the first empty place. -/
theorem first_fresh_arp_neighbour_read (s : lm.State) :
    ∃ index, FirstFreshArpNeighbourReadPost s index := by
  have scan : ∀ (fuel : Nat) (at' : Usize), s.neighbours.val.length - at'.val = fuel → at'.val ≤ s.neighbours.val.length →
      ∃ index, fictionet_layer_link.Link.first_empty_loop s.neighbours.to_slice at' = ok index ∧
        at'.val ≤ index.val ∧ index.val ≤ s.neighbours.val.length ∧
        (index.val < s.neighbours.val.length → ∃ row, s.neighbours.val[index.val]? = some row ∧
          row.kept = .Empty) ∧
        (∀ prior, at'.val ≤ prior → prior < index.val → ∀ row, s.neighbours.val[prior]? = some row →
          row.kept ≠ .Empty) := by
    intro fuel
    induction fuel with
    | zero =>
      intro at' remaining bound
      have atEnd : ¬ at' < s.neighbours.to_slice.len := by scalar_tac
      rw [fictionet_layer_link.Link.first_empty_loop.eq_1, ite_eq_right atEnd]
      exact ⟨s.neighbours.to_slice.len, rfl, by scalar_tac, by scalar_tac,
        fun small => by scalar_tac, fun prior lower upper => by scalar_tac⟩
    | succ fuel ih =>
      intro at' remaining bound
      have inside : at' < s.neighbours.to_slice.len := by scalar_tac
      rw [fictionet_layer_link.Link.first_empty_loop.eq_1, ite_eq_left inside]
      have memberBound : at'.val < s.neighbours.val.length := by omega
      obtain ⟨row, read, item⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.neighbours.to_slice at'
          (by simpa [Slice.length, nb_slice_val] using memberBound))
      rw [read, Std.bind_ok]
      have entry : s.neighbours.val[at'.val]? = some row := by
        rw [List.getElem?_eq_getElem memberBound]
        simp only [nb_slice_val] at item
        rw [item]
      by_cases fresh : row.kept = .Empty
      · simp only [fresh, Std.bind_ok, ↓reduceIte]
        exact ⟨at', rfl, le_refl _, bound, fun _ => ⟨row, entry, fresh⟩, by omega⟩
      · obtain ⟨next, add, nextValue⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
        obtain ⟨index, finished, fromNext, upper, found, skipped⟩ :=
          ih next (by scalar_tac) (by scalar_tac)
        refine ⟨index, ?_, by omega, upper, found, ?_⟩
        · cases kept : row.kept with
          | Empty => exact absurd kept fresh
          | Wanted | Unresolved | Resolved =>
            simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, add, finished]
        · intro prior lower earlier candidate candidateEntry
          by_cases current : prior = at'.val
          · rw [current, entry, Option.some.injEq] at candidateEntry
            rw [← candidateEntry]
            exact fresh
          · exact skipped prior (by scalar_tac) earlier candidate candidateEntry
  obtain ⟨index, run, -, bound, found, skipped⟩ := scan _ 0#usize rfl (Nat.zero_le _)
  have before := fun prior => skipped prior (Nat.zero_le _)
  refine ⟨index, { run := ?_, le := bound, found := found, before := before }⟩
  unfold fictionet_layer_link.Link.first_empty
  rw [mem_nb_ref, Std.bind_ok, run]

private theorem first_reusable_arp_neighbour_read (s : lm.State) (now : U64) :
    ∀ (fuel : Nat) (at' : Usize), s.neighbours.val.length - at'.val = fuel → at'.val ≤ s.neighbours.val.length →
      ∃ index, fictionet_layer_link.Link.first_free_loop lm.mem s now s.neighbours.to_slice.len at' = ok index ∧
        at'.val ≤ index.val ∧ index.val ≤ s.neighbours.val.length ∧
        (index.val < s.neighbours.val.length → ∃ row, s.neighbours.val[index.val]? = some row ∧ ArpSlotReusable row now) ∧
        (∀ prior, at'.val ≤ prior → prior < index.val → ∀ row, s.neighbours.val[prior]? = some row →
          ¬ ArpSlotReusable row now) := by
  intro fuel
  induction fuel with
  | zero =>
    intro at' remaining bound
    have atEnd : ¬ at' < s.neighbours.to_slice.len := by scalar_tac
    rw [fictionet_layer_link.Link.first_free_loop.eq_1, ite_eq_right atEnd]
    exact ⟨s.neighbours.to_slice.len, rfl, by scalar_tac, by scalar_tac,
      fun small => by scalar_tac, fun prior lower upper => by scalar_tac⟩
  | succ fuel ih =>
    intro at' remaining bound
    have inside : at' < s.neighbours.to_slice.len := by scalar_tac
    rw [fictionet_layer_link.Link.first_free_loop.eq_1, ite_eq_left inside]
    have inArena : at'.val < s.neighbours.val.length := by
      omega
    let row := s.neighbours.val[at'.val]'inArena
    have entry : s.neighbours.val[at'.val]? = some row := List.getElem?_eq_getElem inArena
    obtain ⟨free, read, reflects⟩ := free_arp_neighbour_read s at' now row entry
    rw [read, Std.bind_ok]
    cases free with
    | true =>
      exact ⟨at', rfl, le_refl _, bound, fun _ => ⟨row, entry, reflects.mp rfl⟩, by omega⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨next, add, nextValue⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      rw [add, Std.bind_ok]
      obtain ⟨index, run, lower, upper, found, skipped⟩ := ih next (by scalar_tac) (by scalar_tac)
      refine ⟨index, run, by omega, upper, found, ?_⟩
      intro prior fromAt earlier candidate candidateEntry
      by_cases current : prior = at'.val
      · rw [current, entry, Option.some.injEq] at candidateEntry
        rw [← candidateEntry]
        exact fun reusable => Bool.noConfusion (reflects.mpr reusable)
      · exact skipped prior (by scalar_tac) earlier candidate candidateEntry

/-- What `free_arp_place_read` gives about `index`. -/
structure FreeArpPlaceReadPost (s : lm.State) (now : U64) (index : Aeneas.Std.Usize) : Prop where
  run : fictionet_layer_link.Link.free_place lm.mem s now = ok index
  le : index.val ≤ s.neighbours.val.length
  found : (index.val < s.neighbours.val.length → ∃ row, s.neighbours.val[index.val]? = some row ∧
      ArpSlotReusable row now)
  full : (index.val = s.neighbours.val.length → ∀ row ∈ s.neighbours.val,
      ¬ ArpSlotReusable row now)

/-- An empty place is taken before one whose link address is out of date. -/
theorem free_arp_place_read (s : lm.State) (now : U64) :
    ∃ index, FreeArpPlaceReadPost s now index := by
  have count : fictionet_layer_link.Link.neighbours_len lm.mem s = ok s.neighbours.to_slice.len :=
    LinkLayerArp.neighbours_len_eq s
  obtain ⟨fresh, freshPost⟩ := first_fresh_arp_neighbour_read s
  have scan := freshPost.run
  have freshBound := freshPost.le
  have foundFresh := freshPost.found
  by_cases inside : fresh < s.neighbours.to_slice.len
  · refine ⟨fresh, { run := ?_, le := freshBound, found := ?_, full := fun full => by scalar_tac }⟩
    · unfold fictionet_layer_link.Link.free_place
      rw [scan, Std.bind_ok, count, Std.bind_ok, ite_eq_left inside]
    · intro small
      obtain ⟨row, entry, freshRow⟩ := foundFresh small
      exact ⟨row, entry, Or.inl freshRow⟩
  · obtain ⟨index, run, -, upper, found, skipped⟩ :=
      first_reusable_arp_neighbour_read s now _ 0#usize rfl (Nat.zero_le _)
    refine ⟨index, { run := ?_, le := upper, found := ?_, full := ?_ }⟩
    · unfold fictionet_layer_link.Link.free_place
      rw [scan, Std.bind_ok, count, Std.bind_ok, ite_eq_right inside]
      unfold fictionet_layer_link.Link.first_free
      rw [count, Std.bind_ok]
      exact run
    · intro small
      obtain ⟨row, entry, reusable⟩ := found small
      exact ⟨row, entry, reusable⟩
    · intro atEnd row member
      obtain ⟨prior, bound, rfl⟩ := List.getElem_of_mem member
      have real : prior < s.neighbours.val.length := by
        omega
      have entry := List.getElem?_eq_getElem (l := s.neighbours.val) bound
      exact skipped prior (Nat.zero_le _) (by omega) _ entry

end LinkLayerState
