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

/-- A neighbour slot with a live resolution or cooldown cannot be reused. -/
theorem free_arp_neighbour_read (s : ArrayLink) (index : Usize) (now : U64) (row : Neighbour)
    (entry : s.neighbours.val[index.val]? = some row) :
    ∃ free, fictionet_layer_link.Link.free Mem s index now = ok free ∧
      (free = true ↔ ¬ LinkEffect.isPending row.kept ∧ row.until.val ≤ now.val ∧
        (match row.asked with
          | .Never => True
          | .At asked => asked.val + RETRY_MS.val ≤ now.val)) := by
  obtain ⟨bound, rowValue⟩ := List.getElem?_eq_some_iff.mp entry
  have sliceBound : index.val < s.neighbours.to_slice.length := by
    simpa [Slice.length, Array.val_to_slice] using bound
  obtain ⟨item, read, itemValue⟩ :=
    LinkStationSend.ok_of_spec (Slice.index_usize_spec s.neighbours.to_slice index sliceBound)
  have suchRow : item = row := by
    exact (by simpa only [Array.val_to_slice] using itemValue : item = _).trans rowValue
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
  have held : fictionet_layer_link.Link.held Mem s index now =
      ok (match row.kept with
        | .Resolved => decide (now.val < row.until.val)
        | _ => false) := by
    unfold fictionet_layer_link.Link.held
    rw [mem_nb_ref, Std.bind_ok, ite_eq_right within, read, Std.bind_ok]
    cases row.kept <;> simp [Std.bind_ok]
  unfold fictionet_layer_link.Link.free
  rw [held, Std.bind_ok]
  cases kept : row.kept with
  | Wanted | Unresolved => exact ⟨false, by simp [read, kept], by simp⟩
  | Empty =>
    by_cases past : row.until.val ≤ now.val
    · refine ⟨isSpaced, by simp [read, kept, elapsed, past], ?_⟩
      cases when : row.asked <;> simp [isSpaced, when, past]
    · exact ⟨false, by simp [read, kept, past], by simp [past]⟩
  | Resolved =>
    by_cases past : row.until.val ≤ now.val
    · refine ⟨isSpaced, by simp [read, kept, elapsed, show ¬ now.val < row.until.val by omega], ?_⟩
      cases when : row.asked <;> simp [isSpaced, when, past]
    · exact ⟨false, by simp [show now.val < row.until.val by omega], by simp [past]⟩

/-- What `first_fresh_arp_neighbour_read` gives about `index`. -/
structure FirstFreshArpNeighbourReadPost (s : ArrayLink) (index : Aeneas.Std.Usize) : Prop where
  run : fictionet_layer_link.Link.first_empty Mem s = ok index
  le : index.val ≤ 8
  found : (index.val < 8 → ∃ row, s.neighbours.val[index.val]? = some row ∧
      row.kept = .Empty ∧ row.until = 0#u64)
  before : (∀ prior, prior < index.val → ∀ row, s.neighbours.val[prior]? = some row →
      ¬ (row.kept = .Empty ∧ row.until = 0#u64))

/-- The first empty scan skips slots which still carry a cooldown deadline. -/
theorem first_fresh_arp_neighbour_read (s : ArrayLink) :
    ∃ index, FirstFreshArpNeighbourReadPost s index := by
  have size : s.neighbours.val.length = 8 := s.neighbours.property
  have sliceSize : s.neighbours.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice, size]
  have scan : ∀ (fuel : Nat) (at' : Usize), 8 - at'.val = fuel → at'.val ≤ 8 →
      ∃ index, fictionet_layer_link.Link.first_empty_loop s.neighbours.to_slice at' = ok index ∧
        at'.val ≤ index.val ∧ index.val ≤ 8 ∧
        (index.val < 8 → ∃ row, s.neighbours.val[index.val]? = some row ∧
          row.kept = .Empty ∧ row.until = 0#u64) ∧
        (∀ prior, at'.val ≤ prior → prior < index.val → ∀ row, s.neighbours.val[prior]? = some row →
          ¬ (row.kept = .Empty ∧ row.until = 0#u64)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro at' remaining bound
      have atEnd : ¬ at' < 8#usize := by scalar_tac
      rw [fictionet_layer_link.Link.first_empty_loop.eq_1, sliceSize, ite_eq_right atEnd]
      exact ⟨8#usize, rfl, by scalar_tac, by scalar_tac,
        fun small => by scalar_tac, fun prior lower upper => by scalar_tac⟩
    | succ fuel ih =>
      intro at' remaining bound
      have inside : at' < 8#usize := by scalar_tac
      rw [fictionet_layer_link.Link.first_empty_loop.eq_1, sliceSize, ite_eq_left inside]
      have memberBound : at'.val < s.neighbours.val.length := by rw [size]; omega
      obtain ⟨row, read, item⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.neighbours.to_slice at'
          (by simpa [Slice.length, Array.val_to_slice] using memberBound))
      rw [read, Std.bind_ok]
      have entry : s.neighbours.val[at'.val]? = some row := by
        rw [List.getElem?_eq_getElem memberBound]
        simp only [Array.val_to_slice] at item
        rw [item]
      by_cases fresh : row.kept = .Empty ∧ row.until = 0#u64
      · simp only [fresh.1, fresh.2, Std.bind_ok, ↓reduceIte]
        exact ⟨at', rfl, le_refl _, bound, fun _ => ⟨row, entry, fresh⟩, by omega⟩
      · obtain ⟨next, add, nextValue⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
        obtain ⟨index, finished, fromNext, upper, found, skipped⟩ :=
          ih next (by scalar_tac) (by scalar_tac)
        refine ⟨index, ?_, by omega, upper, found, ?_⟩
        · cases kept : row.kept with
          | Empty =>
            have cooled : row.until ≠ 0#u64 := fun h => fresh ⟨kept, h⟩
            simp only [Std.bind_ok, cooled, ↓reduceIte, add, finished]
          | Wanted | Unresolved | Resolved =>
            simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, add, finished]
        · intro prior lower earlier candidate candidateEntry
          by_cases current : prior = at'.val
          · rw [current, entry, Option.some.injEq] at candidateEntry
            rw [← candidateEntry]
            exact fresh
          · exact skipped prior (by scalar_tac) earlier candidate candidateEntry
  obtain ⟨index, run, -, bound, found, skipped⟩ := scan 8 0#usize (by decide) (by decide)
  have before := fun prior => skipped prior (Nat.zero_le _)
  refine ⟨index, { run := ?_, le := bound, found := found, before := before }⟩
  unfold fictionet_layer_link.Link.first_empty
  rw [mem_nb_ref, Std.bind_ok, run]

/-- The native time and status conditions for recycling an ARP row. -/
abbrev ArpSlotReusable (row : Neighbour) (now : U64) : Prop :=
  ¬ LinkEffect.isPending row.kept ∧ row.until.val ≤ now.val ∧
    (match row.asked with
      | .Never => True
      | .At asked => asked.val + RETRY_MS.val ≤ now.val)

private theorem first_reusable_arp_neighbour_read (s : ArrayLink) (now : U64) :
    ∀ (fuel : Nat) (at' : Usize), 8 - at'.val = fuel → at'.val ≤ 8 →
      ∃ index, fictionet_layer_link.Link.first_free_loop Mem s now 8#usize at' = ok index ∧
        at'.val ≤ index.val ∧ index.val ≤ 8 ∧
        (index.val < 8 → ∃ row, s.neighbours.val[index.val]? = some row ∧ ArpSlotReusable row now) ∧
        (∀ prior, at'.val ≤ prior → prior < index.val → ∀ row, s.neighbours.val[prior]? = some row →
          ¬ ArpSlotReusable row now) := by
  intro fuel
  induction fuel with
  | zero =>
    intro at' remaining bound
    have atEnd : ¬ at' < 8#usize := by scalar_tac
    rw [fictionet_layer_link.Link.first_free_loop.eq_1, ite_eq_right atEnd]
    exact ⟨8#usize, rfl, by scalar_tac, by scalar_tac,
      fun small => by scalar_tac, fun prior lower upper => by scalar_tac⟩
  | succ fuel ih =>
    intro at' remaining bound
    have inside : at' < 8#usize := by scalar_tac
    rw [fictionet_layer_link.Link.first_free_loop.eq_1, ite_eq_left inside]
    have inArena : at'.val < s.neighbours.val.length := by
      have size : s.neighbours.val.length = 8 := s.neighbours.property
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
structure FreeArpPlaceReadPost (s : ArrayLink) (now : U64) (index : Aeneas.Std.Usize) : Prop where
  run : fictionet_layer_link.Link.free_place Mem s now = ok index
  le : index.val ≤ 8
  found : (index.val < 8 → ∃ row, s.neighbours.val[index.val]? = some row ∧
      (row.kept = .Empty ∧ row.until = 0#u64 ∨ ArpSlotReusable row now))
  full : (index.val = 8 → ∀ row ∈ s.neighbours.val,
      ¬ (row.kept = .Empty ∧ row.until = 0#u64) ∧ ¬ ArpSlotReusable row now)

/-- Slot selection uses a fresh row before considering reusable expired rows. -/
theorem free_arp_place_read (s : ArrayLink) (now : U64) :
    ∃ index, FreeArpPlaceReadPost s now index := by
  have count : fictionet_layer_link.Link.neighbours_len Mem s = ok 8#usize :=
    LinkLayerArp.neighbours_len_eq s
  obtain ⟨fresh, freshPost⟩ := first_fresh_arp_neighbour_read s
  have scan := freshPost.run
  have freshBound := freshPost.le
  have foundFresh := freshPost.found
  have skippedFresh := freshPost.before
  by_cases inside : fresh < 8#usize
  · refine ⟨fresh, { run := ?_, le := freshBound, found := ?_, full := fun full => by scalar_tac }⟩
    · unfold fictionet_layer_link.Link.free_place
      rw [scan, Std.bind_ok, count, Std.bind_ok, ite_eq_left inside]
    · intro small
      obtain ⟨row, entry, freshRow⟩ := foundFresh small
      exact ⟨row, entry, Or.inl freshRow⟩
  · obtain ⟨index, run, -, upper, found, skipped⟩ :=
      first_reusable_arp_neighbour_read s now 8 0#usize (by decide) (by decide)
    refine ⟨index, { run := ?_, le := upper, found := ?_, full := ?_ }⟩
    · unfold fictionet_layer_link.Link.free_place
      rw [scan, Std.bind_ok, count, Std.bind_ok, ite_eq_right inside]
      unfold fictionet_layer_link.Link.first_free
      rw [count, Std.bind_ok]
      exact run
    · intro small
      obtain ⟨row, entry, reusable⟩ := found small
      exact ⟨row, entry, Or.inr reusable⟩
    · intro atEnd row member
      obtain ⟨prior, bound, rfl⟩ := List.getElem_of_mem member
      have real : prior < 8 := by
        have size : s.neighbours.val.length = 8 := s.neighbours.property
        omega
      have entry := List.getElem?_eq_getElem (l := s.neighbours.val) bound
      exact ⟨skippedFresh prior (by scalar_tac) _ entry, skipped prior (Nat.zero_le _) (by omega) _ entry⟩

end LinkLayerState
