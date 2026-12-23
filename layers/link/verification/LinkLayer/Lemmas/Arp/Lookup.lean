import LinkLayer.Effect.CachedLink
import LinkLayer.Lemmas.Arp.Table
import LinkLayer.Lemmas.StationSend

/-! # What a send reads of a ready ARP table -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkEffect

set_option autoImplicit false

namespace LinkLayerArp

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer

/-- No two rows in use have one address. -/
private theorem one_row {l : ArrayLink} (ready : LinkCoherent l ∧ Distinct l) {m n : Neighbour}
    (atM : m ∈ l.neighbours.val) (atN : n ∈ l.neighbours.val) (mKept : m.kept ≠ .Empty)
    (nKept : n.kept ≠ .Empty) (same : m.address = n.address) : m = n := by
  obtain ⟨i, iLow, rfl⟩ := List.getElem_of_mem atM
  obtain ⟨j, jLow, rfl⟩ := List.getElem_of_mem atN
  by_cases apart : i = j
  · subst apart; rfl
  · rw [nb_len_8] at iLow jLow
    exact absurd same (ready.2 i j iLow jLow apart _ _ (List.getElem?_eq_getElem _)
      (List.getElem?_eq_getElem _) mKept nKept)

/-- `Link::lookup` reads the rows: it answers the address of the one resolved row of `other` that is
not past its time at `t`, and none when there is no such row. -/
theorem lookup_table {l : ArrayLink} (ready : LinkCoherent l ∧ Distinct l) (other : U32) (t : U64) :
    ∃ found, Link.lookup Mem l other t = ok found ∧ ∀ link, found = some link ↔
      ∃ n ∈ l.neighbours.val, n.address = other ∧ (n.kept = .Resolved ∧ t.val < n.until.val) ∧
        n.link = link := by
  have used := ready.1.used_le
  have hint : l.neighbour_hint.until ≠ 0#u64 →
      ∃ n, l.neighbours.to_slice.val[l.neighbour_hint.at.val]? = some n ∧ n.kept = .Resolved ∧
        n.address = l.neighbour_hint.address ∧ n.link = l.neighbour_hint.link ∧
        n.until = l.neighbour_hint.until := fun set => (ready.1.hint_valid set).2
  obtain ⟨found, run, sound⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.lookup_spec Mem l l.neighbours.to_slice (mem_nb_ref l.neighbours) used hint other t)
  refine ⟨found, run, fun link => ⟨fun is => ?_, ?_⟩⟩
  · obtain ⟨n, mem, resolved, named, live, linked⟩ := sound link is
    exact ⟨n, by simpa only [Array.val_to_slice] using mem, named, ⟨resolved, live⟩, linked⟩
  · rintro ⟨n, mem, named, ⟨resolved, live⟩, rfl⟩
    have kept : n.kept ≠ .Empty := by rw [resolved]; exact nofun
    cases found with
    | some link =>
      obtain ⟨m, memM, resolvedM, namedM, _, rfl⟩ := sound link rfl
      rw [Array.val_to_slice] at memM
      rw [one_row ready memM mem (by rw [resolvedM]; exact nofun) kept (namedM.trans named.symm)]
    | none =>
      obtain ⟨place, placeAt⟩ := neighbour_place ready other
      obtain ⟨j, high, rfl⟩ := List.getElem_of_mem mem
      have high8 : j < 8 := by rwa [nb_len_8] at high
      have low : place.val < 8 := by
        by_contra past
        exact placeAt.none_before j (by omega) _ (List.getElem?_eq_getElem high) kept named
      obtain ⟨m, atM, keptM, namedM⟩ := placeAt.found low
      obtain rfl := one_row ready (List.mem_of_getElem? atM) mem keptM kept (namedM.trans named.symm)
      have held : Link.held Mem l place t = ok true := by
        rw [held_eq_spec, atM]
        exact congrArg ok (decide_eq_true ⟨resolved, live⟩)
      obtain ⟨row, read, _⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec l.neighbours.to_slice place
          (by simp [Slice.length, Array.val_to_slice]; exact low))
      have slot : Link.lookup_slot Mem l other t = ok (some (place, row.link)) := by
        unfold Link.lookup_slot
        rw [placeAt.run, bind_ok, held, bind_ok, ite_eq_left rfl, mem_nb_ref, bind_ok, read, bind_ok]
      unfold Link.lookup at run
      rw [cached_link_eq, bind_ok] at run
      by_cases hinted : l.neighbour_hint.address = other ∧ t < l.neighbour_hint.until
      · rw [ite_eq_left hinted] at run
        cases Result.ok_injective run
      · rw [ite_eq_right hinted] at run
        dsimp only at run
        rw [slot, bind_ok] at run
        cases Result.ok_injective run

/-- The group addresses ignored: multicast, the limited broadcast, and a configured directed
broadcast. Zero is none of them. -/
theorem neighbour_group_iff (l : ArrayLink) (address : U32) :
    Link.arp_group4 Mem l address = ok true ↔
      address.val / 2 ^ 28 = 14 ∨ address = core.num.U32.MAX ∨
        (address &&& 3#u32) = 3#u32 ∧
          address ∈ l.ipv4_broadcasts.val.take l.broadcasts_len.val := by
  obtain ⟨isGroup, read, reflects⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.arp_group4_spec Mem l l.ipv4_broadcasts.to_slice rfl address)
  rw [read, ok.injEq]
  simpa only [Array.val_to_slice] using reflects

end LinkLayerArp
