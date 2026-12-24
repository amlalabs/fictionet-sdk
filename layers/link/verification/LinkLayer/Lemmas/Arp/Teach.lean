import LinkLayer.Effect.PlaceToTeach
import LinkLayer.Lemmas.Arp.Place

/-! # The place a pair the host is taught takes in the ARP cache

`place_to_teach_spec` reads `Link::place_to_teach` over the eight places: the
place it answers is free; or none is, and its address waits for its request
(`MayForget`); or no place is either, and it gives way to a peer's address and
runs out first. When it answers none, no place is any of these. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

/-- The row `n` was never used, or is out of date or failed, and spaced: `Link::free_place` answers it. -/
abbrev Unused (n : Neighbour) (now : U64) : Prop := n.kept = .Empty ∧ n.until = 0#u64 ∨ ArpSlotReusable n now

/-- What `place_to_teach_spec` gives about `r`. -/
structure PlaceToTeachPost (s : ArrayLink) (now : U64) (r : Usize) : Prop where
  run : Link.place_to_teach Mem s now = ok r
  le : r.val ≤ 8
  found : r.val < 8 → ∃ n, s.neighbours.val[r.val]? = some n ∧
    (Unused n now ∨ (∀ m ∈ s.neighbours.val, ¬ Unused m now) ∧
      (MayForget n now ∨ givesWay n .Peer now = true ∧ ∀ m ∈ s.neighbours.val,
        ¬ MayForget m now ∧ (givesWay m .Peer now = true → n.until.val ≤ m.until.val)))
  none : r.val = 8 → ∀ n ∈ s.neighbours.val,
    ¬ Unused n now ∧ ¬ MayForget n now ∧ givesWay n .Peer now = false

theorem place_to_teach_spec (s : ArrayLink) (now : U64) : ∃ r, PlaceToTeachPost s now r := by
  have count := neighbours_len_eq s
  obtain ⟨p, free⟩ := free_arp_place_read s now
  obtain ⟨w, wanted⟩ := first_wanted_spec s now
  obtain ⟨peer, place⟩ := place_for_spec s now .Peer
  have run {none_} := (place_to_teach_effect Mem s now peer).mpr (.peer count free.run none_ place.run)
  by_cases full : p = 8#usize
  · have noneFree : ∀ m ∈ s.neighbours.val, ¬ Unused m now := fun m member =>
      not_or.mpr (free.full (by rw [full]; rfl) m member)
    by_cases inside : w < 8#usize
    · refine ⟨w, (place_to_teach_effect Mem s now w).mpr (.wanted count (full ▸ free.run) wanted.run inside),
        wanted.le, fun low => ?_, fun eq => absurd eq (by scalar_tac)⟩
      obtain ⟨n, at_, may⟩ := wanted.found low
      exact ⟨n, at_, .inr ⟨noneFree, .inl may⟩⟩
    · have noneWaits := wanted.none (by have := wanted.le; scalar_tac)
      refine ⟨peer, run (none_ := .inr ⟨w, wanted.run, inside⟩), place.le, fun low => ?_, fun eq n member =>
        ⟨noneFree n member, noneWaits n member, (place.none eq n member).2.2.1⟩⟩
      obtain ⟨n, at_, -⟩ := place.found low
      rcases place.first rfl low n at_ with unused | ⟨gives, others⟩
      · exact ⟨n, at_, .inl unused⟩
      · exact ⟨n, at_, .inr ⟨noneFree, .inr ⟨gives, fun m member => ⟨noneWaits m member, (others m member).2.2⟩⟩⟩⟩
  · have some_ : p.val < 8 := by
      have := free.le
      have : p.val ≠ 8 := fun eq => full (UScalar.eq_of_val_eq eq)
      omega
    obtain ⟨n, at_, unused⟩ := free.found some_
    have member := List.mem_of_getElem? at_
    have notNone (m : Neighbour) (h : m ∈ s.neighbours.val → ¬ (m.kept = .Empty ∧ m.until = 0#u64) ∧ ¬ ArpSlotReusable m now)
        (same : m = n) : False := by
      subst same
      exact unused.elim (h member).1 (h member).2
    refine ⟨peer, run (none_ := .inl full), place.le, fun low => ?_, fun eq => ?_⟩
    · obtain ⟨old, there, -⟩ := place.found low
      rcases place.first rfl low old there with free | ⟨-, others⟩
      · exact ⟨old, there, .inl free⟩
      · exact (notNone n (fun h => ⟨(others n h).1, (others n h).2.1⟩) rfl).elim
    · exact (notNone n (fun h => ⟨(place.none eq n h).1, (place.none eq n h).2.1⟩) rfl).elim

end LinkLayerArp
