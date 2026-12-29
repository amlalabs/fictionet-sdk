import LinkLayer.Effect.PlaceToTeach
import LinkLayer.Lemmas.Arp.Place

/-! # The place a pair the host is taught takes in the ARP cache

`place_to_teach_spec` reads `Link::place_to_teach` over the table's places: the
place it answers is free; or none is, and its address waits for its request
(`MayForget`); or no place is either, and it gives way to a peer's address and
runs out first. When it answers none, no place is any of these. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

/-- What `place_to_teach_spec` gives about `r`. -/
structure PlaceToTeachPost (s : lm.State) (now : U64) (r : Usize) : Prop where
  run : Link.place_to_teach lm.mem s now = ok r
  le : r.val ≤ s.neighbours.val.length
  found : r.val < s.neighbours.val.length → ∃ n, s.neighbours.val[r.val]? = some n ∧
    (ArpSlotReusable n now ∨ (∀ m ∈ s.neighbours.val, ¬ ArpSlotReusable m now) ∧
      (MayForget n now ∨ givesWay n .Peer now = true ∧ ∀ m ∈ s.neighbours.val,
        ¬ MayForget m now ∧ (givesWay m .Peer now = true → n.until.val ≤ m.until.val)))
  none : r.val = s.neighbours.val.length → ∀ n ∈ s.neighbours.val,
    ¬ ArpSlotReusable n now ∧ ¬ MayForget n now ∧ givesWay n .Peer now = false

theorem place_to_teach_spec (s : lm.State) (now : U64) : ∃ r, PlaceToTeachPost s now r := by
  have count := neighbours_len_eq s
  obtain ⟨p, free⟩ := free_arp_place_read s now
  obtain ⟨w, wanted⟩ := first_wanted_spec s now
  obtain ⟨peer, place⟩ := place_for_spec s now .Peer
  have run {none_} := (place_to_teach_effect lm.mem s now peer).mpr (.peer count free.run none_ place.run)
  by_cases full : p = s.neighbours.to_slice.len
  · have noneFree : ∀ m ∈ s.neighbours.val, ¬ ArpSlotReusable m now := free.full (by rw [full, nb_slice_len])
    by_cases inside : w < s.neighbours.to_slice.len
    · refine ⟨w, (place_to_teach_effect lm.mem s now w).mpr (.wanted count (full ▸ free.run) wanted.run inside),
        wanted.le, fun low => ?_, fun eq => absurd eq (by scalar_tac)⟩
      obtain ⟨n, at_, may⟩ := wanted.found low
      exact ⟨n, at_, .inr ⟨noneFree, .inl may⟩⟩
    · have noneWaits := wanted.none (by have := wanted.le; scalar_tac)
      refine ⟨peer, run (none_ := .inr ⟨w, wanted.run, inside⟩), place.le, fun low => ?_, fun eq n member =>
        ⟨noneFree n member, noneWaits n member, (place.none eq n member).2.1⟩⟩
      obtain ⟨n, at_, -⟩ := place.found low
      rcases place.first rfl low n at_ with unused | ⟨gives, others⟩
      · exact ⟨n, at_, .inl unused⟩
      · exact ⟨n, at_, .inr ⟨noneFree, .inr ⟨gives, fun m member => ⟨noneWaits m member, (others m member).2⟩⟩⟩⟩
  · have some_ : p.val < s.neighbours.val.length := by
      have := free.le
      have : p.val ≠ s.neighbours.val.length := fun eq => full (UScalar.eq_of_val_eq (eq.trans (nb_slice_len _).symm))
      omega
    obtain ⟨n, at_, unused⟩ := free.found some_
    have member := List.mem_of_getElem? at_
    refine ⟨peer, run (none_ := .inl full), place.le, fun low => ?_, fun eq => ?_⟩
    · obtain ⟨old, there, -⟩ := place.found low
      rcases place.first rfl low old there with free | ⟨-, others⟩
      · exact ⟨old, there, .inl free⟩
      · exact absurd unused (others n member).1
    · exact absurd unused (place.none eq n member).1

end LinkLayerArp
