import LinkLayer.Effect.FirstWanted
import LinkLayer.Effect.PlaceFor

/-! # `Link::place_to_teach`, the one place proofs read it

The place a pair this host is taught takes at `now`: with no empty or free
one, the first whose address waits for its request (`Link::first_wanted`);
otherwise the one a peer's packet takes (`Link::place_for`). It answers the
number of places for none.

`place_to_teach_effect` states it; this is the only file that unfolds it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The effect relation of `Link::place_to_teach`, one constructor per outcome. -/
inductive PlaceToTeachRun (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) : Usize → Prop
  /-- None free: the first whose address waits for its request. -/
  | wanted {count r : Usize}
      (len : Link.neighbours_len mem s = ok count)
      (full : Link.free_place mem s now = ok count)
      (first : Link.first_wanted mem s now = ok r)
      (inside : r < count) :
      PlaceToTeachRun s now r
  /-- One is free, or none whose address waits for its request: as for a peer's packet. -/
  | peer {count p r : Usize}
      (len : Link.neighbours_len mem s = ok count)
      (free : Link.free_place mem s now = ok p)
      (none : p ≠ count ∨ ∃ w, Link.first_wanted mem s now = ok w ∧ ¬ w < count)
      (offered : Link.place_for mem s now .Peer = ok r) :
      PlaceToTeachRun s now r

theorem place_to_teach_effect (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (r : Usize) :
    Link.place_to_teach mem s now = ok r ↔ PlaceToTeachRun mem s now r := by
  constructor
  · intro h
    unfold Link.place_to_teach at h
    obtain ⟨count, len, h⟩ := Library.bind_ok_inv h
    obtain ⟨p, free, h⟩ := Library.bind_ok_inv h
    by_cases full : p = count
    · rw [ite_eq_left full] at h
      subst full
      obtain ⟨w, first, h⟩ := Library.bind_ok_inv h
      by_cases inside : w < p
      · rw [ite_eq_left inside] at h
        cases Result.ok_injective h
        exact .wanted len free first inside
      · rw [ite_eq_right inside] at h
        exact .peer len free (.inr ⟨w, first, inside⟩) h
    · rw [ite_eq_right full] at h
      exact .peer len free (.inl full) h
  · intro run
    unfold Link.place_to_teach
    cases run with
    | wanted len full first inside =>
      rw [len, Std.bind_ok, full, Std.bind_ok, ite_eq_left rfl, first, Std.bind_ok, ite_eq_left inside]
    | @peer count p r len free none offered =>
      rw [len, Std.bind_ok, free, Std.bind_ok]
      by_cases full : p = count
      · obtain ⟨w, first, outside⟩ := none.resolve_left (not_not.mpr full)
        rw [ite_eq_left full, first, Std.bind_ok, ite_eq_right outside, offered]
      · rw [ite_eq_right full, offered]

/-- It reads the ARP table alone. -/
theorem place_to_teach_same {s t : Link M A N O N6 R6 D6 Ow OU} (rows : t.neighbours = s.neighbours)
    (now : U64) : Link.place_to_teach mem t now = Link.place_to_teach mem s now := by
  unfold Link.place_to_teach
  rw [neighbours_len_same mem rows, free_place_same mem rows, first_wanted_same mem rows, place_for_same mem rows]

end LinkEffect
