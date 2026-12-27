import LinkLayer.Effect.PlaceFor

/-! # `Link::place_to_add`, the one place proofs read it

The place the sender of a peer's packet takes at `now`: none for address zero
or one of this host's, else the one of `Link::place_for`. It answers the
number of places for none.

`place_to_add_effect` states it; only this file unfolds it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The effect relation of `Link::place_to_add`, one constructor per outcome. -/
inductive PlaceToAddRun (s : Link M A N O N6 R6 D6 Ow OU) (address : U32) (now : U64) : Usize → Prop
  /-- Address zero or one of this host's: no place. -/
  | none {count : Usize} (refused : address = 0#u32 ∨ Link.ours mem s address = ok true)
      (len : Link.neighbours_len mem s = ok count) :
      PlaceToAddRun s address now count
  /-- Another host's address. -/
  | peer {r : Usize} (nonzero : address ≠ 0#u32) (other : Link.ours mem s address = ok false)
      (offered : Link.place_for mem s now .Peer = ok r) :
      PlaceToAddRun s address now r

theorem place_to_add_effect (s : Link M A N O N6 R6 D6 Ow OU) (address : U32) (now : U64) (r : Usize) :
    Link.place_to_add mem s address now = ok r ↔ PlaceToAddRun mem s address now r := by
  unfold Link.place_to_add
  by_cases zero : address = 0#u32
  · rw [ite_eq_left zero]
    exact ⟨.none (.inl zero), fun | .none _ len => len | .peer nonzero _ _ => absurd zero nonzero⟩
  · rw [ite_eq_right zero]
    constructor
    · intro h
      obtain ⟨own, ours, h⟩ := Library.bind_ok_inv h
      cases own with
      | true => exact .none (.inr ours) h
      | false => exact .peer zero ours h
    · rintro (⟨refused, len⟩ | ⟨_, other, offered⟩)
      · rw [refused.resolve_left zero, Std.bind_ok, ite_eq_left rfl, len]
      · rw [other, Std.bind_ok, ite_eq_right Bool.false_ne_true, offered]

/-- It reads the ARP table and this host's addresses alone. -/
theorem place_to_add_same {s t : Link M A N O N6 R6 D6 Ow OU} (rows : t.neighbours = s.neighbours)
    (table : t.addresses = s.addresses) (count : t.addresses_len = s.addresses_len) (address : U32) (now : U64) :
    Link.place_to_add mem t address now = Link.place_to_add mem s address now := by
  unfold Link.place_to_add Link.ours
  rw [table, count, neighbours_len_same mem rows, place_for_same mem rows]

end LinkEffect
