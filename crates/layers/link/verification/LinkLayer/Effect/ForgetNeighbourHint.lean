import FictionetLayerLink

/-! # `Link::forget_neighbour_hint`, the one place proofs read it

Straight-line effect equation for `Link.forget_neighbour_hint`: zeroes
`neighbour_hint.until` when the cached hint points at slot `at_`, leaving every
other field unchanged. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- Hint after forgetting slot `at_`. -/
def forgottenHint (hint : NeighbourHint) (at_ : Usize) : NeighbourHint :=
  if hint.at = at_ then { hint with «until» := 0#u64 } else hint

/-- Link state after `Link.forget_neighbour_hint`. -/
def forgottenHintLink {M A N O N6 R6 D6 Ow OU : Type _}
    (s : Link M A N O N6 R6 D6 Ow OU) (at_ : Usize) : Link M A N O N6 R6 D6 Ow OU :=
  { s with neighbour_hint := forgottenHint s.neighbour_hint at_ }

/-- Pure effect equation of `Link::forget_neighbour_hint`. -/
theorem forget_neighbour_hint_eq {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (at_ : Usize) :
    Link.forget_neighbour_hint mem s at_ = ok (forgottenHintLink s at_) := by
  unfold Link.forget_neighbour_hint forgottenHintLink forgottenHint
  by_cases h : s.neighbour_hint.at = at_
  · simp [h]
  · simp [h]

end LinkEffect
