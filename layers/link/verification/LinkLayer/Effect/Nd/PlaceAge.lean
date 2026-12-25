import FictionetLayerLink

/-! # `nd::place_age`, the one place proofs read it

`place_age` gives the time the places of one rank are ordered by. Which of them
goes is the host's choice (RFC 4861 section 5.3), so proofs read only that it
returns one. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

theorem place_age_returns (n : nd.Neighbour6) : ∃ age, nd.place_age n = ok age := by
  unfold nd.place_age
  cases n.entry.reach <;> cases n.confirmed <;> exact ⟨_, rfl⟩

end LinkEffect
