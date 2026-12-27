import FictionetEngineDhcp.Groups.server_places_same_standing

/-! # `places::same_standing`, the one place proofs read it

`same_standing a b`: whether two standings are equal.

Form: straight-line (one outcome). `same_standing_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerPlaces

/-- Boolean equality on `Standing`. -/
def standingEq : server.places.Standing → server.places.Standing → Bool
  | .Off, .Off | .Fresh, .Fresh | .Reused, .Reused => true
  | _, _ => false

/-- `same_standing` equals `standingEq`. -/
theorem same_standing_eq (a b : server.places.Standing) :
    server.places.same_standing a b = ok (standingEq a b) := by
  unfold server.places.same_standing
  cases a <;> cases b <;> rfl

end DhcpServerPlaces
