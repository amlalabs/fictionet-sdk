import FictionetEngineDhcp.Groups.server_places_standing_of

/-! # `places::standing_of`, the one place proofs read it

`standing_of p`: which list place `p` belongs on from its marks.

Form: straight-line (one outcome). `standing_of_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerPlaces

/-- The standing `standing_of` computes for `p`. -/
def standingVal (p : server.places.Place) : server.places.Standing :=
  if p.declined || p.held || decide (p.live ≠ 0#usize) then .Off
  else if p.recorded = 0#usize then .Fresh
  else .Reused

/-- `standing_of` always returns `standingVal p`. -/
theorem standing_of_eq (p : server.places.Place) :
    server.places.standing_of p = ok (standingVal p) := by
  unfold server.places.standing_of standingVal
  cases p.declined <;> cases p.held <;> by_cases hl : p.live = 0#usize <;>
    by_cases hr : p.recorded = 0#usize <;> simp [hl, hr]

end DhcpServerPlaces
