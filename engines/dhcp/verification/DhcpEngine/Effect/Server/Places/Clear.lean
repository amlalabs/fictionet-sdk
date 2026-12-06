import FictionetEngineDhcp.Groups.server_places_clear
import DhcpEngine.Lemmas.Server.Lib

/-! # `places::clear`, the one place proofs read it

`clear places i address`: writes a self-linked, unmarked place holding
`address` at row `i`.

Form: straight-line (one outcome). `clear_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerPlaces

/-- The cleared place written at row `i` for `address`. -/
def clearedPlace (i : Usize) (address : U32) : server.places.Place :=
  { address := address
    prev := i
    next := i
    standing := .Off
    declined := false
    held := false
    live := 0#usize
    recorded := 0#usize }

/-- `clear` writes `clearedPlace i address` at row `i` in bounds. -/
theorem clear_eq (places : Slice server.places.Place) (i : Usize) (address : U32)
    (hi : i.val < places.val.length) :
    server.places.clear places i address = ok (places.set i (clearedPlace i address)) := by
  unfold server.places.clear clearedPlace
  obtain ⟨s, hs, hsv⟩ :=
    DhcpServerEffect.ok_of_spec (Slice.update_spec places i (clearedPlace i address) hi)
  rw [hsv] at hs
  exact hs

end DhcpServerPlaces
