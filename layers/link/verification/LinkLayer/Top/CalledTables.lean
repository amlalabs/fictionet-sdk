import LinkLayer.Step.Called

/-! # The tables of a link that calls lead to -/

open Aeneas.Std fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {room : Usize} {defers : Prop} {s : ArrayLink}

/-- A link keeps the room for directed broadcasts it was made with, and holds no more of them than that. -/
theorem LinkCalled.places (called : LinkCalled room defers s) :
    s.broadcasts_capacity = room ∧ s.broadcasts_len.val ≤ min room.val 4 :=
  called.ready.2.2.2.2

/-- The table of IPv6 addresses has four rows. -/
theorem LinkCalled.own_len (called : LinkCalled room defers s) : s.nd.own_len.val ≤ 4 :=
  called.ready.1.own_len

/-- No two of its rows have one address. -/
theorem LinkCalled.own_distinct (called : LinkCalled room defers s) :
    ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address).Nodup :=
  called.ready.1.own_distinct

#print axioms LinkCalled.places
#print axioms LinkCalled.own_len
#print axioms LinkCalled.own_distinct

end LinkLayerTop
