import LinkLayer.Inv.State.Memory

/-! # The free rows of an ARP table and the clock

A row whose address nobody answered for is free again, and keeps the time of its last request. RFC 1122
section 2.3.2.1 limits the requests for one address to one a second, so a row is freed only when that
second is over. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

/-- Of the ARP rows `rows`, each free one that names a request names one made a second or more before `now`. -/
def EmptySpacedAt (rows : Std.Array Neighbour 8#usize) (now : U64) : Prop :=
  ∀ n ∈ rows.val, n.kept = .Empty → ∀ asked : U64, n.asked = .At asked → asked.val + 1000 ≤ now.val

end LinkLayerArp
