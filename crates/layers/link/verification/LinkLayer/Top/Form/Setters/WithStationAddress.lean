import LinkLayer.Effect.New
import LinkLayer.Inv.State.Memory

/-! # The link with another station address -/

open Aeneas Aeneas.Std
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerForm

/-- The Link with the Ethernet address `address` and everything else kept. -/
abbrev withStationAddress (link : ArrayLink) (address : Std.Array U8 6#usize) : ArrayLink :=
  { link with address }

end LinkLayerForm
