import LinkLayer.Effect.New
import LinkLayer.Inv.State.Memory

/-! # The link with another station address -/

open Aeneas Aeneas.Std
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The Link with the Ethernet address `address` and everything else kept. -/
abbrev withStationAddress (link : lm.State) (address : Std.Array U8 6#usize) : lm.State :=
  { link with address }

end LinkLayerForm
