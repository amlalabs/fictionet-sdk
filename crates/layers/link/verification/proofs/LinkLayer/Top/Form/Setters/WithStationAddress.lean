import LinkLayer.Effect.New
import LinkLayer.Inv.State.Memory
import LinkLayer.Top.ReceiveLimit

/-! # The link with another station address -/

open Aeneas Aeneas.Std
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The Link with the Ethernet address `address` and everything else kept. -/
abbrev withStationAddress (link : lm.State) (address : Std.Array U8 6#usize) : lm.State :=
  { link with address }

/-- The receive limit and the address are set apart. -/
theorem limited_withStationAddress (limit : Usize) (link : lm.State) (address : Std.Array U8 6#usize) :
    LinkLayerTop.limited limit (withStationAddress link address) =
      withStationAddress (LinkLayerTop.limited limit link) address := by
  simp only [LinkLayerTop.limited]

end LinkLayerForm
