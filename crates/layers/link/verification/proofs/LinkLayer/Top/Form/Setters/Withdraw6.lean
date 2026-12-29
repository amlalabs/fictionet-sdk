import LinkLayer.Inv.State.Memory

/-! # Withdrawing an IPv6 address reads no clock -/

open Aeneas Aeneas.Std fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Native `discovery.Link.request` on `.Withdraw` ignores its `now` argument. -/
theorem request6_withdraw_ignores_now (link : lm.State) (now₁ now₂ : U64) (addr : U128) :
    discovery.Link.request lm.mem link now₁ (.Withdraw addr) =
      discovery.Link.request lm.mem link now₂ (.Withdraw addr) :=
  rfl

end LinkLayerForm
