import FictionetLayerLink

/-! # `Link::mtu_for` toward an IPv4 next hop -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- Toward an IPv4 next hop the link MTU is the device's. -/
theorem mtu_for_v4 (s : Link M A N O N6 R6 D6 Ow OU) (hop : Std.Array U8 4#usize) :
    Link.mtu_for mem s (.V4 hop) = ok s.device_mtu := by
  unfold Link.mtu_for; rfl

end LinkEffect
