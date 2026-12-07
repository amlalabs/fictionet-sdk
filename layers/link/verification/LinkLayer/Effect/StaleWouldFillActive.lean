import FictionetLayerLink

/-! # `Link::stale_would_fill_active` for an IPv4 hop

`stale_would_fill_active` answers whether sending to an IPv6 next hop would
start NUD and fill the last active Neighbor Cache slot (RFC 4861 section
7.3.3). `stale_v4` states it for an IPv4 hop. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- An IPv4 hop never fills the IPv6 cache: `stale_would_fill_active`
answers `false` for it without reading anything. -/
theorem stale_v4 (s : Link M A N O N6 R6 D6 Ow OU) (a : Std.Array U8 4#usize) :
    Link.stale_would_fill_active mem s (.V4 a) = ok false := by
  unfold Link.stale_would_fill_active
  rfl

end LinkEffect
