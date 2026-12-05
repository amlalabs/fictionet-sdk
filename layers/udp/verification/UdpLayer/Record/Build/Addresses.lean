import FictionetLayerUdp.Groups.memory_Addresses

/-! # The builder of `fictionet_layer_udp.memory.Addresses`

The one place proofs and checks build a `Addresses` from nothing
(the fields that matter as arguments, the rest defaulted), so a field the Rust
code adds changes this builder, not every proof. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpBuild

/-- The host's other addresses (not every address, by default). -/
@[simp] abbrev addresses
    (v4 : Std.Array U32 4#usize)
    (v6 : Std.Array U128 4#usize)
    (any_ip : Bool := false) :
    memory.Addresses :=
  { v4 := v4,
    v6 := v6,
    any_ip := any_ip }

end UdpBuild
