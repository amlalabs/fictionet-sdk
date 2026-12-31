import FictionetLayerUdp.Groups.memory_HostConfig

/-! # The builder of `fictionet_layer_udp.memory.HostConfig`

The one place proofs and checks build a `HostConfig` from nothing
(the fields that matter as arguments, the rest defaulted), so a field the Rust
code adds changes this builder, not every proof. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpBuild

/-- A host configuration: source addresses (the ephemeral ports' key all zero by default). -/
@[simp] abbrev hostConfig
    (source4 : U32)
    (source6 : U128)
    (ephemeral_key : Std.Array U8 32#usize := Std.Array.repeat 32#usize 0#u8) :
    memory.HostConfig :=
  { source4 := source4,
    source6 := source6,
    ephemeral_key := ephemeral_key }

end UdpBuild
