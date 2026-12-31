import FictionetLayerUdp.Groups.memory_Config

/-! # The builder of `fictionet_layer_udp.memory.Config`

The one place proofs and checks build a `Config` from nothing
(the fields that matter as arguments, the rest defaulted), so a field the Rust
code adds changes this builder, not every proof. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpBuild

/-- A configuration for this many sockets. -/
@[simp] abbrev config
    (sockets : Usize) :
    memory.Config :=
  { sockets := sockets }

end UdpBuild
