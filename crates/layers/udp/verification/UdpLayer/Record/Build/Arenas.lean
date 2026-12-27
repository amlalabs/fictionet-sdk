import FictionetLayerUdp.Groups.memory_Arenas

/-! # The builder of `fictionet_layer_udp.memory.Arenas`

The one place proofs and checks build a `Arenas` from nothing
(the fields that matter as arguments, the rest defaulted), so a field the Rust
code adds changes this builder, not every proof. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpBuild

/-- The arenas: the socket rows and the address set. -/
@[simp] abbrev arenas
    {X M P R AD : Type}
    (rows : R)
    (addresses : AD) :
    memory.Arenas X M P R AD :=
  { rows := rows,
    addresses := addresses }

end UdpBuild
