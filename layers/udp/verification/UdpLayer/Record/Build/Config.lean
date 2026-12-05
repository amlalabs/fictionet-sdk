import FictionetLayerUdp.Groups.memory_Config

/-! # The builder of `fictionet_layer_udp.memory.Config`

The one place proofs and checks build a `Config` from nothing
(the fields that matter as arguments, the rest defaulted), so a field the Rust
code adds changes this builder, not every proof. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpBuild

/-- A queue configuration: sockets, entries per queue and payload octets per queue. -/
@[simp] abbrev config
    (sockets : Usize)
    (entries : Usize)
    (payload_bytes : Usize) :
    memory.Config :=
  { sockets := sockets,
    entries := entries,
    payload_bytes := payload_bytes }

end UdpBuild
