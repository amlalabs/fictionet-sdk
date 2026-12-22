import FictionetLayerUdp.Groups.memory_Addresses
import FictionetLayerUdp.Groups.memory_Addresses_Insts_Fictionet_layer_udpMemoryAddressList_any_ip

/-! # The builder of `fictionet_layer_udp.memory.Addresses`

The one place proofs and checks build a `Addresses` from nothing
(the fields that matter as arguments, the rest defaulted), so a field the Rust
code adds changes this builder, not every proof. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpBuild

/-- The host's other addresses (not every address, by default). -/
@[simp] abbrev addresses
    {V4 V6 : Type}
    (v4 : V4)
    (v6 : V6)
    (any_ip : Bool := false) :
    memory.Addresses V4 V6 :=
  { v4 := v4,
    v6 := v6,
    any_ip := any_ip }

end UdpBuild
