import FictionetInterfaceDatagramsWithPorts.Groups.ReceivePort

/-! # The builder of `fictionet_interface_datagrams_with_ports.ReceivePort`

The one place proofs and checks build a `ReceivePort` from nothing
(the fields that matter as arguments, the rest defaulted), so a field the Rust
code adds changes this builder, not every proof. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace UdpBuild

/-- A receive port on `port`: every local address and every remote unless `address` and `remote` name one. -/
@[simp] abbrev receivePort
    (port : U16)
    (address : Option fictionet_core.addresses.Address := none)
    (remote : Option (fictionet_core.addresses.Address × U16) := none) :
    fictionet_interface_datagrams_with_ports.ReceivePort :=
  { address := address,
    port := port,
    remote := remote }

end UdpBuild
