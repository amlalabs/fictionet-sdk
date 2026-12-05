import FictionetInterfaceDatagramsWithPorts.Groups.Held

/-! # The builder of `fictionet_interface_datagrams_with_ports.Held`

The one place proofs and checks build a `Held` from nothing
(the fields that matter as arguments, the rest defaulted), so a field the Rust
code adds changes this builder, not every proof. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace UdpBuild

/-- A datagram held for a receive port, with its options (no type of service by default). -/
@[simp] abbrev held
    {Bd : Type}
    (port : fictionet_interface_datagrams_with_ports.ReceivePort)
    (datagram : fictionet_interface_datagrams_with_ports.Delivered Bd)
    (options : Bd)
    (tos : Option U8 := none) :
    fictionet_interface_datagrams_with_ports.Held Bd :=
  { port := port,
    datagram := datagram,
    options := options,
    tos := tos }

end UdpBuild
