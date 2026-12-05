import FictionetInterfaceDatagramsWithPorts.Groups.IpAddrs

/-! # The builder of `fictionet_interface_datagrams_with_ports.IpAddrs`

The one place proofs and checks build a `IpAddrs` from nothing
(the fields that matter as arguments, the rest defaulted), so a field the Rust
code adds changes this builder, not every proof. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace UdpBuild

/-- A source and destination address. -/
@[simp] abbrev ipAddrs
    (src : fictionet_core.addresses.Address)
    (dst : fictionet_core.addresses.Address) :
    fictionet_interface_datagrams_with_ports.IpAddrs :=
  { src := src,
    dst := dst }

end UdpBuild
