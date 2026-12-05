import FictionetInterfaceDatagramsWithPorts.Groups.Delivered

/-! # The builder of `fictionet_interface_datagrams_with_ports.Delivered`

The one place proofs and checks build a `Delivered` from nothing
(the fields that matter as arguments, the rest defaulted), so a field the Rust
code adds changes this builder, not every proof. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace UdpBuild

/-- A datagram as delivered: ports, data, addresses, whether it carried a checksum, and the specific destination. -/
@[simp] abbrev delivered
    {Bd : Type}
    (src_port : Option U16)
    (dst_port : U16)
    (data : Bd)
    (addrs : fictionet_interface_datagrams_with_ports.IpAddrs)
    (checksummed : Bool)
    (specific_destination : Option fictionet_core.addresses.Address) :
    fictionet_interface_datagrams_with_ports.Delivered Bd :=
  { src_port := src_port,
    dst_port := dst_port,
    data := data,
    addrs := addrs,
    checksummed := checksummed,
    specific_destination := specific_destination }

end UdpBuild
