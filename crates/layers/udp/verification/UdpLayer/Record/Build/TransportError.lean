import FictionetInterfaceDatagrams.Groups.Control

/-! # The builder of `fictionet_interface_datagrams.TransportError`

The one place proofs and checks build a `TransportError` from nothing
(the fields that matter as arguments, the rest defaulted), so a field the Rust
code adds changes this builder, not every proof. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace UdpBuild

/-- An ICMP error for a transport protocol: its control part, the protocol, the quoted headers and octets, and the message. -/
@[simp] abbrev transportError
    {Bd Mg : Type}
    (control : fictionet_interface_datagrams.Control Bd)
    (protocol : U8)
    (original_header : Bd)
    (quoted : Bd)
    (message : Mg) :
    fictionet_interface_datagrams.TransportError Bd Mg :=
  { control := control,
    protocol := protocol,
    original_header := original_header,
    quoted := quoted,
    message := message }

end UdpBuild
