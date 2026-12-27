import FictionetInterfaceDatagrams.Groups.PortUnreachable

/-! # The builder of `fictionet_interface_datagrams.PortUnreachable`

The one place proofs and checks build a `PortUnreachable` from nothing
(the fields that matter as arguments, the rest defaulted), so a field the Rust
code adds changes this builder, not every proof. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace UdpBuild

/-- The refusal of `datagram`: no port takes it. -/
@[simp] abbrev portUnreachable
    {D : Type}
    (datagram : D) :
    fictionet_interface_datagrams.PortUnreachable D :=
  { datagram := datagram }

end UdpBuild
