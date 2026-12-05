import FictionetInterfaceDatagrams.Groups.Control

/-! # The builder of `fictionet_interface_datagrams.Control`

The one place proofs and checks build a `Control` from nothing
(the fields that matter as arguments, the rest defaulted), so a field the Rust
code adds changes this builder, not every proof. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace UdpBuild

/-- The control part of an ICMP message as IP hands it up. -/
@[simp] abbrev control
    {Bd : Type}
    (source : fictionet_core.addresses.Address)
    (destination : fictionet_core.addresses.Address)
    (hop_limit : U8)
    (fragment_header : Bool)
    (header : Bd)
    (spec_dest : Option fictionet_core.addresses.Address)
    (bytes : Bd) :
    fictionet_interface_datagrams.Control Bd :=
  { source := source,
    destination := destination,
    hop_limit := hop_limit,
    fragment_header := fragment_header,
    header := header,
    spec_dest := spec_dest,
    bytes := bytes }

end UdpBuild
