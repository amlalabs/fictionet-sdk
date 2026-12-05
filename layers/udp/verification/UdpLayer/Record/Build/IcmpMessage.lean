import FictionetInterfaceDatagrams.Groups.IcmpMessage

/-! # The builder of `fictionet_interface_datagrams.IcmpMessage`

The one place proofs and checks build a `IcmpMessage` from nothing
(the fields that matter as arguments, the rest defaulted), so a field the Rust
code adds changes this builder, not every proof. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace UdpBuild

/-- An ICMP message: type, code and the four octets after the checksum. -/
@[simp] abbrev icmpMessage
    (kind : U8)
    (code : U8)
    (rest : Std.Array U8 4#usize) :
    fictionet_interface_datagrams.IcmpMessage :=
  { kind := kind,
    code := code,
    rest := rest }

end UdpBuild
