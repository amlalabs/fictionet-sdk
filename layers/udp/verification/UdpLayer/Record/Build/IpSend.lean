import FictionetInterfaceDatagrams.Groups.IpSend

/-! # The builder of `fictionet_interface_datagrams.IpSend`

The one place proofs and checks build a `IpSend` from nothing
(the fields that matter as arguments, the rest defaulted), so a field the Rust
code adds changes this builder, not every proof. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace UdpBuild

/-- A send to IP (no receiver limit, not initializing, by default). -/
@[simp] abbrev ipSend
    {Bd O : Type}
    (source : fictionet_core.addresses.Address)
    (destination : fictionet_core.addresses.Address)
    (protocol : U8)
    (tos : U8)
    (hop_limit : Option U8)
    (dont_fragment : Bool)
    (options : O)
    (payload : Bd)
    (receiver_limit : Option U32 := none)
    (initializing : Bool := false) :
    fictionet_interface_datagrams.IpSend Bd O :=
  { source := source,
    destination := destination,
    protocol := protocol,
    tos := tos,
    hop_limit := hop_limit,
    dont_fragment := dont_fragment,
    options := options,
    payload := payload,
    receiver_limit := receiver_limit,
    initializing := initializing }

end UdpBuild
