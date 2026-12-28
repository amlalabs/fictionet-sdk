import FictionetLayerUdp.Groups.WaitV6

/-! # The builder of `fictionet_layer_udp.Meta`

The one place proofs and checks build a `Meta` from nothing
(the fields that matter as arguments, the rest defaulted), so a field the Rust
code adds changes this builder, not every proof. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpBuild

/-- A queue entry: its addresses and port, where its octets sit in the payload ring, what kind of entry it is and the lookup it waits for, none by default. -/
@[simp] abbrev queueMeta
    («local» : fictionet_core.addresses.Address)
    (remote : fictionet_core.addresses.Address)
    (port : U16)
    (offset : Usize)
    (len : Usize)
    (entry : Entry)
    (wait_v6 : WaitV6 := .None) :
    Meta :=
  { «local» := «local»,
    remote := remote,
    port := port,
    offset := offset,
    len := len,
    entry := entry,
    wait_v6 := wait_v6 }

end UdpBuild
