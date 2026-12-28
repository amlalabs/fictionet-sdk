import FictionetLayerUdp.Groups.Socket

/-! # The builder of `fictionet_layer_udp.Socket`

The one place proofs and checks build a `Socket` from nothing
(the fields that matter as arguments, the rest defaulted), so a field the Rust
code adds changes this builder, not every proof. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpBuild

/-- A socket on `port` with queues `rx` and `tx`: by default no datagram put off, every local address and remote, sources not checked, no bootstrap mode. -/
@[simp] abbrev socket
    {M P : Type}
    (port : U16)
    (rx : Queue M P)
    (tx : Queue M P)
    (waiting : Usize := 0#usize)
    (address : Option fictionet_core.addresses.Address := none)
    (checked4 : SourceCheck := SourceCheck.Unchecked)
    (checked6 : SourceCheck := SourceCheck.Unchecked)
    (remote : Option (fictionet_core.addresses.Address × U16) := none)
    (bootstrap : Bootstrap := Bootstrap.Off) :
    Socket M P :=
  { port := port,
    waiting := waiting,
    address := address,
    checked4 := checked4,
    checked6 := checked6,
    remote := remote,
    bootstrap := bootstrap,
    rx := rx,
    tx := tx }

end UdpBuild
