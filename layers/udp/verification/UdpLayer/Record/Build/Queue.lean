import FictionetLayerUdp.Groups.Queue
import FictionetLayerUdp.Groups.Queue_place

/-! # The builder of `fictionet_layer_udp.Queue`

The one place proofs and checks build a `Queue` from nothing
(the fields that matter as arguments, the rest defaulted), so a field the Rust
code adds changes this builder, not every proof. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpBuild

/-- A queue on `meta` and `payload` (empty, at the start, by default). -/
@[simp] abbrev queue
    {M P : Type}
    («meta» : M)
    (payload : P)
    (start : Usize := 0#usize)
    (len : Usize := 0#usize)
    (tail : Usize := 0#usize) :
    Queue M P :=
  { «meta» := «meta»,
    payload := payload,
    start := start,
    len := len,
    tail := tail }

end UdpBuild
