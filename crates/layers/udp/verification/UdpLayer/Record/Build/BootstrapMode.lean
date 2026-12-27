import FictionetLayerUdp.Groups.BootstrapMode

/-! # The builder of `fictionet_layer_udp.BootstrapMode`

The one place proofs and checks build a `BootstrapMode` from nothing
(the fields that matter as arguments, the rest defaulted), so a field the Rust
code adds changes this builder, not every proof. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpBuild

/-- A bootstrap mode set to `mode`. -/
@[simp] abbrev bootstrapMode
    {X : Type}
    (mode : Bootstrap)
    (memory : core.marker.PhantomData Unit := ()) :
    BootstrapMode X :=
  { mode := mode,
    memory := memory }

end UdpBuild
