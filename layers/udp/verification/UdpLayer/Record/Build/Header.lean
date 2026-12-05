import FictionetCore.Groups.layer_Header

/-! # The builder of `fictionet_core.layer.Header`

The one place proofs and checks build a `Header` from nothing
(the fields that matter as arguments, the rest defaulted), so a field the Rust
code adds changes this builder, not every proof. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace UdpBuild

/-- The header a layer asks the layer below to leave room for: `len` octets for `requested` (`least` `0` by default). -/
@[simp] abbrev header
    {R : Type}
    (len : Usize)
    (requested : R)
    (least : Usize := 0#usize) :
    fictionet_core.layer.Header R :=
  { len := len,
    requested := requested,
    least := least }

end UdpBuild
