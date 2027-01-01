import FictionetLayerLink

/-! # A link with another receive limit -/

open Aeneas Aeneas.Std fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerTop

/-- The link that `Link::set_receive_limit` leaves. -/
@[irreducible] def limited {M A N O N6 R6 D6 Ow OU : Type} (limit : Usize) (s : Link M A N O N6 R6 D6 Ow OU) :
    Link M A N O N6 R6 D6 Ow OU :=
  { s with receive_limit := limit }

end LinkLayerTop
