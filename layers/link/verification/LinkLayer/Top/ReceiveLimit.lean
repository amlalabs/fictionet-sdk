import LinkLayer.Effect.SetReceiveLimit

/-! # What Link's receive limit setter does, for the stack -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerTop

variable {M A N O N6 R6 D6 Ow OU : Type}

/-- The setter stores the limit it is given and changes nothing else. -/
theorem set_receive_limit_eq (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU)
    (limit : Usize) : Link.set_receive_limit mem s limit = ok { s with receive_limit := limit } :=
  LinkEffect.set_receive_limit_eq mem s limit

#print axioms set_receive_limit_eq

end LinkLayerTop
