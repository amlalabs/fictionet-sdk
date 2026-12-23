import FictionetLayerLink

/-! # `Link::receive_limit` reads the field -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type}

theorem receive_limit_eq (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) :
    Link.impl.receive_limit mem s = ok s.receive_limit := by
  unfold Link.impl.receive_limit
  rfl

end LinkEffect
