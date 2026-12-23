import FictionetLayerLink
import Library
import LinkLayer.Record.SameTactic

/-! # `Link::set_receive_limit`: the parts it changes

`Link::set_receive_limit` sets the receive limit, and keeps every other
part of the link. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type}

/-- `Link::set_receive_limit` stores the limit it is given. -/
theorem set_receive_limit_eq (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU)
    (limit : Usize) : Link.set_receive_limit mem s limit = ok { s with receive_limit := limit } := by
  unfold Link.set_receive_limit
  rfl

/-- `Link::set_receive_limit` changes the receive limit alone. -/
theorem set_receive_limit_keeps_parts (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {limit : Usize}
    (run : Link.set_receive_limit mem s limit = ok s') :
    LinkRecord.Keeps [.receiveLimit] s s' := by
  rw [set_receive_limit_eq] at run
  cases Library.ok_inj run
  frame_same

end LinkEffect
