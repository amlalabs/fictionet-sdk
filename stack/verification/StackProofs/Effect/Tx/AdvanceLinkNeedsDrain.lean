import FictionetStack.Groups.tx_Stack_advance_link_needs_drain

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

variable {R MB : Usize}

theorem advance_link_needs_drain_eq
  (self : Stack R MB) :
    tx.Stack.advance_link_needs_drain self = (do
  let l ←
    fictionet_layer_link.Link.advance
      fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      self.link self.last_now
  ok ((l.owed_len > 0#usize) || (self.last_now >= self.link_due),
    { self with link := l })
  ) := by
  rfl

end StackEffect.Tx
