import FictionetStack.Groups.Stack_advance_link_now

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

theorem advance_link_now_eq (self : Stack R MB) :
    Stack.advance_link_now self = (
  do
    let l ←
      fictionet_layer_link.Link.advance
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        self.link self.last_now
    ok { self with link := l }) := by
  rfl

end StackEffect
