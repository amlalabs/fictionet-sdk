import FictionetStack.Groups.Stack_deliver_short_eth_loop

/-! # Frame delivery delegation
The equation records the translated call directly. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

theorem deliver_frame_slow_eq {U : Type _} (inst : Upper U) (s : Stack R MB) (upper : U)
    (frame : Slice U8) :
    Stack.deliver_frame_slow inst s upper frame = Stack.deliver_frame inst s upper frame := rfl

end StackEffect
