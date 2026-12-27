import FictionetStack.Groups.Stack_lower_wake
import FictionetStack.Groups.Stack_poll_delay_ms
import FictionetStack.Groups.Stack_next_poll_ms

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

theorem next_poll_ms_eq
  (self : Stack R MB) (raw_now_ms : Std.U64) (transport_wake : Std.U64) :
    Stack.next_poll_ms self raw_now_ms transport_wake = (
  do
    let now ← Stack.clamped_now self raw_now_ms
    let a ← Stack.lower_wake self
    let «at» ← if a < transport_wake
                   then ok a
                   else ok transport_wake
    if «at» = core.num.U64.MAX
    then ok none
    else if «at» < now
         then ok (some now)
         else ok (some «at»)) := by
  rfl

end StackEffect
