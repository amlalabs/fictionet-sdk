module

public import FictionetStack.Groups.Stack_clamped_now

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

theorem clamped_now_eq
  (self : Stack R MB) (raw_now_ms : Std.U64) :
    Stack.clamped_now self raw_now_ms = (
  do
    if raw_now_ms < self.last_now
    then ok self.last_now
    else ok raw_now_ms) := by
  rfl

end StackEffect
