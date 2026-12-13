module

public import FictionetStack.Groups.Stack_clamped_now

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

theorem advance_clock_eq
  (self : Stack R MB) (raw_now_ms : Std.U64) :
    Stack.advance_clock self raw_now_ms = (
  do
    let now ← Stack.clamped_now self raw_now_ms
    ok (now, { self with last_now := now })) := by
  rfl

end StackEffect
