module

public import FictionetStack.Groups.Stack_impl_last_now
import all FictionetStack.Groups.Stack_impl_last_now

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

/-- `last_now` answers the field. -/
theorem last_now_eq (s : Stack R MB) : Stack.impl.last_now s = ok s.last_now := by
  rfl

end StackEffect
