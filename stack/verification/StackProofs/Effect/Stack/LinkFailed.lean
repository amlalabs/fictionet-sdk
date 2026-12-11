module

public import FictionetStack.Groups.Stack_impl_link_failed

@[expose] public section

/-! The exact result equation for `link_failed`. This is its defining proof. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

theorem link_failed_eq (self : Stack R MB) :
    Stack.impl.link_failed self =
  (do
      ok self.link_failed) := by
  rfl

end StackEffect
