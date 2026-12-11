module

public import FictionetStack.Groups.Stack_any_ip

@[expose] public section

/-! The exact result equation for `any_ip`. This is its defining proof. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

theorem any_ip_eq (self : Stack R MB) :
    Stack.any_ip self =
  (do
      ok self.ip.host.config.any_ip) := by
  rfl

end StackEffect
