module

public import FictionetStack.Groups.Stack_is_ip_medium

@[expose] public section

/-! The exact result equation for `is_ip_medium`. This is its defining proof. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

theorem is_ip_medium_eq (self : Stack R MB) :
    Stack.is_ip_medium self =
  (do
      match self.link.medium with
      | fictionet_layer_link.Medium.Ethernet => ok false
      | fictionet_layer_link.Medium.Ip => ok true) := by
  rfl

end StackEffect
