module

public import FictionetStack.Groups.Stack_is_ip_medium
import all FictionetStack.Groups.Stack_is_ip_medium

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

/-- Whether the link carries bare IP packets. -/
theorem is_ip_medium_eq (s : Stack R MB) :
    Stack.is_ip_medium s = ok (match s.link.medium with | .Ethernet => false | .Ip => true) := by
  unfold Stack.is_ip_medium
  cases s.link.medium <;> rfl

end StackEffect
