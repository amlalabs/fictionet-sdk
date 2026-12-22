module

public import FictionetStack.Groups.Stack_impl_addresses
import all FictionetStack.Groups.Stack_impl_addresses

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

/-- `addresses` answers the field. -/
theorem addresses_eq (s : Stack R MB) : Stack.impl.addresses s = ok s.addresses := by
  rfl

end StackEffect
