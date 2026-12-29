import FictionetStack.Groups.Stack_impl_addresses
import StackProofs.Acceptance.OnMemory

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {R MB : Usize}

/-- `addresses` answers the field. -/
theorem addresses_eq (s : stackOn! lm R MB) : Stack.impl.addresses lm.mem s = ok s.addresses := by
  rfl

end StackEffect
