import FictionetStack.Groups.Stack_impl_addresses
import StackProofs.Acceptance.OnMemory

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {im : IpMemory}

/-- `addresses` answers the field. -/
theorem addresses_eq (s : stackOn! lm im) : Stack.impl.addresses lm.mem im.mem s = ok s.addresses := by
  rfl

end StackEffect
