import FictionetStack.Groups.Stack_is_ip_medium
import StackProofs.Acceptance.OnMemory

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {im : IpMemory}

/-- Whether the link carries bare IP packets. -/
theorem is_ip_medium_eq (s : stackOn! lm im) :
    Stack.is_ip_medium lm.mem im.mem s = ok (match s.link.medium with | .Ethernet => false | .Ip => true) := by
  unfold Stack.is_ip_medium
  cases s.link.medium <;> rfl

end StackEffect
