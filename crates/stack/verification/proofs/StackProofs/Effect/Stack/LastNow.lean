import FictionetStack.Groups.Stack_impl_last_now
import StackProofs.Acceptance.OnMemory

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {im : IpMemory}

/-- `last_now` answers the field. -/
theorem last_now_eq (s : stackOn! lm im) : Stack.impl.last_now lm.mem im.mem s = ok s.last_now := by
  rfl

end StackEffect
