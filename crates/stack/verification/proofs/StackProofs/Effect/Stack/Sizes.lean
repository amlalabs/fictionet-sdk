import FictionetStack.Groups.Stack_impl_sizes
import StackProofs.Acceptance.OnMemory

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {im : IpMemory}

/-- `sizes` answers the field. -/
theorem sizes_eq (s : stackOn! lm im) : Stack.impl.sizes lm.mem im.mem s = ok s.sizes := by
  rfl

end StackEffect
