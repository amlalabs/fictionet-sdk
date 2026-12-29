import FictionetStack.Groups.Stack_impl_sizes
import StackProofs.Acceptance.OnMemory

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {R MB : Usize}

/-- `sizes` answers the field. -/
theorem sizes_eq (s : stackOn! lm R MB) : Stack.impl.sizes lm.mem s = ok s.sizes := by
  rfl

end StackEffect
