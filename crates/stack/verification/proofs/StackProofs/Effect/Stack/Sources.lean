import FictionetStack.Groups.Stack_impl_sources
import StackProofs.Acceptance.OnMemory

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {R MB : Usize}

/-- `sources` answers the field. -/
theorem sources_eq (s : stackOn! lm R MB) : Stack.impl.sources lm.mem s = ok s.sources := by
  rfl

end StackEffect
