module

public import FictionetStack.Groups.Stack_impl_sizes
import all FictionetStack.Groups.Stack_impl_sizes

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

/-- `sizes` answers the field. -/
theorem sizes_eq (s : Stack R MB) : Stack.impl.sizes s = ok s.sizes := by
  rfl

end StackEffect
