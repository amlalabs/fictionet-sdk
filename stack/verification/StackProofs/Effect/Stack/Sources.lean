module

public import FictionetStack.Groups.Stack_impl_sources
import all FictionetStack.Groups.Stack_impl_sources

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

/-- `sources` answers the field. -/
theorem sources_eq (s : Stack R MB) : Stack.impl.sources s = ok s.sources := by
  rfl

end StackEffect
