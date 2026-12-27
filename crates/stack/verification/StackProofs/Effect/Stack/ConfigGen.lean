module

public import FictionetStack.Groups.Stack_impl_config_gen
import all FictionetStack.Groups.Stack_impl_config_gen

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

/-- `config_gen` answers the field. -/
theorem config_gen_eq (s : Stack R MB) : Stack.impl.config_gen s = ok s.config_gen := by
  rfl

end StackEffect
