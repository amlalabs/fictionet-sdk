import FictionetStack.Groups.Stack_impl_config_gen
import StackProofs.Acceptance.OnMemory

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {im : IpMemory}

/-- `config_gen` answers the field. -/
theorem config_gen_eq (s : stackOn! lm im) : Stack.impl.config_gen lm.mem im.mem s = ok s.config_gen := by
  rfl

end StackEffect
