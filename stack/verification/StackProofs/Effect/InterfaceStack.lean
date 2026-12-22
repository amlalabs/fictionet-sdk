import FictionetStack.Groups.iface_InterfaceOf_impl_stack
import FictionetStack.Groups.iface_InterfaceOf_stack_mut

/-! # The stack an interface lends -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

/-- `InterfaceOf::stack` lends the interface's stack to read. -/
theorem interface_stack_eq (on : iface.InterfaceOf R MB) : iface.InterfaceOf.impl.stack on = ok on.stack := by
  unfold iface.InterfaceOf.impl.stack
  rfl

/-- `InterfaceOf::stack_mut` lends the interface's stack; what is left there is its stack afterwards. -/
theorem interface_stack_mut_eq (on : iface.InterfaceOf R MB) :
    iface.InterfaceOf.stack_mut on = ok (on.stack, fun left => { on with stack := left }) := by
  unfold iface.InterfaceOf.stack_mut
  rfl

end StackEffect
