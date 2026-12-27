import FictionetStack.Groups.iface_InterfaceOf_context_and_stack

/-! # The context an interface lends to `connect`, with its stack -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

/-- `InterfaceOf::context_and_stack` lends the interface's context and shows its stack; what is left there is the
interface's. -/
theorem interface_context_and_stack_eq {R MB : Usize} (s : iface.InterfaceOf R MB) :
    iface.InterfaceOf.context_and_stack s = ok ((s.cx, s.stack), fun left => { s with cx := left }) := by
  unfold iface.InterfaceOf.context_and_stack
  rfl

end StackEffect
