import FictionetStack.Groups.iface_InterfaceOf_context

/-! # The context an interface lends to `connect` -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

/-- `InterfaceOf::context` lends the interface's context; what is left there is the interface's. -/
theorem interface_context_eq {R MB : Usize} (s : iface.InterfaceOf R MB) :
    iface.InterfaceOf.context s = ok (s.cx, fun left => { s with cx := left }) := by
  unfold iface.InterfaceOf.context
  rfl

end StackEffect
