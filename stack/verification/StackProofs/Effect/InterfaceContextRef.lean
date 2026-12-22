import FictionetStack.Groups.iface_InterfaceOf_context_ref

/-! # The context an interface lends -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

/-- `InterfaceOf::context_ref` lends the interface's context to read. -/
theorem interface_context_ref_eq {R MB : Usize} (on : iface.InterfaceOf R MB) :
    iface.InterfaceOf.context_ref on = ok on.cx := by
  unfold iface.InterfaceOf.context_ref
  rfl

end StackEffect
