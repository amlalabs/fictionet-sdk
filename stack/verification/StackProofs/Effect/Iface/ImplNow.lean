module

public import FictionetStack.Groups.iface_InterfaceOf_impl_now
import all FictionetStack.Groups.iface_InterfaceOf_impl_now

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackEffect

/-- The clock a program reads is the interface's. -/
theorem impl_now_eq {R MB : Std.Usize} (i : iface.InterfaceOf R MB) : iface.InterfaceOf.impl.now i = ok i.now := by
  unfold iface.InterfaceOf.impl.now; rfl

end StackEffect
