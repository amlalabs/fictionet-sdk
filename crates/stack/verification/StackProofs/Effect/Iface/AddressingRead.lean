module

public import FictionetStack.Groups.iface_InterfaceOf_addressing
import all FictionetStack.Groups.iface_InterfaceOf_addressing

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackEffect

/-- The addresses and routes a program reads are the ones the interface holds. -/
theorem addressing_eq {R MB : Std.Usize} (i : iface.InterfaceOf R MB) :
    iface.InterfaceOf.addressing i = ok i.cx.addressing := by
  unfold iface.InterfaceOf.addressing; rfl

end StackEffect
