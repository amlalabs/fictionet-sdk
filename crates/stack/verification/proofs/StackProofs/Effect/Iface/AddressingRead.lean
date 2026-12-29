import FictionetStack.Groups.iface_InterfaceOf_addressing
import StackProofs.Acceptance.OnMemory

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

/-- The addresses and routes a program reads are the ones the interface holds. -/
theorem addressing_eq {R MB : Std.Usize} (i : ifaceOn! lm R MB) :
    iface.InterfaceOf.addressing lm.mem i = ok i.cx.addressing := by
  unfold iface.InterfaceOf.addressing; rfl

end StackEffect
