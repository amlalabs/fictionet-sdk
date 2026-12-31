import FictionetStack.Groups.iface_InterfaceOf_addressing
import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Iface.Asked

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

/-- The addresses and routes a program reads are the ones the interface was asked for. -/
theorem addressing_eq {im : _root_.Ip.Calls.IpMemory} (i : ifaceOn! lm im) :
    iface.InterfaceOf.addressing lm.mem im.mem i = ok i.cx.asked := by
  unfold iface.InterfaceOf.addressing iface.context.Context.addressing
  exact addressing_of_eq _ _

end StackEffect
