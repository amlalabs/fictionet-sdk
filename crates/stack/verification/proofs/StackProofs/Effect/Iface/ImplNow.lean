import FictionetStack.Groups.iface_InterfaceOf_impl_now
import StackProofs.Acceptance.OnMemory

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

/-- The clock a program reads is the interface's. -/
theorem impl_now_eq {im : _root_.Ip.Calls.IpMemory} (i : ifaceOn! lm im) : iface.InterfaceOf.impl.now lm.mem im.mem i = ok i.now := by
  unfold iface.InterfaceOf.impl.now; rfl

end StackEffect
