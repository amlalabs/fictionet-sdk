import StackProofs.Acceptance.OnMemory
import FictionetStack

/-! # `InterfaceOf::now`

The one place proofs read the body of the interface's `now`. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

/-- `now` answers the clock the interface holds. -/
theorem interface_now_eq {im : IpMemory} (s : ifaceOn! lm im) : iface.InterfaceOf.impl.now lm.mem im.mem s = ok s.now := rfl

end StackEffect
