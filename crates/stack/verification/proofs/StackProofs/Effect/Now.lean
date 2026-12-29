import StackProofs.Acceptance.OnMemory
import FictionetStack

/-! # `InterfaceOf::now`

The one place proofs read the body of the interface's `now`. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

/-- `now` answers the clock the interface holds. -/
theorem interface_now_eq {R MB : Usize} (s : ifaceOn! lm R MB) : iface.InterfaceOf.impl.now lm.mem s = ok s.now := rfl

end StackEffect
