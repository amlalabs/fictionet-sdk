import FictionetStack

/-! # `InterfaceOf::now`

The one place proofs read the body of the interface's `now`. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

/-- `now` answers the clock the interface holds. -/
theorem interface_now_eq {R MB : Usize} (s : iface.InterfaceOf R MB) : iface.InterfaceOf.impl.now s = ok s.now := rfl

end StackEffect
