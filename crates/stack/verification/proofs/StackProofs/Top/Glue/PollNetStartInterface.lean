import StackProofs.Acceptance.PublicNetStart
import StackProofs.Effect.Stack.SetReceiveLimit
import StackProofs.Top.Glue.PollPublicInterfaceSettersReceive

/-! # The interface a program starts with -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {state : p.State} (start : PublicNetStart p state)
include start

theorem PublicNetStart.iface : state.ifaceState = withReceiveLimit start.fresh start.receiveLimit :=
  Library.ok_inj (start.limited.symm.trans (interface_set_receive_limit _ _))

theorem PublicNetStart.stackLimited :
    Stack.set_receive_limit p.link.mem p.ip.mem start.fresh.stack start.receiveLimit = ok state.ifaceState.stack := by
  rw [start.iface]
  exact StackEffect.set_receive_limit_eq _ _

end StackGlue.Poll
