import FictionetStack.Groups.iface_egress_InterfaceOf_quiet
import IpLayer.Top.Ready
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Tx.Memory

/-! # `InterfaceOf::quiet`, the one place proofs read it -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

/-- IP owes a message that it can offer at the clock of the stack. -/
def owesNow (s : Stack R MB) : Bool := IpEffect.ipReady s.ip s.last_now

theorem owesNow_empty {s : Stack R MB} (empty : s.ip.host.icmp.len = 0#usize) : owesNow s = false :=
  IpEffect.ipReady_empty (by rw [empty]; rfl)

/-- At the end of its output the egress goes on when IP has a message to send now. -/
theorem quiet_eq (s : iface.InterfaceOf R MB) (changed : Bool) :
    iface.egress.InterfaceOf.quiet s changed = ok (changed || owesNow s.stack, owesNow s.stack) := by
  unfold iface.egress.InterfaceOf.quiet owesNow
  rw [last_now_eq, bind_ok, IpEffect.ip_ready_effect, bind_ok]

end StackEffect
