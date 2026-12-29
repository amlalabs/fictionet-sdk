import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.Stack_set_any_ip
import StackProofs.Effect.Tx.Memory

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {im : IpMemory}

/-- `set_any_ip` hands IP the setting at the stack's clock, then copies IP's addresses. -/
theorem set_any_ip_eq (s : stackOn! lm im) (on : Bool) :
    Stack.set_any_ip lm.mem im.mem s on = (do
      let ip ← fictionet_layer_ip.Ip.set_any_ip (Tx.ipMem im) s.ip s.last_now on
      Stack.copied lm.mem im.mem { s with ip := ip }) := by
  rfl

end StackEffect
