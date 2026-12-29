import FictionetStack.Groups.tx_Stack_tcp_first
import StackProofs.Acceptance.OnMemory

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect.Tx

variable {im : IpMemory}

/-- Whether TCP has the next turn. -/
theorem tcp_first_eq (s : stackOn! lm im) :
    tx.Stack.tcp_first lm.mem im.mem s = ok (match s.turn with | .First => true | .Second => false) := by
  unfold tx.Stack.tcp_first
  cases s.turn <;> rfl

end StackEffect.Tx
