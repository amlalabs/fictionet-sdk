import FictionetStack.Groups.tx_Stack_tcp_first
import StackProofs.Acceptance.OnMemory

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect.Tx

variable {R MB : Usize}

/-- Whether TCP has the next turn. -/
theorem tcp_first_eq (s : stackOn! lm R MB) :
    tx.Stack.tcp_first lm.mem s = ok (match s.turn with | .First => true | .Second => false) := by
  unfold tx.Stack.tcp_first
  cases s.turn <;> rfl

end StackEffect.Tx
