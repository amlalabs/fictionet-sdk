module

public import FictionetStack.Groups.tx_Stack_tcp_first
import all FictionetStack.Groups.tx_Stack_tcp_first

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

variable {R MB : Usize}

/-- Whether TCP has the next turn. -/
theorem tcp_first_eq (s : Stack R MB) :
    tx.Stack.tcp_first s = ok (match s.turn with | .First => true | .Second => false) := by
  unfold tx.Stack.tcp_first
  cases s.turn <;> rfl

end StackEffect.Tx
