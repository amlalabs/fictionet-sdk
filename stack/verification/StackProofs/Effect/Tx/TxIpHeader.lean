module

public import FictionetStack.Groups.tx_Stack_tx_ip_header
import all FictionetStack.Groups.tx_Stack_tx_ip_header

@[expose] public section

/-! # `tx_ip_header`: the header a datagram would leave with -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

variable {R MB : Usize}

/-- The header does not depend on whose turn it is. -/
theorem tx_ip_header_turn (s : Stack R MB) (turn : fictionet_core.layer.Turn)
    (request : fictionet_interface_datagrams.IpSend U32 Unit) :
    tx.Stack.tx_ip_header { s with turn := turn } request = tx.Stack.tx_ip_header s request := by
  rfl

end StackEffect.Tx
