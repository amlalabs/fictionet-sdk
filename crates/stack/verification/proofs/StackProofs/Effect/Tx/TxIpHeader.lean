import FictionetStack.Groups.tx_Stack_tx_ip_header
import StackProofs.Acceptance.OnMemory

/-! # `tx_ip_header`: the header a datagram would leave with -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect.Tx

variable {im : IpMemory}

/-- The header does not depend on whose turn it is. -/
theorem tx_ip_header_turn (s : stackOn! lm im) (turn : fictionet_core.layer.Turn)
    (request : fictionet_interface_datagrams.IpSend U32 Unit) :
    tx.Stack.tx_ip_header lm.mem im.mem { s with turn := turn } request = tx.Stack.tx_ip_header lm.mem im.mem s request := by
  rfl

end StackEffect.Tx
