import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.tx_Stack_inside_due
import StackProofs.Lemmas.StackMemory

/-! # What it means that nothing is to settle -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace StackEffect.Tx

variable {lm : _root_.Link.Calls.LinkMemory}

/-- When there is nothing to settle, IP owes nothing, and no reassembly is over. -/
theorem idle_of_inside_due {im : IpMemory} {s : stackOn! lm im} (idle : tx.Stack.inside_due lm.mem im.mem s = ok false) :
    s.ip.host.icmp.len = 0#usize ∧ s.last_now < s.ip.reasm.earliest := by
  unfold tx.Stack.inside_due fictionet_layer_ip.reasm.Reassembly.wake at idle
  simpa using idle

#print axioms idle_of_inside_due

end StackEffect.Tx
