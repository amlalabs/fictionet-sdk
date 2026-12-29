import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Tx.LinkIpChain
import FictionetStack.Groups.tx_LinkPlan
import FictionetStack.Groups.tx_Stack_needs_ip_drain
import FictionetStack.Groups.tx_Stack_needs_link_drain
import FictionetStack.Groups.Stack_lower_wake
import FictionetStack.Groups.tx_LinkPlan_Insts_CoreCloneClone_clone
import FictionetStack.Groups.tx_Stack_prepare_lower_ip
import FictionetStack.Groups.tx_Stack_prepare_lower_link
import FictionetStack.Groups.tx_Stack_prepare_lower
import FictionetStack.Groups.Upper

/-! # The stack's lower preparation and the Link/IP `Chain`: ready cases -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack fictionet_core
set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackDriven.Prepare

open StackEffect.Tx (ipMem)

variable {im : IpMemory}

/-- The fast lower wake is the actual Link/IP chain wake, for every pending header. -/
theorem lower_wake_chain (s : stackOn! lm im) (pending : _) :
    Stack.lower_wake lm.mem im.mem s = chainWake lm im ⟨s.link, s.ip, pending⟩ := by
  rfl

end StackDriven.Prepare

#print axioms StackDriven.Prepare.lower_wake_chain
