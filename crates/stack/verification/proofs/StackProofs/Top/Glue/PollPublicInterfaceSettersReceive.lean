import StackProofs.Acceptance.OnMemory
import FictionetStack
import LinkLayer.Top.ReceiveLimit

/-! The public receive limit: the setter stores the octet count it is given, with no bound of its
own. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- `i` with the receive limit `limit` and everything else kept. -/
abbrev withReceiveLimit (i : ifaceOn! lm im) (limit : Usize) : ifaceOn! lm im :=
  { i with stack := { i.stack with link := LinkLayerTop.limited limit i.stack.link } }

/-- The stack's call is the link's. -/
theorem stack_set_receive_limit_call {before after : stackOn! lm im} {limit : Usize}
    (ran : Stack.set_receive_limit lm.mem im.mem before limit = ok after) :
    Link.set_receive_limit lm.mem before.link limit = ok after.link := by
  unfold Stack.set_receive_limit at ran
  obtain ⟨_, set, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  exact set

/-- The public call stores exactly `limit`. -/
theorem interface_set_receive_limit (i : ifaceOn! lm im) (limit : Usize) :
    iface.settings.InterfaceOf.set_receive_limit lm.mem im.mem i limit = ok (withReceiveLimit i limit) := by
  simp only [iface.settings.InterfaceOf.set_receive_limit, Stack.set_receive_limit, LinkLayerTop.set_receive_limit_eq,
    bind_ok]

/-- The limit an interface has, set again. -/
theorem interface_set_receive_limit_kept (i : ifaceOn! lm im) :
    iface.settings.InterfaceOf.set_receive_limit lm.mem im.mem i i.stack.link.receive_limit = ok i := by
  rw [interface_set_receive_limit, withReceiveLimit,
    LinkLayerTop.limited_same (LinkLayerTop.receive_limit_eq lm.mem i.stack.link)]

end StackGlue.Poll
