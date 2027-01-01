import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.Stack_lower_wake
import Library
import StackProofs.Effect.Tx.Memory

/-! # When the layers below the transports have something to do -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {im : IpMemory} {self : stackOn! lm im} {link ip : U64}

/-- At once while IP owes the host itself a message, and else the lesser of Link's and IP's wakes. -/
theorem lower_wake_eq {place : Usize}
    (linkRun : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake lm.mem self.link = ok link)
    (ipRun : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wake im.mem self.ip = ok ip)
    (first : tx.Stack.first_owed_inside lm.mem im.mem self = ok place) :
    Stack.lower_wake lm.mem im.mem self = ok (if place < self.ip.host.icmp.len then 0#u64 else if link < ip then link else ip) := by
  unfold Stack.lower_wake tx.Stack.owes_inside
  rw [first, bind_ok]
  by_cases owed : place < self.ip.host.icmp.len
  · simp [owed]
  · simp [owed, linkRun, ipRun, ← apply_ite ok]

/-- With no message owed. -/
theorem lower_wake_idle
    (linkRun : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake lm.mem self.link = ok link)
    (ipRun : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wake im.mem self.ip = ok ip)
    (none_ : self.ip.host.icmp.len = 0#usize) : Stack.lower_wake lm.mem im.mem self = ok (if link < ip then link else ip) := by
  have idle : ¬ 0#usize < self.ip.host.icmp.len := by rw [none_]; exact lt_irrefl _
  rw [lower_wake_eq linkRun ipRun (place := 0#usize) (by
    unfold tx.Stack.first_owed_inside; rw [tx.Stack.first_owed_inside_loop, ite_eq_right idle]), ite_eq_right idle]

end StackEffect
