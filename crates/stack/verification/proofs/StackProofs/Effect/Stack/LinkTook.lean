import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.Stack_link_took
import StackProofs.Lemmas.StackMemory
import Library

/-! # `Stack::link_took`

IP, then the transports, are told that they may send what they were told to wait for. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {im : IpMemory} {U : Type} {above : Upper U} {s s' : stackOn! lm im} {u u' : U}

/-- A run of `link_took`: IP's `unblocked`, the transports' `unblocked`, and no other field. -/
theorem link_took_ran (ran : Stack.link_took lm.mem im.mem above s u = ok (s', u')) :
    ∃ ip, fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unblocked
        (stackMem im) s.ip = ok ip ∧ above.unblocked u = ok u' ∧ s' = { s with ip } := by
  unfold Stack.link_took at ran
  obtain ⟨ip, told, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, heard, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  exact ⟨ip, told, heard, rfl⟩

/-- Both calls returned: `link_took` returns what they left. -/
theorem link_took_of {ip : StackIp im}
    (told : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unblocked
      (stackMem im) s.ip = ok ip)
    (heard : above.unblocked u = ok u') : Stack.link_took lm.mem im.mem above s u = ok ({ s with ip }, u') := by
  unfold Stack.link_took
  simp only [told, heard, Std.bind_ok]

end StackEffect
