import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.Stack_learn_neighbour4
import StackProofs.Effect.Stack.LinkTook
import StackProofs.Effect.Stack.SyncLinkDue

/-! # `Stack::learn_neighbour4`

Link learns the pair at the stack's clock, as from an ARP packet that is no announcement, but in a full table
also in the place of a lookup whose request is not written yet (`Insert::Yes`). The stack notes
when Link is next due. Then IP and the transports are told that they may send (`Stack::link_took`), as after an
ARP packet Link took. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {im : IpMemory} {U : Type} {above : Upper U} {s s' : stackOn! lm im} {u u' : U} {address : U32}
  {mac : Std.Array U8 6#usize}

/-- A run of `learn_neighbour4`: Link's `learn`, the time Link is next due, IP's `unblocked`, the
transports' `unblocked`, and no other field. -/
theorem learn_neighbour4_ran (ran : Stack.learn_neighbour4 lm.mem im.mem above s u address mac = ok (s', u')) :
    ∃ merged link ip,
      fictionet_layer_link.Link.learn
        lm.mem
        s.link address mac s.last_now .Yes .Told = ok (merged, link) ∧
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unblocked
        (stackMem im) s.ip = ok ip ∧
      above.unblocked u = ok u' ∧
      s' = { s with link, ip, link_due := if link.due < link.arp_due then link.due else link.arp_due } := by
  unfold Stack.learn_neighbour4 at ran
  obtain ⟨⟨merged, link⟩, learned, ran⟩ := Library.bind_ok_inv ran
  simp only [sync_link_due_run, Std.bind_ok] at ran
  obtain ⟨ip, told, heard, rfl⟩ := link_took_ran ran
  exact ⟨merged, link, ip, learned, told, heard, rfl⟩

/-- The three calls returned: `learn_neighbour4` returns what they left. -/
theorem learn_neighbour4_of {merged : Bool} {link} {ip : StackIp im}
    (learned : fictionet_layer_link.Link.learn
      lm.mem
      s.link address mac s.last_now .Yes .Told = ok (merged, link))
    (told : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unblocked
      (stackMem im) s.ip = ok ip)
    (heard : above.unblocked u = ok u') :
    Stack.learn_neighbour4 lm.mem im.mem above s u address mac =
      ok ({ s with link, ip, link_due := if link.due < link.arp_due then link.due else link.arp_due }, u') := by
  unfold Stack.learn_neighbour4
  simp only [learned, sync_link_due_run, Std.bind_ok]
  exact link_took_of told heard

end StackEffect
