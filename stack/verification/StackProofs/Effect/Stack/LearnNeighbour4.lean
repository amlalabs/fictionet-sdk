import FictionetStack.Groups.Stack_learn_neighbour4
import StackProofs.Effect.Stack.LinkTook
import StackProofs.Effect.Stack.SyncLinkDue

/-! # `Stack::learn_neighbour4`

Link learns the pair at the stack's clock, as from an ARP packet that is no announcement, but in a full table
also in the place of a lookup whose request is not written yet (`Insert::Yes`). The stack notes
when Link is next due. Then IP and the transports are told that they may send (`Stack::link_took`), as after an
ARP packet Link took. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize} {U : Type} {above : Upper U} {s s' : Stack R MB} {u u' : U} {address : U32}
  {mac : Std.Array U8 6#usize}

/-- A run of `learn_neighbour4`: Link's `learn`, the time Link is next due, IP's `unblocked`, the
transports' `unblocked`, and no other field. -/
theorem learn_neighbour4_ran (ran : Stack.learn_neighbour4 above s u address mac = ok (s', u')) :
    ∃ merged link ip,
      fictionet_layer_link.Link.learn
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        s.link address mac s.last_now .Yes .No = ok (merged, link) ∧
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked
        (stackMem R MB) s.ip = ok ip ∧
      above.unblocked u = ok u' ∧
      s' = { s with link, ip, link_due := if link.due < link.arp_due then link.due else link.arp_due } := by
  unfold Stack.learn_neighbour4 at ran
  obtain ⟨⟨merged, link⟩, learned, ran⟩ := Library.bind_ok_inv ran
  simp only [sync_link_due_run, Std.bind_ok] at ran
  obtain ⟨ip, told, heard, rfl⟩ := link_took_ran ran
  exact ⟨merged, link, ip, learned, told, heard, rfl⟩

/-- The three calls returned: `learn_neighbour4` returns what they left. -/
theorem learn_neighbour4_of {merged : Bool} {link} {ip : StackIp R MB}
    (learned : fictionet_layer_link.Link.learn
      fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      s.link address mac s.last_now .Yes .No = ok (merged, link))
    (told : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked
      (stackMem R MB) s.ip = ok ip)
    (heard : above.unblocked u = ok u') :
    Stack.learn_neighbour4 above s u address mac =
      ok ({ s with link, ip, link_due := if link.due < link.arp_due then link.due else link.arp_due }, u') := by
  unfold Stack.learn_neighbour4
  simp only [learned, sync_link_due_run, Std.bind_ok]
  exact link_took_of told heard

end StackEffect
