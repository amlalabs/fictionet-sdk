import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Tx.Lookups
import StackProofs.Effect.Tx.Memory
import LinkLayer.Top.HeaderWaits

/-! # The lookup turn after a transport waits -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue

variable {im : IpMemory}

/-- A waiting transport caches Link's deadline. -/
def lookupWaitState (asked : stackOn! lm im) : stackOn! lm im :=
  { asked with link_due := if asked.link.due < asked.link.arp_due then asked.link.due else asked.link.arp_due }

/-- An asked lookup has Link's writeback. A lookup put off leaves Link and IP in place
and allows another pass when the lookups get their turn. -/
theorem ask_lookup_wait {s asked : stackOn! lm im} {now : U64}
    {request : fictionet_interface_packets.Frame U32} {link : _}
    (unresolved : Link.prepare_header lm.mem s.link request = ok (.Later, link))
    (asks : StackEffect.Tx.ask { s with link := link } now request = ok asked) :
    (Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want lm.mem
        link now request = ok asked.link ∧ asked = { s with link := asked.link }) ∨
    ((∃ hop, asked = { s with lookups := .PutOff hop }) ∧
      tx.Stack.lookups_next lm.mem im.mem (lookupWaitState asked) =
        ok (true, { lookupWaitState asked with lookups := .Now })) := by
  rcases StackEffect.Tx.ask_ran asks with ⟨_, want, rfl⟩ | ⟨_, rfl⟩
  · exact .inl ⟨want, rfl⟩
  · obtain rfl := LinkLayerTop.prepare_header_waits (fun _ impossible => by cases impossible) unresolved
    exact .inr ⟨⟨_, rfl⟩, by simp [StackEffect.Tx.lookups_next_eq, lookupWaitState, StackEffect.Tx.putOff]⟩

end StackGlue
