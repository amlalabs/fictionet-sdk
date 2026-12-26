import StackProofs.Effect.Tx.Lookups
import StackProofs.Effect.Tx.Memory
import LinkLayer.Effect.Header

/-! # The lookup turn after a transport waits -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link

set_option autoImplicit false

namespace StackGlue

variable {R MB : Usize}

/-- A waiting transport caches Link's deadline and hands over the turn. -/
def lookupWaitState (asked : Stack R MB) (turn : layer.Turn) : Stack R MB :=
  { asked with
    link_due := if asked.link.due < asked.link.arp_due then asked.link.due else asked.link.arp_due
    turn := turn }

/-- An asked lookup has Link's writeback. A lookup put off leaves Link and IP in place
and allows another pass when the lookups get their turn. -/
theorem ask_lookup_wait {s asked : Stack R MB} {now : U64}
    {request : fictionet_interface_packets.Frame U32} {link : _} {beforeTurn : layer.Turn} (turn : layer.Turn)
    (unresolved : Link.prepare_header StackEffect.Tx.linkMem s.link request = ok (.Later, link))
    (asks : StackEffect.Tx.ask { s with link := link, turn := beforeTurn } now request = ok asked) :
    (Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want StackEffect.Tx.linkMem
        link now request = ok asked.link ∧ asked = { s with link := asked.link, turn := beforeTurn }) ∨
    (asked = { s with turn := beforeTurn, lookups := .PutOff } ∧
      tx.Stack.lookups_next (lookupWaitState asked turn) =
        ok (true, { lookupWaitState asked turn with lookups := .Now })) := by
  rcases StackEffect.Tx.ask_ran asks with ⟨_, want, rfl⟩ | rfl
  · exact .inl ⟨want, rfl⟩
  · have header := (LinkEffect.send_to_header StackEffect.Tx.linkMem s.link request .Later link unresolved).2
    have read := LinkEffect.header_answer_of_ok StackEffect.Tx.linkMem s.link link request .Later header
    have decision := (LinkEffect.header_effect StackEffect.Tx.linkMem s.link request .Later).mp read
    have keeps := LinkEffect.header_without_destination StackEffect.Tx.linkMem s.link request .Later decision
      (fun _ impossible => by cases impossible)
    obtain rfl := (Library.ok_pair_inj (header.symm.trans keeps)).2
    exact .inr ⟨rfl, by simp [StackEffect.Tx.lookups_next_eq, lookupWaitState]⟩

end StackGlue
