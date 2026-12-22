import StackProofs.Effect.Tx.LinkIpChain
import FictionetStack.Groups.tx_LinkPlan
import FictionetStack.Groups.tx_Stack_needs_ip_drain
import FictionetStack.Groups.tx_Stack_needs_link_drain
import FictionetStack.Groups.Stack_lower_wake
import FictionetStack.Groups.Stack_poll_delay_ms
import FictionetStack.Groups.tx_LinkPlan_Insts_CoreCloneClone_clone
import FictionetStack.Groups.tx_Stack_prepare_lower_ip
import FictionetStack.Groups.tx_Stack_prepare_lower_link
import FictionetStack.Groups.tx_Stack_prepare_lower
import FictionetStack.Groups.Upper

/-! # The stack's lower preparation and the Link/IP `Chain`: ready cases -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_core
set_option autoImplicit false

namespace StackDriven.Prepare

open StackEffect.Tx (linkMem ipMem)

variable {R MB : Usize}

/-- The fast lower wake is the actual Link/IP chain wake, for every pending header. -/
theorem lower_wake_chain (s : Stack R MB) (pending : _) :
    Stack.lower_wake s = chainWake R MB ⟨s.link, s.ip, pending⟩ := by
  rfl

/-- When Link prepares its own frame, both paths keep IP unchanged.
The fast plan retains the unpadded length and refreshes its deadline. -/
theorem prepare_lower_link_now (s : Stack R MB)
    (header : layer.Header fictionet_interface_frames.Device)
    (l : _) (pending : _)
    (drain : tx.Stack.needs_link_drain s = ok true)
    (prepared : linkTakes.LayerInst.prepare s.link s.last_now = ok (some header, l)) :
    tx.Stack.prepare_lower s =
      ok (some (.Link {len := header.len, frame_len := if header.len < header.least then header.least else header.len}),
          {s with link := l, link_due := if l.due < l.arp_due then l.due else l.arp_due}) ∧
    chainPrepare R MB ⟨s.link,s.ip,pending⟩ s.last_now =
      ok (some header, ⟨l,s.ip,.Lower⟩) := by
  constructor
  · unfold tx.Stack.prepare_lower
    rw [drain, Std.bind_ok]
    change tx.Stack.prepare_lower_link s = _
    unfold tx.Stack.prepare_lower_link tx.Stack.prepare_link
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      linkMem s.link s.last_now = _ at prepared
    rw [prepared, Std.bind_ok, uncurry_apply_pair]
    simp only [Stack.sync_link_due]
    split <;> split <;> simp_all only [Std.bind_ok, uncurry_apply_pair]
  · unfold chainPrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
    rw [prepared, Std.bind_ok, uncurry_apply_pair, Std.bind_ok]
    rfl

/-- An immediate Link header saves the same link header length, IP frame
request and packet end in the fast plan and in the pending state of the chain. -/
theorem prepare_lower_ip_now (s : Stack R MB)
    (unit : layer.Header (fictionet_interface_packets.Frame U32))
    (header : layer.Header fictionet_interface_frames.Device)
    (l : _) (ip : _) (pending : _) (total : Usize)
    (drain : tx.Stack.needs_link_drain s = ok true)
    (idle : linkTakes.LayerInst.prepare s.link s.last_now = ok (none, l))
    (due : tx.Stack.needs_ip_drain {s with link := l, link_due := if l.due < l.arp_due then l.due else l.arp_due} = ok true)
    (prepared : (ipLayer R MB).prepare s.ip s.last_now = ok (some unit, ip))
    (headed : _)
    (resolved : linkTakes.LayerInst.header l unit.requested = ok (.Now header, headed))
    (added : header.len + unit.len = ok total) :
    let len := if total < header.least then header.least else total
    tx.Stack.prepare_lower s =
      ok (some (.Ip {link_len := header.len, total, frame_len := len, request := unit.requested}),
          {s with link := headed, ip := ip, link_due := if headed.due < headed.arp_due then headed.due else headed.arp_due}) ∧
    chainPrepare R MB ⟨s.link,s.ip,pending⟩ s.last_now =
      ok (some {header with len := len, least := 0#usize}, ⟨headed,ip,.Upper header.len unit.requested total⟩) := by
  dsimp only
  constructor
  · unfold tx.Stack.prepare_lower
    rw [drain, Std.bind_ok]
    change tx.Stack.prepare_lower_link s = _
    unfold tx.Stack.prepare_lower_link tx.Stack.prepare_link
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      linkMem s.link s.last_now = _ at idle
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      linkMem l unit.requested = _ at resolved
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      (ipMem R MB) s.ip s.last_now = _ at prepared
    rw [idle, Std.bind_ok, uncurry_apply_pair]
    unfold linkMem at idle resolved
    unfold ipMem at prepared
    by_cases timer : l.due < l.arp_due <;> by_cases cached : headed.due < headed.arp_due <;> by_cases padding : total < header.least <;>
      simp only [Stack.sync_link_due, timer, cached, padding, ↓reduceIte, Std.bind_ok, uncurry_apply_pair,
        tx.Stack.prepare_lower_ip, tx.Stack.prepare_ip, prepared, resolved, added] at due ⊢ <;>
      simp only [due, Std.bind_ok, ↓reduceIte]
  · unfold chainPrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
    rw [idle, Std.bind_ok, uncurry_apply_pair]
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      linkMem l unit.requested = _ at resolved
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      (ipMem R MB) s.ip s.last_now = _ at prepared
    by_cases padding : total < header.least <;>
      simp only [prepared, resolved, Std.bind_ok, uncurry_apply_pair, added, padding, ↓reduceIte]

end StackDriven.Prepare

#print axioms StackDriven.Prepare.lower_wake_chain
#print axioms StackDriven.Prepare.prepare_lower_link_now
#print axioms StackDriven.Prepare.prepare_lower_ip_now
