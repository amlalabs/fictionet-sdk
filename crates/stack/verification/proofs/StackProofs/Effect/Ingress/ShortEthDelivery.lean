import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.Stack_ip_refused
import FictionetStack.Groups.is_error
import StackProofs.Effect.Ingress.IsCompleteShortEth
import FictionetStack.Groups.Stack_deliver_frame
import FictionetStack.Groups.Stack_deliver_frame_eth
import FictionetStack.Groups.Stack_deliver_frame_slow

/-! # Short Ethernet frames at the stack's Ethernet entrance

`Stack::deliver_frame_eth` hands a frame shorter than the least Ethernet
frame to `Stack::deliver_frame`, which offers the link that frame itself;
the link decides whether a short frame is complete (`complete_short`) and
pads only a complete one (ruling S5). -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open _root_.Link.Calls (LinkMemory)
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_link (complete_short)

set_option autoImplicit false

namespace StackDifftest

variable {im : IpMemory}

/-- A frame shorter than the least Ethernet frame takes the general path:
the Ethernet entrance answers as `deliver_frame` on the same frame. -/
theorem deliver_frame_eth_short {m : LinkMemory} {U : Type} (UpperInst : Upper U) (s : stackOn! m im) (u : U)
    (frame : Slice U8) (short : frame.val.length < Link.Eth.minFrameNoFcs) :
    Stack.deliver_frame_eth m.mem im.mem UpperInst s u frame = Stack.deliver_frame m.mem im.mem UpperInst s u frame := by
  have least : fictionet_layer_link.MIN_FRAME = 60#usize := by
    unfold fictionet_layer_link.MIN_FRAME; rfl
  have below : ¬ (Slice.len frame ≥ fictionet_layer_link.MIN_FRAME) := by
    rw [least]
    unfold Link.Eth.minFrameNoFcs at short
    have hlen : (Slice.len frame).val = frame.val.length := rfl
    scalar_tac
  unfold Stack.deliver_frame_eth Stack.deliver_frame_slow
  simp only [below, ↓reduceIte]

/-- **Short frames at the Ethernet entrance (ruling S5).** A short
untagged ARP frame (`0x0806`) in `[14, Link.Eth.minFrameNoFcs)` reaches the
link unchanged through `deliver_frame`, and the link takes it as complete
iff `Link.Arp.decode` succeeds with positive `ar$hln` and `ar$pln`. -/
theorem short_eth_accepts_complete_arp_rfc {m : LinkMemory} {U : Type} (UpperInst : Upper U) (s : stackOn! m im)
    (u : U) (frame : Slice U8)
    (hge : 14 ≤ frame.val.length)
    (hlt : frame.val.length < Link.Eth.minFrameNoFcs)
    (harp : Link.be16At (frame.val.map Link.ofWire) 12 = Link.Eth.etherTypeArp) :
    Stack.deliver_frame_eth m.mem im.mem UpperInst s u frame = Stack.deliver_frame m.mem im.mem UpperInst s u frame ∧
    (complete_short frame = ok true ↔
      ∃ pkt, Link.Arp.decode ((frame.val.drop 14).map Link.ofWire) = .ok pkt ∧
        0 < pkt.sha.length ∧ 0 < pkt.spa.length) :=
  ⟨deliver_frame_eth_short UpperInst s u frame hlt,
    complete_short_accepts_complete_arp frame hge hlt harp⟩

/-- **Short frames at the Ethernet entrance (ruling S5).** A frame shorter
than the least Ethernet frame reaches the link unchanged through
`deliver_frame`; the link takes as complete only frames in
`[14, Link.Eth.minFrameNoFcs)` whose inner payload is complete: for ARP
(`0x0806`), iff `Link.Arp.decode` succeeds with positive `ar$hln` and
`ar$pln`; for IPv6 (`0x86DD`) of Payload Length 0, iff the Next Header is
not Hop-by-Hop Options, 0 (a jumbogram's, RFC 2675 section 3). -/
theorem short_eth_pad_sound_and_runt_rejected_rfc {m : LinkMemory} {U : Type} (UpperInst : Upper U)
    (s : stackOn! m im) (u : U) (frame : Slice U8) :
    (frame.val.length < Link.Eth.minFrameNoFcs →
      Stack.deliver_frame_eth m.mem im.mem UpperInst s u frame = Stack.deliver_frame m.mem im.mem UpperInst s u frame) ∧
    (complete_short frame = ok true →
      14 ≤ frame.val.length ∧ frame.val.length < Link.Eth.minFrameNoFcs) ∧
    (14 ≤ frame.val.length →
      frame.val.length < Link.Eth.minFrameNoFcs →
      Link.be16At (frame.val.map Link.ofWire) 12 = Link.Eth.etherTypeArp →
      (complete_short frame = ok true ↔
        ∃ pkt, Link.Arp.decode ((frame.val.drop 14).map Link.ofWire) = .ok pkt ∧
          0 < pkt.sha.length ∧ 0 < pkt.spa.length)) ∧
    (54 ≤ frame.val.length →
      frame.val.length < Link.Eth.minFrameNoFcs →
      Link.be16At (frame.val.map Link.ofWire) 12 = Link.Eth.etherTypeIPv6 →
      Link.be16At (frame.val.map Link.ofWire) 18 = 0 →
      (complete_short frame = ok true ↔ Link.byteAt (frame.val.map Link.ofWire) 20 ≠ 0)) :=
  ⟨deliver_frame_eth_short UpperInst s u frame, complete_short_pad_sound_and_runt_rejected frame⟩

end StackDifftest
