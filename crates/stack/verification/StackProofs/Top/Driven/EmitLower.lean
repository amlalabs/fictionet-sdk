import StackProofs.Top.Driven.IfaceChain
import FictionetStack.Groups.tx_Stack_emit_link
import FictionetStack.Groups.tx_Stack_emit_lower

/-! # The stack's lower emission and the full four-layer `Chain` emission -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_core
set_option autoImplicit false

namespace StackDriven.Prepare

open StackEffect.Tx (linkMem ipMem)

variable {R MB : Usize}

theorem entire_frame (input output : Slice U8)
    (same : output.length = input.length) :
    ∃ put, core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice U8) input
      { «end» := input.len } = ok (input, put) ∧ put output = output := by
  let put := fun bytes : Slice U8 => input.setSlice! 0 bytes.val
  refine ⟨put, ?_, ?_⟩
  · rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst]
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
    rw [ite_eq_left (by simp)]
    congr 2
    apply Slice.ext
    simp
  · apply Slice.ext
    change output.val.length = input.val.length at same
    simp [put, Slice.setSlice!, List.setSlice!, same]

variable {T B G C O X U P D A : Type}
variable (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
variable (udp : fictionet_layer_udp.memory.Memory X U P D A)

/-- Emitting a Link frame filling the device grant agrees on bytes and both layer states. -/
theorem iface_link_emit (s : Stack R MB)
    (t : fictionet_layer_tcp.Tcp T B G C O) (u : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (input output : Slice U8) (l : _) (ip : _)
    (emitted : linkTakes.LayerInst.emit s.link s.last_now input = ok (l, output))
    (progress : (ipLayer R MB).lower_progress s.ip = ok ip)
    (same : output.length = input.length) :
    tx.Stack.emit_lower s (.Link ⟨input.len,input.len⟩) input =
      ok ({s with link := l, ip := ip, link_due := if l.due < l.arp_due then l.due else l.arp_due}, output) ∧
    ifaceEmit tcp udp R MB
      ⟨⟨s.link, s.ip, .Lower⟩, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩, .Lower⟩
      s.last_now input =
    ok (⟨⟨l, ip, .Nothing⟩,
       ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩, .Nothing⟩, output) := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
    linkMem s.link s.last_now input = _ at emitted
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
    (ipMem R MB) s.ip = _ at progress
  constructor
  · obtain ⟨put, whole, back⟩ := entire_frame input output same
    unfold linkMem at emitted
    unfold ipMem at progress
    unfold tx.Stack.emit_lower
    by_cases timer : l.due < l.arp_due <;>
      simp [tx.Stack.emit_link, whole, emitted, progress, back, timer, Std.bind_ok] <;>
      simp only [Stack.sync_link_due, timer, ↓reduceIte, Std.bind_ok]
  · unfold ifaceEmit layer.Chain.Insts.Fictionet_coreLayerLayer.emit
    simp only [layer.emit_through]
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.emit
    simp only [layer.emit_through, layer.Layer.lower_progress.default]
    simp only [emitted, progress, Std.bind_ok, uncurry_apply_pair]

theorem tail_frame (input : Slice U8) (start : Usize) :
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) input
      { start, «end» := input.len } =
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      input { start } := by
  rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst, Slice.index_mut_SliceIndexRangeFromUsizeSliceInst]
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut
  simp [Slice.drop, List.slice]
  have h : (input.val.drop start.val).take (input.val.length - start.val) = input.val.drop start.val :=
    List.take_of_length_le (by simp)
  simp only [h]

/-- Both public paths wrap the emitted IP packet and zero the same suffix of the exact grant. -/
theorem iface_ip_emit (s : Stack R MB)
    (t : fictionet_layer_tcp.Tcp T B G C O) (u : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (input body payload frame wire : Slice U8)
    (put wrap : Slice U8 → Slice U8) (l : _) (ip : _)
    (plan : tx.IpOnlyPlan)
    (head : plan.link_len ≤ plan.total)
    (room : plan.total ≤ plan.frame_len)
    (grant : plan.frame_len = input.len)
    (part : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
       input {start := plan.link_len, «end» := plan.total} = ok (body, put))
    (emitted : (ipLayer R MB).emit s.ip s.last_now body = ok (ip, payload))
    (beforePad : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
       (put payload) {«end» := plan.total} = ok (frame, wrap))
    (wrapped : linkTakes.LayerInst.wrap s.link s.last_now plan.request frame = ok (l, wire))
    (same : (wrap wire).len = plan.frame_len)
    (output : Slice U8)
    (pad : (if plan.total < plan.frame_len then do
        let (tail, back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
          (wrap wire) {start := plan.total}
        let bytes ← core.slice.Slice.fill core.clone.CloneU8 tail 0#u8
        ok (back bytes)
      else ok (wrap wire)) = ok output) :
    tx.Stack.emit_lower s (.Ip plan) input =
      ok ({s with link := l, ip := ip, link_due := if l.due < l.arp_due then l.due else l.arp_due}, output) ∧
    ifaceEmit tcp udp R MB
      ⟨⟨s.link, s.ip, .Upper plan.link_len plan.request plan.total⟩,
       ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩, .Lower⟩
      s.last_now input =
    ok (⟨⟨l, ip, .Nothing⟩,
       ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩, .Nothing⟩, output) := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
    linkMem s.link s.last_now plan.request frame = _ at wrapped
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
    (ipMem R MB) s.ip s.last_now body = _ at emitted
  constructor
  · unfold linkMem at wrapped
    unfold ipMem at emitted
    have fits : plan.frame_len ≤ input.len := le_of_eq grant
    have tail := tail_frame (wrap wire) plan.total
    rw [same] at tail
    unfold tx.Stack.emit_lower tx.Stack.emit_ip
    simp only [head, room, fits, decide_true, Bool.and_self, ↓reduceIte, part, emitted, beforePad, wrapped,
       tail, pad, Std.bind_ok, uncurry_apply_pair]
    by_cases timer : l.due < l.arp_due <;> simp [Stack.sync_link_due, timer, Std.bind_ok]
  · unfold ifaceEmit layer.Chain.Insts.Fictionet_coreLayerLayer.emit
    simp only [layer.emit_through]
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.emit
    simp only [layer.emit_through, layer.Layer.lower_progress.default]
    simp only [part, emitted, beforePad, wrapped, same, Std.bind_ok, uncurry_apply_pair]
    have room2 : plan.total.val ≤ (wrap wire).length := by
      have h := le_trans room (le_of_eq same.symm)
      simpa using h
    have slice : ∃ bytes back, core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (wrap wire) {start := plan.total} = ok (bytes, back) := by
      rw [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst]
      unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut
      rw [ite_eq_left room2]
      exact ⟨_, _, rfl⟩
    obtain ⟨bytes, back, slice⟩ := slice
    have lifted := congrArg (fun c : Result (Slice U8) => Std.bind c (fun bytes =>
      ok (l, ip, (layer.Pending.Nothing : layer.Pending (fictionet_interface_packets.Frame U32)), bytes))) pad
    by_cases required : plan.total < plan.frame_len <;>
      simp only [required, ↓reduceIte, slice, Std.bind_assoc, Std.bind_ok, uncurry_apply_pair] at lifted <;>
      simp only [required, ↓reduceIte, slice, lifted, Std.bind_ok, uncurry_apply_pair]

end StackDriven.Prepare

#print axioms StackDriven.Prepare.entire_frame
#print axioms StackDriven.Prepare.tail_frame
#print axioms StackDriven.Prepare.iface_link_emit
#print axioms StackDriven.Prepare.iface_ip_emit
