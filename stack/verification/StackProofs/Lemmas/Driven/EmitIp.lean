import StackProofs.Lemmas.Driven.LinkDue
import Library
import StackProofs.Effect.Tx.EmitIp
import LinkLayer.Lemmas.StationSend

/-! # `emit_ip`'s frame

`Stack::emit_ip` (`stack/src/tx.rs:299`) hands IP the packet's range of the
frame buffer (`out[link_len..total]`), then the link the packet's prefix
(`out[..total]`) to write its header in front of, and zeroes the rest of the
buffer up to the plan's frame length. `emit_ip_assemble`: for any IP whose
`emit` writes a packet of the length asked and any link whose `wrap`
writes a frame of the prefix's length, keeping the packet after the
header, `emit_ip` returns; IP's `emit` ran on the packet's range, the link's
`wrap` on a prefix whose packet is what IP wrote, and the buffer written is
the link's frame followed by zeros. The one proof of `emit_ip`'s slices:
`StackDifftest.emit_ip_ready_source_with_prefix` reads it. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackDriven

variable {R MB : Usize}

/-- **What `emit_ip` writes.** -/
theorem emit_ip_assemble (s : Stack R MB) (plan : tx.IpOnlyPlan) (out : Slice U8)
    (linkLe : plan.link_len.val ≤ plan.total.val) (frameFits : plan.total.val ≤ plan.frame_len.val)
    (room : out.length = plan.frame_len.val)
    (ipReady : ∀ body : Slice U8, body.length = plan.total.val - plan.link_len.val →
      ∃ ip packet, fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        s.ip s.last_now body = ok (ip, packet) ∧
        packet.length = body.length)
    (linkReady : ∀ pre : Slice U8, pre.length = plan.total.val →
      ∃ link frame, fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        s.link s.last_now plan.request pre = ok (link, frame) ∧
        frame.length = pre.length ∧
        frame.val.drop plan.link_len.val = pre.val.drop plan.link_len.val) :
    ∃ (next : Stack R MB) (written body packet pre frame : Slice U8),
      tx.Stack.emit_ip s plan out = ok (next, written) ∧
      next = { s with link := next.link, ip := next.ip, link_due := next.link_due } ∧
      next.link_due.val = min next.link.due.val next.link.arp_due.val ∧
      body.length = plan.total.val - plan.link_len.val ∧
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        s.ip s.last_now body = ok (next.ip, packet) ∧
      pre.length = plan.total.val ∧ pre.val.drop plan.link_len.val = packet.val ∧
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        s.link s.last_now plan.request pre = ok (next.link, frame) ∧
      frame.length = plan.total.val ∧
      written.val = frame.val ++ List.replicate (plan.frame_len.val - plan.total.val) 0#u8 := by
  have outValLen : out.val.length = plan.frame_len.val := by simpa only [Slice.length] using room
  have totalLe : plan.total.val ≤ out.length := by omega
  obtain ⟨⟨body, bodyBack⟩, bodyIndex, _, bodyLen, bodyBackEq⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      ({ start := plan.link_len, «end» := plan.total } : core.ops.range.Range Usize) out linkLe totalLe)
  change body.length = plan.total.val - plan.link_len.val at bodyLen
  obtain ⟨ip, packet, ipEmit, packetLen⟩ := ipReady body bodyLen
  have packetValLen : packet.val.length = plan.total.val - plan.link_len.val := by
    simpa only [Slice.length] using packetLen.trans bodyLen
  let afterIp := bodyBack packet
  have afterIpVal : afterIp.val = out.val.setSlice! plan.link_len.val packet.val := by
    simp only [afterIp, bodyBackEq, Slice.setSlice!_val]
  have afterIpLen : afterIp.length = out.length := by
    change afterIp.val.length = out.val.length
    rw [afterIpVal, List.length_setSlice!]
  obtain ⟨⟨pre, preBack⟩, preIndex, preVal, preLen, preBackEq⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      ({ «end» := plan.total } : core.ops.range.RangeTo Usize) afterIp (by rw [afterIpLen]; exact totalLe))
  change pre.val = afterIp.val.slice 0 plan.total.val at preVal
  obtain ⟨link, frame, wrapped, frameLen, preserved⟩ := linkReady pre preLen
  have frameLen' : frame.length = plan.total.val := frameLen.trans preLen
  have frameValLen : frame.val.length = plan.total.val := by simpa only [Slice.length] using frameLen'
  have packetFits : plan.link_len.val + packet.val.length ≤ out.val.length := by omega
  have afterIpShape :
      afterIp.val = out.val.take plan.link_len.val ++ packet.val ++ out.val.drop plan.total.val := by
    rw [afterIpVal, LinkStationSend.setSlice_eq _ _ _ packetFits]
    have endIp : plan.link_len.val + packet.val.length = plan.total.val := by omega
    rw [endIp]
  have prePacket : pre.val.drop plan.link_len.val = packet.val := by
    rw [preVal, List.slice, List.drop_zero, Nat.sub_zero, List.drop_take, afterIpShape]
    have firstLen : (out.val.take plan.link_len.val).length = plan.link_len.val := by
      rw [List.length_take, Nat.min_eq_left]
      omega
    rw [List.append_assoc, List.drop_append_of_le_length (by rw [firstLen]),
      List.drop_take, Nat.sub_self, List.take_zero, List.nil_append]
    have span : plan.total.val - plan.link_len.val = packet.val.length := by omega
    rw [span, List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]
  let full := preBack frame
  have fullVal : full.val = afterIp.val.setSlice! 0 frame.val := by
    simp only [full, preBackEq]
  have fullLen : full.length = out.length := by
    change full.val.length = out.val.length
    rw [fullVal, List.length_setSlice!]
    exact afterIpLen
  have fullShape : full.val = frame.val ++ afterIp.val.drop plan.total.val := by
    rw [fullVal, LinkStationSend.setSlice_eq _ _ 0 (by simp only [Slice.length] at afterIpLen; omega)]
    simp only [List.take_zero, List.nil_append, Nat.zero_add]
    rw [frameValLen]
  have fullPrefix : full.val.take plan.total.val = frame.val := by
    rw [fullShape, ← frameValLen, List.take_append_of_le_length (Nat.le_refl _),
      List.take_of_length_le (Nat.le_refl _)]
  have padding : ∃ written : Slice U8,
      (if plan.total < plan.frame_len then do
        let (tail, back) ← core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeUsizeSlice U8) full
          { start := plan.total, «end» := plan.frame_len }
        let zeros ← core.slice.Slice.fill core.clone.CloneU8 tail 0#u8
        ok (back zeros)
      else ok full) = ok written ∧
      written.val = frame.val ++ List.replicate (plan.frame_len.val - plan.total.val) 0#u8 := by
    by_cases padded : plan.total < plan.frame_len
    · obtain ⟨⟨tail, back⟩, indexed, _, tailLen, backEq⟩ := Library.ok_of_spec
        (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
          ({ start := plan.total, «end» := plan.frame_len } : core.ops.range.Range Usize) full
          (by exact frameFits) (by rw [fullLen, room]))
      change tail.length = plan.frame_len.val - plan.total.val at tailLen
      have tailValLen : tail.val.length = plan.frame_len.val - plan.total.val := by
        simpa only [Slice.length] using tailLen
      obtain ⟨zeros, filled, zerosLen, zerosVal⟩ := Library.ok_of_spec
        (core.slice.Slice.fill.spec core.clone.CloneU8 tail 0#u8 (by simp [liftFun1]))
      have zerosCount : zeros.val.length = plan.frame_len.val - plan.total.val := by
        simpa only [Slice.length] using zerosLen.trans tailLen
      have zerosShape : zeros.val = List.replicate (plan.frame_len.val - plan.total.val) 0#u8 := by
        simpa only [Slice.length, tailValLen] using zerosVal
      refine ⟨back zeros, ?_, ?_⟩
      · rw [ite_eq_left padded]
        have nativeIndex : core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeUsizeSlice U8) full
            { start := plan.total, «end» := plan.frame_len } = ok (tail, back) := indexed
        rw [nativeIndex, Std.bind_ok]
        simp only [uncurry_apply_pair, filled, Std.bind_ok]
      · rw [backEq, Slice.setSlice!_val]
        change full.val.setSlice! plan.total.val zeros.val = _
        have fullValLen : full.val.length = out.val.length := by simpa only [Slice.length] using fullLen
        rw [LinkStationSend.setSlice_eq _ _ plan.total.val (by omega), fullPrefix]
        have endAt : plan.total.val + zeros.val.length = full.val.length := by omega
        rw [endAt, List.drop_length, List.append_nil, zerosShape]
    · have notLt : ¬ plan.total.val < plan.frame_len.val := padded
      have equal : plan.total.val = plan.frame_len.val := by omega
      refine ⟨full, by rw [ite_eq_right padded], ?_⟩
      rw [fullShape]
      have noTail : afterIp.val.drop plan.total.val = [] := List.drop_eq_nil_of_le (by
        change afterIp.length ≤ plan.total.val
        rw [afterIpLen, room, equal])
      rw [noTail, List.append_nil, ← equal, Nat.sub_self, List.replicate_zero, List.append_nil]
  obtain ⟨written, padded, writtenVal⟩ := padding
  obtain ⟨next, synced⟩ := sync_link_due_returns { s with link := link, ip := ip }
  obtain ⟨nextEq, nextDue⟩ := sync_link_due_spec synced
  have nl : next.link = link := by rw [nextEq]
  have ni : next.ip = ip := by rw [nextEq]
  refine ⟨next, written, body, packet, pre, frame, ?_, ?_, ?_, bodyLen, by rw [ni]; exact ipEmit,
    preLen, prePacket, by rw [nl]; exact wrapped, frameLen', writtenVal⟩
  · rw [StackEffect.Tx.emit_ip_eq]
    dsimp only
    have guard : ((plan.link_len ≤ plan.total) && (plan.total ≤ plan.frame_len)) &&
        (plan.frame_len ≤ Slice.len out) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨linkLe, frameFits⟩, by change plan.frame_len.val ≤ out.length; omega⟩
    rw [ite_eq_left guard]
    have nativeBody : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice U8) out
        { start := plan.link_len, «end» := plan.total } = ok (body, bodyBack) := bodyIndex
    have nativePre : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) afterIp
        { «end» := plan.total } = ok (pre, preBack) := preIndex
    have nativeEmit : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        s.ip s.last_now body = ok (ip, packet) := ipEmit
    have nativeWrap : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        s.link s.last_now plan.request pre = ok (link, frame) := wrapped
    rw [nativeBody, Std.bind_ok]
    simp only [uncurry_apply_pair, nativeEmit, Std.bind_ok]
    rw [nativePre, Std.bind_ok]
    simp only [uncurry_apply_pair, nativeWrap, Std.bind_ok]
    rw [padded, Std.bind_ok, synced, Std.bind_ok]
  · rw [nl, ni]
    exact nextEq
  · rw [nl]
    exact nextDue

end StackDriven
