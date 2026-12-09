import FictionetStack.Groups.tx_Stack_emit_ip
import LinkLayer.Effect.Prepare
import FictionetStack
import TcpLayer.Effect.Conn.Constants
import Link.Facts.Core
import Link.Facts.NdHost
import Ip.Facts.ProtoSpec
import IpLayer.Effect.ArenasFit
import IpLayer.Effect.HostNew
import IpLayer.Effect.MemoryLayout
import IpLayer.Effect.New
import StackProofs.Lemmas.IpInvCfgFrame
import IpLayer.Lemmas.Host.HostJoinGroup6
import IpLayer.Lemmas.V4.Refused
import IpLayer.Step.DropTo
import IpLayer.Step.Prepare
import IpLayer.Step.Send
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6
import LinkLayer.Lemmas.Nd.Core.Apply6Failure
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.DadTimer
import LinkLayer.Lemmas.Nd.Core.DropOldest
import LinkLayer.Lemmas.Nd.Core.DropOwed
import LinkLayer.Lemmas.Nd.Core.ExpireAnycastOwed
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.PruneOwed
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.Sending6
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Step.Nd.Core
import LinkLayer.Top.Nd.Bridge
import TcpProtoSpec
import StackProofs.Lemmas.EffectSupport
import StackProofs.Effect.Stack.SyncLinkDue

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackDifftest

/-- A correctly sized native IP callback assembles the actual settled IP
emit and current Link wrap certificates. The copied head is consumed once,
the remainder stays owed, and the callback frame has the exact zero tail.
Neither a short-buffer no-op nor device availability is used as success. -/
theorem emit_ip_ready_source_with_prefix (s : Stack) (plan : tx.IpOnlyPlan)
    (head : StackBoundary.Frame) (rest : List StackBoundary.Frame) (out : Slice U8)
    (packetSpan : plan.total.val = plan.link_len.val + head.bytes.length)
    (frameFits : plan.total ≤ plan.frame_len) (room : out.length = plan.frame_len.val)
    (ipReady : ∀ body : Slice U8, body.length = head.bytes.length →
      ∃ ip packet,
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
          IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
          s.ip s.last_now body = ok (ip, packet) ∧
        packet.length = head.bytes.length ∧ IpLayerWire.wire packet.val = head.bytes ∧
        ip.host.now.val = max (min s.last_now.val (U64.max - 1)) s.ip.host.now.val ∧
        IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
          ip.host.icmp rest)
    (linkReady : ∀ prefixBytes : Slice U8, prefixBytes.length = plan.total.val →
      ∃ link frame,
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
          LinkLayerState.Mem s.link s.last_now plan.request prefixBytes = ok (link, frame) ∧
        frame.length = plan.total.val ∧
        frame.val.drop plan.link_len.val = prefixBytes.val.drop plan.link_len.val) :
    ∃ (next : Stack) (written body packet prefixBytes frame : Slice U8),
      tx.Stack.emit_ip s plan out = ok (next, written) ∧
      next = { s with link := next.link, ip := next.ip, link_due := if next.link.due < next.link.arp_due then next.link.due else next.link.arp_due } ∧
      next.ip.host.now.val = max (min s.last_now.val (U64.max - 1)) s.ip.host.now.val ∧
      IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
        next.ip.host.icmp rest ∧
      written.length = plan.frame_len.val ∧ frame.length = plan.total.val ∧
      written.val = frame.val ++ List.replicate (plan.frame_len.val - plan.total.val) 0#u8 ∧
      packet.length = head.bytes.length ∧ IpLayerWire.wire packet.val = head.bytes ∧
      frame.val.drop plan.link_len.val = packet.val ∧
      IpLayerWire.wire ((written.val.drop plan.link_len.val).take head.bytes.length) = head.bytes ∧
      body.length = head.bytes.length ∧
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
        IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
        s.ip s.last_now body = ok (next.ip, packet) ∧
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
        LinkLayerState.Mem s.link s.last_now plan.request prefixBytes = ok (next.link, frame) ∧
      prefixBytes.length = plan.total.val := by
  have frameBound : plan.total.val ≤ plan.frame_len.val := frameFits
  have outValLen : out.val.length = plan.frame_len.val := by simpa only [Slice.length] using room
  have linkLe : plan.link_len.val ≤ plan.total.val := by omega
  have totalLe : plan.total.val ≤ out.length := by omega
  obtain ⟨⟨body, bodyBack⟩, bodyIndex, _, bodyLen, bodyBackEq⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      ({ start := plan.link_len, «end» := plan.total } : core.ops.range.Range Usize) out linkLe totalLe)
  change body.length = plan.total.val - plan.link_len.val at bodyLen
  have bodyRoom : body.length = head.bytes.length := by rw [bodyLen]; omega
  obtain ⟨ip, packet, ipEmit, packetLen, packetBytes, ipClock, remaining⟩ := ipReady body bodyRoom
  have packetValLen : packet.val.length = head.bytes.length := by simpa only [Slice.length] using packetLen
  let afterIp := bodyBack packet
  have afterIpVal : afterIp.val = out.val.setSlice! plan.link_len.val packet.val := by
    simp only [afterIp, bodyBackEq, Slice.setSlice!_val]
  have afterIpLen : afterIp.length = out.length := by
    change afterIp.val.length = out.val.length
    rw [afterIpVal, List.length_setSlice!]
  obtain ⟨⟨prefixBytes, prefixBack⟩, prefixIndex, prefixVal, prefixLen, prefixBackEq⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      ({ «end» := plan.total } : core.ops.range.RangeTo Usize) afterIp (by rw [afterIpLen]; exact totalLe))
  change prefixBytes.val = afterIp.val.slice 0 plan.total.val at prefixVal
  obtain ⟨link, frame, wrapped, frameLen, preserved⟩ := linkReady prefixBytes prefixLen
  have frameValLen : frame.val.length = plan.total.val := by simpa only [Slice.length] using frameLen
  have afterIpValLen : afterIp.val.length = out.val.length := by simpa only [Slice.length] using afterIpLen
  have packetFits : plan.link_len.val + packet.val.length ≤ out.val.length := by
    change plan.link_len.val + packet.length ≤ out.length
    omega
  have afterIpShape : afterIp.val = out.val.take plan.link_len.val ++ packet.val ++ out.val.drop plan.total.val := by
    rw [afterIpVal, LinkStationSend.setSlice_eq _ _ _ packetFits]
    have endIp : plan.link_len.val + packet.val.length = plan.total.val := by omega
    rw [endIp]
  have prefixPacket : prefixBytes.val.drop plan.link_len.val = packet.val := by
    rw [prefixVal, List.slice, List.drop_zero, Nat.sub_zero, List.drop_take, afterIpShape]
    have firstLen : (out.val.take plan.link_len.val).length = plan.link_len.val := by
      rw [List.length_take, Nat.min_eq_left]
      change plan.link_len.val ≤ out.length
      omega
    rw [List.append_assoc, List.drop_append_of_le_length (by rw [firstLen]),
      List.drop_take, Nat.sub_self, List.take_zero, List.nil_append]
    have span : plan.total.val - plan.link_len.val = packet.val.length := by change _ = packet.length; omega
    rw [span, List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]
  have framePacket : frame.val.drop plan.link_len.val = packet.val := preserved.trans prefixPacket
  let full := prefixBack frame
  have fullVal : full.val = afterIp.val.setSlice! 0 frame.val := by
    simp only [full, prefixBackEq]
  have fullLen : full.length = out.length := by
    change full.val.length = out.val.length
    rw [fullVal, List.length_setSlice!]
    exact afterIpLen
  have fullShape : full.val = frame.val ++ afterIp.val.drop plan.total.val := by
    rw [fullVal, LinkStationSend.setSlice_eq _ _ 0 (by omega)]
    simp only [List.take_zero, List.nil_append, Nat.zero_add]
    rw [frameValLen]
  have fullPrefix : full.val.take plan.total.val = frame.val := by
    rw [fullShape]
    have fLen : frame.val.length = plan.total.val := frameLen
    rw [← fLen, List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]
  have fullValLen : full.val.length = out.val.length := by simpa only [Slice.length] using fullLen
  have padding : ∃ written : Slice U8,
      (if plan.total < plan.frame_len then do
        let (tail, back) ← core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeUsizeSlice U8) full
          { start := plan.total, «end» := plan.frame_len }
        let zeros ← core.slice.Slice.fill core.clone.CloneU8 tail 0#u8
        ok (back zeros)
      else ok full) = ok written ∧ written.length = plan.frame_len.val ∧
      written.val = frame.val ++ List.replicate (plan.frame_len.val - plan.total.val) 0#u8 := by
    by_cases padded : plan.total < plan.frame_len
    · obtain ⟨⟨tail, back⟩, indexed, _, tailLen, backEq⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
          ({ start := plan.total, «end» := plan.frame_len } : core.ops.range.Range Usize) full
          (by exact frameFits) (by rw [fullLen, room]))
      change tail.length = plan.frame_len.val - plan.total.val at tailLen
      have tailValLen : tail.val.length = plan.frame_len.val - plan.total.val := by simpa only [Slice.length] using tailLen
      obtain ⟨zeros, filled, zerosLen, zerosVal⟩ := ok_of_spec
        (core.slice.Slice.fill.spec core.clone.CloneU8 tail 0#u8 (by simp [liftFun1]))
      have zerosCount : zeros.val.length = plan.frame_len.val - plan.total.val := by
        simpa only [Slice.length] using zerosLen.trans tailLen
      have zerosShape : zeros.val = List.replicate (plan.frame_len.val - plan.total.val) 0#u8 := by
        simpa only [Slice.length, tailValLen] using zerosVal
      refine ⟨back zeros, ?_, ?_, ?_⟩
      · rw [ite_eq_left padded]
        have nativeIndex : core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeUsizeSlice U8) full
            { start := plan.total, «end» := plan.frame_len } = ok (tail, back) := indexed
        rw [nativeIndex, Std.bind_ok]
        simp only [uncurry_apply_pair, filled, Std.bind_ok]
      · change (back zeros).val.length = plan.frame_len.val
        rw [backEq, Slice.setSlice!_val, List.length_setSlice!]
        change full.length = plan.frame_len.val
        rw [fullLen, room]
      · rw [backEq, Slice.setSlice!_val]
        change full.val.setSlice! plan.total.val zeros.val = _
        rw [LinkStationSend.setSlice_eq _ _ plan.total.val (by omega), fullPrefix]
        have endAt : plan.total.val + zeros.val.length = full.val.length := by omega
        rw [endAt, List.drop_length, List.append_nil, zerosShape]
    · have notLt : ¬ plan.total.val < plan.frame_len.val := padded
      have equal : plan.total.val = plan.frame_len.val := by omega
      refine ⟨full, by rw [ite_eq_right padded], by rw [fullLen, room], ?_⟩
      rw [fullShape]
      have noTail : afterIp.val.drop plan.total.val = [] := List.drop_eq_nil_of_le (by
        change afterIp.length ≤ plan.total.val
        rw [afterIpLen, room, equal])
      rw [noTail, List.append_nil, ← equal, Nat.sub_self, List.replicate_zero, List.append_nil]
  obtain ⟨written, padded, writtenLen, writtenVal⟩ := padding
  have writtenPacket : (written.val.drop plan.link_len.val).take head.bytes.length = packet.val := by
    rw [writtenVal, List.drop_append_of_le_length (by rw [frameValLen]; exact linkLe), framePacket]
    rw [← packetValLen, List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]
  have writtenBytes : IpLayerWire.wire ((written.val.drop plan.link_len.val).take head.bytes.length) = head.bytes := by
    rw [writtenPacket]
    exact packetBytes
  let next : Stack := { s with link := link, ip := ip, link_due := if link.due < link.arp_due then link.due else link.arp_due }
  have synced : Stack.sync_link_due { s with link := link, ip := ip } = ok next := by
    by_cases h : link.due < link.arp_due <;> simp [StackEffect.sync_link_due_eq, next, h]
  refine ⟨next, written, body, packet, prefixBytes, frame, ?_, rfl, ipClock, remaining,
    writtenLen, frameLen, writtenVal, packetLen, packetBytes, framePacket, writtenBytes, bodyRoom, ipEmit, wrapped, prefixLen⟩
  unfold tx.Stack.emit_ip
  dsimp only
  have guard : ((plan.link_len ≤ plan.total) && (plan.total ≤ plan.frame_len)) &&
      (plan.frame_len ≤ Slice.len out) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨linkLe, frameFits⟩, by change plan.frame_len.val ≤ out.length; omega⟩
  rw [ite_eq_left guard]
  have nativeBody : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice U8) out
      { start := plan.link_len, «end» := plan.total } = ok (body, bodyBack) := bodyIndex
  have nativePrefix : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice U8) afterIp
      { «end» := plan.total } = ok (prefixBytes, prefixBack) := prefixIndex
  rw [nativeBody, Std.bind_ok]
  simp only [uncurry_apply_pair, ipEmit, Std.bind_ok]
  rw [nativePrefix, Std.bind_ok]
  simp only [uncurry_apply_pair, wrapped, Std.bind_ok]
  rw [padded, Std.bind_ok, synced, Std.bind_ok]

theorem emit_ip_ready_source (s : Stack) (plan : tx.IpOnlyPlan)
    (head : StackBoundary.Frame) (rest : List StackBoundary.Frame) (out : Slice U8)
    (packetSpan : plan.total.val = plan.link_len.val + head.bytes.length)
    (frameFits : plan.total ≤ plan.frame_len) (room : out.length = plan.frame_len.val)
    (ipReady : ∀ body : Slice U8, body.length = head.bytes.length →
      ∃ ip packet,
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
          IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
          s.ip s.last_now body = ok (ip, packet) ∧
        packet.length = head.bytes.length ∧ IpLayerWire.wire packet.val = head.bytes ∧
        ip.host.now.val = max (min s.last_now.val (U64.max - 1)) s.ip.host.now.val ∧
        IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
          ip.host.icmp rest)
    (linkReady : ∀ prefixBytes : Slice U8, prefixBytes.length = plan.total.val →
      ∃ link frame,
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
          LinkLayerState.Mem s.link s.last_now plan.request prefixBytes = ok (link, frame) ∧
        frame.length = plan.total.val ∧
        frame.val.drop plan.link_len.val = prefixBytes.val.drop plan.link_len.val) :
    ∃ (next : Stack) (written body packet prefixBytes frame : Slice U8),
      tx.Stack.emit_ip s plan out = ok (next, written) ∧
      next = { s with link := next.link, ip := next.ip, link_due := if next.link.due < next.link.arp_due then next.link.due else next.link.arp_due } ∧
      next.ip.host.now.val = max (min s.last_now.val (U64.max - 1)) s.ip.host.now.val ∧
      IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
        next.ip.host.icmp rest ∧
      written.length = plan.frame_len.val ∧ frame.length = plan.total.val ∧
      written.val = frame.val ++ List.replicate (plan.frame_len.val - plan.total.val) 0#u8 ∧
      packet.length = head.bytes.length ∧ IpLayerWire.wire packet.val = head.bytes ∧
      frame.val.drop plan.link_len.val = packet.val ∧
      IpLayerWire.wire ((written.val.drop plan.link_len.val).take head.bytes.length) = head.bytes ∧
      body.length = head.bytes.length ∧
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
        IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
        s.ip s.last_now body = ok (next.ip, packet) ∧
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
        LinkLayerState.Mem s.link s.last_now plan.request prefixBytes = ok (next.link, frame) := by
  obtain ⟨next, written, body, packet, prefixBytes, frame, emitted, state, clock, owed,
    writtenLen, frameLen, writtenVal, packetLen, packetBytes, framePacket, writtenBytes,
    bodyRoom, ipEmit, linkWrap, _⟩ :=
    emit_ip_ready_source_with_prefix s plan head rest out packetSpan frameFits room ipReady linkReady
  exact ⟨next, written, body, packet, prefixBytes, frame, emitted, state, clock, owed,
    writtenLen, frameLen, writtenVal, packetLen, packetBytes, framePacket, writtenBytes,
    bodyRoom, ipEmit, linkWrap⟩

end StackDifftest

open Aeneas Aeneas.Std Result ControlFlow Error

namespace StackEffect.Tx

theorem emit_ip_eq
  (self : Stack) (plan : tx.IpOnlyPlan) (out : Slice Std.U8) :
    tx.Stack.emit_ip self plan out = (do
  let i := Slice.len out
  if ((plan.link_len <= plan.total) && (plan.total <= plan.frame_len)) &&
    (plan.frame_len <= i)
  then
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out
        { start := plan.link_len, «end» := plan.total }
    let (i1, s1) ←
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
        IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
        self.ip self.last_now s
    let out1 := index_mut_back s1
    let (s2, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) out1
        { «end» := plan.total }
    let (l, s3) ←
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        self.link self.last_now plan.request s2
    let out2 ←
      if plan.total < plan.frame_len
      then
        do
        let out3 := index_mut_back1 s3
        let (s4, index_mut_back2) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out3
            { start := plan.total, «end» := plan.frame_len }
        let s5 ← core.slice.Slice.fill core.clone.CloneU8 s4 0#u8
        ok (index_mut_back2 s5)
      else ok (index_mut_back1 s3)
    let self1 ← Stack.sync_link_due { self with link := l, ip := i1 }
    ok (self1, out2)
  else ok (self, out)
  ) := by
  rfl

end StackEffect.Tx
