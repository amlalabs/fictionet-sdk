import FictionetStack.Groups.tx_Stack_emit_ip
import StackProofs.Effect.Tx.EmitIp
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
import StackProofs.Lemmas.Driven.EmitIp

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackDifftest

variable {R MB : Usize}

/-- A correctly sized native IP callback assembles the actual settled IP
emit and current Link wrap certificates. The copied head is consumed once,
the remainder stays owed, and the callback frame has the exact zero tail.
Neither a short-buffer no-op nor device availability is used as success. -/
theorem emit_ip_ready_source_with_prefix (s : Stack R MB) (plan : tx.IpOnlyPlan)
    (head : StackBoundary.Frame) (rest : List StackBoundary.Frame) (out : Slice U8)
    (packetSpan : plan.total.val = plan.link_len.val + head.bytes.length)
    (frameFits : plan.total ≤ plan.frame_len) (room : out.length = plan.frame_len.val)
    (ipReady : ∀ body : Slice U8, body.length = head.bytes.length →
      ∃ ip packet,
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
          (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
          s.ip s.last_now body = ok (ip, packet) ∧
        packet.length = head.bytes.length ∧ IpLayerWire.wire packet.val = head.bytes ∧
        ip.host.now.val = max (min s.last_now.val (U64.max - 1)) s.ip.host.now.val ∧
        IpLayerQueue.Owes (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
          ip.host.icmp rest)
    (linkReady : ∀ prefixBytes : Slice U8, prefixBytes.length = plan.total.val →
      ∃ link frame,
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
          LinkLayerState.Mem s.link s.last_now plan.request prefixBytes = ok (link, frame) ∧
        frame.length = plan.total.val ∧
        frame.val.drop plan.link_len.val = prefixBytes.val.drop plan.link_len.val) :
    ∃ (next : Stack R MB) (written body packet prefixBytes frame : Slice U8),
      tx.Stack.emit_ip s plan out = ok (next, written) ∧
      next = { s with link := next.link, ip := next.ip, link_due := if next.link.due < next.link.arp_due then next.link.due else next.link.arp_due } ∧
      next.ip.host.now.val = max (min s.last_now.val (U64.max - 1)) s.ip.host.now.val ∧
      IpLayerQueue.Owes (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        next.ip.host.icmp rest ∧
      written.length = plan.frame_len.val ∧ frame.length = plan.total.val ∧
      written.val = frame.val ++ List.replicate (plan.frame_len.val - plan.total.val) 0#u8 ∧
      packet.length = head.bytes.length ∧ IpLayerWire.wire packet.val = head.bytes ∧
      frame.val.drop plan.link_len.val = packet.val ∧
      IpLayerWire.wire ((written.val.drop plan.link_len.val).take head.bytes.length) = head.bytes ∧
      body.length = head.bytes.length ∧
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        s.ip s.last_now body = ok (next.ip, packet) ∧
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
        LinkLayerState.Mem s.link s.last_now plan.request prefixBytes = ok (next.link, frame) ∧
      prefixBytes.length = plan.total.val := by
  have frameBound : plan.total.val ≤ plan.frame_len.val := frameFits
  have linkLe : plan.link_len.val ≤ plan.total.val := by omega
  obtain ⟨next, written, body, packet, prefixBytes, frame, emitted, nextEq, nextDue, bodyLen, ipEmit,
      prefixLen, prefixPacket, wrapped, frameLen, writtenVal⟩ :=
    StackDriven.emit_ip_assemble s plan out linkLe frameBound room
      (fun body hbody => by
        obtain ⟨ip, packet, e, len, -⟩ := ipReady body (by rw [hbody]; omega)
        exact ⟨ip, packet, e, by rw [len, hbody]; omega⟩)
      (fun pre hpre => by
        obtain ⟨link, frame, e, len, keep⟩ := linkReady pre hpre
        exact ⟨link, frame, e, len.trans hpre.symm, keep⟩)
  have bodyRoom : body.length = head.bytes.length := by rw [bodyLen]; omega
  obtain ⟨ip, packet', ipEmit', packetLen, packetBytes, ipClock, remaining⟩ := ipReady body bodyRoom
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ipEmit.symm.trans ipEmit')
  obtain ⟨link, frame', wrapped', -, preserved⟩ := linkReady prefixBytes prefixLen
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (wrapped.symm.trans wrapped')
  have framePacket : frame.val.drop plan.link_len.val = packet.val := preserved.trans prefixPacket
  have frameValLen : frame.val.length = plan.total.val := frameLen
  have packetValLen : packet.val.length = head.bytes.length := packetLen
  have writtenLen : written.length = plan.frame_len.val := by
    change written.val.length = plan.frame_len.val
    rw [writtenVal, List.length_append, List.length_replicate, frameValLen]
    omega
  have writtenPacket : (written.val.drop plan.link_len.val).take head.bytes.length = packet.val := by
    rw [writtenVal, List.drop_append_of_le_length (by rw [frameValLen]; exact linkLe), framePacket]
    rw [← packetValLen, List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]
  have writtenBytes : IpLayerWire.wire ((written.val.drop plan.link_len.val).take head.bytes.length) = head.bytes := by
    rw [writtenPacket]
    exact packetBytes
  have dueEq : next.link_due =
      if next.link.due < next.link.arp_due then next.link.due else next.link.arp_due := by
    apply UScalar.eq_of_val_eq
    by_cases h : next.link.due < next.link.arp_due
    · have hv : next.link.due.val < next.link.arp_due.val := h
      simp only [h, ↓reduceIte]
      omega
    · have hv : ¬ next.link.due.val < next.link.arp_due.val := h
      simp only [h, ↓reduceIte]
      omega
  refine ⟨next, written, body, packet, prefixBytes, frame, emitted, ?_, ipClock, remaining,
    writtenLen, frameLen, writtenVal, packetLen, packetBytes, framePacket, writtenBytes, bodyRoom, ipEmit,
    wrapped, prefixLen⟩
  rw [← dueEq]
  exact nextEq

theorem emit_ip_ready_source (s : Stack R MB) (plan : tx.IpOnlyPlan)
    (head : StackBoundary.Frame) (rest : List StackBoundary.Frame) (out : Slice U8)
    (packetSpan : plan.total.val = plan.link_len.val + head.bytes.length)
    (frameFits : plan.total ≤ plan.frame_len) (room : out.length = plan.frame_len.val)
    (ipReady : ∀ body : Slice U8, body.length = head.bytes.length →
      ∃ ip packet,
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
          (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
          s.ip s.last_now body = ok (ip, packet) ∧
        packet.length = head.bytes.length ∧ IpLayerWire.wire packet.val = head.bytes ∧
        ip.host.now.val = max (min s.last_now.val (U64.max - 1)) s.ip.host.now.val ∧
        IpLayerQueue.Owes (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
          ip.host.icmp rest)
    (linkReady : ∀ prefixBytes : Slice U8, prefixBytes.length = plan.total.val →
      ∃ link frame,
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
          LinkLayerState.Mem s.link s.last_now plan.request prefixBytes = ok (link, frame) ∧
        frame.length = plan.total.val ∧
        frame.val.drop plan.link_len.val = prefixBytes.val.drop plan.link_len.val) :
    ∃ (next : Stack R MB) (written body packet prefixBytes frame : Slice U8),
      tx.Stack.emit_ip s plan out = ok (next, written) ∧
      next = { s with link := next.link, ip := next.ip, link_due := if next.link.due < next.link.arp_due then next.link.due else next.link.arp_due } ∧
      next.ip.host.now.val = max (min s.last_now.val (U64.max - 1)) s.ip.host.now.val ∧
      IpLayerQueue.Owes (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        next.ip.host.icmp rest ∧
      written.length = plan.frame_len.val ∧ frame.length = plan.total.val ∧
      written.val = frame.val ++ List.replicate (plan.frame_len.val - plan.total.val) 0#u8 ∧
      packet.length = head.bytes.length ∧ IpLayerWire.wire packet.val = head.bytes ∧
      frame.val.drop plan.link_len.val = packet.val ∧
      IpLayerWire.wire ((written.val.drop plan.link_len.val).take head.bytes.length) = head.bytes ∧
      body.length = head.bytes.length ∧
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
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
