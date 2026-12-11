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
import StackProofs.Effect.Tx.PrepareIp
import StackProofs.Lemmas.Egress.EmitIpFrame
import StackProofs.Lemmas.Egress.IpPreparedEmit
import StackProofs.Lemmas.Egress.LinkNowWrap
import StackProofs.Lemmas.Egress.LinkCallback
import StackProofs.Effect.Stack.Sync6

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackDifftest

variable {R MB : Usize}

/-- A real fresh IP plan and current Link resolution supply the positive callback. -/
theorem prepare_ip_emit_owned_rel {linkConfig : _root_.Link.Calls.Config}
    (s settled : Stack R MB) (c : fictionet_layer_ip.Config)
    (e4 : List fictionet_layer_ip.Cidr4) (e6 : List fictionet_layer_ip.Cidr6)
    (g4 : List U32) (g6 : List U128) (q : FictionetSpec.Ip.Host.Whole.State)
    (ipHeader : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (linkHeader : fictionet_core.layer.Header fictionet_interface_frames.Device)
    {l h} (related : LinkLayerTop.TopRel linkConfig s.link l h)
    (inv : IpLayerSend.IpInv (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB) c e4 e6 g4 g6 s.ip q)
    (inv6 : IpLayerV6.ReasmV6Inv (IpLayerHost.hostOf c e4 e6 g4 g6) q.reasm)
    (unfinished : ∀ e ∈ q.reasm, ¬ ∃ n z, FictionetSpec.Ip.Host.Finished e.2 n z)
    (prepared : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB) s.ip s.last_now = ok (some ipHeader, settled.ip))
    (resolved : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      LinkLayerState.Mem s.link ipHeader.requested = ok (.Now linkHeader))
    (sumFits : linkHeader.len.val + ipHeader.len.val ≤ Usize.max) :
    ∃ (plan : tx.IpOnlyPlan) (ready : Stack R MB) (head : StackBoundary.Frame)
      (rest : List StackBoundary.Frame) (qReady : FictionetSpec.Ip.Host.Whole.State),
      tx.Stack.prepare_ip s = ok (some (.Emit plan), ready) ∧
      IpLayerSend.IpInv (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB) c e4 e6 g4 g6 ready.ip qReady ∧
      qReady.owed = head :: rest ∧
      IpLayerQueue.Owes (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB) ready.ip.host.icmp (head :: rest) ∧
      plan.request = ipHeader.requested ∧
      IpLayerWire.addrOf plan.request.next_hop = head.nextHop ∧
      ∀ out : Slice U8, out.length = plan.frame_len.val →
        ∃ (next : Stack R MB) (written packet : Slice U8)
          (qAfter : FictionetSpec.Ip.Host.Whole.State) (events : List _root_.Link.Calls.Ev),
          tx.Stack.emit_ip ready plan out = ok (next, written) ∧
          IpLayerQueue.Owes (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB) next.ip.host.icmp rest ∧
          next.ip.host.now.val = max (min ready.last_now.val (U64.max - 1)) ready.ip.host.now.val ∧
          written.length = plan.frame_len.val ∧
          IpLayerWire.wire ((written.val.drop plan.link_len.val).take head.bytes.length) = head.bytes ∧
          IpLayerSend.IpInv (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB) c e4 e6 g4 g6 next.ip qAfter ∧ qAfter.owed = rest ∧
          FictionetSpec.Ip.Host.Whole.Step (IpLayerHost.hostOf c e4 e6 g4 g6) IpLayerHost.ipChoices
            qReady (.out (max (min ready.last_now.val (U64.max - 1)) ready.ip.host.now.val) head) qAfter ∧
          packet.length = head.bytes.length ∧ IpLayerWire.wire packet.val = head.bytes ∧
          LinkLayerTop.TopRel linkConfig next.link (l ++ events)
            (h ++ [.above (.unit plan.request packet.val), .down (.unit linkHeader.requested written.val)]) ∧
          (_root_.Link.Calls.rfc linkConfig).At ((_root_.Link.Calls.rfc linkConfig).clock l ready.last_now) events ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc linkConfig) l events
            ((_root_.Link.Calls.rfc linkConfig).clock l ready.last_now)
            ((_root_.Link.Calls.rfc linkConfig).clock l ready.last_now) := by
  obtain ⟨head, rest, qReady, readyInv, readyOwed, owed, ipSpan, hop, requestBytes, _, ipLeaf⟩ :=
    ip_prepared_emit_leaf_with_inv (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB) c e4 e6 g4 g6 s.ip settled.ip q s.last_now s.last_now
      ipHeader inv inv6 unfinished prepared
  obtain ⟨plan, ready, planned, request, linkSpan, totalSpan, frameSpan, ipState, linkState, clock⟩ :=
    prepare_ip_ready_from_current_header s settled.ip ipHeader linkHeader prepared resolved sumFits
  refine ⟨plan, ready, head, rest, qReady, planned, ?_, readyOwed, ?_, request, ?_, ?_⟩
  · simpa only [ipState] using readyInv
  · simpa only [ipState] using owed
  · simpa only [request] using hop
  · intro out room
    have packetSpan : plan.total.val = plan.link_len.val + head.bytes.length := by
      rw [totalSpan, linkSpan, ipSpan]
    have frameFits : plan.total ≤ plan.frame_len := by
      change plan.total.val ≤ plan.frame_len.val
      rw [frameSpan]
      exact Nat.le_max_left _ _
    have currentHeader : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
        LinkLayerState.Mem ready.link plan.request = ok (.Now linkHeader) := by
      simpa only [linkState, request] using resolved
    have currentRel : LinkLayerTop.TopRel linkConfig ready.link l h := by
      simpa only [linkState] using related
    have wrappedWithRel := link_now_wrap_leaf_with_rel ready plan linkHeader currentRel currentHeader linkSpan
      (by rw [request, requestBytes, packetSpan]; omega)
      (by rw [packetSpan]; omega)
    have wrapped : ∀ prefixBytes : Slice U8, prefixBytes.length = plan.total.val →
        ∃ link frame,
          fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
            LinkLayerState.Mem ready.link ready.last_now plan.request prefixBytes = ok (link, frame) ∧
          frame.length = plan.total.val ∧
          frame.val.drop plan.link_len.val = prefixBytes.val.drop plan.link_len.val := by
      intro prefixBytes room
      obtain ⟨link, frame, events, called, frameLen, suffix, _⟩ := wrappedWithRel prefixBytes room
      exact ⟨link, frame, called, frameLen, suffix⟩
    rw [← ipState, ← clock] at ipLeaf
    have emittedLeaf : ∀ body : Slice U8, body.length = head.bytes.length →
        ∃ ip packet,
          fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
            (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB) ready.ip ready.last_now body = ok (ip, packet) ∧
          packet.length = head.bytes.length ∧ IpLayerWire.wire packet.val = head.bytes ∧
          ip.host.now.val = max (min ready.last_now.val (U64.max - 1)) ready.ip.host.now.val ∧
          IpLayerQueue.Owes (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB) ip.host.icmp rest := by
      intro body bodyRoom
      obtain ⟨ip, packet, called, packetLen, packetBytes, postClock, remaining, _⟩ := ipLeaf body bodyRoom
      exact ⟨ip, packet, called, packetLen, packetBytes, postClock, remaining⟩
    obtain ⟨next, written, body, packet, prefixBytes, frame, emitted, _, postClock, remaining,
      writtenLen, frameLen, writtenVal, packetLen, packetBytes, framePacket, writtenBytes,
      bodyRoom, ipEmit, linkWrap, prefixRoom⟩ :=
      emit_ip_ready_source_with_prefix ready plan head rest out packetSpan frameFits room emittedLeaf wrapped
    obtain ⟨ip', packet', leafEmit, _, _, _, _, qAfter, afterInv, afterOwed, ipStep⟩ := ipLeaf body bodyRoom
    have alignedIp : ip' = next.ip ∧ packet' = packet :=
      Prod.mk.inj (Result.ok_injective (leafEmit.symm.trans ipEmit))
    rw [alignedIp.1] at afterInv
    obtain ⟨link', frame', events, leafWrap, _, suffix, postRel, stamped, onTime⟩ :=
      wrappedWithRel prefixBytes prefixRoom
    have alignedLink : link' = next.link ∧ frame' = frame :=
      Prod.mk.inj (Result.ok_injective (leafWrap.symm.trans linkWrap))
    rw [alignedLink.1, alignedLink.2] at postRel
    rw [alignedLink.2] at suffix
    have prefixPacket : prefixBytes.val.drop plan.link_len.val = packet.val := suffix.symm.trans framePacket
    have physical : written.val = Machines.Calls.pad linkHeader.least.val frame.val := by
      rw [writtenVal, Machines.Calls.pad]
      have frameValLen : frame.val.length = plan.total.val := by simpa only [Slice.length] using frameLen
      rw [frameValLen, frameSpan]
      congr 2
      omega
    rw [prefixPacket, ← physical] at postRel
    exact ⟨next, written, packet, qAfter, events, emitted, remaining, postClock, writtenLen,
      writtenBytes, afterInv, afterOwed, ipStep, packetLen, packetBytes, postRel, stamped, onTime⟩

theorem prepare_ip_emit_owned_source {linkConfig : _root_.Link.Calls.Config}
    (s settled : Stack R MB) (c : fictionet_layer_ip.Config)
    (e4 : List fictionet_layer_ip.Cidr4) (e6 : List fictionet_layer_ip.Cidr6)
    (g4 : List U32) (g6 : List U128) (q : FictionetSpec.Ip.Host.Whole.State)
    (ipHeader : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (linkHeader : fictionet_core.layer.Header fictionet_interface_frames.Device)
    {l h} (related : LinkLayerTop.TopRel linkConfig s.link l h)
    (inv : IpLayerSend.IpInv (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB) c e4 e6 g4 g6 s.ip q)
    (inv6 : IpLayerV6.ReasmV6Inv (IpLayerHost.hostOf c e4 e6 g4 g6) q.reasm)
    (unfinished : ∀ e ∈ q.reasm, ¬ ∃ n z, FictionetSpec.Ip.Host.Finished e.2 n z)
    (prepared : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB) s.ip s.last_now = ok (some ipHeader, settled.ip))
    (resolved : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      LinkLayerState.Mem s.link ipHeader.requested = ok (.Now linkHeader))
    (sumFits : linkHeader.len.val + ipHeader.len.val ≤ Usize.max) :
    ∃ (plan : tx.IpOnlyPlan) (ready : Stack R MB) (head : StackBoundary.Frame)
      (rest : List StackBoundary.Frame),
      tx.Stack.prepare_ip s = ok (some (.Emit plan), ready) ∧
      IpLayerQueue.Owes (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB) ready.ip.host.icmp (head :: rest) ∧
      plan.request = ipHeader.requested ∧
      IpLayerWire.addrOf plan.request.next_hop = head.nextHop ∧
      ∀ out : Slice U8, out.length = plan.frame_len.val →
        ∃ (next : Stack R MB) (written : Slice U8),
          tx.Stack.emit_ip ready plan out = ok (next, written) ∧
          IpLayerQueue.Owes (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB) next.ip.host.icmp rest ∧
          next.ip.host.now.val = max (min ready.last_now.val (U64.max - 1)) ready.ip.host.now.val ∧
          written.length = plan.frame_len.val ∧
          IpLayerWire.wire ((written.val.drop plan.link_len.val).take head.bytes.length) = head.bytes := by
  obtain ⟨plan, ready, head, rest, qReady, planned, _, _, owed, request, hop, callback⟩ :=
    prepare_ip_emit_owned_rel s settled c e4 e6 g4 g6 q ipHeader linkHeader related inv inv6
      unfinished prepared resolved sumFits
  refine ⟨plan, ready, head, rest, planned, owed, request, hop, ?_⟩
  intro out room
  obtain ⟨next, written, packet, qAfter, events, emitted, remaining, clock, writtenLen, writtenBytes, _⟩ :=
    callback out room
  exact ⟨next, written, emitted, remaining, clock, writtenLen, writtenBytes⟩

/-- Without an actual IPv6 reconfiguration, the callback prefix retains
its initial IP context through quiet reentry and the real settled IP emit.
The native calls, header resolution and each callback's room are inputs. -/
theorem native_link_prefix_ip_emit_unchanged_sync (linkConfig : _root_.Link.Calls.Config) :
    ∃ burst : LinkLayerState.ArrayLink → Nat,
      ∀ (count : Nat) (states : Nat → Stack R MB) (quietState synchronized settled : Stack R MB)
        (c : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4)
        (e6 : List fictionet_layer_ip.Cidr6) (g4 : List U32) (g6 : List U128)
        (q : FictionetSpec.Ip.Host.Whole.State)
        (ipHeader : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
        (linkHeader : fictionet_core.layer.Header fictionet_interface_frames.Device) {l h},
        LinkLayerTop.TopRel linkConfig (states 0).link l h →
        (states 0).link.owed_up_len = 0#usize → 0 < (states 0).ip.host.icmp.len.val →
        IpLayerSend.IpInv (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB) c e4 e6 g4 g6 (states 0).ip q →
        IpLayerV6.ReasmV6Inv (IpLayerHost.hostOf c e4 e6 g4 g6) q.reasm →
        (∀ e ∈ q.reasm, ¬ ∃ n z, FictionetSpec.Ip.Host.Finished e.2 n z) →
        (∀ k, k < count →
          max (states k).last_now.val (states k).link.now.val <
            min (states k).link.due.val (states k).link.arp_due.val ∧
          ∃ (selected : Stack R MB) (plan : tx.LinkPlan) (out written : Slice U8),
            tx.Stack.prepare_link (states k) = ok (some plan, selected) ∧
            out.length = plan.frame_len.val ∧
            tx.Stack.emit_link selected plan out = ok (states (k + 1), written)) →
        max (states count).last_now.val (states count).link.now.val <
            min (states count).link.due.val (states count).link.arp_due.val →
        LinkLayerDeferred.Undeferred (states count).link
          (max (states count).link.now.val (min (states count).last_now.val (U64.max - 1))) →
        tx.Stack.prepare_link (states count) = ok (none, quietState) →
        Stack.sync6 quietState = ok (false, synchronized) →
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
          (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB) synchronized.ip synchronized.last_now = ok (some ipHeader, settled.ip) →
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
          LinkLayerState.Mem synchronized.link ipHeader.requested = ok (.Now linkHeader) →
        linkHeader.len.val + ipHeader.len.val ≤ Usize.max →
        ∃ (events quietEvents : List _root_.Link.Calls.Ev), ∃ controls, ∃
          (plan : tx.IpOnlyPlan) (ready : Stack R MB) (head : StackBoundary.Frame)
          (rest : List StackBoundary.Frame) (qReady : FictionetSpec.Ip.Host.Whole.State),
          controls.length = count ∧ count + burst (states count).link ≤ burst (states 0).link ∧
          synchronized.ip = (states 0).ip ∧
          tx.Stack.has_link_owed synchronized = ok false ∧ tx.Stack.needs_ip_drain synchronized = ok true ∧
          tx.Stack.prepare_ip synchronized = ok (some (.Emit plan), ready) ∧
          qReady.owed = head :: rest ∧
          ∀ out : Slice U8, out.length = plan.frame_len.val →
            ∃ (next : Stack R MB) (written packet : Slice U8)
              (qAfter : FictionetSpec.Ip.Host.Whole.State) (emitEvents : List _root_.Link.Calls.Ev),
              tx.Stack.emit_ip ready plan out = ok (next, written) ∧
              IpLayerSend.IpInv (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB) c e4 e6 g4 g6 next.ip qAfter ∧ qAfter.owed = rest ∧
              FictionetSpec.Ip.Host.Whole.Step (IpLayerHost.hostOf c e4 e6 g4 g6) IpLayerHost.ipChoices
                qReady (.out (max (min ready.last_now.val (U64.max - 1)) ready.ip.host.now.val) head) qAfter ∧
              packet.length = head.bytes.length ∧ IpLayerWire.wire packet.val = head.bytes ∧
              written.length = plan.frame_len.val ∧
              IpLayerWire.wire ((written.val.drop plan.link_len.val).take head.bytes.length) = head.bytes ∧
              LinkLayerTop.TopRel linkConfig next.link (l ++ (events ++ quietEvents ++ emitEvents))
                (h ++ (controls ++ [.above (.unit plan.request packet.val),
                  .down (.unit linkHeader.requested written.val)])) ∧
              (_root_.Link.Calls.rfc linkConfig).At
                ((_root_.Link.Calls.rfc linkConfig).clock l (states 0).last_now)
                (events ++ quietEvents ++ emitEvents) ∧
              Machines.Calls.OnTime (_root_.Link.Calls.rfc linkConfig) l
                (events ++ quietEvents ++ emitEvents)
                ((_root_.Link.Calls.rfc linkConfig).clock l (states 0).last_now)
                ((_root_.Link.Calls.rfc linkConfig).clock l (states 0).last_now) := by
  obtain ⟨burst, prefixFacts⟩ := native_link_callback_prefix linkConfig
  refine ⟨burst, ?_⟩
  intro count states quietState synchronized settled c e4 e6 g4 g6 q ipHeader linkHeader l h
    initial empty owed inv inv6 unfinished visits terminalEarly undeferred quiet synced ipPrepared resolved sumFits
  obtain ⟨events, controls, related, length, budget, sameIp, sameClock, noUp, stamped, onTime⟩ :=
    prefixFacts count states initial empty visits
  obtain ⟨quietEvents, quietRelated, quietAt, quietOn⟩ :=
    native_link_quiet_rel related terminalEarly noUp quiet
  have keptRelated := related
  obtain ⟨linkState, _, _, linkInv, _, _⟩ := keptRelated
  obtain ⟨_, quietIp, quietClock⟩ :=
    native_link_quiet_source (states count) quietState linkState linkInv terminalEarly noUp quiet
  have syncState : synchronized = quietState :=
    (sync6_queue_clock quietState synchronized false inv.memLaws synced).2.1 rfl
  have synchronizedIp : synchronized.ip = (states 0).ip := by rw [syncState, quietIp, sameIp]
  have synchronizedClock : synchronized.last_now = (states 0).last_now := by
    rw [syncState, quietClock, sameClock]
  have synchronizedInv : IpLayerSend.IpInv (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB) c e4 e6 g4 g6 synchronized.ip q := by
    rw [synchronizedIp]
    exact inv
  have synchronizedRel : LinkLayerTop.TopRel linkConfig synchronized.link
      (l ++ (events ++ quietEvents)) (h ++ controls) := by
    rw [syncState]
    simpa only [List.append_assoc] using quietRelated
  have stillOwed : 0 < (states count).ip.host.icmp.len.val := by rw [sameIp]; exact owed
  obtain ⟨_, _, noLink, needed, _⟩ := quiet_link_sync6_ip_reentry_guards
    (states count) quietState synchronized linkState false inv.memLaws linkInv terminalEarly noUp
      stillOwed quiet synced (fun h => Bool.noConfusion h) undeferred
  have quietTick : (_root_.Link.Calls.rfc linkConfig).clock (l ++ events) (states count).last_now =
      (_root_.Link.Calls.rfc linkConfig).clock l (states 0).last_now := by
    rw [sameClock]
    exact Machines.Calls.clock_append_at stamped
  rw [quietTick] at quietAt quietOn
  have initialAt : (_root_.Link.Calls.rfc linkConfig).At
      ((_root_.Link.Calls.rfc linkConfig).clock l (states 0).last_now) (events ++ quietEvents) := by
    intro e member
    rcases List.mem_append.mp member with old | added
    · exact stamped e old
    · exact quietAt e added
  have initialOn : Machines.Calls.OnTime (_root_.Link.Calls.rfc linkConfig) l (events ++ quietEvents)
      ((_root_.Link.Calls.rfc linkConfig).clock l (states 0).last_now)
      ((_root_.Link.Calls.rfc linkConfig).clock l (states 0).last_now) := by
    intro recoverable
    simpa only [List.append_assoc] using quietOn (onTime recoverable)
  obtain ⟨plan, ready, head, rest, qReady, planned, _, readyOwed, _, _, _, callback⟩ :=
    prepare_ip_emit_owned_rel synchronized settled c e4 e6 g4 g6 q ipHeader linkHeader
      synchronizedRel synchronizedInv inv6 unfinished ipPrepared resolved sumFits
  obtain ⟨plan', ready', planned', _, _, _, _, _, _, readyClock'⟩ :=
    prepare_ip_ready_from_current_header synchronized settled.ip ipHeader linkHeader ipPrepared resolved sumFits
  have same : some (tx.IpStep.Emit plan') = some (tx.IpStep.Emit plan) ∧ ready' = ready :=
    Prod.mk.inj (Result.ok_injective (planned'.symm.trans planned))
  have readyClock : ready.last_now = (states 0).last_now := by
    rw [← same.2, readyClock', synchronizedClock]
  refine ⟨events, quietEvents, controls, plan, ready, head, rest, qReady, length, budget,
    synchronizedIp, noLink, needed, planned, readyOwed, ?_⟩
  intro out room
  obtain ⟨next, written, packet, qAfter, emitEvents, emitted, _, _, writtenLen, writtenBytes,
    afterInv, afterOwed, ipStep, packetLen, packetBytes, postRel, emittedAt, emittedOn⟩ := callback out room
  have emitTick : (_root_.Link.Calls.rfc linkConfig).clock (l ++ (events ++ quietEvents)) ready.last_now =
      (_root_.Link.Calls.rfc linkConfig).clock l (states 0).last_now := by
    rw [readyClock]
    exact Machines.Calls.clock_append_at initialAt
  rw [emitTick] at emittedAt emittedOn
  refine ⟨next, written, packet, qAfter, emitEvents, emitted, afterInv, afterOwed, ipStep,
    packetLen, packetBytes, writtenLen, writtenBytes, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc] using postRel
  · intro e member
    rcases List.mem_append.mp member with old | added
    · exact initialAt e old
    · exact emittedAt e added
  · intro recoverable
    simpa only [List.append_assoc] using emittedOn (initialOn recoverable)

/-- `native_link_prefix_ip_emit_unchanged_sync` while the layer below deferred
a frame at the terminal quiet call's time: the callback prefix retains its
initial IP context through quiet reentry and the real settled IP emit, and the
link the quiet exit left keeps its owed frames, changing the owed ring only to
expire anycast advertisements past their reply window, and while a frame is
owed asks to be woken at the next time. -/
theorem native_link_prefix_ip_emit_unchanged_sync_deferred (linkConfig : _root_.Link.Calls.Config) :
    ∃ burst : LinkLayerState.ArrayLink → Nat,
      ∀ (count : Nat) (states : Nat → Stack R MB) (quietState synchronized settled : Stack R MB)
        (c : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4)
        (e6 : List fictionet_layer_ip.Cidr6) (g4 : List U32) (g6 : List U128)
        (q : FictionetSpec.Ip.Host.Whole.State)
        (ipHeader : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
        (linkHeader : fictionet_core.layer.Header fictionet_interface_frames.Device) {l h},
        LinkLayerTop.TopRel linkConfig (states 0).link l h →
        (states 0).link.owed_up_len = 0#usize → 0 < (states 0).ip.host.icmp.len.val →
        IpLayerSend.IpInv (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB) c e4 e6 g4 g6 (states 0).ip q →
        IpLayerV6.ReasmV6Inv (IpLayerHost.hostOf c e4 e6 g4 g6) q.reasm →
        (∀ e ∈ q.reasm, ¬ ∃ n z, FictionetSpec.Ip.Host.Finished e.2 n z) →
        (∀ k, k < count →
          max (states k).last_now.val (states k).link.now.val <
            min (states k).link.due.val (states k).link.arp_due.val ∧
          ∃ (selected : Stack R MB) (plan : tx.LinkPlan) (out written : Slice U8),
            tx.Stack.prepare_link (states k) = ok (some plan, selected) ∧
            out.length = plan.frame_len.val ∧
            tx.Stack.emit_link selected plan out = ok (states (k + 1), written)) →
        max (states count).last_now.val (states count).link.now.val <
            min (states count).link.due.val (states count).link.arp_due.val →
        (∃ x : U64, (states count).link.deferred = .At x ∧
          x.val = max (states count).link.now.val (min (states count).last_now.val (U64.max - 1))) →
        tx.Stack.prepare_link (states count) = ok (none, quietState) →
        Stack.sync6 quietState = ok (false, synchronized) →
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
          (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB) synchronized.ip synchronized.last_now = ok (some ipHeader, settled.ip) →
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
          LinkLayerState.Mem synchronized.link ipHeader.requested = ok (.Now linkHeader) →
        linkHeader.len.val + ipHeader.len.val ≤ Usize.max →
        ∃ (events quietEvents : List _root_.Link.Calls.Ev), ∃ controls, ∃
          (plan : tx.IpOnlyPlan) (ready : Stack R MB) (head : StackBoundary.Frame)
          (rest : List StackBoundary.Frame) (qReady : FictionetSpec.Ip.Host.Whole.State),
          controls.length = count ∧ count + burst (states count).link ≤ burst (states 0).link ∧
          synchronized.ip = (states 0).ip ∧
          synchronized.link = { (states count).link with now := synchronized.link.now,
                                                         owed := synchronized.link.owed, owed_start := synchronized.link.owed_start,
                                                         owed_len := synchronized.link.owed_len } ∧
          synchronized.link.now.val =
            max (states count).link.now.val (min (states count).last_now.val (U64.max - 1)) ∧
          ((∀ out ∈ LinkLayerState.owedNds (LinkLayerState.ringElems (states count).link.owed.val
              (states count).link.owed_start.val (states count).link.owed_len.val 8),
              ∀ t0 : U64, out.anycast_at = .At t0 →
                max (states count).link.now.val (min (states count).last_now.val (U64.max - 1)) <
                  t0.val + 1001) →
            synchronized.link = { (states count).link with now := synchronized.link.now }) ∧
          (tx.Stack.has_link_owed synchronized = ok true →
            ∃ w, fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
              LinkLayerState.Mem synchronized.link = ok w ∧
              w.val = min (synchronized.link.now.val + 1) (U64.max - 1)) ∧
          tx.Stack.needs_ip_drain synchronized = ok true ∧
          tx.Stack.prepare_ip synchronized = ok (some (.Emit plan), ready) ∧
          qReady.owed = head :: rest ∧
          ∀ out : Slice U8, out.length = plan.frame_len.val →
            ∃ (next : Stack R MB) (written packet : Slice U8)
              (qAfter : FictionetSpec.Ip.Host.Whole.State) (emitEvents : List _root_.Link.Calls.Ev),
              tx.Stack.emit_ip ready plan out = ok (next, written) ∧
              IpLayerSend.IpInv (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB) c e4 e6 g4 g6 next.ip qAfter ∧ qAfter.owed = rest ∧
              FictionetSpec.Ip.Host.Whole.Step (IpLayerHost.hostOf c e4 e6 g4 g6) IpLayerHost.ipChoices
                qReady (.out (max (min ready.last_now.val (U64.max - 1)) ready.ip.host.now.val) head) qAfter ∧
              packet.length = head.bytes.length ∧ IpLayerWire.wire packet.val = head.bytes ∧
              written.length = plan.frame_len.val ∧
              IpLayerWire.wire ((written.val.drop plan.link_len.val).take head.bytes.length) = head.bytes ∧
              LinkLayerTop.TopRel linkConfig next.link (l ++ (events ++ quietEvents ++ emitEvents))
                (h ++ (controls ++ [.above (.unit plan.request packet.val),
                  .down (.unit linkHeader.requested written.val)])) ∧
              (_root_.Link.Calls.rfc linkConfig).At
                ((_root_.Link.Calls.rfc linkConfig).clock l (states 0).last_now)
                (events ++ quietEvents ++ emitEvents) ∧
              Machines.Calls.OnTime (_root_.Link.Calls.rfc linkConfig) l
                (events ++ quietEvents ++ emitEvents)
                ((_root_.Link.Calls.rfc linkConfig).clock l (states 0).last_now)
                ((_root_.Link.Calls.rfc linkConfig).clock l (states 0).last_now) := by
  obtain ⟨burst, prefixFacts⟩ := native_link_callback_prefix linkConfig
  refine ⟨burst, ?_⟩
  intro count states quietState synchronized settled c e4 e6 g4 g6 q ipHeader linkHeader l h
    initial empty owed inv inv6 unfinished visits terminalEarly deferred quiet synced ipPrepared resolved sumFits
  obtain ⟨events, controls, related, length, budget, sameIp, sameClock, noUp, stamped, onTime⟩ :=
    prefixFacts count states initial empty visits
  obtain ⟨quietEvents, quietRelated, quietAt, quietOn⟩ :=
    native_link_quiet_rel related terminalEarly noUp quiet
  have keptRelated := related
  obtain ⟨linkState, _, _, linkInv, _, _⟩ := keptRelated
  obtain ⟨_, quietIp, quietClock⟩ :=
    native_link_quiet_source (states count) quietState linkState linkInv terminalEarly noUp quiet
  have syncState : synchronized = quietState :=
    (sync6_queue_clock quietState synchronized false inv.memLaws synced).2.1 rfl
  have synchronizedIp : synchronized.ip = (states 0).ip := by rw [syncState, quietIp, sameIp]
  have synchronizedClock : synchronized.last_now = (states 0).last_now := by
    rw [syncState, quietClock, sameClock]
  have synchronizedInv : IpLayerSend.IpInv (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB) c e4 e6 g4 g6 synchronized.ip q := by
    rw [synchronizedIp]
    exact inv
  have synchronizedRel : LinkLayerTop.TopRel linkConfig synchronized.link
      (l ++ (events ++ quietEvents)) (h ++ controls) := by
    rw [syncState]
    simpa only [List.append_assoc] using quietRelated
  have stillOwed : 0 < (states count).ip.host.icmp.len.val := by rw [sameIp]; exact owed
  obtain ⟨_, _, needed, _, linkFrame, linkNow, linkKept, linkWake⟩ :=
    quiet_link_sync6_ip_reentry_guards_deferred
    (states count) quietState synchronized linkState false inv.memLaws linkInv terminalEarly noUp
      stillOwed quiet synced (fun h => Bool.noConfusion h) deferred
  have quietTick : (_root_.Link.Calls.rfc linkConfig).clock (l ++ events) (states count).last_now =
      (_root_.Link.Calls.rfc linkConfig).clock l (states 0).last_now := by
    rw [sameClock]
    exact Machines.Calls.clock_append_at stamped
  rw [quietTick] at quietAt quietOn
  have initialAt : (_root_.Link.Calls.rfc linkConfig).At
      ((_root_.Link.Calls.rfc linkConfig).clock l (states 0).last_now) (events ++ quietEvents) := by
    intro e member
    rcases List.mem_append.mp member with old | added
    · exact stamped e old
    · exact quietAt e added
  have initialOn : Machines.Calls.OnTime (_root_.Link.Calls.rfc linkConfig) l (events ++ quietEvents)
      ((_root_.Link.Calls.rfc linkConfig).clock l (states 0).last_now)
      ((_root_.Link.Calls.rfc linkConfig).clock l (states 0).last_now) := by
    intro recoverable
    simpa only [List.append_assoc] using quietOn (onTime recoverable)
  obtain ⟨plan, ready, head, rest, qReady, planned, _, readyOwed, _, _, _, callback⟩ :=
    prepare_ip_emit_owned_rel synchronized settled c e4 e6 g4 g6 q ipHeader linkHeader
      synchronizedRel synchronizedInv inv6 unfinished ipPrepared resolved sumFits
  obtain ⟨plan', ready', planned', _, _, _, _, _, _, readyClock'⟩ :=
    prepare_ip_ready_from_current_header synchronized settled.ip ipHeader linkHeader ipPrepared resolved sumFits
  have same : some (tx.IpStep.Emit plan') = some (tx.IpStep.Emit plan) ∧ ready' = ready :=
    Prod.mk.inj (Result.ok_injective (planned'.symm.trans planned))
  have readyClock : ready.last_now = (states 0).last_now := by
    rw [← same.2, readyClock', synchronizedClock]
  refine ⟨events, quietEvents, controls, plan, ready, head, rest, qReady, length, budget,
    synchronizedIp, linkFrame, linkNow, linkKept, linkWake, needed, planned, readyOwed, ?_⟩
  intro out room
  obtain ⟨next, written, packet, qAfter, emitEvents, emitted, _, _, writtenLen, writtenBytes,
    afterInv, afterOwed, ipStep, packetLen, packetBytes, postRel, emittedAt, emittedOn⟩ := callback out room
  have emitTick : (_root_.Link.Calls.rfc linkConfig).clock (l ++ (events ++ quietEvents)) ready.last_now =
      (_root_.Link.Calls.rfc linkConfig).clock l (states 0).last_now := by
    rw [readyClock]
    exact Machines.Calls.clock_append_at initialAt
  rw [emitTick] at emittedAt emittedOn
  refine ⟨next, written, packet, qAfter, emitEvents, emitted, afterInv, afterOwed, ipStep,
    packetLen, packetBytes, writtenLen, writtenBytes, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc] using postRel
  · intro e member
    rcases List.mem_append.mp member with old | added
    · exact initialAt e old
    · exact emittedAt e added
  · intro recoverable
    simpa only [List.append_assoc] using emittedOn (initialOn recoverable)

end StackDifftest
