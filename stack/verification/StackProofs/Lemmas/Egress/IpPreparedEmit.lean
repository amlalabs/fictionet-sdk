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

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackDifftest

/-- A successful prepare identifies the actual settled queue head used by emit. -/
theorem ip_prepared_emit_leaf_with_inv {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4)
    (e6 : List fictionet_layer_ip.Cidr6) (g4 : List U32) (g6 : List U128)
    (before ready : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : FictionetSpec.Ip.Host.Whole.State) (now emitNow : U64)
    (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (inv : IpLayerSend.IpInv mem c e4 e6 g4 g6 before q)
    (inv6 : IpLayerV6.ReasmV6Inv (IpLayerHost.hostOf c e4 e6 g4 g6) q.reasm)
    (unfinished : ∀ e ∈ q.reasm, ¬ ∃ n z, FictionetSpec.Ip.Host.Finished e.2 n z)
    (prepared : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      mem before now = ok (some hd, ready)) :
    ∃ (head : StackBoundary.Frame) (rest : List StackBoundary.Frame) (settledQ : FictionetSpec.Ip.Host.Whole.State),
      IpLayerSend.IpInv mem c e4 e6 g4 g6 ready settledQ ∧
      settledQ.owed = head :: rest ∧
      IpLayerQueue.Owes mem ready.host.icmp (head :: rest) ∧
      hd.len.val = head.bytes.length ∧
      IpLayerWire.addrOf hd.requested.next_hop = head.nextHop ∧
      hd.requested.bytes.val = head.bytes.length ∧ hd.requested.tos.val = head.tos ∧
      ∀ body : Slice U8, body.length = head.bytes.length →
        ∃ ip packet,
          fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
            mem ready emitNow body = ok (ip, packet) ∧
          packet.length = head.bytes.length ∧ IpLayerWire.wire packet.val = head.bytes ∧
          ip.host.now.val = max (min emitNow.val (U64.max - 1)) ready.host.now.val ∧
          IpLayerQueue.Owes mem ip.host.icmp rest ∧
          ∃ after, IpLayerSend.IpInv mem c e4 e6 g4 g6 ip after ∧ after.owed = rest ∧
            FictionetSpec.Ip.Host.Whole.Step (IpLayerHost.hostOf c e4 e6 g4 g6) IpLayerHost.ipChoices
              settledQ (.out (max (min emitNow.val (U64.max - 1)) ready.host.now.val) head) after := by
  obtain ⟨o, settled, q', ag, ds, es, post⟩ :=
    IpLayerExpire.ip_prepare_spec mem c e4 e6 g4 g6 before q now inv inv6 unfinished
  have run := post.prepare_eq
  have settledInv := post.inv
  have emptyNone := post.owed_nil_none
  have front := post.front
  rw [prepared, ok.injEq, Prod.mk.injEq] at run
  rcases run with ⟨rfl, rfl⟩
  cases owed : q'.owed with
  | nil =>
    have impossible := emptyNone owed
    cases impossible
  | cons head rest =>
    obtain ⟨chosen, same, span, _, hop, bytes, tos, _, fits⟩ := front head rest owed
      (fun deferred => nomatch post.deferred_none deferred)
    cases same
    refine ⟨head, rest, q', settledInv, owed, ?_, span, hop, bytes, tos, ?_⟩
    · simpa only [owed] using settledInv.owed
    · intro body room
      obtain ⟨ip, packet, after, emitted, packetLen, packetBytes, clock, _, _, _, remaining, step, afterInv⟩ :=
        IpLayerSend.emit_spec mem c e4 e6 g4 g6 ready q' emitNow (max (min emitNow.val (U64.max - 1)) ready.host.now.val)
          head rest body settledInv owed room fits
      exact ⟨ip, packet, emitted, packetLen, packetBytes, clock,
        by simpa only [remaining] using afterInv.owed, after, afterInv, remaining, step⟩

theorem ip_prepared_emit_leaf {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4)
    (e6 : List fictionet_layer_ip.Cidr6) (g4 : List U32) (g6 : List U128)
    (before ready : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : FictionetSpec.Ip.Host.Whole.State) (now emitNow : U64)
    (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (inv : IpLayerSend.IpInv mem c e4 e6 g4 g6 before q)
    (inv6 : IpLayerV6.ReasmV6Inv (IpLayerHost.hostOf c e4 e6 g4 g6) q.reasm)
    (unfinished : ∀ e ∈ q.reasm, ¬ ∃ n z, FictionetSpec.Ip.Host.Finished e.2 n z)
    (prepared : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      mem before now = ok (some hd, ready)) :
    ∃ (head : StackBoundary.Frame) (rest : List StackBoundary.Frame),
      IpLayerQueue.Owes mem ready.host.icmp (head :: rest) ∧
      hd.len.val = head.bytes.length ∧
      IpLayerWire.addrOf hd.requested.next_hop = head.nextHop ∧
      hd.requested.bytes.val = head.bytes.length ∧ hd.requested.tos.val = head.tos ∧
      ∀ body : Slice U8, body.length = head.bytes.length →
        ∃ ip packet,
          fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
            mem ready emitNow body = ok (ip, packet) ∧
          packet.length = head.bytes.length ∧ IpLayerWire.wire packet.val = head.bytes ∧
          ip.host.now.val = max (min emitNow.val (U64.max - 1)) ready.host.now.val ∧
          IpLayerQueue.Owes mem ip.host.icmp rest := by
  obtain ⟨head, rest, settledQ, _, _, owed, span, hop, bytes, tos, leaf⟩ :=
    ip_prepared_emit_leaf_with_inv mem c e4 e6 g4 g6 before ready q now emitNow hd inv inv6 unfinished prepared
  refine ⟨head, rest, owed, span, hop, bytes, tos, ?_⟩
  intro body room
  obtain ⟨ip, packet, emitted, packetLen, packetBytes, clock, remaining, _⟩ := leaf body room
  exact ⟨ip, packet, emitted, packetLen, packetBytes, clock, remaining⟩

end StackDifftest
