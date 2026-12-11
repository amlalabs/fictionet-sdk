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

variable {R MB : Usize}

/-- The current Link header supplies its actual suffix-preserving wrap writer. -/
theorem link_now_wrap_leaf_with_rel {c : _root_.Link.Calls.Config}
    (s : Stack R MB) (plan : tx.IpOnlyPlan) (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
    {l h} (related : LinkLayerTop.TopRel c s.link l h)
    (header : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      LinkLayerState.Mem s.link plan.request = ok (.Now hd))
    (linkSpan : plan.link_len = hd.len)
    (packetSpan : plan.total.val - plan.link_len.val = plan.request.bytes.val)
    (linkFits : plan.link_len.val ≤ plan.total.val) :
    ∀ prefixBytes : Slice U8, prefixBytes.length = plan.total.val →
      ∃ link frame es,
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
          LinkLayerState.Mem s.link s.last_now plan.request prefixBytes = ok (link, frame) ∧
        frame.length = plan.total.val ∧
        frame.val.drop plan.link_len.val = prefixBytes.val.drop plan.link_len.val ∧
        LinkLayerTop.TopRel c link (l ++ es)
          (h ++ [.above (.unit plan.request (prefixBytes.val.drop plan.link_len.val)),
            .down (.unit hd.requested (Machines.Calls.pad hd.least.val frame.val))]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l s.last_now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l s.last_now) ((_root_.Link.Calls.rfc c).clock l s.last_now) := by
  obtain ⟨o, chose, nowLaw, _, _⟩ :=
    LinkLayerTop.link_header_spec (LinkLayerNdBridge.topDeps c) plan.request related
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
    LinkLayerState.Mem s.link plan.request = ok o at chose
  rw [header, ok.injEq] at chose
  subst o
  obtain ⟨_, _, wrapLaw, _⟩ := nowLaw hd rfl
  intro prefixBytes room
  obtain ⟨link, frame, es, wrapped, frameLen, suffix, _, postRel, stamped, onTime⟩ :=
    wrapLaw s.last_now prefixBytes (by rw [room, ← linkSpan]; exact linkFits)
      (by rw [room, ← linkSpan]; exact packetSpan)
  exact ⟨link, frame, es, wrapped, frameLen.trans room,
    by simpa only [linkSpan] using suffix,
    by simpa only [linkSpan] using postRel, stamped, onTime⟩

theorem link_now_wrap_leaf {c : _root_.Link.Calls.Config}
    (s : Stack R MB) (plan : tx.IpOnlyPlan) (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
    {l h} (related : LinkLayerTop.TopRel c s.link l h)
    (header : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      LinkLayerState.Mem s.link plan.request = ok (.Now hd))
    (linkSpan : plan.link_len = hd.len)
    (packetSpan : plan.total.val - plan.link_len.val = plan.request.bytes.val)
    (linkFits : plan.link_len.val ≤ plan.total.val) :
    ∀ prefixBytes : Slice U8, prefixBytes.length = plan.total.val →
      ∃ link frame,
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
          LinkLayerState.Mem s.link s.last_now plan.request prefixBytes = ok (link, frame) ∧
        frame.length = plan.total.val ∧
        frame.val.drop plan.link_len.val = prefixBytes.val.drop plan.link_len.val := by
  intro prefixBytes room
  obtain ⟨link, frame, es, wrapped, frameLen, suffix, _⟩ :=
    link_now_wrap_leaf_with_rel s plan hd related header linkSpan packetSpan linkFits prefixBytes room
  exact ⟨link, frame, wrapped, frameLen, suffix⟩

end StackDifftest
