import FictionetStack.Groups.tx_Stack_prepare_ip_loop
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
import StackProofs.Effect.Tx.PrepareIpLoop
import StackProofs.Effect.Stack.SyncLinkDue

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackDifftest

variable {R MB : Usize}

/-- Re-entering native IP preparation uses its newly produced next hop and
the current Link header decision. Successful resolution yields the actual
Emit plan and exact returned IP state, including any legitimate settling. -/
theorem prepare_ip_ready_from_current_header (s : Stack R MB)
    (ip : fictionet_layer_ip.Ip (IpArena R MB) (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 R)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 MB) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize))
    (ipHeader : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (linkHeader : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (prepared : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
      s.ip s.last_now = ok (some ipHeader, ip))
    (resolved : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      LinkLayerState.Mem s.link ipHeader.requested = ok (.Now linkHeader))
    (sumFits : linkHeader.len.val + ipHeader.len.val ≤ Usize.max) :
    ∃ plan next, tx.Stack.prepare_ip s = ok (some (.Emit plan), next) ∧
      plan.request = ipHeader.requested ∧ plan.link_len = linkHeader.len ∧
      plan.total.val = linkHeader.len.val + ipHeader.len.val ∧
      plan.frame_len.val = max plan.total.val linkHeader.least.val ∧
      next.ip = ip ∧ next.link = s.link ∧ next.last_now = s.last_now := by
  obtain ⟨total, added, totalVal⟩ := ok_of_spec
    (Usize.add_spec (x := linkHeader.len) (y := ipHeader.len) (by scalar_tac))
  let plan : tx.IpOnlyPlan := { link_len := linkHeader.len, total := total, frame_len := if total < linkHeader.least then linkHeader.least else total, request := ipHeader.requested }
  have loop : tx.Stack.prepare_ip_loop s.last_now s.link s.ip none false =
      ok (s.link, ip, some (.Emit plan)) := by
    conv_lhs => rw [StackEffect.Tx.prepare_ip_loop_eq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [prepared, Std.bind_ok]
    simp only [uncurry_apply_pair, resolved, Std.bind_ok, added]
    by_cases padding : total < linkHeader.least
    · rw [ite_eq_left padding, StackEffect.Tx.prepare_ip_loop_eq]
      simp only [↓reduceIte, plan, padding]
    · rw [ite_eq_right padding, StackEffect.Tx.prepare_ip_loop_eq]
      simp only [↓reduceIte, plan, padding]
  let next : Stack R MB := { s with ip := ip, link_due := if s.link.due < s.link.arp_due then s.link.due else s.link.arp_due }
  have sync : Stack.sync_link_due { s with ip := ip } = ok next := by
    by_cases h : s.link.due < s.link.arp_due <;> simp [StackEffect.sync_link_due_eq, next, h]
  have frame : plan.frame_len.val = max total.val linkHeader.least.val := by
    by_cases h : total < linkHeader.least
    · have hv : total.val < linkHeader.least.val := h
      simp only [plan, h, ↓reduceIte]
      exact (Nat.max_eq_right (Nat.le_of_lt hv)).symm
    · have hv : linkHeader.least.val ≤ total.val := by change ¬ total.val < linkHeader.least.val at h; omega
      simp only [plan, h, ↓reduceIte]
      exact (Nat.max_eq_left hv).symm
  refine ⟨plan, next, ?_, rfl, rfl, totalVal, frame, rfl, rfl, rfl⟩
  unfold tx.Stack.prepare_ip
  rw [loop, Std.bind_ok]
  simp only [uncurry_apply_pair, sync, Std.bind_ok]

end StackDifftest

open Aeneas Aeneas.Std Result ControlFlow Error

namespace StackEffect.Tx

variable {R MB : Usize}

theorem prepare_ip_eq
  (self : Stack R MB) :
    tx.Stack.prepare_ip self = (do
  let (link, ip, result) ←
    tx.Stack.prepare_ip_loop self.last_now self.link self.ip none false
  let self1 ← Stack.sync_link_due { self with link, ip }
  ok (result, self1)
  ) := by
  rfl

end StackEffect.Tx
