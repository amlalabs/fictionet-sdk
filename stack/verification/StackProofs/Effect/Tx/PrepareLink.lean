import FictionetStack.Groups.tx_Stack_prepare_link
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

variable {R MB : Usize}

/-- When actual Link preparation has no upward notice to drain, native
prepare_link keeps the complete IP state while installing the selected
Link state and refreshing its deadline. -/
theorem prepare_link_empty_up_plan_frame (s next : Stack R MB) (link : LinkLayerState.ArrayLink)
    (header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device))
    (plan : Option tx.LinkPlan)
    (prepared : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      LinkLayerState.Mem s.link s.last_now = ok (header, link))
    (empty : link.owed_up_len = 0#usize)
    (run : tx.Stack.prepare_link s = ok (plan, next)) :
    next.ip = s.ip ∧ next.link = link ∧ next.last_now = s.last_now ∧
      plan = header.map (fun hd => ({ len := hd.len, frame_len := if hd.len < hd.least then hd.least else hd.len } : tx.LinkPlan)) := by
  unfold tx.Stack.prepare_link at run
  rw [prepared, Std.bind_ok] at run
  simp only [uncurry_apply_pair, empty, gt_iff_lt, lt_self_iff_false, ↓reduceIte, Std.bind_ok] at run
  obtain ⟨synced, synced_eq, run⟩ := LinkLayerState.bind_success run
  have result : synced = next ∧ plan = header.map (fun hd => ({ len := hd.len, frame_len := if hd.len < hd.least then hd.least else hd.len } : tx.LinkPlan)) := by
    cases header with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨rfl, by simp_all⟩
    | some hd =>
      dsimp only at run
      split at run <;>
        (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact ⟨rfl, by simp_all⟩)
  obtain ⟨same, shape⟩ := result
  subst next
  rw [StackEffect.sync_link_due_eq] at synced_eq
  split at synced_eq <;>
    (obtain rfl := Result.ok_injective synced_eq; exact ⟨rfl, rfl, rfl, shape⟩)

theorem prepare_link_empty_up_result_frame (s next : Stack R MB) (link : LinkLayerState.ArrayLink)
    (header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device))
    (plan : Option tx.LinkPlan)
    (prepared : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      LinkLayerState.Mem s.link s.last_now = ok (header, link))
    (empty : link.owed_up_len = 0#usize)
    (run : tx.Stack.prepare_link s = ok (plan, next)) :
    next.ip = s.ip ∧ next.link = link ∧ next.last_now = s.last_now ∧
      (plan = none ↔ header = none) := by
  obtain ⟨ip, installed, clock, shape⟩ :=
    prepare_link_empty_up_plan_frame s next link header plan prepared empty run
  refine ⟨ip, installed, clock, ?_⟩
  rw [shape]
  cases header <;> simp

theorem prepare_link_empty_up_frame (s next : Stack R MB) (link : LinkLayerState.ArrayLink)
    (header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device))
    (plan : Option tx.LinkPlan)
    (prepared : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      LinkLayerState.Mem s.link s.last_now = ok (header, link))
    (empty : link.owed_up_len = 0#usize)
    (run : tx.Stack.prepare_link s = ok (plan, next)) :
    next.ip = s.ip ∧ next.link = link ∧ next.last_now = s.last_now := by
  obtain ⟨ip, installed, clock, _⟩ :=
    prepare_link_empty_up_result_frame s next link header plan prepared empty run
  exact ⟨ip, installed, clock⟩
/-- Preparing before both link deadlines leaves the notice queue unchanged, so it
retains the whole IP FIFO and exposes an empty upward queue for the next
native callback. The effective clock includes the old Link clock. -/
theorem prepare_link_before_due_queue_frame {c : _root_.Link.Calls.Config}
    (s prepared : Stack R MB) (q : _root_.Link.Calls.State) (plan : Option tx.LinkPlan)
    (inv : LinkLayerState.StateInv c s.link q)
    (early : max s.last_now.val s.link.now.val < min s.link.due.val s.link.arp_due.val)
    (empty : s.link.owed_up_len = 0#usize)
    (run : tx.Stack.prepare_link s = ok (plan, prepared)) :
    prepared.ip = s.ip ∧ prepared.link.owed_up_len = 0#usize ∧
      prepared.last_now = s.last_now := by
  have native := run
  unfold tx.Stack.prepare_link at native
  obtain ⟨⟨header, link⟩, selected, _⟩ := LinkLayerState.bind_success native
  have up := LinkLayerNdCore.prepare_owed_up_eq_before_due inv s.last_now
    (callTime_max_lt (Nat.lt_min.mp early).1) (callTime_max_lt (Nat.lt_min.mp early).2) header selected
  obtain ⟨ip, installed, clock⟩ :=
    prepare_link_empty_up_frame s prepared link header plan selected (up.trans empty) run
  exact ⟨ip, by rw [installed]; exact up.trans empty, clock⟩

end StackDifftest

open Aeneas Aeneas.Std Result ControlFlow Error

namespace StackEffect.Tx

variable {R MB : Usize}

theorem prepare_link_eq
  (self : Stack R MB) :
    tx.Stack.prepare_link self = (do
  let (next, l) ←
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      self.link self.last_now
  let self1 ←
    if l.owed_up_len > 0#usize
    then Stack.drain_link_up { self with link := l }
    else ok { self with link := l }
  let self2 ← Stack.sync_link_due self1
  match next with
  | none => ok (none, self2)
  | some next1 =>
    if next1.len < next1.least
    then ok (some { len := next1.len, frame_len := next1.least }, self2)
    else ok (some { len := next1.len, frame_len := next1.len }, self2)
  ) := by
  rfl

end StackEffect.Tx
