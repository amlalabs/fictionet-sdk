import FictionetStack.Groups.tx_Stack_emit_link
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

/-- A completed native Link callback leaves the entire IP state and its
pending FIFO unchanged. Emission also retains the upward notice count;
preparation and its possible notice drain are separate operations. -/
theorem emit_link_queue_frame_with_source (s next : Stack) (plan : tx.LinkPlan)
    (out written : Slice U8)
    (run : tx.Stack.emit_link s plan out = ok (next, written)) :
    next.ip = s.ip ∧ next.link.owed_up_len = s.link.owed_up_len ∧
      next.last_now = s.last_now ∧
      (plan.len ≤ plan.frame_len ∧ plan.frame_len.val ≤ out.length →
        ∃ body wire : Slice U8, body.length = plan.len.val ∧
          fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
            LinkLayerState.Mem s.link s.last_now body = ok (next.link, wire)) := by
  unfold tx.Stack.emit_link at run
  dsimp only at run
  split at run
  · obtain ⟨⟨body, back⟩, indexed, run⟩ := LinkLayerState.bind_success run
    have bodyLen : body.length = plan.len.val := by
      change core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := plan.len } out =
        ok (body, back) at indexed
      have bound : plan.len.val ≤ out.length := by scalar_tac
      obtain ⟨⟨part, back'⟩, sliced, _, len, _⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
          ({ «end» := plan.len } : core.ops.range.RangeTo Usize) out bound)
      rw [indexed, ok.injEq] at sliced
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj sliced
      exact len
    obtain ⟨⟨link, wire⟩, emitted, run⟩ := LinkLayerState.bind_success run
    have up := LinkLayerState.emit_owed_up_eq s.link link s.last_now body wire emitted
    obtain ⟨padded, padded_eq, run⟩ := LinkLayerState.bind_success run
    obtain ⟨synced, synced_eq, run⟩ := LinkLayerState.bind_success run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    rw [StackEffect.sync_link_due_eq] at synced_eq
    split at synced_eq <;>
      (obtain rfl := Result.ok_injective synced_eq; exact ⟨rfl, up, rfl, fun _ => ⟨body, wire, bodyLen, emitted⟩⟩)
  · rename_i guard
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro room
    exfalso
    apply guard
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨room.1, room.2⟩

theorem emit_link_queue_frame (s next : Stack) (plan : tx.LinkPlan)
    (out written : Slice U8)
    (run : tx.Stack.emit_link s plan out = ok (next, written)) :
    next.ip = s.ip ∧ next.link.owed_up_len = s.link.owed_up_len ∧
      next.last_now = s.last_now := by
  obtain ⟨ip, up, clock, _⟩ := emit_link_queue_frame_with_source s next plan out written run
  exact ⟨ip, up, clock⟩

end StackDifftest

open Aeneas Aeneas.Std Result ControlFlow Error

namespace StackEffect.Tx

theorem emit_link_eq
  (self : Stack) (plan : tx.LinkPlan) (out : Slice Std.U8) :
    tx.Stack.emit_link self plan out = (do
  let i := Slice.len out
  if (plan.len <= plan.frame_len) && (plan.frame_len <= i)
  then
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) out
        { «end» := plan.len }
    let (l, s1) ←
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        self.link self.last_now s
    let out1 ←
      if plan.len < plan.frame_len
      then
        do
        let out2 := index_mut_back s1
        let (s2, index_mut_back1) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out2
            { start := plan.len, «end» := plan.frame_len }
        let s3 ← core.slice.Slice.fill core.clone.CloneU8 s2 0#u8
        ok (index_mut_back1 s3)
      else ok (index_mut_back s1)
    let self1 ← Stack.sync_link_due { self with link := l }
    ok (self1, out1)
  else ok (self, out)
  ) := by
  rfl

end StackEffect.Tx
