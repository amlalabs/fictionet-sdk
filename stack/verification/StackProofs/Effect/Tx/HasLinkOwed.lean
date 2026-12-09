import FictionetStack.Groups.tx_Stack_has_link_owed
import LinkLayer.Effect.Prepare
import LinkLayer.Effect.DeferredNow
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

/-- `tx.Stack.has_link_owed` returns `ok true` iff the owed ring has positive
    occupancy (`Link.Nd.Host.QueueCapacity owed_len`), and agrees strictly with
    `Link.wake = ok 0` when no timers or up-notices are pending and the layer
    below has not deferred a frame at the link's time — over every host config.
    Every queued entry carries its link address and is ready to prepare
    directly. -/
theorem has_link_owed_iff_ready_rfc (s : Stack)
    (hup : s.link.owed_up_len = 0#usize)
    (hdue : s.link.due = core.num.U64.MAX)
    (harp : s.link.arp_due = core.num.U64.MAX)
    (hlive : ∀ t : U64, s.link.deferred = .At t → t ≠ s.link.now) :
    (tx.Stack.has_link_owed s = ok true ↔
      Link.Nd.Host.QueueCapacity s.link.owed_len.val) ∧
    (tx.Stack.has_link_owed s = ok true ↔
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        s.link = ok 0#u64) := by
  constructor
  · unfold tx.Stack.has_link_owed Link.Nd.Host.QueueCapacity
    simp only [Result.ok.injEq, decide_eq_true_eq]
    constructor <;> intro h <;> scalar_tac
  · unfold tx.Stack.has_link_owed
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
    have hlive' : LinkEffect.deferredAt s.link.deferred s.link.now = false := by
      cases hd : s.link.deferred with
      | Never => rfl
      | At t => simpa [LinkEffect.deferredAt] using hlive t hd
    simp only [LinkEffect.deferred_now_eq, hlive', Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    by_cases hpos : s.link.owed_len > 0#usize
    · simp [hpos, hup]
    · have hne : core.num.U64.MAX ≠ 0#u64 := by decide
      simp [hpos, hup, hdue, harp, hne]

/-- Any reachable stack whose owed ring holds a non-expired pending frame
    (`tx.Stack.has_link_owed s = ok true`), and whose layer below has not
    deferred a frame at the call's time, prepares a ready outbound frame
    header through `Link.prepare`. -/
theorem has_link_owed_prepares_frame {c : _root_.Link.Calls.Config}
    (s : Stack) (q : _root_.Link.Calls.State)
    (inv : LinkLayerState.StateInv c s.link q)
    (hnow_lt : s.link.now.val < U64.max)
    (hdue : s.link.due = core.num.U64.MAX)
    (howed : tx.Stack.has_link_owed s = ok true)
    (hlive : ∀ t : U64, s.link.deferred = .At t →
      t.val ≠ max s.link.now.val (min s.last_now.val (U64.max - 1)))
    (hfresh : ∀ out ∈ LinkLayerState.owedNds
      (LinkLayerState.ringElems s.link.owed.val s.link.owed_start.val s.link.owed_len.val 8),
      ∀ t0 : U64, out.anycast_at = .At t0 →
        max s.link.now.val (min s.last_now.val (U64.max - 1)) ≤ t0.val + 1000) :
    ∃ header next,
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        s.link s.last_now = ok (some header, next) := by
  have hpos : s.link.owed_len > 0#usize := by
    unfold tx.Stack.has_link_owed at howed
    simpa only [Result.ok.injEq, decide_eq_true_eq] using howed
  have hnow1_lt : max s.link.now.val (min s.last_now.val (U64.max - 1)) < s.link.due.val := by
    rw [hdue, LinkLayerState.u64_max_val]
    have hmax := LinkLayerState.u64_max_nat
    omega
  have hadv := LinkLayerState.advance_spec s.link s.last_now
  let s1 := { s.link with now := if LinkLayerState.callNow s.last_now > s.link.now then LinkLayerState.callNow s.last_now else s.link.now }
  have hs1_now : s1.now.val = max s.link.now.val (min s.last_now.val (U64.max - 1)) :=
    LinkLayerState.advance_now_val s.link s.last_now
  have hnot_due : ¬ (s1.now ≥ s1.due) := by
    intro h; have : s1.due.val ≤ s1.now.val := h
    change s.link.due.val ≤ s1.now.val at this; omega
  have inv1 : LinkLayerState.StateInv c s1 (q.at s1.now.val) :=
    inv.tick s1.now (by rw [hs1_now]; exact le_max_left _ _)
  obtain ⟨s3, _, q3, hpr_post⟩ := LinkLayerNdCore.prune_owed_spec inv1
  have hs3_pos : s3.owed_len ≠ 0#usize := by
    intro hzero
    have hpr := hpr_post.run
    rw [LinkEffect.prune_owed_eq] at hpr
    rw [ite_eq_right hnot_due, Std.bind_ok] at hpr
    obtain ⟨s2, _, _, hexp_post⟩ := LinkLayerNdCore.expire_anycast_owed_spec inv1
    rw [hexp_post.run, Result.ok.injEq] at hpr
    have hs2_len : s2.owed_len.val = 0 := by rw [hpr, hzero]; rfl
    have fresh : LinkLayerNdCore.AnycastOwedFresh s1 := by
      intro out hout t0 hat
      have := hfresh out hout t0 hat
      omega
    rw [hexp_post.kept (Or.inl fresh)] at hs2_len
    have : 0 < s1.owed_len.val := hpos
    omega
  have hlive3 : LinkEffect.deferredAt s3.deferred s3.now = false := by
    rw [hpr_post.deferred_eq, hpr_post.now_eq]
    show LinkEffect.deferredAt s.link.deferred s1.now = false
    cases hd : s.link.deferred with
    | Never => rfl
    | At t =>
      simp only [LinkEffect.deferredAt, decide_eq_false_iff_not]
      intro ht
      exact hlive t hd (by rw [ht, hs1_now])
  obtain ⟨item, hitem, -⟩ := ok_of_spec
    (Slice.index_usize_spec s3.owed.to_slice s3.owed_start
      (by simp [Slice.length, Array.val_to_slice, s3.owed.property]; exact hpr_post.inv.owed_start_lt))
  obtain ⟨n_len, hn_post⟩ := LinkLayerNdWire.owed_len_of_spec item
  refine ⟨⟨n_len, (), 0#usize⟩, s3, ?_⟩
  exact (LinkEffect.prepare_effect _ s.link s.last_now _ _).mpr
    (.owed ⟨hadv, .early hnot_due, .owed hpos hpr_post.run⟩ hlive3 hs3_pos (LinkLayerState.mem_owed_ref s3.owed) hitem hn_post.run)

end StackDifftest

open Aeneas Aeneas.Std Result ControlFlow Error

namespace StackEffect.Tx

theorem has_link_owed_eq (self : Stack) :
    tx.Stack.has_link_owed self = (do
  ok (self.link.owed_len > 0#usize)
  ) := by
  rfl

end StackEffect.Tx
