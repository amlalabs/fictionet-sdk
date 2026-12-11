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
import StackProofs.Effect.Tx.PrepareLink
import StackProofs.Effect.Tx.HasLinkOwed
import StackProofs.Effect.Tx.NeedsIpDrain
import StackProofs.Lemmas.Egress.EmitLinkFrame
import StackProofs.Effect.Tx.PrepareIp
import StackProofs.Effect.Stack.Sync6
import LinkLayer.Lemmas.Deferred.Held

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackDifftest

variable {R MB : Usize}

/-- One actually completed competing Link callback retains the entire IP
state. Device room and token availability remain separate external facts;
no future deadline equality or another scheduled visit is asserted. -/
theorem prepare_emit_link_before_due_queue_frame {c : _root_.Link.Calls.Config}
    (s prepared next : Stack R MB) (q : _root_.Link.Calls.State) (plan : tx.LinkPlan)
    (out written : Slice U8) (inv : LinkLayerState.StateInv c s.link q)
    (early : max s.last_now.val s.link.now.val < min s.link.due.val s.link.arp_due.val)
    (empty : s.link.owed_up_len = 0#usize)
    (selected : tx.Stack.prepare_link s = ok (some plan, prepared))
    (emitted : tx.Stack.emit_link prepared plan out = ok (next, written)) :
    prepared.ip = s.ip ∧ next.ip = s.ip ∧
      prepared.link.owed_up_len = 0#usize ∧ next.link.owed_up_len = 0#usize ∧
      next.last_now = s.last_now := by
  obtain ⟨ip, up, clock⟩ := prepare_link_before_due_queue_frame s prepared q (some plan)
    inv early empty selected
  obtain ⟨ip', up', clock'⟩ := emit_link_queue_frame prepared next plan out written emitted
  exact ⟨ip, ip'.trans ip, up, up'.trans up, clock'.trans clock⟩
/-- After the checked competing Link callback, IP preparation can re-enter
at the same clock. Next-hop resolution is required on the actual returned
Link state, not on the state from before the competing transmission. -/
theorem link_callback_then_prepare_ip_ready {c : _root_.Link.Calls.Config}
    (s selected next : Stack R MB) (q : _root_.Link.Calls.State) (linkPlan : tx.LinkPlan)
    (out written : Slice U8)
    (ip : fictionet_layer_ip.Ip (IpArena R MB) (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 R)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 MB) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize))
    (ipHeader : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (linkHeader : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (inv : LinkLayerState.StateInv c s.link q)
    (early : max s.last_now.val s.link.now.val < min s.link.due.val s.link.arp_due.val)
    (empty : s.link.owed_up_len = 0#usize)
    (selection : tx.Stack.prepare_link s = ok (some linkPlan, selected))
    (emitted : tx.Stack.emit_link selected linkPlan out = ok (next, written))
    (ipPrepared : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
      s.ip s.last_now = ok (some ipHeader, ip))
    (resolved : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      LinkLayerState.Mem next.link ipHeader.requested = ok (.Now linkHeader))
    (sumFits : linkHeader.len.val + ipHeader.len.val ≤ Usize.max) :
    ∃ plan final, tx.Stack.prepare_ip next = ok (some (.Emit plan), final) ∧
      plan.request = ipHeader.requested ∧ plan.link_len = linkHeader.len ∧
      plan.total.val = linkHeader.len.val + ipHeader.len.val ∧
      plan.frame_len.val = max plan.total.val linkHeader.least.val ∧
      final.ip = ip ∧ final.link = next.link ∧ final.last_now = s.last_now := by
  obtain ⟨_, sameIp, _, _, sameClock⟩ := prepare_emit_link_before_due_queue_frame
    s selected next q linkPlan out written inv early empty selection emitted
  have reentered : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
      next.ip next.last_now = ok (some ipHeader, ip) := by
    rw [sameIp, sameClock]
    exact ipPrepared
  obtain ⟨plan, final, run, request, linkLen, total, frame, ipEq, linkEq, clock⟩ :=
    prepare_ip_ready_from_current_header next ip ipHeader linkHeader reentered resolved sumFits
  exact ⟨plan, final, run, request, linkLen, total, frame, ipEq, linkEq, clock.trans sameClock⟩

/-- The terminal quiet native preparation identifies the raw Link result
and retains the complete IP state and stack clock. -/
theorem native_link_quiet_source {c : _root_.Link.Calls.Config}
    (s next : Stack R MB) (q : _root_.Link.Calls.State)
    (inv : LinkLayerState.StateInv c s.link q)
    (early : max s.last_now.val s.link.now.val < min s.link.due.val s.link.arp_due.val)
    (empty : s.link.owed_up_len = 0#usize)
    (quiet : tx.Stack.prepare_link s = ok (none, next)) :
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      LinkLayerState.Mem s.link s.last_now = ok (none, next.link) ∧
      next.ip = s.ip ∧ next.last_now = s.last_now := by
  have native := quiet
  rw [StackEffect.Tx.prepare_link_eq] at native
  obtain ⟨⟨header, link⟩, prepared, _⟩ := LinkLayerState.bind_success native
  have up := LinkLayerNdCore.prepare_owed_up_eq_before_due inv s.last_now
    (callTime_max_lt (Nat.lt_min.mp early).1) (callTime_max_lt (Nat.lt_min.mp early).2) header prepared
  obtain ⟨ip, installed, clock, shape⟩ := prepare_link_empty_up_result_frame
    s next link header none prepared (up.trans empty) quiet
  have headerNone := shape.mp rfl
  subst header
  refine ⟨?_, ip, clock⟩
  rwa [installed]

/-- Quiet preparation appends its actual source suffix to the same Link
history. The quiet next-instant credit is used only to retain current-form
OnTime; no later call or hardware service is inferred. -/
theorem native_link_quiet_rel {c : _root_.Link.Calls.Config}
    {s next : Stack R MB} {l h}
    (related : LinkLayerTop.TopRel c s.link l h)
    (early : max s.last_now.val s.link.now.val < min s.link.due.val s.link.arp_due.val)
    (empty : s.link.owed_up_len = 0#usize)
    (quiet : tx.Stack.prepare_link s = ok (none, next)) :
    ∃ events, LinkLayerTop.TopRel c next.link (l ++ events) h ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l s.last_now) events ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l events
        ((_root_.Link.Calls.rfc c).clock l s.last_now)
        ((_root_.Link.Calls.rfc c).clock l s.last_now) := by
  have keptRelated := related
  obtain ⟨q, _, _, inv, _, _⟩ := related
  obtain ⟨rawQuiet, _, _⟩ := native_link_quiet_source s next q inv early empty quiet
  obtain ⟨o, chosen, events, chose, after, stamped, _, idle⟩ :=
    LinkLayerTop.link_prepare_spec (LinkLayerNdBridge.topDeps c) s.last_now keptRelated
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
    LinkLayerState.Mem s.link s.last_now = ok (o, chosen) at chose
  rw [rawQuiet, ok.injEq] at chose
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj chose
  refine ⟨events, after, stamped, ?_⟩
  intro recoverable
  exact ((idle rfl).1 recoverable).mono (Nat.le_succ _)

/-- A real quiet Link preparation, with no frame deferred at the call's time,
removes the native outbound-ready guard.
A positive retained IP queue sets the next native IP-drain guard. No token
supply or termination of preceding Link callbacks follows from these facts. -/
theorem quiet_link_ip_reentry_guards {c : _root_.Link.Calls.Config}
    (s next : Stack R MB) (q : _root_.Link.Calls.State)
    (inv : LinkLayerState.StateInv c s.link q)
    (early : max s.last_now.val s.link.now.val < min s.link.due.val s.link.arp_due.val)
    (empty : s.link.owed_up_len = 0#usize)
    (owed : 0 < s.ip.host.icmp.len.val)
    (quiet : tx.Stack.prepare_link s = ok (none, next))
    (undeferred : LinkLayerDeferred.Undeferred s.link (max s.link.now.val (min s.last_now.val (U64.max - 1)))) :
    next.ip = s.ip ∧ next.last_now = s.last_now ∧
      tx.Stack.has_link_owed next = ok false ∧ tx.Stack.needs_ip_drain next = ok true := by
  obtain ⟨prepared, ip, clock⟩ := native_link_quiet_source s next q inv early empty quiet
  have readyNext := LinkLayerNdCore.prepare_none_owed_len_before_due inv s.last_now
    (callTime_max_lt (Nat.lt_min.mp early).1) (callTime_max_lt (Nat.lt_min.mp early).2) prepared
    undeferred
  have positive : next.ip.host.icmp.len > 0#usize := by rw [ip]; exact owed
  refine ⟨ip, clock, ?_, ?_⟩
  · simp [StackEffect.Tx.has_link_owed_eq, readyNext]
  · simp [StackEffect.Tx.needs_ip_drain_eq, fictionet_layer_ip.reasm.Reassembly.wake, positive]

/-- `quiet_link_ip_reentry_guards` while the layer below deferred a frame at
the call's time: the quiet Link preparation keeps the IP state and the stack
clock, and the IP drain guard is set; the link advances its clock to the
call's time and keeps its owed frames, changing the owed ring only to expire
anycast advertisements past their reply window, and while a frame is owed it
asks to be woken at the next time. -/
theorem quiet_link_ip_reentry_guards_deferred {c : _root_.Link.Calls.Config}
    (s next : Stack R MB) (q : _root_.Link.Calls.State)
    (inv : LinkLayerState.StateInv c s.link q)
    (early : max s.last_now.val s.link.now.val < min s.link.due.val s.link.arp_due.val)
    (empty : s.link.owed_up_len = 0#usize)
    (owed : 0 < s.ip.host.icmp.len.val)
    (quiet : tx.Stack.prepare_link s = ok (none, next))
    (deferred : ∃ x : U64, s.link.deferred = .At x ∧
      x.val = max s.link.now.val (min s.last_now.val (U64.max - 1))) :
    next.ip = s.ip ∧ next.last_now = s.last_now ∧ tx.Stack.needs_ip_drain next = ok true ∧
      next.link = { s.link with now := next.link.now,
                                owed := next.link.owed, owed_start := next.link.owed_start,
                                owed_len := next.link.owed_len } ∧
      next.link.now.val =
        max s.link.now.val (min s.last_now.val (U64.max - 1)) ∧
      ((∀ out ∈ LinkLayerState.owedNds (LinkLayerState.ringElems s.link.owed.val
          s.link.owed_start.val s.link.owed_len.val 8),
          ∀ t0 : U64, out.anycast_at = .At t0 →
            max s.link.now.val (min s.last_now.val (U64.max - 1)) <
              t0.val + 1001) →
        next.link = { s.link with now := next.link.now }) ∧
      (tx.Stack.has_link_owed next = ok true →
        ∃ w, fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
          LinkLayerState.Mem next.link = ok w ∧
          w.val = min (next.link.now.val + 1) (U64.max - 1)) := by
  obtain ⟨prepared, ip, clock⟩ := native_link_quiet_source s next q inv early empty quiet
  have early' : max s.link.now.val (min s.last_now.val (U64.max - 1)) < s.link.due.val := by
    have := (Nat.lt_min.mp early).1
    omega
  obtain ⟨frame, hnow, kept⟩ :=
    LinkLayerDeferred.prepare_held_before_due inv s.last_now early' deferred prepared
  have positive : next.ip.host.icmp.len > 0#usize := by rw [ip]; exact owed
  refine ⟨ip, clock, ?_, frame, hnow, kept, ?_⟩
  · simp [StackEffect.Tx.needs_ip_drain_eq, fictionet_layer_ip.reasm.Reassembly.wake, positive]
  · intro howed
    have hpos : next.link.owed_len > 0#usize := by
      rw [StackEffect.Tx.has_link_owed_eq] at howed
      simpa only [Result.ok.injEq, decide_eq_true_eq] using howed
    obtain ⟨x, hx, hxv⟩ := deferred
    have hdef : next.link.deferred = .At next.link.now := by
      have e : next.link.deferred = s.link.deferred := by rw [frame]
      rw [e, hx]
      exact congrArg _ (UScalar.eq_of_val_eq (by rw [hxv, hnow]))
    have hup : next.link.owed_up_len = 0#usize := by
      have e : next.link.owed_up_len = s.link.owed_up_len := by rw [frame]
      rw [e]; exact empty
    exact LinkLayerDeferred.wake_deferred_owed next.link hdef hup hpos
/-- Native IPv6 synchronization after the quiet Link exit keeps the Link
quiet. An owed frame after synchronization enables the IP drain. -/
theorem quiet_link_sync6_ip_reentry_guards {c : _root_.Link.Calls.Config}
    (s quietState final : Stack R MB) (q : _root_.Link.Calls.State) (changed : Bool)
    (hlaws : IpLayerWire.MemLaws (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB))
    (inv : LinkLayerState.StateInv c s.link q)
    (early : max s.last_now.val s.link.now.val < min s.link.due.val s.link.arp_due.val)
    (empty : s.link.owed_up_len = 0#usize) (owed : 0 < s.ip.host.icmp.len.val)
    (quiet : tx.Stack.prepare_link s = ok (none, quietState))
    (synced : Stack.sync6 quietState = ok (changed, final))
    (owedAfter : changed = true → 0 < final.ip.host.icmp.len.val)
    (undeferred : LinkLayerDeferred.Undeferred s.link (max s.link.now.val (min s.last_now.val (U64.max - 1)))) :
    (changed = false → final.ip.host.icmp = s.ip.host.icmp) ∧ final.ip.host.now = s.ip.host.now ∧
      tx.Stack.has_link_owed final = ok false ∧ tx.Stack.needs_ip_drain final = ok true ∧
      (changed = false → final.last_now = s.last_now) := by
  obtain ⟨sameIp, clock, noLink, _⟩ := quiet_link_ip_reentry_guards
    s quietState q inv early empty owed quiet undeferred
  obtain ⟨hostClock, unchanged, _⟩ := sync6_queue_clock quietState final changed hlaws synced
  have sameLink := sync6_link_frame quietState final changed hlaws synced
  have sameIcmp (same : changed = false) : final.ip.host.icmp = s.ip.host.icmp := by
    rw [unchanged same, sameIp]
  have positive : final.ip.host.icmp.len > 0#usize := by
    cases changed with
    | false => rw [sameIcmp rfl]; exact owed
    | true => exact owedAfter rfl
  refine ⟨sameIcmp, ?_, ?_, ?_, ?_⟩
  · rw [hostClock, sameIp]
  · rw [StackEffect.Tx.has_link_owed_eq] at noLink ⊢
    simpa only [sameLink] using noLink
  · simp [StackEffect.Tx.needs_ip_drain_eq, fictionet_layer_ip.reasm.Reassembly.wake, positive]
  · intro noChange
    rw [unchanged noChange]
    exact clock


/-- `quiet_link_sync6_ip_reentry_guards` while the layer below deferred a
frame at the call's time: native IPv6 synchronization after the quiet Link
exit keeps the link the quiet exit left, which keeps its owed frames, and an
owed frame after synchronization enables the IP drain. -/
theorem quiet_link_sync6_ip_reentry_guards_deferred {c : _root_.Link.Calls.Config}
    (s quietState final : Stack R MB) (q : _root_.Link.Calls.State) (changed : Bool)
    (hlaws : IpLayerWire.MemLaws (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB))
    (inv : LinkLayerState.StateInv c s.link q)
    (early : max s.last_now.val s.link.now.val < min s.link.due.val s.link.arp_due.val)
    (empty : s.link.owed_up_len = 0#usize) (owed : 0 < s.ip.host.icmp.len.val)
    (quiet : tx.Stack.prepare_link s = ok (none, quietState))
    (synced : Stack.sync6 quietState = ok (changed, final))
    (owedAfter : changed = true → 0 < final.ip.host.icmp.len.val)
    (deferred : ∃ x : U64, s.link.deferred = .At x ∧
      x.val = max s.link.now.val (min s.last_now.val (U64.max - 1))) :
    (changed = false → final.ip.host.icmp = s.ip.host.icmp) ∧ final.ip.host.now = s.ip.host.now ∧
      tx.Stack.needs_ip_drain final = ok true ∧
      (changed = false → final.last_now = s.last_now) ∧
      final.link = { s.link with now := final.link.now,
                                 owed := final.link.owed, owed_start := final.link.owed_start,
                                 owed_len := final.link.owed_len } ∧
      final.link.now.val =
        max s.link.now.val (min s.last_now.val (U64.max - 1)) ∧
      ((∀ out ∈ LinkLayerState.owedNds (LinkLayerState.ringElems s.link.owed.val
          s.link.owed_start.val s.link.owed_len.val 8),
          ∀ t0 : U64, out.anycast_at = .At t0 →
            max s.link.now.val (min s.last_now.val (U64.max - 1)) <
              t0.val + 1001) →
        final.link = { s.link with now := final.link.now }) ∧
      (tx.Stack.has_link_owed final = ok true →
        ∃ w, fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
          LinkLayerState.Mem final.link = ok w ∧
          w.val = min (final.link.now.val + 1) (U64.max - 1)) := by
  obtain ⟨sameIp, clock, _, frame, hnow, kept, wake⟩ := quiet_link_ip_reentry_guards_deferred
    s quietState q inv early empty owed quiet deferred
  obtain ⟨hostClock, unchanged, _⟩ := sync6_queue_clock quietState final changed hlaws synced
  have sameLink := sync6_link_frame quietState final changed hlaws synced
  have sameIcmp (same : changed = false) : final.ip.host.icmp = s.ip.host.icmp := by
    rw [unchanged same, sameIp]
  have positive : final.ip.host.icmp.len > 0#usize := by
    cases changed with
    | false => rw [sameIcmp rfl]; exact owed
    | true => exact owedAfter rfl
  have sameOwed : tx.Stack.has_link_owed final = tx.Stack.has_link_owed quietState := by
    rw [StackEffect.Tx.has_link_owed_eq, StackEffect.Tx.has_link_owed_eq, sameLink]
  refine ⟨sameIcmp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hostClock, sameIp]
  · simp [StackEffect.Tx.needs_ip_drain_eq, fictionet_layer_ip.reasm.Reassembly.wake, positive]
  · intro noChange
    rw [unchanged noChange]
    exact clock
  · rw [sameLink]; exact frame
  · rw [sameLink]; exact hnow
  · rw [sameLink]; exact kept
  · rw [sameOwed, sameLink]; exact wake
/-- Exact raw Link operations performed inside a native callback. Both the
rank and relation continuations consume this shared source certificate. -/
theorem native_link_callback_source {c : _root_.Link.Calls.Config}
    (s selected next : Stack R MB) (q : _root_.Link.Calls.State)
    (plan : tx.LinkPlan) (out written : Slice U8)
    (inv : LinkLayerState.StateInv c s.link q)
    (early : max s.last_now.val s.link.now.val < min s.link.due.val s.link.arp_due.val)
    (empty : s.link.owed_up_len = 0#usize)
    (prepared : tx.Stack.prepare_link s = ok (some plan, selected))
    (room : out.length = plan.frame_len.val)
    (emitted : tx.Stack.emit_link selected plan out = ok (next, written)) :
    ∃ (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
      (link : LinkLayerState.ArrayLink) (body wire : Slice U8),
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
        LinkLayerState.Mem s.link s.last_now = ok (some hd, link) ∧
      body.length = hd.len.val ∧
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
        LinkLayerState.Mem link s.last_now body = ok (next.link, wire) := by
  have native := prepared
  rw [StackEffect.Tx.prepare_link_eq] at native
  obtain ⟨⟨header, link⟩, rawPrepared, _⟩ := LinkLayerState.bind_success native
  have up := LinkLayerNdCore.prepare_owed_up_eq_before_due inv s.last_now
    (callTime_max_lt (Nat.lt_min.mp early).1) (callTime_max_lt (Nat.lt_min.mp early).2) header rawPrepared
  obtain ⟨_, installed, clock, planShape⟩ := prepare_link_empty_up_plan_frame
    s selected link header (some plan) rawPrepared (up.trans empty) prepared
  cases header with
  | none => simp at planShape
  | some hd =>
    have planEq : plan = ({ len := hd.len, frame_len := if hd.len < hd.least then hd.least else hd.len } : tx.LinkPlan) := by
      simpa only [Option.map_some, Option.some.injEq] using planShape
    have planLen : plan.len = hd.len := by rw [planEq]
    have validRoom : plan.len ≤ plan.frame_len ∧ plan.frame_len.val ≤ out.length := by
      refine ⟨?_, by rw [room]⟩
      rw [planEq]
      dsimp only
      split <;> scalar_tac
    obtain ⟨_, _, _, source⟩ := emit_link_queue_frame_with_source selected next plan out written emitted
    obtain ⟨body, wire, bodyLen, rawEmitted⟩ := source validRoom
    rw [installed, clock] at rawEmitted
    have rawRoom : body.length = hd.len.val := by rw [bodyLen, planLen]
    exact ⟨hd, link, body, wire, rawPrepared, rawRoom, rawEmitted⟩

/-- The existing Link burst measure also decreases across the actual
before-deadline native prepare and correctly sized emission callback.
This bounds successful callback prefixes, not native scheduling or token supply. -/
theorem native_link_callback_burst_lt (c : _root_.Link.Calls.Config) :
    ∃ burst : LinkLayerState.ArrayLink → Nat,
      ∀ {s selected next : Stack R MB} {l h} (plan : tx.LinkPlan) (out written : Slice U8),
        LinkLayerTop.TopRel c s.link l h →
        max s.last_now.val s.link.now.val < min s.link.due.val s.link.arp_due.val →
        s.link.owed_up_len = 0#usize →
        tx.Stack.prepare_link s = ok (some plan, selected) →
        out.length = plan.frame_len.val →
        tx.Stack.emit_link selected plan out = ok (next, written) →
        burst next.link < burst s.link := by
  obtain ⟨_, burst, _, _, _, _, decrease, _⟩ :=
    LinkLayerTop.link_progress_spec (LinkLayerNdBridge.topDeps c)
  refine ⟨burst, ?_⟩
  intro s selected next l h plan out written related early empty prepared room emitted
  have keptRelated := related
  obtain ⟨q, _, _, inv, _, _⟩ := related
  obtain ⟨hd, link, body, wire, rawPrepared, rawRoom, rawEmitted⟩ :=
    native_link_callback_source s selected next q plan out written inv early empty prepared room emitted
  exact decrease s.last_now hd link body next.link wire keptRelated rawPrepared rawRoom rawEmitted

/-- An actual native callback extends the same Link history by the raw
prepare and emit suffixes. The crossing records the actual raw emitted
wire; identifying a device's full padded buffer is a separate fact. -/
theorem native_link_callback_rel {c : _root_.Link.Calls.Config}
    {s selected next : Stack R MB} {l h}
    (plan : tx.LinkPlan) (out written : Slice U8)
    (related : LinkLayerTop.TopRel c s.link l h)
    (early : max s.last_now.val s.link.now.val < min s.link.due.val s.link.arp_due.val)
    (empty : s.link.owed_up_len = 0#usize)
    (prepared : tx.Stack.prepare_link s = ok (some plan, selected))
    (room : out.length = plan.frame_len.val)
    (emitted : tx.Stack.emit_link selected plan out = ok (next, written)) :
    ∃ (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
      (link : LinkLayerState.ArrayLink) (body wire : Slice U8)
      (esPrepare esEmit : List _root_.Link.Calls.Ev),
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
        LinkLayerState.Mem s.link s.last_now = ok (some hd, link) ∧
      body.length = hd.len.val ∧
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
        LinkLayerState.Mem link s.last_now body = ok (next.link, wire) ∧
      LinkLayerTop.TopRel c next.link (l ++ (esPrepare ++ esEmit))
        (h ++ [.down (.unit hd.requested wire.val)]) ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l s.last_now)
        (esPrepare ++ esEmit) ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l (esPrepare ++ esEmit)
        ((_root_.Link.Calls.rfc c).clock l s.last_now)
        ((_root_.Link.Calls.rfc c).clock l s.last_now) := by
  have keptRelated := related
  obtain ⟨q, _, _, inv, _, _⟩ := related
  obtain ⟨hd, link, body, wire, rawPrepared, rawRoom, rawEmitted⟩ :=
    native_link_callback_source s selected next q plan out written inv early empty prepared room emitted
  obtain ⟨o, chosen, esPrepare, chose, afterPrepare, atPrepare, ready, _⟩ :=
    LinkLayerTop.link_prepare_spec (LinkLayerNdBridge.topDeps c) s.last_now keptRelated
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
    LinkLayerState.Mem s.link s.last_now = ok (o, chosen) at chose
  rw [rawPrepared, ok.injEq] at chose
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj chose
  obtain ⟨_, _, onPrepare, emitReady, _, _⟩ := ready hd rfl
  obtain ⟨after, rawWire, esEmit, produced, _, afterEmit, atEmit, onEmit⟩ := emitReady body rawRoom
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
    LinkLayerState.Mem link s.last_now body = ok (after, rawWire) at produced
  rw [rawEmitted, ok.injEq] at produced
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj produced
  rw [Machines.Calls.clock_append_at atPrepare] at atEmit onEmit
  refine ⟨hd, link, body, wire, esPrepare, esEmit, rawPrepared, rawRoom, rawEmitted, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc] using afterEmit
  · intro e member
    rcases List.mem_append.mp member with left | right
    · exact atPrepare e left
    · exact atEmit e right
  · intro recoverable
    simpa only [List.append_assoc] using onEmit (onPrepare recoverable)

/-- A supplied finite prefix of actual native callbacks extends one initial
Link history. The existing burst bounds its length; callbacks retain the
same IP state, clock and empty notice queue. The hypotheses provide the
calls and their room, not a hardware scheduler or an eventual next token. -/
theorem native_link_callback_prefix (c : _root_.Link.Calls.Config) :
    ∃ burst : LinkLayerState.ArrayLink → Nat,
      ∀ (count : Nat) (states : Nat → Stack R MB) {l h},
        LinkLayerTop.TopRel c (states 0).link l h →
        (states 0).link.owed_up_len = 0#usize →
        (∀ k, k < count →
          max (states k).last_now.val (states k).link.now.val <
            min (states k).link.due.val (states k).link.arp_due.val ∧
          ∃ (selected : Stack R MB) (plan : tx.LinkPlan) (out written : Slice U8),
            tx.Stack.prepare_link (states k) = ok (some plan, selected) ∧
            out.length = plan.frame_len.val ∧
            tx.Stack.emit_link selected plan out = ok (states (k + 1), written)) →
        ∃ events controls,
          LinkLayerTop.TopRel c (states count).link (l ++ events) (h ++ controls) ∧
          controls.length = count ∧
          count + burst (states count).link ≤ burst (states 0).link ∧
          (states count).ip = (states 0).ip ∧
          (states count).last_now = (states 0).last_now ∧
          (states count).link.owed_up_len = 0#usize ∧
          (_root_.Link.Calls.rfc c).At
            ((_root_.Link.Calls.rfc c).clock l (states 0).last_now) events ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l events
            ((_root_.Link.Calls.rfc c).clock l (states 0).last_now)
            ((_root_.Link.Calls.rfc c).clock l (states 0).last_now) := by
  obtain ⟨burst, decreases⟩ := native_link_callback_burst_lt c
  refine ⟨burst, ?_⟩
  intro count states l h initial empty visits
  have prefixFacts : ∀ k, k ≤ count → ∃ events controls,
      LinkLayerTop.TopRel c (states k).link (l ++ events) (h ++ controls) ∧
      controls.length = k ∧ k + burst (states k).link ≤ burst (states 0).link ∧
      (states k).ip = (states 0).ip ∧ (states k).last_now = (states 0).last_now ∧
      (states k).link.owed_up_len = 0#usize ∧
      (_root_.Link.Calls.rfc c).At
        ((_root_.Link.Calls.rfc c).clock l (states 0).last_now) events ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l events
        ((_root_.Link.Calls.rfc c).clock l (states 0).last_now)
        ((_root_.Link.Calls.rfc c).clock l (states 0).last_now) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], [], ?_, rfl, by omega, rfl, rfl, empty, ?_, ?_⟩
      · simpa only [List.append_nil] using initial
      · intro e member
        simp at member
      · intro recoverable
        simpa only [List.append_nil] using recoverable
    | succ k ih =>
      intro within
      obtain ⟨events, controls, related, length, budget, sameIp, sameClock, noUp, atOld, onOld⟩ := ih (by omega)
      obtain ⟨early, selected, plan, out, written, prepared, room, emitted⟩ := visits k (by omega)
      have decrease := decreases plan out written related early noUp prepared room emitted
      obtain ⟨hd, _, _, wire, esPrepare, esEmit, _, _, _, nextRel, atNext, onNext⟩ :=
        native_link_callback_rel plan out written related early noUp prepared room emitted
      have relatedForFrame := related
      obtain ⟨q, _, _, inv, _, _⟩ := relatedForFrame
      obtain ⟨_, ipNext, _, noUpNext, clockNext⟩ := prepare_emit_link_before_due_queue_frame
        (states k) selected (states (k + 1)) q plan out written inv early noUp prepared emitted
      have clockEq : (_root_.Link.Calls.rfc c).clock (l ++ events) (states k).last_now =
          (_root_.Link.Calls.rfc c).clock l (states 0).last_now := by
        rw [sameClock]
        exact Machines.Calls.clock_append_at atOld
      rw [clockEq] at atNext onNext
      refine ⟨events ++ (esPrepare ++ esEmit), controls ++ [.down (.unit hd.requested wire.val)],
        ?_, ?_, by omega, ipNext.trans sameIp, clockNext.trans sameClock, noUpNext, ?_, ?_⟩
      · simpa only [List.append_assoc] using nextRel
      · simp only [List.length_append, List.length_singleton, length]
      · intro e member
        rcases List.mem_append.mp member with old | added
        · exact atOld e old
        · exact atNext e added
      · intro recoverable
        simpa only [List.append_assoc] using onNext (onOld recoverable)
  exact prefixFacts count (Nat.le_refl _)

/-- An actual quiet exit after the supplied callback prefix permits native
IP planning after synchronization. The IP header and Link resolution come
from the synchronized state. An unchanged generation preserves the FIFO,
and changed synchronization requires an owed frame after revalidation. -/
theorem native_link_prefix_ip_reentry (c : _root_.Link.Calls.Config) :
    ∃ burst : LinkLayerState.ArrayLink → Nat,
      ∀ (count : Nat) (states : Nat → Stack R MB) (quietState synchronized : Stack R MB) (changed : Bool)
        (ip : fictionet_layer_ip.Ip (IpArena R MB) (Std.Array fictionet_layer_ip.Cidr4 4#usize)
          (Std.Array fictionet_layer_ip.Cidr6 4#usize)
          (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
          (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
          (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 R)
          (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 MB) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize))
        (ipHeader : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
        (linkHeader : fictionet_core.layer.Header fictionet_interface_frames.Device) {l h},
        LinkLayerTop.TopRel c (states 0).link l h →
        (states 0).link.owed_up_len = 0#usize → 0 < (states 0).ip.host.icmp.len.val →
        IpLayerWire.MemLaws (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB) →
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
        Stack.sync6 quietState = ok (changed, synchronized) →
        (changed = true → 0 < synchronized.ip.host.icmp.len.val) →
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
          (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
          synchronized.ip synchronized.last_now = ok (some ipHeader, ip) →
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
          LinkLayerState.Mem synchronized.link ipHeader.requested = ok (.Now linkHeader) →
        linkHeader.len.val + ipHeader.len.val ≤ Usize.max →
        ∃ events controls quietEvents plan final,
          LinkLayerTop.TopRel c final.link (l ++ (events ++ quietEvents)) (h ++ controls) ∧
          controls.length = count ∧ count + burst (states count).link ≤ burst (states 0).link ∧
          (changed = false → synchronized.ip.host.icmp = (states 0).ip.host.icmp) ∧
          synchronized.ip.host.now = (states 0).ip.host.now ∧
          tx.Stack.has_link_owed synchronized = ok false ∧ tx.Stack.needs_ip_drain synchronized = ok true ∧
          tx.Stack.prepare_ip synchronized = ok (some (.Emit plan), final) ∧
          plan.request = ipHeader.requested ∧ plan.link_len = linkHeader.len ∧
          plan.total.val = linkHeader.len.val + ipHeader.len.val ∧
          plan.frame_len.val = max plan.total.val linkHeader.least.val ∧
          final.ip = ip ∧ final.link = synchronized.link ∧ final.last_now = synchronized.last_now ∧
          (_root_.Link.Calls.rfc c).At
            ((_root_.Link.Calls.rfc c).clock l (states 0).last_now) (events ++ quietEvents) ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l (events ++ quietEvents)
            ((_root_.Link.Calls.rfc c).clock l (states 0).last_now)
            ((_root_.Link.Calls.rfc c).clock l (states 0).last_now) := by
  obtain ⟨burst, prefixFacts⟩ := native_link_callback_prefix c
  refine ⟨burst, ?_⟩
  intro count states quietState synchronized changed ip ipHeader linkHeader l h initial empty owed laws
    visits terminalEarly undeferred quiet synced owedAfter ipPrepared resolved sumFits
  obtain ⟨events, controls, related, length, budget, sameIp, sameClock, noUp, stamped, onTime⟩ :=
    prefixFacts count states initial empty visits
  obtain ⟨quietEvents, quietRelated, quietAt, quietOn⟩ :=
    native_link_quiet_rel related terminalEarly noUp quiet
  have currentRelated := related
  obtain ⟨q, _, _, inv, _, _⟩ := currentRelated
  have stillOwed : 0 < (states count).ip.host.icmp.len.val := by rw [sameIp]; exact owed
  obtain ⟨fifo, hostClock, noLink, ipNeeded, _⟩ := quiet_link_sync6_ip_reentry_guards
    (states count) quietState synchronized q changed laws inv terminalEarly noUp stillOwed quiet synced owedAfter
    undeferred
  have sameLink := sync6_link_frame quietState synchronized changed laws synced
  obtain ⟨plan, final, ready, request, linkLen, total, frame, finalIp, finalLink, finalClock⟩ :=
    prepare_ip_ready_from_current_header synchronized ip ipHeader linkHeader ipPrepared resolved sumFits
  have sameTick : (_root_.Link.Calls.rfc c).clock (l ++ events) (states count).last_now =
      (_root_.Link.Calls.rfc c).clock l (states 0).last_now := by
    rw [sameClock]
    exact Machines.Calls.clock_append_at stamped
  rw [sameTick] at quietAt quietOn
  refine ⟨events, controls, quietEvents, plan, final, ?_, length, budget,
    ?_, ?_, noLink, ipNeeded, ready, request, linkLen, total, frame, finalIp, finalLink, finalClock, ?_, ?_⟩
  · rw [finalLink, sameLink]
    simpa only [List.append_assoc] using quietRelated
  · intro same
    rw [fifo same, sameIp]
  · rw [hostClock, sameIp]
  · intro e member
    rcases List.mem_append.mp member with old | added
    · exact stamped e old
    · exact quietAt e added
  · intro recoverable
    simpa only [List.append_assoc] using quietOn (onTime recoverable)
/-- `native_link_prefix_ip_reentry` while the layer below deferred a frame at
the terminal quiet call's time: native IP planning after synchronization is
the same, and the link the quiet exit left keeps its owed frames, changing the
owed ring only to expire anycast advertisements past their reply window, and
while a frame is owed asks to be woken at the next time. -/
theorem native_link_prefix_ip_reentry_deferred (c : _root_.Link.Calls.Config) :
    ∃ burst : LinkLayerState.ArrayLink → Nat,
      ∀ (count : Nat) (states : Nat → Stack R MB) (quietState synchronized : Stack R MB) (changed : Bool)
        (ip : fictionet_layer_ip.Ip (IpArena R MB) (Std.Array fictionet_layer_ip.Cidr4 4#usize)
          (Std.Array fictionet_layer_ip.Cidr6 4#usize)
          (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
          (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
          (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 R)
          (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 MB) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize))
        (ipHeader : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
        (linkHeader : fictionet_core.layer.Header fictionet_interface_frames.Device) {l h},
        LinkLayerTop.TopRel c (states 0).link l h →
        (states 0).link.owed_up_len = 0#usize → 0 < (states 0).ip.host.icmp.len.val →
        IpLayerWire.MemLaws (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB) →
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
        Stack.sync6 quietState = ok (changed, synchronized) →
        (changed = true → 0 < synchronized.ip.host.icmp.len.val) →
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
          (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
          synchronized.ip synchronized.last_now = ok (some ipHeader, ip) →
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
          LinkLayerState.Mem synchronized.link ipHeader.requested = ok (.Now linkHeader) →
        linkHeader.len.val + ipHeader.len.val ≤ Usize.max →
        ∃ events controls quietEvents plan final,
          LinkLayerTop.TopRel c final.link (l ++ (events ++ quietEvents)) (h ++ controls) ∧
          controls.length = count ∧ count + burst (states count).link ≤ burst (states 0).link ∧
          (changed = false → synchronized.ip.host.icmp = (states 0).ip.host.icmp) ∧
          synchronized.ip.host.now = (states 0).ip.host.now ∧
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
          tx.Stack.prepare_ip synchronized = ok (some (.Emit plan), final) ∧
          plan.request = ipHeader.requested ∧ plan.link_len = linkHeader.len ∧
          plan.total.val = linkHeader.len.val + ipHeader.len.val ∧
          plan.frame_len.val = max plan.total.val linkHeader.least.val ∧
          final.ip = ip ∧ final.link = synchronized.link ∧ final.last_now = synchronized.last_now ∧
          (_root_.Link.Calls.rfc c).At
            ((_root_.Link.Calls.rfc c).clock l (states 0).last_now) (events ++ quietEvents) ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l (events ++ quietEvents)
            ((_root_.Link.Calls.rfc c).clock l (states 0).last_now)
            ((_root_.Link.Calls.rfc c).clock l (states 0).last_now) := by
  obtain ⟨burst, prefixFacts⟩ := native_link_callback_prefix c
  refine ⟨burst, ?_⟩
  intro count states quietState synchronized changed ip ipHeader linkHeader l h initial empty owed laws
    visits terminalEarly deferred quiet synced owedAfter ipPrepared resolved sumFits
  obtain ⟨events, controls, related, length, budget, sameIp, sameClock, noUp, stamped, onTime⟩ :=
    prefixFacts count states initial empty visits
  obtain ⟨quietEvents, quietRelated, quietAt, quietOn⟩ :=
    native_link_quiet_rel related terminalEarly noUp quiet
  have currentRelated := related
  obtain ⟨q, _, _, inv, _, _⟩ := currentRelated
  have stillOwed : 0 < (states count).ip.host.icmp.len.val := by rw [sameIp]; exact owed
  obtain ⟨fifo, hostClock, ipNeeded, _, linkFrame, linkNow, linkKept, linkWake⟩ :=
    quiet_link_sync6_ip_reentry_guards_deferred
    (states count) quietState synchronized q changed laws inv terminalEarly noUp stillOwed quiet synced owedAfter
    deferred
  have sameLink := sync6_link_frame quietState synchronized changed laws synced
  obtain ⟨plan, final, ready, request, linkLen, total, frame, finalIp, finalLink, finalClock⟩ :=
    prepare_ip_ready_from_current_header synchronized ip ipHeader linkHeader ipPrepared resolved sumFits
  have sameTick : (_root_.Link.Calls.rfc c).clock (l ++ events) (states count).last_now =
      (_root_.Link.Calls.rfc c).clock l (states 0).last_now := by
    rw [sameClock]
    exact Machines.Calls.clock_append_at stamped
  rw [sameTick] at quietAt quietOn
  refine ⟨events, controls, quietEvents, plan, final, ?_, length, budget,
    ?_, ?_, linkFrame, linkNow, linkKept, linkWake, ipNeeded, ready, request, linkLen, total, frame, finalIp, finalLink, finalClock, ?_, ?_⟩
  · rw [finalLink, sameLink]
    simpa only [List.append_assoc] using quietRelated
  · intro same
    rw [fifo same, sameIp]
  · rw [hostClock, sameIp]
  · intro e member
    rcases List.mem_append.mp member with old | added
    · exact stamped e old
    · exact quietAt e added
  · intro recoverable
    simpa only [List.append_assoc] using quietOn (onTime recoverable)

end StackDifftest
