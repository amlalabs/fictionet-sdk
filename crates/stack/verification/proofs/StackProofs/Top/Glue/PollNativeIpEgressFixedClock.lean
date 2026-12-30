import IpLayer.Top.Wrap
import IpLayer.Top.Join.Retries
import IpLayer.Top.LocalCall
import IpLayer.Top.Rfc.NoticeDone
import IpLayer.Top.Routed.HeadReady
import StackProofs.Top.Glue.IpWrapReading
import StackProofs.Top.Glue.PollNativeRoute6OperativeWrap
import StackProofs.Top.Glue.PollEntryIpNativeHeaderRefusalsV6
import StackProofs.Top.Glue.PollNativeTransportClockCache
import StackProofs.Top.Glue.PollEntryIpNativePrepareCache
import StackProofs.Top.Glue.IpSameReading
import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback
import StackProofs.Top.Glue.PollNativeEmptyRoutesInductiveOps

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop Machines
open StackIpLessons (ipApi)
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- IP readiness at the egress tick. With a static route installed IP is at the
tick, and with an IPv6 one the cached route has not ended. -/
structure IpEgressClockReadyAt (tick : U64) (s : StackDriven.IpState im) : Prop where
  ceiling : s.host.now.val ≤ callTime tick
  settled : HasRoutes s → s.host.now.val = callTime tick
  fresh : IpSendLast6Fresh (triedRoutes6 s) s

/-- IP is ready for a turn of the transports: at the tick, and a report that it makes now finds its place without a drop. -/
structure IpTurnReadyAt (tick : U64) (s : StackDriven.IpState im) : Prop extends IpEgressClockReadyAt tick s where
  head : HeadReady (ipMem im) (callTime tick) s.host

theorem IpPollClockReady.toIpEgressClockReadyAt {stack : stackOn! lm im} (h : IpPollClockReady stack) :
    IpEgressClockReadyAt stack.last_now stack.ip :=
  ⟨by rw [callTime_eq_val_of_lt_max h.clockBound]; exact h.lowerReady.ipClock, h.cacheFresh.1, h.cacheFresh.2⟩

/-- A step that settles the tables leaves no IPv6 route where there was none. -/
theorem SameSettled.has_routes6 {s next : StackDriven.IpState im} (same : SameSettled s next)
    (nonempty : triedRoutes6 next ≠ []) : triedRoutes6 s ≠ [] := by
  rwa [ne_eq, triedRoutes6_eq_nil, same.liveRoutes6_eq, ← triedRoutes6_eq_nil] at nonempty

/-- A call that keeps the routes, and with one installed the clock and the cached
route, keeps IP ready. -/
private theorem IpEgressClockReadyAt.of_kept {tick : U64} {s next : StackDriven.IpState im}
    (h : IpEgressClockReadyAt tick s) (routes : SameSettled s next)
    (ceiling : next.host.now.val ≤ callTime tick)
    (kept : HasRoutes next → next.host.now = s.host.now ∧ next.host.last6 = s.host.last6 ∧
      next.host.last6_until = s.host.last6_until) :
    IpEgressClockReadyAt tick next := by
  refine ⟨ceiling, fun live => ?_, fun nonempty => ?_⟩
  · rw [(kept live).1]
    exact h.settled (.of_lens routes.routeLens.1 routes.routeLens.2 live)
  · obtain ⟨clock, cached, untilEq⟩ := kept (.of_routes6 nonempty)
    rw [cached, clock, untilEq]
    exact h.fresh (routes.has_routes6 nonempty)

theorem IpEgressClockReadyAt.of_prepare {tick : U64} {s next : StackDriven.IpState im}
    {header : Option (layer.Header (Frame U32))}
    (h : IpEgressClockReadyAt tick s) (bounded : tick.val < U64.max)
    (ran : (ipLayer im).prepare s tick = ok (header, next)) :
    IpEgressClockReadyAt tick next := by
  obtain ⟨_, atTick, fresh⟩ := ipNative_prepare_last6Fresh h.ceiling ran
  have same := callTime_eq_val_of_lt_max bounded
  exact ⟨same.symm ▸ ip_prepare_clock_le ran (same ▸ h.ceiling) le_rfl, atTick, fresh⟩

theorem IpEgressClockReadyAt.of_wrap {tick : U64} {s next : StackDriven.IpState im}
    {rq : IpSend U32 Unit} {out out' : Slice U8}
    (h : IpEgressClockReadyAt tick s) (bounded : tick.val < U64.max)
    (ran : (ipLayer im).wrap s tick rq out = ok (next, out')) :
    IpEgressClockReadyAt tick next := by
  have same := callTime_eq_val_of_lt_max bounded
  have routes := (SameFitted.of ((IpLayerTop.wrap_reads StackDriven.ipMem_laws ran).mono fun _ _ => IpLayerTop.Wrapped.fitted)).settled
  refine ⟨same.symm ▸ ip_wrap_clock_le ran (same ▸ h.ceiling) le_rfl, ?_, ?_⟩
  · intro live
    exact (ipNative_wrap_preserves_last6Fresh_at_poll_clock
      (h.settled (.of_lens routes.routeLens.1 routes.routeLens.2 live)).symm h.fresh ran).1
  · intro nonempty
    exact (ipNative_wrap_preserves_last6Fresh_at_poll_clock
      (h.settled (.of_routes6 (routes.has_routes6 nonempty))).symm h.fresh ran).2.2 nonempty

/-- A call for a packet that stays inside the host keeps IP ready, whatever it writes beside the host. -/
theorem IpEgressClockReadyAt.of_local {tick : U64} {ip : StackDriven.IpState im} (h : IpEgressClockReadyAt tick ip)
    (bounded : tick.val < U64.max) {host memory} (call : LocalCall (ipMem im) tick ip.host host) :
    IpEgressClockReadyAt tick { ip with host, reasm := { ip.reasm with memory } } := by
  have same := callTime_eq_val_of_lt_max bounded
  have most := h.ceiling
  obtain ⟨_, _, _, run⟩ | rests := call.wraps_or_rests
  · have ready := h.of_wrap bounded (IpLayerTop.wrap_iff.mpr ⟨_, rfl, run⟩)
    exact ⟨ready.ceiling, ready.settled, ready.fresh⟩
  · have late := rests.late
    have routes : SameSettled ip { ip with host, reasm := { ip.reasm with memory } } :=
      .of (IpLayerTop.local_reads StackDriven.ipMem_laws call)
    have stands (live : HasRoutes ip) : host.now = ip.host.now :=
      UScalar.eq_of_val_eq (by have := h.settled live; have := rests.clock; omega)
    refine ⟨by dsimp only; omega, fun live => ?_, fun nonempty => ?_⟩
    · have was : HasRoutes ip := .of_lens routes.routeLens.1 routes.routeLens.2 live
      exact (congrArg (·.val) (stands was)).trans (h.settled was)
    · replace nonempty := routes.has_routes6 nonempty
      refine rests.last6.elim (fun ⟨last, until_⟩ => ?_) .inl
      dsimp only
      rw [last, until_, stands (.of_routes6 nonempty)]
      exact h.fresh nonempty

theorem IpEgressClockReadyAt.of_want {tick : U64} {s next : StackDriven.IpState im}
    {rq : IpSend U32 Unit} (h : IpEgressClockReadyAt tick s)
    (ran : (ipLayer im).want s tick rq = ok next) : IpEgressClockReadyAt tick next := by
  obtain ⟨_, clock, _, _, cached, untilEq, _⟩ := ip_want_keeps_cache_fields ran
  exact h.of_kept ((SameFitted.of (IpLayerTop.want_reads StackDriven.ipMem_laws ran)).settled) (clock ▸ h.ceiling) fun _ => ⟨clock, cached, untilEq⟩

private theorem path_too_big_keeps_cache_at_settled_clock
    {tick : U64} {s next : StackDriven.IpState im} {notice : TooBig}
    (atTick : callTime tick ≤ s.host.now.val)
    (ran : Ip.path_too_big (ipMem im) s tick notice = ok next) :
    next.host.now = s.host.now ∧ next.host.last6 = s.host.last6 ∧
      next.host.last6_until = s.host.last6_until := by
  unfold Ip.path_too_big at ran
  rw [ipNative_host_tick_at_settled_clock s.host tick atTick, Std.bind_ok, Std.uncurry_apply_pair] at ran
  cases destination : notice.destination with
  | V4 d =>
    simp only [destination] at ran
    obtain ⟨dest4, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨host', updated, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    have keep := IpLayerTop.lower_path_paths_only (ipMem im) s.host dest4 notice
    rw [updated, Std.bind_ok, ok.injEq] at keep
    exact ⟨congrArg (·.now) keep, congrArg (·.last6) keep, congrArg (·.last6_until) keep⟩
  | V6 d =>
    simp only [destination] at ran
    obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    split at ran
    · obtain ⟨dest6, -, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨host', updated, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
      have keep := IpLayerTop.too_big6_paths_only (ipMem im) s.host s.host.now dest6 notice.mtu
      rw [updated, Std.bind_ok, ok.injEq] at keep
      exact ⟨congrArg (·.now) keep, congrArg (·.last6) keep, congrArg (·.last6_until) keep⟩
    · cases Library.ok_inj ran
      exact ⟨rfl, rfl, rfl⟩

theorem IpEgressClockReadyAt.of_path_too_big
    {tick : U64} {s next : StackDriven.IpState im} {notice : TooBig}
    (h : IpEgressClockReadyAt tick s) (bounded : tick.val < U64.max)
    (ran : Ip.path_too_big (ipMem im) s tick notice = ok next) :
    IpEgressClockReadyAt tick next := by
  have same := callTime_eq_val_of_lt_max bounded
  have routes := (SameFitted.of (IpLayerTop.path_too_big_reads StackDriven.ipMem_laws ran)).settled
  exact h.of_kept routes (same.symm ▸ ip_path_too_big_clock_le ran (same ▸ h.ceiling) le_rfl) fun live =>
    path_too_big_keeps_cache_at_settled_clock (h.settled (.of_lens routes.routeLens.1 routes.routeLens.2 live)).ge ran

theorem IpEgressClockReadyAt.of_transport_call
    {tick : U64} {s next : StackDriven.IpState im}
    {q : RfcFormIpReading.IpCall} {answer : RfcFormIpReading.IpAnswer}
    (h : IpEgressClockReadyAt tick s) (bounded : tick.val < U64.max)
    (ran : (ipApi (ipMem im)).call s tick q = ok (answer, next)) :
    IpEgressClockReadyAt tick next := by
  cases q with
  | maxSizes rq =>
    change (do let sizes ← Ip.max_sizes4 (ipMem im) s tick rq; ok (.sizes sizes, s)) =
      ok (answer, next) at ran
    obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    cases (Library.ok_pair_inj ran).2
    exact h
  | pathTooBig notice =>
    change (do let updated ← Ip.path_too_big (ipMem im) s tick notice; ok (.taken, updated)) =
      ok (answer, next) at ran
    obtain ⟨_, updated, ran⟩ := Library.bind_ok_inv ran
    cases (Library.ok_pair_inj ran).2
    exact h.of_path_too_big bounded updated
  | acquiring _ | loopback _ | reassemblyTimeout _ | anyIp _ | gateway4 _ _ =>
    simp [ipApi, IpLayerTop.ipTransportApi] at ran

theorem IpEgressClockReadyAt.of_pull {tick : U64} {s next : StackDriven.IpState im}
    {answer}
    (h : IpEgressClockReadyAt tick s)
    (ran : (ipTakes im).pull s tick = ok (answer, next)) :
    IpEgressClockReadyAt tick next := by
  have expected := IpLayerSend.pull_spec (ipMem im) s tick
  cases (Library.ok_pair_inj (expected.symm.trans ran)).2
  exact h

theorem IpEgressClockReadyAt.of_same_host {tick : U64} {s next : StackDriven.IpState im}
    (h : IpEgressClockReadyAt tick s) (sameHost : next.host = s.host) :
    IpEgressClockReadyAt tick next :=
  h.of_kept (SameFitted.of_host sameHost).settled (sameHost ▸ h.ceiling) fun _ => by rw [sameHost]; exact ⟨rfl, rfl, rfl⟩

theorem IpEgressClockReadyAt.of_unblocked {tick : U64} {s next : StackDriven.IpState im}
    (h : IpEgressClockReadyAt tick s)
    (ran : (ipLayer im).unblocked s = ok next) : IpEgressClockReadyAt tick next := by
  have same := congrArg Ip.host (unblocked_shape (mem := ipMem im) ran)
  exact h.of_same_host same

theorem IpEgressClockReadyAt.of_deferred {tick now : U64} {s next : StackDriven.IpState im}
    (h : IpEgressClockReadyAt tick s)
    (ran : (ipLayer im).deferred s now = ok next) : IpEgressClockReadyAt tick next := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred
    (ipMem im) s now = ok next at ran
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  split at ran <;> (cases Library.ok_inj ran; exact h.of_same_host rfl)

theorem IpEgressClockReadyAt.of_lower_progress {tick : U64}
    {s next : StackDriven.IpState im}
    (h : IpEgressClockReadyAt tick s)
    (ran : (ipLayer im).lower_progress s = ok next) : IpEgressClockReadyAt tick next := by
  rw [lower_progress_shape (ipMem im) ran]
  exact h.of_same_host rfl

theorem IpEgressClockReadyAt.of_deferred_for {tick now : U64}
    {s next : StackDriven.IpState im} {retry : layer.Retry}
    (h : IpEgressClockReadyAt tick s)
    (ran : (ipLayer im).deferred_for s now retry = ok next) : IpEgressClockReadyAt tick next := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
    (ipMem im) s now retry = ok next at ran
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for at ran
  obtain ⟨deferred, ranDefer, ran⟩ := Library.bind_ok_inv ran
  have ready := h.of_deferred ranDefer
  obtain ⟨choice, _, ran⟩ := Library.bind_ok_inv ran
  cases choice <;> (cases Library.ok_inj ran; exact ready.of_same_host rfl)

theorem IpEgressClockReadyAt.of_unsent {tick : U64} {s next : StackDriven.IpState im}
    {why : SendRefusal}
    (h : IpEgressClockReadyAt tick s)
    (ran : (ipLayer im).unsent s tick why = ok next) : IpEgressClockReadyAt tick next := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
    (ipMem im) s tick why = ok next at ran
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  exact h.of_kept (.refl _) h.ceiling fun _ => ⟨rfl, rfl, rfl⟩

theorem IpEgressClockReadyAt.of_emit {tick : U64} {s next : StackDriven.IpState im}
    {out out' : Slice U8}
    (h : IpEgressClockReadyAt tick s) (bounded : tick.val < U64.max)
    (ran : (ipLayer im).emit s tick out = ok (next, out')) : IpEgressClockReadyAt tick next := by
  have same := callTime_eq_val_of_lt_max bounded
  have routes := (SameFitted.of (IpLayerTop.emit_reads StackDriven.ipMem_laws ran)).settled
  have clockCache (live : HasRoutes next) :
      next.host.now = s.host.now ∧ next.host.last6 = s.host.last6 ∧
        next.host.last6_until = s.host.last6_until := by
    have atTick := h.settled (.of_lens routes.routeLens.1 routes.routeLens.2 live)
    change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
      (ipMem im) s tick out = ok (next, out') at ran
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit at ran
    rw [ipNative_host_tick_at_settled_clock s.host tick atTick.ge, Std.bind_ok, Std.uncurry_apply_pair] at ran
    iterate 2 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    cases (Library.ok_pair_inj ran).1
    exact ⟨rfl, rfl, rfl⟩
  exact h.of_kept routes (same.symm ▸ ip_emit_clock_le ran (same ▸ h.ceiling) le_rfl) clockCache

private theorem owed_only_keeps_clock_cache {host after : StackIpHost im}
    {call : Result (StackIpHost im)}
    (owedOnly : call = Std.bind call (fun r => ok (withOwed host (hostOwed r))))
    (ran : call = ok after) :
    after.now = host.now ∧ after.last6 = host.last6 ∧ after.last6_until = host.last6_until := by
  rw [ran, Std.bind_ok, ok.injEq] at owedOnly
  exact ⟨congrArg (·.now) owedOnly, congrArg (·.last6) owedOnly, congrArg (·.last6_until) owedOnly⟩

theorem IpEgressClockReadyAt.of_refused {tick : U64} {s next : StackDriven.IpState im}
    {why : PollIpRefusal}
    (h : IpEgressClockReadyAt tick s) (bounded : tick.val < U64.max)
    (ran : (ipTakes im).refused s tick why = ok next) : IpEgressClockReadyAt tick next := by
  have same := callTime_eq_val_of_lt_max bounded
  have routes := (SameSettled.of (IpLayerTop.refused_reads StackDriven.ipMem_laws ran))
  have clockCache (live : HasRoutes next) :
      next.host.now = s.host.now ∧ next.host.last6 = s.host.last6 ∧
        next.host.last6_until = s.host.last6_until := by
    have atTick := h.settled (.of_lens routes.routeLens.1 routes.routeLens.2 live)
    dsimp only [ipTakes] at ran
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused at ran
    obtain ⟨refusal, _, ran⟩ := Library.bind_ok_inv ran
    cases refusal with
    | none => cases Library.ok_inj ran; exact ⟨rfl, rfl, rfl⟩
    | some refused =>
      rcases refused with ⟨d, which⟩
      dsimp only at ran
      rw [ipNative_host_tick_at_settled_clock s.host tick atTick.ge] at ran
      simp only [Std.bind_ok, Std.uncurry_apply_pair] at ran
      iterate 2 obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
      split at ran
      · obtain ⟨_, answered, ran⟩ := Library.bind_ok_inv ran
        cases Library.ok_inj ran
        exact owed_only_keeps_clock_cache (IpLayerTop.v6_refused_owed (ipMem im) s.host s.host.now d.link d.packet which
          (by rw [Machines.callNow_val]; exact Nat.min_le_left _ _)) answered
      · obtain ⟨_, answered, ran⟩ := Library.bind_ok_inv ran
        cases Library.ok_inj ran
        exact owed_only_keeps_clock_cache (IpLayerTop.v4_refused_owed (ipMem im) s.host s.host.now d.link false d.packet which
          (by rw [Machines.callNow_val]; exact Nat.min_le_left _ _)) answered
  exact h.of_kept routes (same.symm ▸ ip_refused_clock_le ran (same ▸ h.ceiling) le_rfl) clockCache

theorem IpEgressClockReadyAt.of_release {tick : U64} {s next : StackDriven.IpState im}
    {refused : Option (Option fictionet_layer_ip.Refused)}
    (h : IpEgressClockReadyAt tick s) (bounded : tick.val < U64.max)
    (ran : (ipTakes im).HoldsInst.release s tick refused = ok next) :
    IpEgressClockReadyAt tick next := by
  have same := callTime_eq_val_of_lt_max bounded
  have routes := (SameSettled.of (IpLayerTop.release_reads StackDriven.ipMem_laws ran))
  have clockCache (live : HasRoutes next) :
      next.host.now = s.host.now ∧ next.host.last6 = s.host.last6 ∧
        next.host.last6_until = s.host.last6_until := by
    have atTick := h.settled (.of_lens routes.routeLens.1 routes.routeLens.2 live)
    dsimp only [ipTakes] at ran
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release at ran
    obtain ⟨_, host, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    split at host
    · obtain ⟨slot, -, host⟩ := Library.bind_ok_inv host
      obtain ⟨unit, -, host⟩ := Library.bind_ok_inv host
      cases refused with
      | none => cases Library.ok_inj host; exact ⟨rfl, rfl, rfl⟩
      | some request =>
        cases request with
        | none => cases Library.ok_inj host; exact ⟨rfl, rfl, rfl⟩
        | some which =>
          dsimp only at host
          rw [ipNative_host_tick_at_settled_clock s.host tick atTick.ge, Std.bind_ok, Std.uncurry_apply_pair] at host
          cases version : slot.key.version with
          | V4 =>
            simp only [version] at host
            exact owed_only_keeps_clock_cache
              (IpLayerTop.v4_refused_owed (ipMem im) s.host s.host.now slot.cast false unit which
                (by rw [Machines.callNow_val]; exact Nat.min_le_left _ _)) host
          | V6 =>
            simp only [version] at host
            exact owed_only_keeps_clock_cache
              (IpLayerTop.v6_refused_owed (ipMem im) s.host s.host.now slot.cast unit which
                (by rw [Machines.callNow_val]; exact Nat.min_le_left _ _)) host
    · cases Library.ok_inj host; exact ⟨rfl, rfl, rfl⟩
  exact h.of_kept routes (same.symm ▸ ip_release_clock_le ran (same ▸ h.ceiling) le_rfl) clockCache

#print axioms IpPollClockReady.toIpEgressClockReadyAt
#print axioms IpEgressClockReadyAt.of_prepare
#print axioms IpEgressClockReadyAt.of_wrap
#print axioms IpEgressClockReadyAt.of_local
#print axioms IpEgressClockReadyAt.of_want
#print axioms IpEgressClockReadyAt.of_path_too_big
#print axioms IpEgressClockReadyAt.of_transport_call
#print axioms IpEgressClockReadyAt.of_pull
#print axioms IpEgressClockReadyAt.of_unblocked
#print axioms IpEgressClockReadyAt.of_deferred
#print axioms IpEgressClockReadyAt.of_unsent
#print axioms IpEgressClockReadyAt.of_emit
#print axioms IpEgressClockReadyAt.of_refused
#print axioms IpEgressClockReadyAt.of_release

end StackGlue.Poll
