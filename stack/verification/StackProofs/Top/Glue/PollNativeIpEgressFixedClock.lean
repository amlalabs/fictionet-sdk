import StackProofs.Top.Glue.PollNativeMixedPollClockFresh
import StackProofs.Top.Glue.PollEntryIpNativePrepareCache
import StackProofs.Top.Glue.PollPublicRouteLifecycleIpOps

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop Machines
open StackIpLessons (ipApi)
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- IP readiness at the egress tick. When static IPv6 routes are installed,
the current clock and cached-route expiry are ready for a header read. -/
structure IpEgressClockReadyAt (tick : U64) (s : StackDriven.IpState R MB) : Prop where
  ceiling : s.host.now.val ≤ callTime tick
  settled : liveRoutes6 s ≠ [] → s.host.now.val = callTime tick
  fresh : IpSendLast6Fresh (liveRoutes6 s) s

theorem IpPollClockReady.toIpEgressClockReadyAt {stack : Stack R MB} (h : IpPollClockReady stack) :
    IpEgressClockReadyAt stack.last_now stack.ip :=
  ⟨by rw [callTime_eq_val_of_lt_max h.clockBound]; exact h.lowerReady.ipClock, h.cacheFresh.1, h.cacheFresh.2⟩

theorem IpEgressClockReadyAt.last6Fresh {tick : U64} {s : StackDriven.IpState R MB}
    (h : IpEgressClockReadyAt tick s) : Last6Fresh (liveRoutes6 s) s := by
  intro nonempty cached
  rcases h.fresh nonempty with empty | untilFuture
  · exact (cached empty).elim
  · exact untilFuture

private theorem IpEgressClockReadyAt.of_cache_fields {tick : U64}
    {s next : StackDriven.IpState R MB}
    (h : IpEgressClockReadyAt tick s)
    (clock : next.host.now = s.host.now) (routes : liveRoutes6 next = liveRoutes6 s)
    (cached : next.host.last6 = s.host.last6) (untilEq : next.host.last6_until = s.host.last6_until) :
    IpEgressClockReadyAt tick next := by
  refine ⟨?_, ?_, ?_⟩
  · rw [clock]
    exact h.ceiling
  · rw [routes, clock]
    exact h.settled
  · intro nonempty
    rw [cached, clock, untilEq]
    exact h.fresh (routes ▸ nonempty)

theorem IpEgressClockReadyAt.of_prepare {tick : U64} {s next : StackDriven.IpState R MB}
    {header : Option (layer.Header (Frame U32))}
    (h : IpEgressClockReadyAt tick s) (bounded : tick.val < U64.max)
    (ran : (ipLayer R MB).prepare s tick = ok (header, next)) :
    IpEgressClockReadyAt tick next := by
  obtain ⟨_, atTick, fresh⟩ := ipNative_prepare_last6Fresh h.ceiling ran
  have same := callTime_eq_val_of_lt_max bounded
  exact ⟨same.symm ▸ ip_prepare_clock_le ran (same ▸ h.ceiling) le_rfl, atTick, fresh⟩

theorem IpEgressClockReadyAt.of_wrap {tick : U64} {s next : StackDriven.IpState R MB}
    {rq : IpSend U32 Unit} {out out' : Slice U8}
    (h : IpEgressClockReadyAt tick s) (bounded : tick.val < U64.max)
    (ran : (ipLayer R MB).wrap s tick rq out = ok (next, out')) :
    IpEgressClockReadyAt tick next := by
  have same := callTime_eq_val_of_lt_max bounded
  have routes := (ip_wrap_keeps_installed_routes ran).liveRoutes6_eq
  refine ⟨same.symm ▸ ip_wrap_clock_le ran (same ▸ h.ceiling) le_rfl, ?_, ?_⟩
  · intro nonempty
    exact (ipNative_wrap_preserves_last6Fresh_at_poll_clock
      (h.settled (routes ▸ nonempty)).symm h.fresh ran).1
  · intro nonempty
    exact (ipNative_wrap_preserves_last6Fresh_at_poll_clock
      (h.settled (routes ▸ nonempty)).symm h.fresh ran).2.2 nonempty

theorem IpEgressClockReadyAt.of_want {tick : U64} {s next : StackDriven.IpState R MB}
    {rq : IpSend U32 Unit} (h : IpEgressClockReadyAt tick s)
    (ran : (ipLayer R MB).want s tick rq = ok next) : IpEgressClockReadyAt tick next := by
  obtain ⟨_, clock, routes, routeCount, cached, untilEq⟩ := ip_want_keeps_cache_fields ran
  exact h.of_cache_fields clock (by rw [liveRoutes6, liveRoutes6, routes, routeCount]) cached untilEq

private theorem path_too_big_keeps_cache_at_settled_clock
    {tick : U64} {s next : StackDriven.IpState R MB} {notice : TooBig}
    (atTick : callTime tick ≤ s.host.now.val)
    (ran : Ip.path_too_big (ipMem R MB) s tick notice = ok next) :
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
    have keep := IpLayerTop.lower_path_paths_only (ipMem R MB) s.host dest4 notice
    rw [updated, Std.bind_ok, ok.injEq] at keep
    exact ⟨congrArg (·.now) keep, congrArg (·.last6) keep, congrArg (·.last6_until) keep⟩
  | V6 d =>
    simp only [destination] at ran
    obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    split at ran
    · obtain ⟨dest6, -, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨host', updated, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
      have keep := IpLayerTop.too_big6_paths_only (ipMem R MB) s.host s.host.now dest6 notice.mtu
      rw [updated, Std.bind_ok, ok.injEq] at keep
      exact ⟨congrArg (·.now) keep, congrArg (·.last6) keep, congrArg (·.last6_until) keep⟩
    · cases Library.ok_inj ran
      exact ⟨rfl, rfl, rfl⟩

theorem IpEgressClockReadyAt.of_path_too_big
    {tick : U64} {s next : StackDriven.IpState R MB} {notice : TooBig}
    (h : IpEgressClockReadyAt tick s) (bounded : tick.val < U64.max)
    (ran : Ip.path_too_big (ipMem R MB) s tick notice = ok next) :
    IpEgressClockReadyAt tick next := by
  have same := callTime_eq_val_of_lt_max bounded
  have routes := (ip_path_too_big_keeps_installed_routes ran).liveRoutes6_eq
  refine ⟨same.symm ▸ ip_path_too_big_clock_le ran (same ▸ h.ceiling) le_rfl, ?_, ?_⟩
  · intro nonempty
    have before := h.settled (routes ▸ nonempty)
    have clock := (path_too_big_keeps_cache_at_settled_clock before.ge ran).1
    rw [clock]
    exact before
  · intro nonempty
    have before := h.settled (routes ▸ nonempty)
    obtain ⟨clock, cached, untilEq⟩ := path_too_big_keeps_cache_at_settled_clock before.ge ran
    exact (h.of_cache_fields clock routes cached untilEq).fresh nonempty

theorem IpEgressClockReadyAt.of_transport_call
    {tick : U64} {s next : StackDriven.IpState R MB}
    {q : RfcFormIpReading.IpCall} {answer : RfcFormIpReading.IpAnswer}
    (h : IpEgressClockReadyAt tick s) (bounded : tick.val < U64.max)
    (ran : (ipApi (ipMem R MB)).call s tick q = ok (answer, next)) :
    IpEgressClockReadyAt tick next := by
  cases q with
  | maxSizes rq =>
    change (do let sizes ← Ip.max_sizes4 (ipMem R MB) s tick rq; ok (.sizes sizes, s)) =
      ok (answer, next) at ran
    obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    cases (Library.ok_pair_inj ran).2
    exact h
  | pathTooBig notice =>
    change (do let updated ← Ip.path_too_big (ipMem R MB) s tick notice; ok (.taken, updated)) =
      ok (answer, next) at ran
    obtain ⟨_, updated, ran⟩ := Library.bind_ok_inv ran
    cases (Library.ok_pair_inj ran).2
    exact h.of_path_too_big bounded updated
  | acquiring _ =>
    simp [ipApi, IpLayerTop.ipTransportApi] at ran

theorem IpEgressClockReadyAt.of_pull {tick : U64} {s next : StackDriven.IpState R MB}
    {answer}
    (h : IpEgressClockReadyAt tick s)
    (ran : (ipTakes R MB).pull s tick = ok (answer, next)) :
    IpEgressClockReadyAt tick next := by
  have expected := IpLayerSend.pull_spec (ipMem R MB) s tick
  cases (Library.ok_pair_inj (expected.symm.trans ran)).2
  exact h

theorem IpEgressClockReadyAt.of_same_host {tick : U64} {s next : StackDriven.IpState R MB}
    (h : IpEgressClockReadyAt tick s) (sameHost : next.host = s.host) :
    IpEgressClockReadyAt tick next :=
  h.of_cache_fields (by rw [sameHost]) (by rw [liveRoutes6, liveRoutes6, sameHost])
    (by rw [sameHost]) (by rw [sameHost])

theorem IpEgressClockReadyAt.of_unblocked {tick : U64} {s next : StackDriven.IpState R MB}
    (h : IpEgressClockReadyAt tick s)
    (ran : (ipLayer R MB).unblocked s = ok next) : IpEgressClockReadyAt tick next := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked
    (ipMem R MB) s = ok next at ran
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked at ran
  cases Library.ok_inj ran
  exact h.of_same_host rfl

theorem IpEgressClockReadyAt.of_deferred {tick now : U64} {s next : StackDriven.IpState R MB}
    (h : IpEgressClockReadyAt tick s)
    (ran : (ipLayer R MB).deferred s now = ok next) : IpEgressClockReadyAt tick next := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred
    (ipMem R MB) s now = ok next at ran
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  split at ran <;> (cases Library.ok_inj ran; exact h.of_same_host rfl)

theorem IpEgressClockReadyAt.of_lower_progress {tick : U64}
    {s next : StackDriven.IpState R MB}
    (h : IpEgressClockReadyAt tick s)
    (ran : (ipLayer R MB).lower_progress s = ok next) : IpEgressClockReadyAt tick next := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
    (ipMem R MB) s = ok next at ran
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress at ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  split at ran
  · exact h.of_same_host (ip_unblocked_keeps_now ran)
  · cases Library.ok_inj ran; exact h.of_same_host rfl

theorem IpEgressClockReadyAt.of_deferred_for {tick now : U64}
    {s next : StackDriven.IpState R MB} {retry : layer.Retry}
    (h : IpEgressClockReadyAt tick s)
    (ran : (ipLayer R MB).deferred_for s now retry = ok next) : IpEgressClockReadyAt tick next := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
    (ipMem R MB) s now retry = ok next at ran
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for at ran
  obtain ⟨deferred, ranDefer, ran⟩ := Library.bind_ok_inv ran
  have ready := h.of_deferred ranDefer
  obtain ⟨choice, _, ran⟩ := Library.bind_ok_inv ran
  cases choice <;> (cases Library.ok_inj ran; exact ready.of_same_host rfl)

theorem IpEgressClockReadyAt.of_unsent {tick : U64} {s next : StackDriven.IpState R MB}
    {why : SendRefusal}
    (h : IpEgressClockReadyAt tick s)
    (ran : (ipLayer R MB).unsent s tick why = ok next) : IpEgressClockReadyAt tick next := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
    (ipMem R MB) s tick why = ok next at ran
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  exact h.of_cache_fields rfl rfl rfl rfl

theorem IpEgressClockReadyAt.of_emit {tick : U64} {s next : StackDriven.IpState R MB}
    {out out' : Slice U8}
    (h : IpEgressClockReadyAt tick s) (bounded : tick.val < U64.max)
    (ran : (ipLayer R MB).emit s tick out = ok (next, out')) : IpEgressClockReadyAt tick next := by
  have same := callTime_eq_val_of_lt_max bounded
  have routes := (ip_emit_keeps_installed_routes ran).liveRoutes6_eq
  have clockCache (nonempty : liveRoutes6 next ≠ []) :
      next.host.now = s.host.now ∧ next.host.last6 = s.host.last6 ∧
        next.host.last6_until = s.host.last6_until := by
    have atTick := h.settled (routes ▸ nonempty)
    change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
      (ipMem R MB) s tick out = ok (next, out') at ran
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit at ran
    rw [ipNative_host_tick_at_settled_clock s.host tick atTick.ge, Std.bind_ok, Std.uncurry_apply_pair] at ran
    obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    cases (Library.ok_pair_inj ran).1
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨same.symm ▸ ip_emit_clock_le ran (same ▸ h.ceiling) le_rfl, ?_, ?_⟩
  · intro nonempty
    rw [(clockCache nonempty).1]
    exact h.settled (routes ▸ nonempty)
  · intro nonempty
    obtain ⟨clock, cached, untilEq⟩ := clockCache nonempty
    exact (h.of_cache_fields clock routes cached untilEq).fresh nonempty

private theorem owed_only_keeps_clock_cache {host after : StackIpHost R MB}
    {call : Result (StackIpHost R MB)}
    (owedOnly : call = Std.bind call (fun r => ok (withOwed host (hostOwed r))))
    (ran : call = ok after) :
    after.now = host.now ∧ after.last6 = host.last6 ∧ after.last6_until = host.last6_until := by
  rw [ran, Std.bind_ok, ok.injEq] at owedOnly
  exact ⟨congrArg (·.now) owedOnly, congrArg (·.last6) owedOnly, congrArg (·.last6_until) owedOnly⟩

theorem IpEgressClockReadyAt.of_refused {tick : U64} {s next : StackDriven.IpState R MB}
    {why : PollIpRefusal}
    (h : IpEgressClockReadyAt tick s) (bounded : tick.val < U64.max)
    (ran : (ipTakes R MB).refused s tick why = ok next) : IpEgressClockReadyAt tick next := by
  have same := callTime_eq_val_of_lt_max bounded
  have routes := (ip_refused_keeps_installed_routes ran).liveRoutes6_eq
  have clockCache (nonempty : liveRoutes6 next ≠ []) :
      next.host.now = s.host.now ∧ next.host.last6 = s.host.last6 ∧
        next.host.last6_until = s.host.last6_until := by
    have atTick := h.settled (routes ▸ nonempty)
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
        exact owed_only_keeps_clock_cache (IpLayerTop.v6_refused_owed (ipMem R MB) s.host s.host.now d.link d.packet which) answered
      · obtain ⟨_, answered, ran⟩ := Library.bind_ok_inv ran
        cases Library.ok_inj ran
        exact owed_only_keeps_clock_cache (IpLayerTop.v4_refused_owed (ipMem R MB) s.host s.host.now d.link d.packet which) answered
  refine ⟨same.symm ▸ ip_refused_clock_le ran (same ▸ h.ceiling) le_rfl, ?_, ?_⟩
  · intro nonempty
    rw [(clockCache nonempty).1]
    exact h.settled (routes ▸ nonempty)
  · intro nonempty
    obtain ⟨clock, cached, untilEq⟩ := clockCache nonempty
    exact (h.of_cache_fields clock routes cached untilEq).fresh nonempty

theorem IpEgressClockReadyAt.of_release {tick : U64} {s next : StackDriven.IpState R MB}
    {refused : Option (Option fictionet_layer_ip.Refused)}
    (h : IpEgressClockReadyAt tick s) (bounded : tick.val < U64.max)
    (ran : (ipTakes R MB).HoldsInst.release s tick refused = ok next) :
    IpEgressClockReadyAt tick next := by
  have same := callTime_eq_val_of_lt_max bounded
  have routes := (ip_release_keeps_installed_routes ran).liveRoutes6_eq
  have clockCache (nonempty : liveRoutes6 next ≠ []) :
      next.host.now = s.host.now ∧ next.host.last6 = s.host.last6 ∧
        next.host.last6_until = s.host.last6_until := by
    have atTick := h.settled (routes ▸ nonempty)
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
              (IpLayerTop.v4_refused_owed (ipMem R MB) s.host s.host.now slot.cast unit which) host
          | V6 =>
            simp only [version] at host
            exact owed_only_keeps_clock_cache
              (IpLayerTop.v6_refused_owed (ipMem R MB) s.host s.host.now slot.cast unit which) host
    · cases Library.ok_inj host; exact ⟨rfl, rfl, rfl⟩
  refine ⟨same.symm ▸ ip_release_clock_le ran (same ▸ h.ceiling) le_rfl, ?_, ?_⟩
  · intro nonempty
    rw [(clockCache nonempty).1]
    exact h.settled (routes ▸ nonempty)
  · intro nonempty
    obtain ⟨clock, cached, untilEq⟩ := clockCache nonempty
    exact (h.of_cache_fields clock routes cached untilEq).fresh nonempty

/-- A header at the fixed reached clock uses the current native cache and the
existing clean static-route invariant. -/
theorem IpEgressClockReadyAt.header_clause
    {tick : U64} {s : StackDriven.IpState R MB}
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {log : List IpEvolvedEv} {hist : List IpEv} {rq : IpSend U32 Unit}
    (h : IpEgressClockReadyAt tick s)
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s log hist)
    (v4Clean : ∀ c e4 e6 r4 r6 st,
      IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s log hist st →
      IpNativeStaticRoutes4Clean e4 r4 s st.q.paths)
    (v6Clean : ∀ c e4 e6 r4 r6 st,
      IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s log hist st →
      IpNativeStaticRoutes6Clean r6 st.q.paths) :
    IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s log hist rq :=
  ipNativeEvolvedRel_header_of_static_obligation rq rel
    (ipNativeStaticHeaderRouteObligation_of_clean v4Clean v6Clean (fun _ => h.last6Fresh))

#print axioms IpPollClockReady.toIpEgressClockReadyAt
#print axioms IpEgressClockReadyAt.of_prepare
#print axioms IpEgressClockReadyAt.of_wrap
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
#print axioms IpEgressClockReadyAt.header_clause

end StackGlue.Poll
