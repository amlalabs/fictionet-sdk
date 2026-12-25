import IpLayer.Top.Join.Retries
import IpLayer.Top.Rfc.NoticeDone
import StackProofs.Top.Glue.PollEntryIpNativeCapSixFrame
import StackProofs.Top.Glue.PollEntryIpNativeCapPrepared
import StackProofs.Top.Glue.PollNativeRoutedLiftBase
import StackProofs.Top.Glue.PollNativeRoutedLiftOps
import StackProofs.Top.Glue.PollEntryIpConfiguredV6Origin

/-! # Unified native IP invariant and relation over arbitrary static routes and IPv6 capacities

Combines the routed IPv4 Redirect invariant (`IpNativeRoutedInv` over
`RoutedPaths` and `RedirUnicast`) with the capacity-aware IPv6 address
relation (`SixCapRel` via `withShadowSix` and `withShadowQSix`), while carrying
IPv4 Redirect cache cleanliness (`noStale4`), IPv6 route-cache cleanliness
(`clean6`), and the `< 1280` no-IPv6 invariant (`lt1280NoV6`) over the operative
routed transition system `IpNativeRoutedStep` / `ipNativeRoutedRfc`.

All projections back to `IpNativeRoutedInv`, `IpNativeCapInv`, and
`IpNativeEvolvedInv` hold strictly on their demonstrated domains. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerSix IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section UnifiedIpInvariant

variable {R MB : Usize}

/-- Unified native IP invariant over the full `68..65535` MTU range: coincides
with `IpNativeRoutedInv` on every IPv4, Redirect, route-table, reassembly, owed,
and path field, while replacing `SixRel` with `SixCapRel (stackV6Cap s)` via
the compact shadow state `(withShadowSix s e6, withShadowQSix q s.host.six e6)`. -/
structure IpNativeUnifiedInv
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) : Prop where
  shadowRouted : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6
    (withShadowSix s e6) (withShadowQSix q s.host.six e6)
  sixLen : s.host.six.len.val ≤ 8
  sixValid : ∀ e ∈ s.host.six.addresses.val.take s.host.six.len.val,
    e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1
  six : SixCapRel (stackV6Cap s) s.host.six e6 c.gateway6 q.six

theorem IpNativeCapInv.toUnified
    {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeCapInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) :
    IpNativeUnifiedInv c e4 e6 r4 r6 g4 g6 s q :=
  ⟨h.shadowInv, h.sixLen, h.sixValid, h.six⟩

theorem IpNativeUnifiedInv.toCapInv
    {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeUnifiedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) :
    IpNativeCapInv c e4 e6 r4 r6 g4 g6 s q :=
  ⟨h.shadowRouted, h.sixLen, h.sixValid, h.six⟩

theorem IpNativeRoutedInv.toUnified
    {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeRoutedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) :
    IpNativeUnifiedInv c e4 e6 r4 r6 g4 g6 s q :=
  (IpNativeEvolvedInv.toCap h).toUnified

theorem IpNativeUnifiedInv.toRoutedInv
    {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeUnifiedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) :
    IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q :=
  h.toCapInv.toNativeInv

/-- Lift an `IpNativeRoutedInv` post-state on `withShadowSix s' e6` back to
`IpNativeUnifiedInv` on `s'` whenever `host.six`, `host.address_limits`, and
`q.six` are preserved. -/
theorem IpNativeUnifiedInv.of_shadowStep
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s s' : StackDriven.IpState R MB} {q qSh' : Whole.State}
    (hOld : IpNativeUnifiedInv c e4 e6 r4 r6 g4 g6 s q)
    (hSixEq : s'.host.six = s.host.six)
    (hLimEq : s'.host.address_limits = s.host.address_limits)
    (hQSixSh : qSh'.six = shadowQSixOf e6 s.host.six)
    (hSh : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 (withShadowSix s' e6) qSh') :
    IpNativeUnifiedInv c e4 e6 r4 r6 g4 g6 s' { qSh' with six := q.six } where
  shadowRouted := by
    have hEq : withShadowQSix { qSh' with six := q.six } s'.host.six e6 = qSh' := by
      unfold withShadowQSix; rw [hSixEq, ← hQSixSh]
    rw [hEq]; exact hSh
  sixLen := by rw [hSixEq]; exact hOld.sixLen
  sixValid := by rw [hSixEq]; exact hOld.sixValid
  six := by
    have hCap : stackV6Cap s' = stackV6Cap s := by unfold stackV6Cap; rw [hLimEq]
    rw [hCap, hSixEq]; exact hOld.six

theorem IpNativeUnifiedInv.with_retry
    {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeUnifiedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q)
    (deferAt : U64) (retry : Option (addresses.Address × layer.Retry)) :
    IpNativeUnifiedInv c e4 e6 r4 r6 g4 g6 { s with deferred_at := deferAt, retry := retry } q where
  shadowRouted :=
    { h.shadowRouted with
      pmax := h.shadowRouted.pmax.frame rfl rfl rfl
      routeCache := ⟨h.shadowRouted.routeCache.last4_empty, h.shadowRouted.routeCache.last6_valid⟩ }
  sixLen := h.sixLen
  sixValid := h.sixValid
  six := h.six

theorem IpNativeUnifiedInv.with_failed_v6
    {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeUnifiedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q)
    (failedV6 : U64) :
    IpNativeUnifiedInv c e4 e6 r4 r6 g4 g6 { s with failed_v6 := failedV6 } q where
  shadowRouted :=
    { h.shadowRouted with
      pmax := h.shadowRouted.pmax.frame rfl rfl rfl
      routeCache := ⟨h.shadowRouted.routeCache.last4_empty, h.shadowRouted.routeCache.last6_valid⟩ }
  sixLen := h.sixLen
  sixValid := h.sixValid
  six := h.six

theorem IpNativeUnifiedInv.with_deferred
    {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeUnifiedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q)
    (deferredAt : U64) :
    IpNativeUnifiedInv c e4 e6 r4 r6 g4 g6
      { s with deferred_at := deferredAt, retry := none } q :=
  h.with_retry deferredAt none

theorem IpNativeUnifiedInv.nativeBounds
    {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeUnifiedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) :
    IpNativeLiveBounds s :=
  { h.shadowRouted.toEvolvedCleared.nativeBounds with sixLen := h.sixLen }

theorem IpNativeUnifiedInv.egressMtu
    {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeUnifiedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) :
    IpEgressMtu c.mtu s :=
  let hSh := IpEgressMtu.of_nativeInv h.shadowRouted.toEvolvedCleared
    (congrArg Config.mtu h.shadowRouted.cfgEq)
  ⟨hSh.device, hSh.ipv6, hSh.payload⟩

theorem IpNativeUnifiedInv.lower_progress
    {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeUnifiedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) :
    ∃ s', Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
      (ipMem R MB) s = ok s' ∧ s'.host = s.host ∧
      IpNativeUnifiedInv c e4 e6 r4 r6 g4 g6 s' q := by
  obtain ⟨next, ran⟩ := lower_progress_returns (ipMem R MB) s
  refine ⟨next, ran, ?_⟩
  rw [lower_progress_shape (ipMem R MB) ran]
  exact ⟨rfl, h.with_retry _ _⟩

theorem IpNativeUnifiedInv.routes4_empty_iff
    {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeUnifiedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) :
    liveRoutes4 s = [] ↔ r4 = [] := by rw [show liveRoutes4 s = r4 from h.shadowRouted.routes4Take]

theorem IpNativeUnifiedInv.routes6_empty_iff
    {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeUnifiedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) :
    liveRoutes6 s = [] ↔ r6 = [] := by rw [show liveRoutes6 s = r6 from h.shadowRouted.routes6Take]

end UnifiedIpInvariant

#print axioms IpNativeRoutedInv.toUnified
#print axioms IpNativeUnifiedInv.toRoutedInv
#print axioms IpNativeUnifiedInv.of_shadowStep
#print axioms IpNativeUnifiedInv.lower_progress

end StackGlue.Poll
