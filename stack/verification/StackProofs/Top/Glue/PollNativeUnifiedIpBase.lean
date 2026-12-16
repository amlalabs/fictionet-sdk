import StackProofs.Top.Glue.PollEntryIpNativeCapSixFrame
import StackProofs.Top.Glue.PollEntryIpNativeCapPrepared
import StackProofs.Top.Glue.PollNativeRoutedLiftBase
import StackProofs.Top.Glue.PollNativeRoutedLiftOps
import StackProofs.Top.Glue.PollEntryIpConfiguredV6Origin

/-! # Unified native IP invariant and relation over arbitrary static routes and IPv6 capacities

Combines the routed IPv4 Redirect invariant (`IpNativeRoutedInv` over
`RoutedPathsInv` and `RoutedRedirUsable`) with the capacity-aware IPv6 address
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

theorem IpNativeRoutedInv.e6_length_le_four
    {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeRoutedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) :
    e6.length ≤ 4 := by
  obtain ⟨s6, hs6, hle, htake⟩ := h.addr6
  have hs6Eq : s6 = s.host.v6.to_slice := Result.ok_injective hs6.symm
  subst hs6Eq
  have hLen : s.host.v6.to_slice.length = 4 := by simp [Array.to_slice, Slice.length]
  rw [← htake, List.length_take]
  omega

/-- Every `IpNativeRoutedInv` whose assigned IPv6 list fits `stackV6Cap s`
embeds into `IpNativeUnifiedInv`. -/
theorem IpNativeRoutedInv.toUnified
    {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeRoutedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q)
    (hFit : q.six.assigned.length ≤ stackV6Cap s) :
    IpNativeUnifiedInv c e4 e6 r4 r6 g4 g6 s q := by
  have hE6Le : e6.length ≤ 8 := le_trans h.e6_length_le_four (by omega)
  have hSixSh : SixRel (withShadowSix s e6).host.six e6 c.gateway6 (withShadowQSix q s.host.six e6).six :=
    shadowSixOf_sixRel hE6Le h.six.default
  have hPmax : PayloadMax c e4 e6 g4 g6 (withShadowSix s e6) (withShadowQSix q s.host.six e6) :=
    h.pmax.frame rfl rfl rfl
  have hShadow : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6
      (withShadowSix s e6) (withShadowQSix q s.host.six e6) :=
    { memLaws := h.memLaws, cfgEq := h.cfgEq, cfgOk := h.cfgOk, pmax := hPmax
      addr4 := h.addr4, addr6 := h.addr6
      groups4Len := h.groups4Len, groups4Take := h.groups4Take
      groups6Len := h.groups6Len, groups6Take := h.groups6Take
      last4 := h.last4, last4Redir := h.last4Redir, redirRouter := h.redirRouter
      routeCache := ⟨h.routeCache.last4_empty, h.routeCache.last6_valid⟩
      reasm := h.reasm, owed := h.owed, icmpCountHalf := h.icmpCountHalf
      icmpSizeMtu := h.icmpSizeMtu, icmpSizeMax := h.icmpSizeMax, owedWire := h.owedWire
      limit := h.limit, limit4 := h.limit4, limitLeNow := h.limitLeNow
      nowBelowMax := h.nowBelowMax, paths := h.paths
      ident4Valid := h.ident4Valid, ident4Clock := h.ident4Clock
      ident4Deadline := h.ident4Deadline, sent4Ids := h.sent4Ids
      heldNone := h.heldNone, anyIpOff := h.anyIpOff
      routes4Len := h.routes4Len, routes4Take := h.routes4Take
      routes6Len := h.routes6Len, routes6Take := h.routes6Take
      expiry6Min := h.expiry6Min, expiry4Min := h.expiry4Min, agedLe := h.agedLe
      slotsFrozen := h.slotsFrozen, ringFrozen := h.ringFrozen, dataRoom := h.dataRoom
      reassemblyData4 := h.reassemblyData4, sound := h.sound, v4Live := h.v4Live
      pmtu := h.pmtu, pmtu4 := h.pmtu4, acquiring4 := h.acquiring4
      sixLen := by
        change (shadowSixOf e6 _ _ _).len.val ≤ 8
        rw [shadowSixOf_len hE6Le]
        exact hE6Le
      six := hSixSh
      sixValid := by
        intro e he
        change e ∈ (shadowSixOf e6 s.host.six.gateway s.host.six.router s.host.six.changes).addresses.val.take
          (shadowSixOf e6 s.host.six.gateway s.host.six.router s.host.six.changes).len.val at he
        rw [shadowSixOf_addresses_take hE6Le] at he
        exact h.cfgOk.addrs6_ok e he
      holdNone := h.holdNone }
  exact ⟨hShadow, h.sixLen, h.sixValid, sixRel_toCap h.six hFit⟩

/-- Every `IpNativeCapInv` embeds unconditionally into `IpNativeUnifiedInv`. -/
theorem IpNativeCapInv.toUnified
    {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeCapInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) :
    IpNativeUnifiedInv c e4 e6 r4 r6 g4 g6 s q where
  shadowRouted := h.shadowInv.toRouted
  sixLen := h.sixLen
  sixValid := h.sixValid
  six := h.six

/-- On fitting IPv6 states (`q.six.assigned.length ≤ stackV6Cap s`),
`IpNativeUnifiedInv` projects back to `IpNativeRoutedInv` verbatim. -/
theorem IpNativeUnifiedInv.toRoutedInv
    {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeUnifiedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q)
    (hFit : q.six.assigned.length ≤ stackV6Cap s) :
    IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q :=
  { memLaws := h.shadowRouted.memLaws, cfgEq := h.shadowRouted.cfgEq
    cfgOk := h.shadowRouted.cfgOk
    pmax := h.shadowRouted.pmax.frame rfl rfl rfl
    addr4 := h.shadowRouted.addr4, addr6 := h.shadowRouted.addr6
    groups4Len := h.shadowRouted.groups4Len, groups4Take := h.shadowRouted.groups4Take
    groups6Len := h.shadowRouted.groups6Len, groups6Take := h.shadowRouted.groups6Take
    last4 := h.shadowRouted.last4, last4Redir := h.shadowRouted.last4Redir
    redirRouter := h.shadowRouted.redirRouter
    routeCache := ⟨h.shadowRouted.routeCache.last4_empty, h.shadowRouted.routeCache.last6_valid⟩
    reasm := h.shadowRouted.reasm, owed := h.shadowRouted.owed
    icmpCountHalf := h.shadowRouted.icmpCountHalf
    icmpSizeMtu := h.shadowRouted.icmpSizeMtu, icmpSizeMax := h.shadowRouted.icmpSizeMax
    owedWire := h.shadowRouted.owedWire
    limit := h.shadowRouted.limit, limit4 := h.shadowRouted.limit4
    limitLeNow := h.shadowRouted.limitLeNow, nowBelowMax := h.shadowRouted.nowBelowMax
    paths := h.shadowRouted.paths
    ident4Valid := h.shadowRouted.ident4Valid, ident4Clock := h.shadowRouted.ident4Clock
    ident4Deadline := h.shadowRouted.ident4Deadline, sent4Ids := h.shadowRouted.sent4Ids
    heldNone := h.shadowRouted.heldNone, anyIpOff := h.shadowRouted.anyIpOff
    routes4Len := h.shadowRouted.routes4Len, routes4Take := h.shadowRouted.routes4Take
    routes6Len := h.shadowRouted.routes6Len, routes6Take := h.shadowRouted.routes6Take
    expiry6Min := h.shadowRouted.expiry6Min, expiry4Min := h.shadowRouted.expiry4Min
    agedLe := h.shadowRouted.agedLe
    slotsFrozen := h.shadowRouted.slotsFrozen, ringFrozen := h.shadowRouted.ringFrozen
    dataRoom := h.shadowRouted.dataRoom, reassemblyData4 := h.shadowRouted.reassemblyData4
    sound := h.shadowRouted.sound, v4Live := h.shadowRouted.v4Live
    pmtu := h.shadowRouted.pmtu, pmtu4 := h.shadowRouted.pmtu4
    acquiring4 := h.shadowRouted.acquiring4
    sixLen := h.sixLen, six := h.six.toSixRel hFit
    sixValid := h.sixValid, holdNone := h.shadowRouted.holdNone }

/-- On empty IPv4 static routes (`r4 = []`), `IpNativeUnifiedInv` projects
directly to `IpNativeCapInv` without any IPv6 fit restriction. -/
theorem IpNativeUnifiedInv.toCapInv_of_empty_r4
    {c e4 e6 r6 g4 g6 s q}
    (h : IpNativeUnifiedInv (R := R) (MB := MB) c e4 e6 [] r6 g4 g6 s q) :
    IpNativeCapInv c e4 e6 [] r6 g4 g6 s q where
  shadowInv := h.shadowRouted.toNative_of_empty_r4
  sixLen := h.sixLen
  sixValid := h.sixValid
  six := h.six

/-- When a valid non-broadcast default IPv4 router is configured,
`IpNativeUnifiedInv` projects directly to `IpNativeCapInv`. -/
theorem IpNativeUnifiedInv.toCapInv_of_default_router
    {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeUnifiedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q)
    (hDef : c.gateway4 ≠ 0#u32 ∧ bcastHop4 e4 c.gateway4 = false) :
    IpNativeCapInv c e4 e6 r4 r6 g4 g6 s q where
  shadowInv := h.shadowRouted.toNative_of_default_router (Or.inr hDef)
  sixLen := h.sixLen
  sixValid := h.sixValid
  six := h.six

/-- On empty IPv4 static routes and fitting IPv6 capacity, `IpNativeUnifiedInv`
projects back to `IpNativeEvolvedInv`. -/
theorem IpNativeUnifiedInv.toEvolvedInv_of_empty_r4_fit
    {c e4 e6 r6 g4 g6 s q}
    (h : IpNativeUnifiedInv (R := R) (MB := MB) c e4 e6 [] r6 g4 g6 s q)
    (hFit : q.six.assigned.length ≤ stackV6Cap s) :
    IpNativeEvolvedInv c e4 e6 [] r6 g4 g6 s q :=
  (h.toCapInv_of_empty_r4).toNativeInv hFit

/-- On a valid default IPv4 router and fitting IPv6 capacity,
`IpNativeUnifiedInv` projects back to `IpNativeEvolvedInv`. -/
theorem IpNativeUnifiedInv.toEvolvedInv_of_default_fit
    {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeUnifiedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q)
    (hDef : c.gateway4 ≠ 0#u32 ∧ bcastHop4 e4 c.gateway4 = false)
    (hFit : q.six.assigned.length ≤ stackV6Cap s) :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q :=
  (h.toCapInv_of_default_router hDef).toNativeInv hFit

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
  rcases IpEffect.ip_lower_progress_effect (ipMem R MB) s with kept | cleared
  · exact ⟨s, kept, rfl, h⟩
  · exact ⟨_, cleared, rfl, h.with_retry _ _⟩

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
