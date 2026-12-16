import StackProofs.Top.Glue.PollPublicRouteLifecyclePollRoutes
import StackProofs.Top.Glue.PollEntryIpNativeCommitReplay
import StackProofs.Top.Glue.PollPublicGrantObservations

/-! # Route-capable public `configure`/`poll` actions, sequences, and observations

Defines:
1. `InstalledContextRoutes`: exact alignment between `s.cx.addressing.routing`
   and the installed IPv4/IPv6 static route tables on `s.stack.ip`, with each
   effective length capped by both the requested length and native capacity
   (`min reqLen (min 8 limit)`).
2. `PublicRouteAction`, `PublicRouteStep`, and `PublicRouteSequence` (with
   `.append`, `.snoc`, and `.of_poll_sequence`): real `InterfaceOf.configure`
   (accepted with arbitrary nonempty or empty routes, or refused) and
   `InterfaceOf.poll` transitions with no empty-route restriction.
3. `PublicRouteStepObservation` / `PublicRouteSequenceObservations` (for any
   native-TX driver) and `PublicRouteStepObservationExactTx` /
   `PublicRouteSequenceObservationsExactTx` (for exact-TX drivers): concrete
   observations preserving every accepted route change (including IPv6
   addressed configurations), every refused `configure` result, and every
   `poll` pre-state and returned device/socket/trace record. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip

set_option autoImplicit false

namespace StackGlue.Poll

section RouteLifecycleActions

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- Exact effective length of an installed static route list, capped by both
the requested length and the host's native route-table capacity. -/
def effectiveRouteCount (reqLen limit : Usize) : Nat :=
  min reqLen.val (min 8 limit.val)

/-- Exact alignment between the interface context's configured routing table
and the live static IPv4/IPv6 route tables installed on `s.stack.ip`. -/
def InstalledContextRoutes (s : iface.InterfaceOf R MB) : Prop :=
  s.stack.ip.host.routes4_len.val =
    effectiveRouteCount s.cx.addressing.routing.routes4_len s.stack.ip.host.route_limits.1 ∧
  s.stack.ip.host.routes6_len.val =
    effectiveRouteCount s.cx.addressing.routing.routes6_len s.stack.ip.host.route_limits.2 ∧
  liveRoutes4 s.stack.ip =
    s.cx.addressing.routing.routes4.val.take s.stack.ip.host.routes4_len.val ∧
  liveRoutes6 s.stack.ip =
    s.cx.addressing.routing.routes6.val.take s.stack.ip.host.routes6_len.val

/-- `InterfaceOf.new` starts with empty context routes and empty installed
static routes, establishing `InstalledContextRoutes` unconditionally. -/
theorem installedContextRoutes_of_iface_new
    {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev')) :
    InstalledContextRoutes s := by
  have hEmptyCtx := emptyContextRoutes_of_iface_new ifaceNew
  have hEmptyIp := ipNativeEmptyRoutes_iff_lens_zero.1 (ipNativeEmptyRoutes_of_iface_new ifaceNew)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [effectiveRouteCount, hEmptyCtx.1, hEmptyIp.1]
  · simp [effectiveRouteCount, hEmptyCtx.2, hEmptyIp.2]
  · simp [liveRoutes4, hEmptyIp.1]
  · simp [liveRoutes6, hEmptyIp.2]

/-- Any operation preserving `SameInstalledRoutes` and `cx` preserves
`InstalledContextRoutes`. -/
theorem InstalledContextRoutes.of_same
    {s s' : iface.InterfaceOf R MB}
    (h : InstalledContextRoutes s)
    (hSame : SameInstalledRoutes s.stack.ip.host s'.stack.ip.host)
    (hCx : s'.cx = s.cx) :
    InstalledContextRoutes s' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hSame.2.1, hCx, hSame.2.2.2.2]; exact h.1
  · rw [hSame.2.2.2.1, hCx, hSame.2.2.2.2]; exact h.2.1
  · rw [hSame.liveRoutes4_eq, hCx, hSame.2.1]; exact h.2.2.1
  · rw [hSame.liveRoutes6_eq, hCx, hSame.2.2.2.1]; exact h.2.2.2

/-- One public call recorded in a route-capable lifecycle trace, preserving
the addressing/routing input and accepted/refused outcome of every
`InterfaceOf.configure` and the timestamp and `PollResult` of every
`InterfaceOf.poll`. -/
inductive PublicRouteAction where
  | configure (addressing : iface.Addressing) (applied : Bool)
  | poll (timestamp : time.Instant) (answer : iface.PollResult)

/-- One concrete public step in a route-capable `configure`/`poll` lifecycle,
with real `InterfaceOf.configure` and `InterfaceOf.poll` equalities and no
empty-route restriction. -/
inductive PublicRouteStep
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → PublicRouteAction → State → Prop where
  | configure {before after : State} (addressing : iface.Addressing) (applied : Bool)
      (ran : iface.InterfaceOf.configure before.ifaceState addressing = ok (applied, after.ifaceState))
      (devEq : after.dev = before.dev) (sockEq : after.sockets = before.sockets) :
      PublicRouteStep driver tcp udp before (.configure addressing applied) after
  | poll {before after : State} (timestamp : time.Instant) (answer : iface.PollResult)
      (ran : iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
        ok (answer, after.toTuple)) :
      PublicRouteStep driver tcp udp before (.poll timestamp answer) after

/-- Finite action-indexed sequence of interleaved public `InterfaceOf.configure`
(accepted with arbitrary nonempty or empty routes, or refused) and
`InterfaceOf.poll` calls. -/
inductive PublicRouteSequence
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → List PublicRouteAction → State → Prop where
  | nil (s : State) : PublicRouteSequence driver tcp udp s [] s
  | cons {s₁ s₂ s₃ : State} {act : PublicRouteAction} {rest : List PublicRouteAction}
      (step : PublicRouteStep driver tcp udp s₁ act s₂)
      (tail : PublicRouteSequence driver tcp udp s₂ rest s₃) :
      PublicRouteSequence driver tcp udp s₁ (act :: rest) s₃

/-- Append two route-capable public sequences. -/
theorem PublicRouteSequence.append
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s₁ s₂ s₃ : State} {acts₁ acts₂ : List PublicRouteAction}
    (first : PublicRouteSequence driver tcp udp s₁ acts₁ s₂)
    (second : PublicRouteSequence driver tcp udp s₂ acts₂ s₃) :
    PublicRouteSequence driver tcp udp s₁ (acts₁ ++ acts₂) s₃ := by
  induction first with
  | nil _ => exact second
  | cons step _ ih => exact .cons step (ih second)

/-- Append a single route-capable public step to the end of a sequence. -/
theorem PublicRouteSequence.snoc
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s₁ s₂ s₃ : State} {acts : List PublicRouteAction} {act : PublicRouteAction}
    (prefixSeq : PublicRouteSequence driver tcp udp s₁ acts s₂)
    (last : PublicRouteStep driver tcp udp s₂ act s₃) :
    PublicRouteSequence driver tcp udp s₁ (acts ++ [act]) s₃ :=
  prefixSeq.append (.cons last (.nil _))

/-- Embed any pure `PollSequence` into `PublicRouteSequence`. -/
theorem PublicRouteSequence.of_poll_sequence
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : State} {calls : List (time.Instant × iface.PollResult)}
    (seq : PollSequence driver tcp udp start calls out) :
    PublicRouteSequence driver tcp udp start
      (calls.map (fun p => PublicRouteAction.poll p.1 p.2)) out := by
  induction seq with
  | nil s => exact .nil s
  | cons step _ ih => exact .cons (.poll _ _ step) ih

/-- Concrete per-step observation for any native-TX driver, preserving:
- on accepted `configure` (`applied = true`): the real `InterfaceOf.configure`
  equality, unchanged device and sockets, updated context and `changed = false`,
  unchanged route-table limits, exact effective route lengths capped by both
  requested length and native capacity, exact installed IPv4/IPv6 static route
  slices, default IPv4/IPv6 routers, and installed IPv6 addresses (supporting
  configurations that install IPv6 addresses alongside static routes);
- on refused `configure` (`applied = false`): the real `InterfaceOf.configure`
  equality, full native state equality `after = before`, and unchanged
  installed IPv4/IPv6 routes;
- on `poll`: the real `InterfaceOf.poll` equality from the selected pre-poll
  state `before`, native RX/TX device and socket-sweep observations and trace,
  unchanged context and `changed = false`, and unchanged installed routes. -/
inductive PublicRouteStepObservation
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → PublicRouteAction → State → Prop where
  | configureAccepted {before after : State} (addressing : iface.Addressing)
      (ran : iface.InterfaceOf.configure before.ifaceState addressing = ok (true, after.ifaceState))
      (devEq : after.dev = before.dev) (sockEq : after.sockets = before.sockets)
      (cxEq : after.ifaceState.cx = { before.ifaceState.cx with addressing })
      (changedFalse : after.ifaceState.changed = false)
      (limitsEq : after.ifaceState.stack.ip.host.route_limits =
        before.ifaceState.stack.ip.host.route_limits)
      (routes4LenEq : after.ifaceState.stack.ip.host.routes4_len.val =
        effectiveRouteCount addressing.routing.routes4_len before.ifaceState.stack.ip.host.route_limits.1)
      (routes6LenEq : after.ifaceState.stack.ip.host.routes6_len.val =
        effectiveRouteCount addressing.routing.routes6_len before.ifaceState.stack.ip.host.route_limits.2)
      (routes4Eq : liveRoutes4 after.ifaceState.stack.ip =
        addressing.routing.routes4.val.take after.ifaceState.stack.ip.host.routes4_len.val)
      (routes6Eq : liveRoutes6 after.ifaceState.stack.ip =
        addressing.routing.routes6.val.take after.ifaceState.stack.ip.host.routes6_len.val)
      (router4Eq : liveGateway4 after.ifaceState.stack.ip = addressing.routing.gateway4)
      (router6Eq : after.ifaceState.stack.ip.host.six.gateway = addressing.routing.gateway6)
      (sixLenEq : after.ifaceState.stack.ip.host.six.len.val = min addressing.n6.val 8)
      (sixAddrsEq : after.ifaceState.stack.ip.host.six.addresses.val.take
          after.ifaceState.stack.ip.host.six.len.val =
        addressing.v6.val.take after.ifaceState.stack.ip.host.six.len.val)
      (redirect4Cleared : after.ifaceState.stack.ip.host.redirect4_set = false ∧
        after.ifaceState.stack.ip.host.redirect4_gw = 0#u32)
      (last4Cleared : after.ifaceState.stack.ip.host.last4 = (0#u32, none))
      (last6Cleared : after.ifaceState.stack.ip.host.last6 = (0#u128, 0#u128, none) ∧
        after.ifaceState.stack.ip.host.last6_until = core.num.U64.MAX)
      (pmtu4Cleared : after.ifaceState.stack.ip.host.has_pmtu4 = false ∧
        ∀ row ∈ after.ifaceState.stack.ip.host.pmtu4.val, row = NO_PMTU4) :
      PublicRouteStepObservation driver tcp udp before (.configure addressing true) after
  | configureRefused {before after : State} (addressing : iface.Addressing)
      (ran : iface.InterfaceOf.configure before.ifaceState addressing = ok (false, after.ifaceState))
      (stateEq : after = before)
      (routes4Eq : liveRoutes4 after.ifaceState.stack.ip = liveRoutes4 before.ifaceState.stack.ip)
      (routes6Eq : liveRoutes6 after.ifaceState.stack.ip = liveRoutes6 before.ifaceState.stack.ip) :
      PublicRouteStepObservation driver tcp udp before (.configure addressing false) after
  | poll {before after : State} (timestamp : time.Instant) (answer : iface.PollResult)
      (ran : iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
        ok (answer, after.toTuple))
      (obs : PublicGrantPollStepObservation driver tcp udp before after timestamp answer)
      (trace : GrantPollStepTrace driver tcp udp before after timestamp)
      (cxEq : after.ifaceState.cx = before.ifaceState.cx)
      (changedFalse : after.ifaceState.changed = false)
      (sameRoutes : SameInstalledRoutes before.ifaceState.stack.ip.host after.ifaceState.stack.ip.host)
      (routes4Eq : liveRoutes4 after.ifaceState.stack.ip = liveRoutes4 before.ifaceState.stack.ip)
      (routes6Eq : liveRoutes6 after.ifaceState.stack.ip = liveRoutes6 before.ifaceState.stack.ip) :
      PublicRouteStepObservation driver tcp udp before (.poll timestamp answer) after

/-- Concrete per-step observation for an exact-TX driver, replacing the poll
branch's native-TX record with `PublicPollStepObservation` and `PollStepTrace`. -/
inductive PublicRouteStepObservationExactTx
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → PublicRouteAction → State → Prop where
  | configureAccepted {before after : State} (addressing : iface.Addressing)
      (ran : iface.InterfaceOf.configure before.ifaceState addressing = ok (true, after.ifaceState))
      (devEq : after.dev = before.dev) (sockEq : after.sockets = before.sockets)
      (cxEq : after.ifaceState.cx = { before.ifaceState.cx with addressing })
      (changedFalse : after.ifaceState.changed = false)
      (limitsEq : after.ifaceState.stack.ip.host.route_limits =
        before.ifaceState.stack.ip.host.route_limits)
      (routes4LenEq : after.ifaceState.stack.ip.host.routes4_len.val =
        effectiveRouteCount addressing.routing.routes4_len before.ifaceState.stack.ip.host.route_limits.1)
      (routes6LenEq : after.ifaceState.stack.ip.host.routes6_len.val =
        effectiveRouteCount addressing.routing.routes6_len before.ifaceState.stack.ip.host.route_limits.2)
      (routes4Eq : liveRoutes4 after.ifaceState.stack.ip =
        addressing.routing.routes4.val.take after.ifaceState.stack.ip.host.routes4_len.val)
      (routes6Eq : liveRoutes6 after.ifaceState.stack.ip =
        addressing.routing.routes6.val.take after.ifaceState.stack.ip.host.routes6_len.val)
      (router4Eq : liveGateway4 after.ifaceState.stack.ip = addressing.routing.gateway4)
      (router6Eq : after.ifaceState.stack.ip.host.six.gateway = addressing.routing.gateway6)
      (sixLenEq : after.ifaceState.stack.ip.host.six.len.val = min addressing.n6.val 8)
      (sixAddrsEq : after.ifaceState.stack.ip.host.six.addresses.val.take
          after.ifaceState.stack.ip.host.six.len.val =
        addressing.v6.val.take after.ifaceState.stack.ip.host.six.len.val)
      (redirect4Cleared : after.ifaceState.stack.ip.host.redirect4_set = false ∧
        after.ifaceState.stack.ip.host.redirect4_gw = 0#u32)
      (last4Cleared : after.ifaceState.stack.ip.host.last4 = (0#u32, none))
      (last6Cleared : after.ifaceState.stack.ip.host.last6 = (0#u128, 0#u128, none) ∧
        after.ifaceState.stack.ip.host.last6_until = core.num.U64.MAX)
      (pmtu4Cleared : after.ifaceState.stack.ip.host.has_pmtu4 = false ∧
        ∀ row ∈ after.ifaceState.stack.ip.host.pmtu4.val, row = NO_PMTU4) :
      PublicRouteStepObservationExactTx driver tcp udp before (.configure addressing true) after
  | configureRefused {before after : State} (addressing : iface.Addressing)
      (ran : iface.InterfaceOf.configure before.ifaceState addressing = ok (false, after.ifaceState))
      (stateEq : after = before)
      (routes4Eq : liveRoutes4 after.ifaceState.stack.ip = liveRoutes4 before.ifaceState.stack.ip)
      (routes6Eq : liveRoutes6 after.ifaceState.stack.ip = liveRoutes6 before.ifaceState.stack.ip) :
      PublicRouteStepObservationExactTx driver tcp udp before (.configure addressing false) after
  | poll {before after : State} (timestamp : time.Instant) (answer : iface.PollResult)
      (ran : iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
        ok (answer, after.toTuple))
      (obs : PublicPollStepObservation driver tcp udp before after timestamp answer)
      (trace : PollStepTrace driver tcp udp before after timestamp)
      (cxEq : after.ifaceState.cx = before.ifaceState.cx)
      (changedFalse : after.ifaceState.changed = false)
      (sameRoutes : SameInstalledRoutes before.ifaceState.stack.ip.host after.ifaceState.stack.ip.host)
      (routes4Eq : liveRoutes4 after.ifaceState.stack.ip = liveRoutes4 before.ifaceState.stack.ip)
      (routes6Eq : liveRoutes6 after.ifaceState.stack.ip = liveRoutes6 before.ifaceState.stack.ip) :
      PublicRouteStepObservationExactTx driver tcp udp before (.poll timestamp answer) after

theorem PublicRouteStepObservation.toExactTx
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : State} {act : PublicRouteAction}
    (obs : PublicRouteStepObservation driver tcp udp before act after)
    (exactTx : ∀ t, ExactTxGrant driver t) :
    PublicRouteStepObservationExactTx driver tcp udp before act after := by
  cases obs with
  | configureAccepted addr ran devEq sockEq cxEq chg lim l4 l6 r4 r6 gw4 gw6 s6l s6a red4 l4c l6c p4c =>
    exact .configureAccepted addr ran devEq sockEq cxEq chg lim l4 l6 r4 r6 gw4 gw6 s6l s6a red4 l4c l6c p4c
  | configureRefused addr ran stEq r4 r6 =>
    exact .configureRefused addr ran stEq r4 r6
  | poll ts ans ran pObs _ cxEq chg same r4 r6 =>
    have hEx := pObs.toPublicPollStepObservation exactTx
    exact .poll ts ans ran hEx hEx.toPollStepTrace cxEq chg same r4 r6

/-- Ordered sequence of concrete per-step observations across a route-capable
public `configure`/`poll` trace for any native-TX driver. -/
inductive PublicRouteSequenceObservations
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → List PublicRouteAction → State → Prop where
  | nil (s : State) : PublicRouteSequenceObservations driver tcp udp s [] s
  | cons {s₁ s₂ s₃ : State} {act : PublicRouteAction} {rest : List PublicRouteAction}
      (head : PublicRouteStepObservation driver tcp udp s₁ act s₂)
      (tail : PublicRouteSequenceObservations driver tcp udp s₂ rest s₃) :
      PublicRouteSequenceObservations driver tcp udp s₁ (act :: rest) s₃

/-- Ordered sequence of concrete per-step observations across a route-capable
public `configure`/`poll` trace for an exact-TX driver. -/
inductive PublicRouteSequenceObservationsExactTx
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → List PublicRouteAction → State → Prop where
  | nil (s : State) : PublicRouteSequenceObservationsExactTx driver tcp udp s [] s
  | cons {s₁ s₂ s₃ : State} {act : PublicRouteAction} {rest : List PublicRouteAction}
      (head : PublicRouteStepObservationExactTx driver tcp udp s₁ act s₂)
      (tail : PublicRouteSequenceObservationsExactTx driver tcp udp s₂ rest s₃) :
      PublicRouteSequenceObservationsExactTx driver tcp udp s₁ (act :: rest) s₃

theorem PublicRouteSequenceObservations.append
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s₁ s₂ s₃ : State} {acts₁ acts₂ : List PublicRouteAction}
    (first : PublicRouteSequenceObservations driver tcp udp s₁ acts₁ s₂)
    (second : PublicRouteSequenceObservations driver tcp udp s₂ acts₂ s₃) :
    PublicRouteSequenceObservations driver tcp udp s₁ (acts₁ ++ acts₂) s₃ := by
  induction first with
  | nil _ => exact second
  | cons head _ ih => exact .cons head (ih second)

theorem PublicRouteSequenceObservations.snoc
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s₁ s₂ s₃ : State} {acts : List PublicRouteAction} {act : PublicRouteAction}
    (prefixObs : PublicRouteSequenceObservations driver tcp udp s₁ acts s₂)
    (last : PublicRouteStepObservation driver tcp udp s₂ act s₃) :
    PublicRouteSequenceObservations driver tcp udp s₁ (acts ++ [act]) s₃ :=
  prefixObs.append (.cons last (.nil _))

theorem PublicRouteSequenceObservationsExactTx.append
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s₁ s₂ s₃ : State} {acts₁ acts₂ : List PublicRouteAction}
    (first : PublicRouteSequenceObservationsExactTx driver tcp udp s₁ acts₁ s₂)
    (second : PublicRouteSequenceObservationsExactTx driver tcp udp s₂ acts₂ s₃) :
    PublicRouteSequenceObservationsExactTx driver tcp udp s₁ (acts₁ ++ acts₂) s₃ := by
  induction first with
  | nil _ => exact second
  | cons head _ ih => exact .cons head (ih second)

theorem PublicRouteSequenceObservationsExactTx.snoc
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s₁ s₂ s₃ : State} {acts : List PublicRouteAction} {act : PublicRouteAction}
    (prefixObs : PublicRouteSequenceObservationsExactTx driver tcp udp s₁ acts s₂)
    (last : PublicRouteStepObservationExactTx driver tcp udp s₂ act s₃) :
    PublicRouteSequenceObservationsExactTx driver tcp udp s₁ (acts ++ [act]) s₃ :=
  prefixObs.append (.cons last (.nil _))

theorem PublicRouteSequenceObservations.toExactTx
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : State} {acts : List PublicRouteAction}
    (obs : PublicRouteSequenceObservations driver tcp udp start acts out)
    (exactTx : ∀ t, ExactTxGrant driver t) :
    PublicRouteSequenceObservationsExactTx driver tcp udp start acts out := by
  induction obs with
  | nil s => exact .nil s
  | cons head _ ih => exact .cons (head.toExactTx exactTx) ih

/-- Build the concrete poll-step observation directly from a completed public
`InterfaceOf.poll` starting with `changed = false`. -/
theorem publicRouteStepObservation_of_poll
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (hNotChanged : before.ifaceState.changed = false)
    (ran : iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)) :
    PublicRouteStepObservation driver tcp udp before (.poll timestamp answer) after := by
  have pObs := public_grant_poll_step_observation_iff.1 ran
  obtain ⟨hSame, hCx, hChg⟩ := poll_keeps_installed_routes hNotChanged ran
  exact .poll timestamp answer ran pObs pObs.toGrantPollStepTrace hCx hChg hSame
    hSame.liveRoutes4_eq hSame.liveRoutes6_eq

/-- Build the concrete accepted-configure observation directly from a completed
`InterfaceOf.configure = ok (true, after)` and live IP bounds/owed evidence. -/
theorem publicRouteStepObservation_of_configure_true
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : State} {addressing : iface.Addressing}
    {frames : List StackBoundary.Frame}
    (bounds : IpNativeLiveBounds before.ifaceState.stack.ip)
    (owed : IpLayerQueue.Owes (StackEffect.Tx.ipMem R MB) before.ifaceState.stack.ip.host.icmp frames)
    (ran : iface.InterfaceOf.configure before.ifaceState addressing = ok (true, after.ifaceState))
    (devEq : after.dev = before.dev) (sockEq : after.sockets = before.sockets) :
    PublicRouteStepObservation driver tcp udp before (.configure addressing true) after ∧
      InstalledContextRoutes after.ifaceState := by
  have hCfg := ran
  unfold iface.InterfaceOf.configure at hCfg
  obtain ⟨⟨b, stack⟩, wrote, hCfg⟩ := Library.bind_ok_inv hCfg
  simp only [Std.uncurry_apply_pair] at hCfg
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hCfg
    cases (Library.ok_pair_inj hCfg).1
  | true =>
    simp only [↓reduceIte] at hCfg
    have hIfaceEq : after.ifaceState =
        { before.ifaceState with
          cx := { before.ifaceState.cx with addressing }
          stack := stack
          changed := false } := (Library.ok_pair_inj hCfg).2.symm
    obtain ⟨post, _⟩ := stack_configure_native_readback bounds owed wrote
    have hObs : PublicRouteStepObservation driver tcp udp before (.configure addressing true) after :=
      .configureAccepted addressing ran devEq sockEq
        (by rw [hIfaceEq])
        (by rw [hIfaceEq])
        (by rw [hIfaceEq]; exact post.aux.routeLimitsEq)
        (by rw [hIfaceEq]; exact post.routes4LenEq)
        (by rw [hIfaceEq]; exact post.routes6LenEq)
        (by rw [hIfaceEq]; exact post.routes4Eq)
        (by rw [hIfaceEq]; exact post.routes6Eq)
        (by rw [hIfaceEq]; exact post.gateway4Eq)
        (by rw [hIfaceEq]; exact post.sixGatewayEq)
        (by rw [hIfaceEq]; exact post.sixLenEq)
        (by rw [hIfaceEq]; exact post.sixAddrsEq)
        (by rw [hIfaceEq]; exact post.redirect4Cleared)
        (by rw [hIfaceEq]; exact post.last4Cleared)
        (by rw [hIfaceEq]; exact post.last6Cleared)
        (by rw [hIfaceEq]; exact post.pmtu4Cleared)
    have hInst : InstalledContextRoutes after.ifaceState := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hIfaceEq]; exact post.routes4LenEq.trans (by rw [post.aux.routeLimitsEq]; rfl)
      · rw [hIfaceEq]; exact post.routes6LenEq.trans (by rw [post.aux.routeLimitsEq]; rfl)
      · rw [hIfaceEq]; exact post.routes4Eq
      · rw [hIfaceEq]; exact post.routes6Eq
    exact ⟨hObs, hInst⟩

/-- Build the concrete refused-configure observation directly from a refused
`InterfaceOf.configure = ok (false, after)`. -/
theorem publicRouteStepObservation_of_configure_false
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : State} {addressing : iface.Addressing}
    (ran : iface.InterfaceOf.configure before.ifaceState addressing = ok (false, after.ifaceState))
    (devEq : after.dev = before.dev) (sockEq : after.sockets = before.sockets) :
    PublicRouteStepObservation driver tcp udp before (.configure addressing false) after ∧
      after = before := by
  have hIfaceEq := iface_configure_false_eq ran
  have hStateEq : after = before := by
    cases before; cases after
    simp only at hIfaceEq devEq sockEq
    subst hIfaceEq devEq sockEq; rfl
  exact ⟨.configureRefused addressing ran hStateEq (by rw [hStateEq]) (by rw [hStateEq]), hStateEq⟩

end RouteLifecycleActions

#print axioms installedContextRoutes_of_iface_new
#print axioms InstalledContextRoutes.of_same
#print axioms PublicRouteSequence.append
#print axioms PublicRouteSequence.snoc
#print axioms PublicRouteSequence.of_poll_sequence
#print axioms PublicRouteStepObservation.toExactTx
#print axioms PublicRouteSequenceObservations.append
#print axioms PublicRouteSequenceObservations.snoc
#print axioms PublicRouteSequenceObservationsExactTx.append
#print axioms PublicRouteSequenceObservationsExactTx.snoc
#print axioms PublicRouteSequenceObservations.toExactTx
#print axioms publicRouteStepObservation_of_poll
#print axioms publicRouteStepObservation_of_configure_true
#print axioms publicRouteStepObservation_of_configure_false

end StackGlue.Poll
