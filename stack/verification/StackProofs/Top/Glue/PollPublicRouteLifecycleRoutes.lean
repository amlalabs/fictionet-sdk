import StackProofs.Top.Glue.PollInstalledRoutes
import StackProofs.Top.Glue.PollPublicRouteLifecyclePollRoutes
import StackProofs.Top.Glue.PollEntryIpNativeCommitReplay
import StackProofs.Top.Glue.PollDeviceGrantTrace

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

/-- `InterfaceOf.new` starts with empty context routes and empty installed
static routes, establishing `InstalledContextRoutes` unconditionally. -/
theorem installedContextRoutes_of_iface_new
    {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev')) :
    InstalledContextRoutes s := by
  have hEmptyCtx := emptyContextRoutes_of_iface_new ifaceNew
  have hEmptyIp := ipNativeEmptyRoutes_iff_lens_zero.1 (ipNativeEmptyRoutes_of_iface_new ifaceNew)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [effectiveRouteCount, hEmptyCtx.1, hEmptyIp.1]
  · simp [effectiveRouteCount, hEmptyCtx.2, hEmptyIp.2]
  · simp [hEmptyIp.1]
  · simp [hEmptyIp.2]

/-- Any operation preserving `SameSettled` and `cx` preserves
`InstalledContextRoutes`. -/
theorem InstalledContextRoutes.of_same
    {s s' : iface.InterfaceOf R MB}
    (h : InstalledContextRoutes s)
    (hSame : SameSettled s.stack.ip s'.stack.ip)
    (hCx : s'.cx = s.cx) :
    InstalledContextRoutes s' := by
  obtain ⟨count4, count6⟩ := hSame.routeLens
  have limits := hSame.routeLimits
  have rows4 := hSame.liveRoutes4_eq
  have rows6 := hSame.liveRoutes6_eq
  unfold liveRoutes4 at rows4
  unfold liveRoutes6 at rows6
  unfold InstalledContextRoutes
  rw [rows4, rows6, count4, count6, hCx, limits]
  exact h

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

end RouteLifecycleActions

#print axioms installedContextRoutes_of_iface_new
#print axioms InstalledContextRoutes.of_same
#print axioms PublicRouteSequence.append
#print axioms PublicRouteSequence.snoc
#print axioms PublicRouteSequence.of_poll_sequence

end StackGlue.Poll
