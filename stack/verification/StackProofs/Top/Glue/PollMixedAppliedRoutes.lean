import StackProofs.Top.Glue.PollDeferredRouteTrace
import StackProofs.Top.Glue.PollPublicRoutedMixedTrace

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerQueue
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- The live route table has the entries and effective lengths of the last
applied addressing. The interface context may already contain another request. -/
def InstalledRoutesFrom (s : iface.InterfaceOf R MB) (applied : iface.Addressing) : Prop :=
  InstalledContextRoutes { s with cx := { s.cx with addressing := applied } }

theorem InstalledRoutesFrom.of_context {s : iface.InterfaceOf R MB}
    (h : InstalledContextRoutes s) : InstalledRoutesFrom s s.cx.addressing := by
  simpa [InstalledRoutesFrom] using h

theorem InstalledRoutesFrom.of_same {before after : iface.InterfaceOf R MB}
    {applied : iface.Addressing}
    (h : InstalledRoutesFrom before applied)
    (keep : SameInstalledRoutes before.stack.ip.host after.stack.ip.host) :
    InstalledRoutesFrom after applied := by
  unfold InstalledRoutesFrom InstalledContextRoutes at *
  simp only at h ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [keep.2.1, keep.2.2.2.2]; exact h.1
  · rw [keep.2.2.2.1, keep.2.2.2.2]; exact h.2.1
  · rw [keep.liveRoutes4_eq, keep.2.1]; exact h.2.2.1
  · rw [keep.liveRoutes6_eq, keep.2.2.2.1]; exact h.2.2.2

/-- A route observation advances the last applied addressing only when the
recorded native configure or deferred commit succeeds. Socket calls can be
interleaved through their stack, context addressing, and pending bit frames. -/
inductive AppliedRoutesStep : State → iface.Addressing → State → iface.Addressing → Prop where
  | configureAccepted {before after : State} {applied addressing : iface.Addressing}
      (obs : PublicDeferredRouteStepObservation driver tcp udp before (.configure addressing true) after) :
      AppliedRoutesStep before applied after addressing
  | configureRefused {before after : State} {applied addressing : iface.Addressing}
      (obs : PublicDeferredRouteStepObservation driver tcp udp before (.configure addressing false) after) :
      AppliedRoutesStep before applied after applied
  | setAddressing {before after : State} {applied addressing : iface.Addressing}
      (obs : PublicDeferredRouteStepObservation driver tcp udp before (.setAddressing addressing) after) :
      AppliedRoutesStep before applied after applied
  | pollUnchanged {before after : State} {applied : iface.Addressing}
      (unchanged : before.ifaceState.changed = false)
      (runs : SameInstalledRoutes before.ifaceState.stack.ip.host after.ifaceState.stack.ip.host)
      (sameContext : after.ifaceState.cx = before.ifaceState.cx)
      (afterUnchanged : after.ifaceState.changed = false) :
      AppliedRoutesStep before applied after applied
  | pollAccepted {before after : State} {applied : iface.Addressing}
      {timed cfg : iface.InterfaceOf R MB}
      (commit : DeferredPollCommitAccepted before.ifaceState timed cfg after.ifaceState) :
      AppliedRoutesStep before applied after before.ifaceState.cx.addressing
  | pollRefused {before after : State} {applied : iface.Addressing}
      {timed cfg : iface.InterfaceOf R MB}
      (commit : DeferredPollCommitRefused before.ifaceState timed cfg after.ifaceState) :
      AppliedRoutesStep before applied after applied
  | socket {before after : State} {applied : iface.Addressing}
      (sameStack : after.ifaceState.stack = before.ifaceState.stack)
      (sameRequest : after.ifaceState.cx.addressing = before.ifaceState.cx.addressing)
      (samePending : after.ifaceState.changed = before.ifaceState.changed) :
      AppliedRoutesStep before applied after applied

theorem AppliedRoutesStep.keeps_routes_from
    {before after : State} {applied appliedAfter : iface.Addressing}
    (step : AppliedRoutesStep (driver := driver) (tcp := tcp) (udp := udp) before applied after appliedAfter)
    (h : InstalledRoutesFrom before.ifaceState applied) :
    InstalledRoutesFrom after.ifaceState appliedAfter := by
  cases step with
  | configureAccepted obs =>
    cases obs with
    | configureAccepted _ _ ifaceEq _ installed _ _ _ _ _ _ _ =>
      rw [← show after.ifaceState.cx.addressing = appliedAfter by rw [ifaceEq]]
      exact .of_context installed
  | configureRefused obs =>
    cases obs with
    | configureRefused _ _ same => exact h.of_same same
  | setAddressing obs =>
    cases obs with
    | setAddressing _ _ _ _ same => exact h.of_same same
  | pollUnchanged _ same _ _ => exact h.of_same same
  | pollAccepted commit =>
    rw [← show after.ifaceState.cx.addressing = before.ifaceState.cx.addressing by rw [commit.afterCx]]
    exact .of_context commit.installedRoutes
  | pollRefused commit => exact h.of_same commit.routesUnchanged
  | socket same _ _ =>
    exact h.of_same (by rw [same]; exact SameInstalledRoutes.refl _)

theorem applied_routes_step_of_deferred_observation
    {before after : State} {applied : iface.Addressing} {act : PublicDeferredRouteAction}
    (obs : PublicDeferredRouteStepObservation driver tcp udp before act after) :
    ∃ appliedAfter, AppliedRoutesStep (driver := driver) (tcp := tcp) (udp := udp)
      before applied after appliedAfter := by
  cases obs with
  | configureAccepted addressing stackEq ifaceEq post installed n4 n6 routes4 routes6 limits devEq sockEq =>
    exact ⟨addressing, .configureAccepted
      (.configureAccepted addressing stackEq ifaceEq post installed n4 n6 routes4 routes6 limits devEq sockEq)⟩
  | configureRefused addressing stateEq routes =>
    exact ⟨applied, .configureRefused (.configureRefused addressing stateEq routes)⟩
  | setAddressing addressing ifaceEq devEq sockEq routes =>
    exact ⟨applied, .setAddressing (.setAddressing addressing ifaceEq devEq sockEq routes)⟩
  | pollUnchanged _ _ unchanged _ _ cx changed same =>
    exact ⟨applied, .pollUnchanged unchanged same cx changed⟩
  | pollDeferredAccepted _ _ _ _ _ _ commit _ _ =>
    exact ⟨before.ifaceState.cx.addressing, .pollAccepted commit⟩
  | pollDeferredRefused _ _ _ _ _ _ commit _ _ =>
    exact ⟨applied, .pollRefused commit⟩

/-- The actual native poll supplies both the complete public observation and
the last applied addressing on the same before and after states. -/
theorem applied_routes_step_of_native_route_call
    {before after : State} {applied : iface.Addressing} {act : PublicDeferredRouteAction}
    {frames : List StackBoundary.Frame}
    (bounds : IpNativeLiveBounds before.ifaceState.stack.ip)
    (owed : Owes (ipMem R MB) before.ifaceState.stack.ip.host.icmp frames)
    (ran : PublicDeferredRouteStep driver tcp udp before act after) :
    PublicDeferredRouteStepObservation driver tcp udp before act after ∧
      ∃ appliedAfter, AppliedRoutesStep (driver := driver) (tcp := tcp) (udp := udp)
        before applied after appliedAfter := by
  have obs := public_deferred_route_step_observation_of_step bounds owed ran
  exact ⟨obs, applied_routes_step_of_deferred_observation obs⟩

/-- Exact public observations of a mixed call, including all deferred poll
outcomes with the commit point and the native device trace. -/
inductive PublicMixedDeferredObservation
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → State → Prop where
  | route {before after : State} (act : PublicDeferredRouteAction)
      (obs : PublicDeferredRouteStepObservation driver tcp udp before act after) :
      PublicMixedDeferredObservation driver tcp udp before after
  | socket {before after : State}
      (sameStack : after.ifaceState.stack = before.ifaceState.stack)
      (sameRequest : after.ifaceState.cx.addressing = before.ifaceState.cx.addressing)
      (samePending : after.ifaceState.changed = before.ifaceState.changed)
      (sameDevice : after.dev = before.dev) :
      PublicMixedDeferredObservation driver tcp udp before after

theorem PublicMixedDeferredObservation.appliedRoutesStep
    {before after : State} {applied : iface.Addressing}
    (obs : PublicMixedDeferredObservation driver tcp udp before after) :
    ∃ appliedAfter, AppliedRoutesStep (driver := driver) (tcp := tcp) (udp := udp)
      before applied after appliedAfter := by
  cases obs with
  | route _ routeObs => exact applied_routes_step_of_deferred_observation routeObs
  | socket sameStack sameRequest samePending _ =>
    exact ⟨applied, .socket sameStack sameRequest samePending⟩

theorem public_mixed_deferred_observation_of_step
    {before after : State} {deviceMtu : U32} {frames : List StackBoundary.Frame}
    {pollAdmission : State → time.Instant → Prop}
    (bounds : IpNativeLiveBounds before.ifaceState.stack.ip)
    (owed : Owes (ipMem R MB) before.ifaceState.stack.ip.host.icmp frames)
    (ran : PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after) :
    PublicMixedDeferredObservation driver tcp udp before after := by
  have ofIfaceEq (same : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      PublicMixedDeferredObservation driver tcp udp before after :=
    .socket (congrArg (·.stack) same) (congrArg (·.cx.addressing) same) (congrArg (·.changed) same) devEq
  cases ran <;> try
    exact ofIfaceEq (by assumption) (by assumption)
  case configure addr result wrote devEq sockEq =>
    exact .route (.configure addr result)
      (public_deferred_route_step_observation_of_step bounds owed (.configure addr result wrote devEq sockEq))
  case poll timestamp answer _ wrote =>
    exact .route (.poll timestamp answer)
      (public_deferred_route_step_observation_of_step bounds owed (.poll timestamp answer wrote))
  case connect _ _ _ _ _ _ _ wrote ifaceEq devEq _ =>
    have addrEq := (tcpSockets_connect_keeps_addressing_and_mtu wrote).2
    exact .socket (by rw [ifaceEq]) (by rw [ifaceEq]; exact addrEq) (by rw [ifaceEq]) devEq

/-- The mixed socket and route calls admit the same route provenance even
while a deferred request is pending, or after its installation was refused. -/
theorem applied_routes_step_of_routed_mixed_step
    {before after : State} {applied : iface.Addressing} {deviceMtu : U32}
    {frames : List StackBoundary.Frame}
    (bounds : IpNativeLiveBounds before.ifaceState.stack.ip)
    (owed : Owes (ipMem R MB) before.ifaceState.stack.ip.host.icmp frames)
    (ran : PublicRoutedMixedStep driver tcp udp deviceMtu before after) :
    ∃ appliedAfter, AppliedRoutesStep (driver := driver) (tcp := tcp) (udp := udp)
      before applied after appliedAfter :=
  (public_mixed_deferred_observation_of_step bounds owed ran).appliedRoutesStep

/-- Ordered route provenance across actual deferred observations and
interleaved socket state changes. -/
inductive AppliedRoutesHistory : State → iface.Addressing → State → iface.Addressing → Prop where
  | nil (state : State) (applied : iface.Addressing) : AppliedRoutesHistory state applied state applied
  | cons {before middle after : State} {applied appliedMid appliedAfter : iface.Addressing}
      (step : AppliedRoutesStep (driver := driver) (tcp := tcp) (udp := udp)
        before applied middle appliedMid)
      (rest : AppliedRoutesHistory middle appliedMid after appliedAfter) :
      AppliedRoutesHistory before applied after appliedAfter

theorem AppliedRoutesHistory.append
    {before middle after : State} {applied appliedMid appliedAfter : iface.Addressing}
    (first : AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp)
      before applied middle appliedMid)
    (suffix : AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp)
      middle appliedMid after appliedAfter) :
    AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp)
      before applied after appliedAfter := by
  induction first with
  | nil => exact suffix
  | cons step _ ih => exact .cons step (ih suffix)

theorem AppliedRoutesHistory.keeps_routes_from
    {before after : State} {applied appliedAfter : iface.Addressing}
    (history : AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp)
      before applied after appliedAfter)
    (h : InstalledRoutesFrom before.ifaceState applied) :
    InstalledRoutesFrom after.ifaceState appliedAfter := by
  induction history with
  | nil => exact h
  | cons step _ ih => exact ih (step.keeps_routes_from h)

theorem applied_routes_history_of_deferred_observations
    {before after : State} {acts : List PublicDeferredRouteAction}
    (obs : PublicDeferredRouteSequenceObservations driver tcp udp before acts after)
    (applied : iface.Addressing) :
    ∃ appliedAfter, AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp)
      before applied after appliedAfter := by
  induction obs generalizing applied with
  | nil s => exact ⟨applied, .nil s applied⟩
  | cons head _ ih =>
    obtain ⟨appliedMid, step⟩ := applied_routes_step_of_deferred_observation (applied := applied) head
    obtain ⟨appliedAfter, rest⟩ := ih appliedMid
    exact ⟨appliedAfter, .cons step rest⟩

end StackGlue.Poll
