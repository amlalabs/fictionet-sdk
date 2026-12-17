import StackProofs.Top.Glue.PollDeferredRouteConfig
import StackProofs.Top.Glue.PollPublicGrantObservations

/-! # Six-branch public observation traces and persistence for deferred route updates

Defines the public action algebra (`configure`, `set_addressing`, `poll`), the
six-branch step observation (`PublicDeferredRouteStepObservation` and its
exact-TX counterpart `PublicDeferredRouteStepObservationExactTx`), chronological
sequence observations, and the persistence theorems:
1. Accepted deferred installs persist across all subsequent polls, refused
   `configure` calls, staged `set_addressing` calls, and refused deferred polls
   until a later accepted installation (`deferred_accepted_persists_until_install`).
2. Refused deferred installs preserve both the unchanged installed route table
   and the retained requested context with `changed = false` across subsequent
   polls (`deferred_refused_persists_across_polls`).
3. Several consecutive `set_addressing` calls followed by a real `InterfaceOf.poll`
   observe the last staged request at that poll
   (`consecutive_set_addressing_then_poll_observes_last`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerQueue
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- Public action in an interleaved sequence of immediate configuration calls,
deferred addressing updates, and native polls. -/
inductive PublicDeferredRouteAction where
  | configure (addressing : iface.Addressing) (applied : Bool)
  | setAddressing (addressing : iface.Addressing)
  | poll (timestamp : time.Instant) (answer : iface.PollResult)

/-- One native step corresponding to a `PublicDeferredRouteAction`. -/
inductive PublicDeferredRouteStep
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → PublicDeferredRouteAction → State → Prop where
  | configure {before after : State} (addressing : iface.Addressing) (applied : Bool)
      (ran : iface.InterfaceOf.configure before.ifaceState addressing = ok (applied, after.ifaceState))
      (devEq : after.dev = before.dev) (sockEq : after.sockets = before.sockets) :
      PublicDeferredRouteStep driver tcp udp before (.configure addressing applied) after
  | setAddressing {before after : State} (addressing : iface.Addressing)
      (ran : iface.InterfaceOf.set_addressing before.ifaceState addressing = ok after.ifaceState)
      (devEq : after.dev = before.dev) (sockEq : after.sockets = before.sockets) :
      PublicDeferredRouteStep driver tcp udp before (.setAddressing addressing) after
  | poll {before after : State} (timestamp : time.Instant) (answer : iface.PollResult)
      (ran : iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
        ok (answer, after.toTuple)) :
      PublicDeferredRouteStep driver tcp udp before (.poll timestamp answer) after

/-- Finite chronological sequence of `PublicDeferredRouteStep` transitions. -/
inductive PublicDeferredRouteSequence
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → List PublicDeferredRouteAction → State → Prop where
  | nil (s : State) : PublicDeferredRouteSequence driver tcp udp s [] s
  | cons {s₁ s₂ s₃ : State} {act : PublicDeferredRouteAction}
      {rest : List PublicDeferredRouteAction}
      (step : PublicDeferredRouteStep driver tcp udp s₁ act s₂)
      (tail : PublicDeferredRouteSequence driver tcp udp s₂ rest s₃) :
      PublicDeferredRouteSequence driver tcp udp s₁ (act :: rest) s₃

theorem PublicDeferredRouteSequence.append {s₁ s₂ s₃ : State}
    {a₁ a₂ : List PublicDeferredRouteAction}
    (h₁ : PublicDeferredRouteSequence driver tcp udp s₁ a₁ s₂)
    (h₂ : PublicDeferredRouteSequence driver tcp udp s₂ a₂ s₃) :
    PublicDeferredRouteSequence driver tcp udp s₁ (a₁ ++ a₂) s₃ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons step _ ih => exact .cons step (ih h₂)

theorem PublicDeferredRouteSequence.snoc {s₁ s₂ s₃ : State}
    {acts : List PublicDeferredRouteAction} {act : PublicDeferredRouteAction}
    (h : PublicDeferredRouteSequence driver tcp udp s₁ acts s₂)
    (step : PublicDeferredRouteStep driver tcp udp s₂ act s₃) :
    PublicDeferredRouteSequence driver tcp udp s₁ (acts ++ [act]) s₃ :=
  h.append (.cons step (.nil _))

theorem PublicDeferredRouteSequence.of_poll_sequence {s₁ s₂ : State}
    {calls : List (time.Instant × iface.PollResult)}
    (seq : PollSequence driver tcp udp s₁ calls s₂) :
    PublicDeferredRouteSequence driver tcp udp s₁
      (calls.map fun p => PublicDeferredRouteAction.poll p.1 p.2) s₂ := by
  induction seq with
  | nil _ => exact .nil _
  | cons step _ ih => exact .cons (.poll _ _ step) ih

theorem PublicDeferredRouteSequence.of_consecutive_set_addressing {s₁ s₂ : State}
    {requests : List iface.Addressing}
    (seq : ConsecutiveSetAddressing s₁ requests s₂) :
    PublicDeferredRouteSequence driver tcp udp s₁
      (requests.map PublicDeferredRouteAction.setAddressing) s₂ := by
  induction seq with
  | single addr ran devEq sockEq =>
    exact .cons (.setAddressing addr ran devEq sockEq) (.nil _)
  | cons addr _ ran devEq sockEq _ ih =>
    exact .cons (.setAddressing addr ran devEq sockEq) ih

/-- Six-branch native observation for a single step in a deferred-route sequence:
immediate accepted/refused `configure`, staged `set_addressing`, unchanged `poll`,
and deferred accepted/refused `poll`. -/
inductive PublicDeferredRouteStepObservation
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → PublicDeferredRouteAction → State → Prop where
  | configureAccepted {before after : State} (addressing : iface.Addressing)
      (stackCfg : Stack.configure before.ifaceState.stack addressing.v4 addressing.n4
        addressing.v6 addressing.n6 addressing.routing = ok (true, after.ifaceState.stack))
      (ifaceEq : after.ifaceState = { before.ifaceState with
        cx := { before.ifaceState.cx with addressing }, changed := false,
        stack := after.ifaceState.stack })
      (postCommit : IpNativePostCommit before.ifaceState.stack addressing.v6 addressing.n6
        addressing.routing after.ifaceState.stack)
      (installedRoutes : InstalledContextRoutes after.ifaceState)
      (routes4LenEq : after.ifaceState.stack.ip.host.routes4_len.val =
        effectiveRouteCount addressing.routing.routes4_len
          before.ifaceState.stack.ip.host.route_limits.1)
      (routes6LenEq : after.ifaceState.stack.ip.host.routes6_len.val =
        effectiveRouteCount addressing.routing.routes6_len
          before.ifaceState.stack.ip.host.route_limits.2)
      (liveRoutes4Eq : liveRoutes4 after.ifaceState.stack.ip =
        addressing.routing.routes4.val.take after.ifaceState.stack.ip.host.routes4_len.val)
      (liveRoutes6Eq : liveRoutes6 after.ifaceState.stack.ip =
        addressing.routing.routes6.val.take after.ifaceState.stack.ip.host.routes6_len.val)
      (routeLimitsEq : after.ifaceState.stack.ip.host.route_limits =
        before.ifaceState.stack.ip.host.route_limits)
      (devEq : after.dev = before.dev) (sockEq : after.sockets = before.sockets) :
      PublicDeferredRouteStepObservation driver tcp udp before (.configure addressing true) after
  | configureRefused {before after : State} (addressing : iface.Addressing)
      (stateEq : after = before)
      (routesUnchanged : SameInstalledRoutes before.ifaceState.stack.ip.host after.ifaceState.stack.ip.host) :
      PublicDeferredRouteStepObservation driver tcp udp before (.configure addressing false) after
  | setAddressing {before after : State} (addressing : iface.Addressing)
      (ifaceEq : after.ifaceState = { before.ifaceState with
        cx := { before.ifaceState.cx with addressing }, changed := true })
      (devEq : after.dev = before.dev) (sockEq : after.sockets = before.sockets)
      (routesUnchanged : SameInstalledRoutes before.ifaceState.stack.ip.host after.ifaceState.stack.ip.host) :
      PublicDeferredRouteStepObservation driver tcp udp before (.setAddressing addressing) after
  | pollUnchanged {before after : State} (timestamp : time.Instant) (answer : iface.PollResult)
      (wasUnchanged : before.ifaceState.changed = false)
      (pollObs : PublicGrantPollStepObservation driver tcp udp before after timestamp answer)
      (pollTrace : GrantPollStepTrace driver tcp udp before after timestamp)
      (afterCx : after.ifaceState.cx = before.ifaceState.cx)
      (afterChanged : after.ifaceState.changed = false)
      (routesUnchanged : SameInstalledRoutes before.ifaceState.stack.ip.host after.ifaceState.stack.ip.host) :
      PublicDeferredRouteStepObservation driver tcp udp before (.poll timestamp answer) after
  | pollDeferredAccepted {before after : State} (timestamp effective : time.Instant)
      (answer : iface.PollResult) (timed cfg : iface.InterfaceOf R MB)
      (advance : iface.InterfaceOf.advance_time before.ifaceState timestamp = ok (effective, timed))
      (commit : DeferredPollCommitAccepted before.ifaceState timed cfg after.ifaceState)
      (pollObs : PublicGrantPollStepObservation driver tcp udp before after timestamp answer)
      (pollTrace : GrantPollStepTrace driver tcp udp before after timestamp) :
      PublicDeferredRouteStepObservation driver tcp udp before (.poll timestamp answer) after
  | pollDeferredRefused {before after : State} (timestamp effective : time.Instant)
      (answer : iface.PollResult) (timed cfg : iface.InterfaceOf R MB)
      (advance : iface.InterfaceOf.advance_time before.ifaceState timestamp = ok (effective, timed))
      (commit : DeferredPollCommitRefused before.ifaceState timed cfg after.ifaceState)
      (pollObs : PublicGrantPollStepObservation driver tcp udp before after timestamp answer)
      (pollTrace : GrantPollStepTrace driver tcp udp before after timestamp) :
      PublicDeferredRouteStepObservation driver tcp udp before (.poll timestamp answer) after

/-- Six-branch exact-TX observation for a single step in a deferred-route sequence. -/
inductive PublicDeferredRouteStepObservationExactTx
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → PublicDeferredRouteAction → State → Prop where
  | configureAccepted {before after : State} (addressing : iface.Addressing)
      (stackCfg : Stack.configure before.ifaceState.stack addressing.v4 addressing.n4
        addressing.v6 addressing.n6 addressing.routing = ok (true, after.ifaceState.stack))
      (ifaceEq : after.ifaceState = { before.ifaceState with
        cx := { before.ifaceState.cx with addressing }, changed := false,
        stack := after.ifaceState.stack })
      (postCommit : IpNativePostCommit before.ifaceState.stack addressing.v6 addressing.n6
        addressing.routing after.ifaceState.stack)
      (installedRoutes : InstalledContextRoutes after.ifaceState)
      (routes4LenEq : after.ifaceState.stack.ip.host.routes4_len.val =
        effectiveRouteCount addressing.routing.routes4_len
          before.ifaceState.stack.ip.host.route_limits.1)
      (routes6LenEq : after.ifaceState.stack.ip.host.routes6_len.val =
        effectiveRouteCount addressing.routing.routes6_len
          before.ifaceState.stack.ip.host.route_limits.2)
      (liveRoutes4Eq : liveRoutes4 after.ifaceState.stack.ip =
        addressing.routing.routes4.val.take after.ifaceState.stack.ip.host.routes4_len.val)
      (liveRoutes6Eq : liveRoutes6 after.ifaceState.stack.ip =
        addressing.routing.routes6.val.take after.ifaceState.stack.ip.host.routes6_len.val)
      (routeLimitsEq : after.ifaceState.stack.ip.host.route_limits =
        before.ifaceState.stack.ip.host.route_limits)
      (devEq : after.dev = before.dev) (sockEq : after.sockets = before.sockets) :
      PublicDeferredRouteStepObservationExactTx driver tcp udp before (.configure addressing true) after
  | configureRefused {before after : State} (addressing : iface.Addressing)
      (stateEq : after = before)
      (routesUnchanged : SameInstalledRoutes before.ifaceState.stack.ip.host after.ifaceState.stack.ip.host) :
      PublicDeferredRouteStepObservationExactTx driver tcp udp before (.configure addressing false) after
  | setAddressing {before after : State} (addressing : iface.Addressing)
      (ifaceEq : after.ifaceState = { before.ifaceState with
        cx := { before.ifaceState.cx with addressing }, changed := true })
      (devEq : after.dev = before.dev) (sockEq : after.sockets = before.sockets)
      (routesUnchanged : SameInstalledRoutes before.ifaceState.stack.ip.host after.ifaceState.stack.ip.host) :
      PublicDeferredRouteStepObservationExactTx driver tcp udp before (.setAddressing addressing) after
  | pollUnchanged {before after : State} (timestamp : time.Instant) (answer : iface.PollResult)
      (wasUnchanged : before.ifaceState.changed = false)
      (pollObs : PublicPollStepObservation driver tcp udp before after timestamp answer)
      (pollTrace : PollStepTrace driver tcp udp before after timestamp)
      (afterCx : after.ifaceState.cx = before.ifaceState.cx)
      (afterChanged : after.ifaceState.changed = false)
      (routesUnchanged : SameInstalledRoutes before.ifaceState.stack.ip.host after.ifaceState.stack.ip.host) :
      PublicDeferredRouteStepObservationExactTx driver tcp udp before (.poll timestamp answer) after
  | pollDeferredAccepted {before after : State} (timestamp effective : time.Instant)
      (answer : iface.PollResult) (timed cfg : iface.InterfaceOf R MB)
      (advance : iface.InterfaceOf.advance_time before.ifaceState timestamp = ok (effective, timed))
      (commit : DeferredPollCommitAccepted before.ifaceState timed cfg after.ifaceState)
      (pollObs : PublicPollStepObservation driver tcp udp before after timestamp answer)
      (pollTrace : PollStepTrace driver tcp udp before after timestamp) :
      PublicDeferredRouteStepObservationExactTx driver tcp udp before (.poll timestamp answer) after
  | pollDeferredRefused {before after : State} (timestamp effective : time.Instant)
      (answer : iface.PollResult) (timed cfg : iface.InterfaceOf R MB)
      (advance : iface.InterfaceOf.advance_time before.ifaceState timestamp = ok (effective, timed))
      (commit : DeferredPollCommitRefused before.ifaceState timed cfg after.ifaceState)
      (pollObs : PublicPollStepObservation driver tcp udp before after timestamp answer)
      (pollTrace : PollStepTrace driver tcp udp before after timestamp) :
      PublicDeferredRouteStepObservationExactTx driver tcp udp before (.poll timestamp answer) after

theorem PublicDeferredRouteStepObservation.toExactTx
    {before after : State} {action : PublicDeferredRouteAction}
    (obs : PublicDeferredRouteStepObservation driver tcp udp before action after)
    (exactTx : ∀ ts, ExactTxGrant driver ts) :
    PublicDeferredRouteStepObservationExactTx driver tcp udp before action after := by
  cases obs with
  | configureAccepted a h1 h2 h3 hInst h4 h5 h6 h7 h8 h9 h10 =>
    exact .configureAccepted a h1 h2 h3 hInst h4 h5 h6 h7 h8 h9 h10
  | configureRefused a h1 h2 => exact .configureRefused a h1 h2
  | setAddressing a h1 h2 h3 h4 => exact .setAddressing a h1 h2 h3 h4
  | pollUnchanged ts ans hUnch pObs _ hCx hChg hR =>
    have pEx := pObs.toPublicPollStepObservation exactTx
    exact .pollUnchanged ts ans hUnch pEx pEx.toPollStepTrace hCx hChg hR
  | pollDeferredAccepted ts eff ans timed cfg hAdv hCom pObs _ =>
    have pEx := pObs.toPublicPollStepObservation exactTx
    exact .pollDeferredAccepted ts eff ans timed cfg hAdv hCom pEx pEx.toPollStepTrace
  | pollDeferredRefused ts eff ans timed cfg hAdv hCom pObs _ =>
    have pEx := pObs.toPublicPollStepObservation exactTx
    exact .pollDeferredRefused ts eff ans timed cfg hAdv hCom pEx pEx.toPollStepTrace

/-- Build a six-branch native step observation directly from any
`PublicDeferredRouteStep` once the pre-step IP bounds and ICMP owed queue are
available. -/
theorem public_deferred_route_step_observation_of_step
    {before after : State} {action : PublicDeferredRouteAction}
    {frames : List StackBoundary.Frame}
    (bounds : IpNativeLiveBounds before.ifaceState.stack.ip)
    (owed : Owes (ipMem R MB) before.ifaceState.stack.ip.host.icmp frames)
    (step : PublicDeferredRouteStep driver tcp udp before action after) :
    PublicDeferredRouteStepObservation driver tcp udp before action after := by
  cases step with
  | configure addressing applied ran devEq sockEq =>
    cases applied with
    | true =>
      obtain ⟨hCfg, hIface, hPost, hInst, h4Len, h6Len, h4Live, h6Live, hLim⟩ :=
        iface_configure_accepted_readback bounds owed ran
      exact .configureAccepted addressing hCfg hIface hPost hInst h4Len h6Len h4Live h6Live hLim devEq sockEq
    | false =>
      have hIface := iface_configure_false_eq ran
      have hEq : after = before := by
        cases before; cases after; simp only at hIface devEq sockEq; subst hIface devEq sockEq; rfl
      exact .configureRefused addressing hEq (by rw [hEq]; exact SameInstalledRoutes.refl _)
  | setAddressing addressing ran devEq sockEq =>
    obtain ⟨hIface, _, _, _, _, _, hRoutes⟩ := iface_set_addressing_exact ran
    exact .setAddressing addressing hIface devEq sockEq hRoutes
  | poll timestamp answer ran =>
    have hPollObs := public_grant_poll_step_observation_iff.mp ran
    have hPollTrace := hPollObs.toGrantPollStepTrace
    cases hChg : before.ifaceState.changed with
    | false =>
      obtain ⟨hRoutes, hCx, hAfterChg⟩ := poll_keeps_installed_routes hChg ran
      exact .pollUnchanged timestamp answer hChg hPollObs hPollTrace hCx hAfterChg hRoutes
    | true =>
      obtain ⟨eff, timed, cfg, hAdv, hOut⟩ := public_poll_deferred_commit_outcome hChg bounds owed ran
      rcases hOut with hAcc | hRef
      · exact .pollDeferredAccepted timestamp eff answer timed cfg hAdv hAcc hPollObs hPollTrace
      · exact .pollDeferredRefused timestamp eff answer timed cfg hAdv hRef hPollObs hPollTrace

/-- Chronological native observations for every step in a
`PublicDeferredRouteSequence`. -/
inductive PublicDeferredRouteSequenceObservations
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → List PublicDeferredRouteAction → State → Prop where
  | nil (s : State) : PublicDeferredRouteSequenceObservations driver tcp udp s [] s
  | cons {s₁ s₂ s₃ : State} {act : PublicDeferredRouteAction}
      {rest : List PublicDeferredRouteAction}
      (head : PublicDeferredRouteStepObservation driver tcp udp s₁ act s₂)
      (tail : PublicDeferredRouteSequenceObservations driver tcp udp s₂ rest s₃) :
      PublicDeferredRouteSequenceObservations driver tcp udp s₁ (act :: rest) s₃

/-- Chronological exact-TX observations for every step in a
`PublicDeferredRouteSequence`. -/
inductive PublicDeferredRouteSequenceObservationsExactTx
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → List PublicDeferredRouteAction → State → Prop where
  | nil (s : State) : PublicDeferredRouteSequenceObservationsExactTx driver tcp udp s [] s
  | cons {s₁ s₂ s₃ : State} {act : PublicDeferredRouteAction}
      {rest : List PublicDeferredRouteAction}
      (head : PublicDeferredRouteStepObservationExactTx driver tcp udp s₁ act s₂)
      (tail : PublicDeferredRouteSequenceObservationsExactTx driver tcp udp s₂ rest s₃) :
      PublicDeferredRouteSequenceObservationsExactTx driver tcp udp s₁ (act :: rest) s₃

theorem PublicDeferredRouteSequenceObservations.toExactTx
    {s₁ s₂ : State} {acts : List PublicDeferredRouteAction}
    (obs : PublicDeferredRouteSequenceObservations driver tcp udp s₁ acts s₂)
    (exactTx : ∀ ts, ExactTxGrant driver ts) :
    PublicDeferredRouteSequenceObservationsExactTx driver tcp udp s₁ acts s₂ := by
  induction obs with
  | nil _ => exact .nil _
  | cons head _ ih => exact .cons (head.toExactTx exactTx) ih

theorem PublicDeferredRouteSequenceObservations.append
    {s₁ s₂ s₃ : State} {a₁ a₂ : List PublicDeferredRouteAction}
    (h₁ : PublicDeferredRouteSequenceObservations driver tcp udp s₁ a₁ s₂)
    (h₂ : PublicDeferredRouteSequenceObservations driver tcp udp s₂ a₂ s₃) :
    PublicDeferredRouteSequenceObservations driver tcp udp s₁ (a₁ ++ a₂) s₃ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons head _ ih => exact .cons head (ih h₂)

/-- Predicate stating that no step in an observed suffix performs a successful
route installation (permitting unchanged polls, refused `configure` calls,
staged `set_addressing` calls, and refused deferred polls). -/
inductive DeferredRouteNoInstall
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr} :
    {s₁ s₂ : State} → {acts : List PublicDeferredRouteAction} →
    PublicDeferredRouteSequenceObservations driver tcp udp s₁ acts s₂ → Prop where
  | nil (s : State) : DeferredRouteNoInstall (.nil s)
  | configureRefused {s₁ s₂ s₃ : State} {addr : iface.Addressing} {rest}
      {hEq : s₂ = s₁}
      {hR : SameInstalledRoutes s₁.ifaceState.stack.ip.host s₂.ifaceState.stack.ip.host}
      {tail : PublicDeferredRouteSequenceObservations driver tcp udp s₂ rest s₃}
      (hTail : DeferredRouteNoInstall tail) :
      DeferredRouteNoInstall (.cons (.configureRefused addr hEq hR) tail)
  | setAddressing {s₁ s₂ s₃ : State} {addr : iface.Addressing} {rest}
      {hIface : s₂.ifaceState = { s₁.ifaceState with cx := { s₁.ifaceState.cx with addressing := addr }, changed := true }}
      {hDev : s₂.dev = s₁.dev} {hSock : s₂.sockets = s₁.sockets}
      {hR : SameInstalledRoutes s₁.ifaceState.stack.ip.host s₂.ifaceState.stack.ip.host}
      {tail : PublicDeferredRouteSequenceObservations driver tcp udp s₂ rest s₃}
      (hTail : DeferredRouteNoInstall tail) :
      DeferredRouteNoInstall (.cons (.setAddressing addr hIface hDev hSock hR) tail)
  | pollUnchanged {s₁ s₂ s₃ : State} {ts : time.Instant} {ans : iface.PollResult} {rest}
      {hUnch : s₁.ifaceState.changed = false}
      {pObs : PublicGrantPollStepObservation driver tcp udp s₁ s₂ ts ans}
      {pTr : GrantPollStepTrace driver tcp udp s₁ s₂ ts}
      {hCx : s₂.ifaceState.cx = s₁.ifaceState.cx} {hChg : s₂.ifaceState.changed = false}
      {hR : SameInstalledRoutes s₁.ifaceState.stack.ip.host s₂.ifaceState.stack.ip.host}
      {tail : PublicDeferredRouteSequenceObservations driver tcp udp s₂ rest s₃}
      (hTail : DeferredRouteNoInstall tail) :
      DeferredRouteNoInstall (.cons (.pollUnchanged ts ans hUnch pObs pTr hCx hChg hR) tail)
  | pollDeferredRefused {s₁ s₂ s₃ : State} {ts eff : time.Instant} {ans : iface.PollResult}
      {timed cfg : iface.InterfaceOf R MB} {rest}
      {hAdv : iface.InterfaceOf.advance_time s₁.ifaceState ts = ok (eff, timed)}
      {hCom : DeferredPollCommitRefused s₁.ifaceState timed cfg s₂.ifaceState}
      {pObs : PublicGrantPollStepObservation driver tcp udp s₁ s₂ ts ans}
      {pTr : GrantPollStepTrace driver tcp udp s₁ s₂ ts}
      {tail : PublicDeferredRouteSequenceObservations driver tcp udp s₂ rest s₃}
      (hTail : DeferredRouteNoInstall tail) :
      DeferredRouteNoInstall (.cons (.pollDeferredRefused ts eff ans timed cfg hAdv hCom pObs pTr) tail)

/-- Any observed suffix with no accepted installation preserves the installed
static route table verbatim. -/
theorem DeferredRouteNoInstall.keeps_routes
    {s₁ s₂ : State} {acts : List PublicDeferredRouteAction}
    {obs : PublicDeferredRouteSequenceObservations driver tcp udp s₁ acts s₂}
    (noInstall : DeferredRouteNoInstall obs) :
    SameInstalledRoutes s₁.ifaceState.stack.ip.host s₂.ifaceState.stack.ip.host := by
  induction noInstall with
  | nil _ => exact SameInstalledRoutes.refl _
  | configureRefused _ ih => exact (by assumption : SameInstalledRoutes _ _).trans ih
  | setAddressing _ ih => exact (by assumption : SameInstalledRoutes _ _).trans ih
  | pollUnchanged _ ih => exact (by assumption : SameInstalledRoutes _ _).trans ih
  | @pollDeferredRefused _ _ _ _ _ _ _ _ _ _ hCom _ _ _ _ ih =>
    exact hCom.routesUnchanged.trans ih

/-- An accepted deferred installation persists across every subsequent poll,
refused `configure`, staged `set_addressing`, and refused deferred poll until a
later accepted installation. -/
theorem deferred_accepted_persists_until_install
    {before mid out : State} {timed cfg : iface.InterfaceOf R MB}
    {rest : List PublicDeferredRouteAction}
    (commit : DeferredPollCommitAccepted before.ifaceState timed cfg mid.ifaceState)
    {suffix : PublicDeferredRouteSequenceObservations driver tcp udp mid rest out}
    (noInstall : DeferredRouteNoInstall suffix) :
    SameInstalledRoutes cfg.stack.ip.host out.ifaceState.stack.ip.host ∧
    out.ifaceState.stack.ip.host.routes4_len.val =
      effectiveRouteCount before.ifaceState.cx.addressing.routing.routes4_len
        before.ifaceState.stack.ip.host.route_limits.1 ∧
    out.ifaceState.stack.ip.host.routes6_len.val =
      effectiveRouteCount before.ifaceState.cx.addressing.routing.routes6_len
        before.ifaceState.stack.ip.host.route_limits.2 ∧
    liveRoutes4 out.ifaceState.stack.ip =
      before.ifaceState.cx.addressing.routing.routes4.val.take
        out.ifaceState.stack.ip.host.routes4_len.val ∧
    liveRoutes6 out.ifaceState.stack.ip =
      before.ifaceState.cx.addressing.routing.routes6.val.take
        out.ifaceState.stack.ip.host.routes6_len.val ∧
    out.ifaceState.stack.ip.host.route_limits = before.ifaceState.stack.ip.host.route_limits := by
  have hKeep := noInstall.keeps_routes
  have hFromCfg := commit.routesKept.trans hKeep
  exact ⟨hFromCfg,
    by rw [hKeep.2.1]; exact commit.routes4LenEq,
    by rw [hKeep.2.2.2.1]; exact commit.routes6LenEq,
    by rw [hKeep.liveRoutes4_eq, hKeep.2.1]; exact commit.liveRoutes4Eq,
    by rw [hKeep.liveRoutes6_eq, hKeep.2.2.2.1]; exact commit.liveRoutes6Eq,
    by rw [hKeep.2.2.2.2.1]; exact commit.routeLimitsEq⟩

/-- After a refused deferred installation, any subsequent `PollSequence`
preserves both the unchanged installed route table and the retained requested
context with `changed = false`. -/
theorem deferred_refused_persists_across_polls
    {before mid out : State} {timed cfg : iface.InterfaceOf R MB}
    {calls : List (time.Instant × iface.PollResult)}
    (commit : DeferredPollCommitRefused before.ifaceState timed cfg mid.ifaceState)
    (polls : PollSequence driver tcp udp mid calls out) :
    SameInstalledRoutes before.ifaceState.stack.ip.host out.ifaceState.stack.ip.host ∧
    out.ifaceState.cx = before.ifaceState.cx ∧
    out.ifaceState.changed = false := by
  have hAux : ∀ {s₁ s₂ : State} {cs : List (time.Instant × iface.PollResult)},
      PollSequence driver tcp udp s₁ cs s₂ →
      s₁.ifaceState.changed = false →
      SameInstalledRoutes s₁.ifaceState.stack.ip.host s₂.ifaceState.stack.ip.host ∧
      s₂.ifaceState.cx = s₁.ifaceState.cx ∧
      s₂.ifaceState.changed = false := by
    intro s₁ s₂ cs seq
    induction seq with
    | nil _ => intro hChg; exact ⟨SameInstalledRoutes.refl _, rfl, hChg⟩
    | cons step _ ih =>
      intro hChg
      obtain ⟨hR1, hCx1, hChg1⟩ := poll_keeps_installed_routes hChg step
      obtain ⟨hR2, hCx2, hChg2⟩ := ih hChg1
      exact ⟨hR1.trans hR2, hCx2.trans hCx1, hChg2⟩
  obtain ⟨hR, hCx, hChg⟩ := hAux polls commit.afterChanged
  exact ⟨commit.routesUnchanged.trans hR, hCx.trans commit.afterCx, hChg⟩

/-- Several consecutive `InterfaceOf.set_addressing` calls followed by a real
`InterfaceOf.poll` observe the last staged `Addressing` at that poll (either
accepted with full `IpNativePostCommit` and capped effective routes, or refused
with unchanged installed routes and retained requested context). -/
theorem consecutive_set_addressing_then_poll_observes_last
    {before staged out : State} {requests : List iface.Addressing}
    {timestamp : time.Instant} {answer : iface.PollResult}
    {frames : List StackBoundary.Frame}
    (bounds : IpNativeLiveBounds before.ifaceState.stack.ip)
    (owed : Owes (ipMem R MB) before.ifaceState.stack.ip.host.icmp frames)
    (staging : ConsecutiveSetAddressing before requests staged)
    (polled : iface.InterfaceOf.poll driver tcp udp staged.ifaceState timestamp staged.dev staged.sockets =
      ok (answer, out.toTuple)) :
    ∃ (lastReq : iface.Addressing) (effective : time.Instant) (timed cfg : iface.InterfaceOf R MB),
      requests.getLast? = some lastReq ∧
      staged.ifaceState.cx.addressing = lastReq ∧
      staged.ifaceState.changed = true ∧
      iface.InterfaceOf.advance_time staged.ifaceState timestamp = ok (effective, timed) ∧
      PublicDeferredRouteStepObservation driver tcp udp staged (.poll timestamp answer) out ∧
      (DeferredPollCommitAccepted staged.ifaceState timed cfg out.ifaceState ∨
       DeferredPollCommitRefused staged.ifaceState timed cfg out.ifaceState) := by
  obtain ⟨lastReq, hLast, _, hAddr, _, hChg, hSt, _, _, _⟩ :=
    consecutive_set_addressing_stages_last staging
  have hBoundsSt : IpNativeLiveBounds staged.ifaceState.stack.ip := by rw [hSt]; exact bounds
  have hOwedSt : Owes (ipMem R MB) staged.ifaceState.stack.ip.host.icmp frames := by rw [hSt]; exact owed
  obtain ⟨eff, timed, cfg, hAdv, hOutcome⟩ :=
    public_poll_deferred_commit_outcome hChg hBoundsSt hOwedSt polled
  have hPollObs := public_grant_poll_step_observation_iff.mp polled
  have hPollTrace := hPollObs.toGrantPollStepTrace
  refine ⟨lastReq, eff, timed, cfg, hLast, hAddr, hChg, hAdv, ?_, hOutcome⟩
  rcases hOutcome with hAcc | hRef
  · exact .pollDeferredAccepted timestamp eff answer timed cfg hAdv hAcc hPollObs hPollTrace
  · exact .pollDeferredRefused timestamp eff answer timed cfg hAdv hRef hPollObs hPollTrace

#print axioms public_deferred_route_step_observation_of_step
#print axioms PublicDeferredRouteStepObservation.toExactTx
#print axioms PublicDeferredRouteSequenceObservations.toExactTx
#print axioms DeferredRouteNoInstall.keeps_routes
#print axioms deferred_accepted_persists_until_install
#print axioms deferred_refused_persists_across_polls
#print axioms consecutive_set_addressing_then_poll_observes_last

end StackGlue.Poll
