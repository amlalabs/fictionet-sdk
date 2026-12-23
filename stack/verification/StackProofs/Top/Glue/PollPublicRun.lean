import StackProofs.Top.Glue.PollEgressPhase
import StackProofs.Top.Glue.PollReceiveLoop
import StackProofs.Top.Glue.PollReceivePrep
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Effect.Stack.IsIpMedium
import StackProofs.Top.Glue.ClockedSockets

/-! Split public poll at the entry to egress, including IPv4 acquisition. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

structure PollEgressInput (R MB : Usize) (D TM UM TE UE B G C O U P Rows Addr : Type) where
  state : EgressState R MB D TM UM TE UE B G C O U P Rows Addr
  now : time.Instant
  isIp : Bool
  received : Bool
  udpEmpty : Bool

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

variable (driver : device.Device D)
variable (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)

private def receiveAndPull (isIp : Bool) (start : State) (now : time.Instant) : Result Input := do
  let (_, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp start.ifaceState start.sockets
  let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames isIp false driver tcp udp
    state now start.dev sockets
  let (udpEmpty, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp state sockets
  ok ⟨⟨state, dev, sockets⟩, now, isIp, received, udpEmpty⟩

private def acquisitionBeforeEgress (start : State) (now : time.Instant) : Result Input := do
  let (_, sockets) ← iface.InterfaceOf.prepare_sockets_bootstrap tcp udp start.ifaceState start.sockets
  let (_, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp start.ifaceState sockets
  let (active, sockets) ← iface.InterfaceOf.prepare_sockets_bootstrap tcp udp state sockets
  let stack ← Stack.set_acquiring4 state.stack active
  let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames false true driver tcp udp
    { state with stack } now start.dev sockets
  let stack ← Stack.set_acquiring4 state.stack false
  let (_, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp { state with stack } sockets
  let isIp ← Stack.is_ip_medium state.stack
  ok ⟨⟨state, dev, sockets⟩, now, isIp, received, false⟩

/-- The public poll's exact clock, configuration, receive and pull path.
The acquisition branch reads the medium again after its post-RX pull. -/
def pollBeforeEgress (start : State) (timestamp : time.Instant) : Result Input := do
  let isIp ← Stack.is_ip_medium start.ifaceState.stack
  let (now, state, clocked) ← iface.InterfaceOf.advance_clocks tcp udp start.ifaceState timestamp start.sockets
  let state ← if state.changed then iface.InterfaceOf.routes_due state else ok state
  let ready := { start with ifaceState := state, sockets := clocked }
  let generation ← Stack.impl.config_gen state.stack
  if clocked.config_gen != generation then
    let bootstrap ← sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp clocked
    if bootstrap then acquisitionBeforeEgress driver tcp udp ready now
    else
      let sockets ← iface.InterfaceOf.sync_sockets_slow tcp udp state clocked
      receiveAndPull driver tcp udp isIp { ready with sockets } now
  else receiveAndPull driver tcp udp isIp ready now

def finishPoll (input : Input) :=
  iface.InterfaceOf.finish_frame_cycle input.isIp driver tcp udp input.state.ifaceState input.now
    input.state.dev input.state.sockets input.received input.udpEmpty

private theorem acquisition_finish (start : State) (now : time.Instant) :
    Std.bind (acquisitionBeforeEgress driver tcp udp start now) (finishPoll driver tcp udp) =
      iface.InterfaceOf.acquisition_poll driver tcp udp start.ifaceState now start.dev start.sockets := by
  unfold acquisitionBeforeEgress finishPoll iface.InterfaceOf.acquisition_poll
  simp [Std.bind_assoc]
  congr 1
  funext prep
  rcases prep with ⟨_, sockets⟩
  simp [Std.bind_assoc]
  congr 1
  funext pulled
  rcases pulled with ⟨_, state, sockets⟩
  simp [Std.bind_assoc]
  congr 1
  funext prep
  rcases prep with ⟨active, sockets⟩
  simp [Std.bind_assoc]
  congr 1
  funext stack
  congr 1
  funext rx
  rcases rx with ⟨received, state, dev, sockets⟩
  simp [Std.bind_assoc]
  congr 1
  funext stack
  congr 1
  funext pulled
  rcases pulled with ⟨_, state, sockets⟩
  simp [Std.bind_assoc]
  congr 1
  funext medium
  cases medium <;> rfl

private theorem receive_finish (isIp : Bool) (start : State) (now : time.Instant) :
    Std.bind (receiveAndPull driver tcp udp isIp start now) (finishPoll driver tcp udp) = (do
      let (_, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp start.ifaceState start.sockets
      let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames isIp false
        driver tcp udp state now start.dev sockets
      let (udpEmpty, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp state sockets
      iface.InterfaceOf.finish_frame_cycle isIp driver tcp udp state now dev sockets received udpEmpty) := by
  unfold receiveAndPull finishPoll
  rw [Std.bind_assoc]
  congr 1
  funext pulled0
  rcases pulled0 with ⟨_, state, sockets⟩
  simp [Std.bind_assoc]
  congr 1
  funext received
  rcases received with ⟨changed, state, dev, sockets⟩
  simp [Std.bind_assoc]
  congr 1
  funext pulled
  rcases pulled with ⟨udpEmpty, state, sockets⟩
  simp

private theorem poll_finish (start : State) (timestamp : time.Instant) :
    Std.bind (pollBeforeEgress driver tcp udp start timestamp) (finishPoll driver tcp udp) =
      iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets := by
  rw [poll_dispatch]
  unfold pollBeforeEgress
  rw [StackEffect.is_ip_medium_eq]
  cases start.ifaceState.stack.link.medium <;>
    (dsimp only
     rw [poll_medium_eq, advance_clocks_eq]
     simp only [Std.bind_ok, Std.bind_assoc]
     congr 1
     funext advanced
     rcases advanced with ⟨now, state⟩
     simp only [Std.uncurry_apply_pair, Std.bind_assoc, Std.bind_ok]
     congr 1
     funext configured
     simp only [StackEffect.config_gen_eq, Std.bind_ok]
     split
     · rw [Std.bind_assoc]
       simp only [sockets.upper.SocketSet.has_ipv4_bootstrap]
       congr 1
       funext bootstrap
       cases bootstrap
       · simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]
         congr 1
         funext sockets
         exact receive_finish driver tcp udp _ _ _
       · simp only [↓reduceIte]
         exact acquisition_finish driver tcp udp _ _
     · exact receive_finish driver tcp udp _ _ _)

/-- Observe the public result and the full stack, device and typed socket writebacks
after selecting the queue mode and running egress and its closing sweep. -/
theorem public_poll_run_iff (start out : State) (timestamp : time.Instant) (answer : iface.PollResult) :
    iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple) ↔
    ∃ input mid changed swept,
      pollBeforeEgress driver tcp udp start timestamp = ok input ∧
      EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty input.state mid input.received changed ∧
      sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, out.sockets) ∧
      iface.poll_result_of (changed || swept) = ok answer ∧
      mid.ifaceState = out.ifaceState ∧ mid.dev = out.dev := by
  rw [← poll_finish]
  constructor
  · intro returned
    obtain ⟨input, prepared, finished⟩ := Library.bind_ok_inv returned
    obtain ⟨mid, changed, swept, facts⟩ := (finish_frame_cycle_iff.mp finished)
    exact ⟨input, mid, changed, swept, prepared, facts⟩
  · rintro ⟨input, mid, changed, swept, prepared, facts⟩
    rw [prepared, Std.bind_ok]
    exact finish_frame_cycle_iff.mpr ⟨mid, changed, swept, facts⟩

private theorem received_frames_observed
    {now : time.Instant} {start out : State} {isIp acquiring received : Bool}
    (returned : iface.ingress.InterfaceOf.receive_frames isIp acquiring driver tcp udp
      start.ifaceState now start.dev start.sockets = ok (received, out.toTuple)) :
    ∃ frames, RxDeviceTrace driver now start.dev frames out.dev ∧ received = !frames.isEmpty := by
  have run := (receive_frames_loop_iff isIp acquiring driver tcp udp now
    start.ifaceState start.dev start.sockets false (received, out.toTuple)).1 returned
  simpa only [Bool.false_or] using receive_loop_run_rx_trace run

private theorem receive_and_pull_observed {now : time.Instant} {start : State} {input : Input}
    {isIp : Bool} (returned : receiveAndPull driver tcp udp isIp start now = ok input) :
    ∃ frames, RxDeviceTrace driver input.now start.dev frames input.state.dev ∧
      input.received = !frames.isEmpty := by
  unfold receiveAndPull at returned
  obtain ⟨⟨_, state0, sockets0⟩, _, rest⟩ := Library.bind_ok_inv returned
  obtain ⟨⟨received, state, dev, sockets⟩, rx, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨⟨udpEmpty, state', sockets'⟩, _, eq⟩ := Library.bind_ok_inv rest
  have same := Library.ok_inj eq
  subst input
  exact received_frames_observed driver tcp udp (start := ⟨state0, start.dev, sockets0⟩)
    (out := ⟨state, dev, sockets⟩) rx

private theorem acquisition_observed {now : time.Instant} {start : State} {input : Input}
    (returned : acquisitionBeforeEgress driver tcp udp start now = ok input) :
    ∃ frames, RxDeviceTrace driver input.now start.dev frames input.state.dev ∧
      input.received = !frames.isEmpty := by
  unfold acquisitionBeforeEgress at returned
  obtain ⟨⟨_, sockets⟩, _, rest⟩ := Library.bind_ok_inv returned
  obtain ⟨⟨_, state, sockets⟩, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨⟨_, sockets⟩, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨stack, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨⟨received, state', dev, sockets'⟩, rx, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨_, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨⟨_, _, _⟩, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨_, _, eq⟩ := Library.bind_ok_inv rest
  have same := Library.ok_inj eq
  subst input
  exact received_frames_observed driver tcp udp
    (start := ⟨{ state with stack }, start.dev, sockets⟩) (out := ⟨state', dev, sockets'⟩) rx

/-- The native continuation from the exact first synced sockets through the
public poll's real receive, maintenance and egress-entry transitions. -/
inductive FirstSyncToEgress (cfg : iface.InterfaceOf R MB) (eff : time.Instant)
    (dev : D) (synced : Socks) : Input → Prop where
  | regular {isIp beforeRx received quiet : Bool}
      {beforeRxIface rxIface final : iface.InterfaceOf R MB}
      {rxDev : D} {beforeRxSockets rxSockets finalSockets : Socks}
      (firstPull : iface.InterfaceOf.pull_phase tcp udp cfg synced =
        ok (beforeRx, beforeRxIface, beforeRxSockets))
      (rx : iface.ingress.InterfaceOf.receive_frames isIp false driver tcp udp
        beforeRxIface eff dev beforeRxSockets = ok (received, rxIface, rxDev, rxSockets))
      (pull : iface.InterfaceOf.pull_phase tcp udp rxIface rxSockets = ok (quiet, final, finalSockets)) :
      FirstSyncToEgress cfg eff dev synced ⟨⟨final, rxDev, finalSockets⟩, eff, isIp, received, quiet⟩
  | bootstrap {firstActive beforeRx active received afterRx isIp : Bool}
      {firstSockets beforeRxSockets waiting rxSockets finalSockets : Socks}
      {beforeRxIface rxIface finalIface : iface.InterfaceOf R MB} {rxDev : D}
      {acquiring cleared : Stack R MB}
      (refresh : sockets.upper.SocketSet.refresh_ipv4_bootstrap tcp udp synced = ok (firstActive, firstSockets))
      (firstPull : iface.InterfaceOf.pull_phase tcp udp cfg firstSockets = ok (beforeRx, beforeRxIface, beforeRxSockets))
      (prepare : iface.InterfaceOf.prepare_sockets_bootstrap tcp udp beforeRxIface beforeRxSockets = ok (active, waiting))
      (acquire : Stack.set_acquiring4 beforeRxIface.stack active = ok acquiring)
      (rx : iface.ingress.InterfaceOf.receive_frames false true driver tcp udp
        { beforeRxIface with stack := acquiring } eff dev waiting = ok (received, rxIface, rxDev, rxSockets))
      (clear : Stack.set_acquiring4 rxIface.stack false = ok cleared)
      (lastPull : iface.InterfaceOf.pull_phase tcp udp { rxIface with stack := cleared } rxSockets =
        ok (afterRx, finalIface, finalSockets))
      (medium : Stack.is_ip_medium finalIface.stack = ok isIp) :
      FirstSyncToEgress cfg eff dev synced ⟨⟨finalIface, rxDev, finalSockets⟩, eff, isIp, received, false⟩

/-- Read the actual continuation after a generation mismatch. This applies on
both native public paths and links each returning state to its real successor. -/
theorem pollBeforeEgress_after_first_sync
    {start : State} {timestamp eff : time.Instant} {timed cfg : iface.InterfaceOf R MB}
    {synced : Socks} {input : Input}
    (advance : iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (eff, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg)
    (mismatch : start.sockets.config_gen ≠ cfg.stack.config_gen)
    (needs : facade.needs_config_sync start.sockets.config_gen cfg.stack.config_gen = ok true)
    (sync : iface.InterfaceOf.sync_sockets_slow tcp udp cfg (clockedSockets start.sockets timed.stack.last_now) =
      ok synced)
    (ran : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    FirstSyncToEgress driver tcp udp cfg eff start.dev synced input := by
  unfold pollBeforeEgress at ran
  obtain ⟨isIp, _, ran⟩ := Library.bind_ok_inv ran
  simp only [advance_clocks_ok _ advance, Std.bind_ok, uncurry_apply_pair] at ran
  rw [routes, Std.bind_ok, StackEffect.config_gen_eq, Std.bind_ok, bne_iff_ne.mpr mismatch] at ran
  simp only [↓reduceIte] at ran
  obtain ⟨bootstrap, _, ran⟩ := Library.bind_ok_inv ran
  cases bootstrap with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, sync, Std.bind_ok] at ran
    unfold receiveAndPull at ran
    obtain ⟨⟨beforeRx, beforeRxIface, beforeRxSockets⟩, firstPull, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    obtain ⟨⟨received, rxIface, rxDev, rxSockets⟩, rx, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    obtain ⟨⟨quiet, final, finalSockets⟩, pull, ran⟩ := Library.bind_ok_inv ran
    obtain rfl := Library.ok_inj ran
    exact .regular firstPull rx pull
  | true =>
    simp only [↓reduceIte] at ran
    unfold acquisitionBeforeEgress at ran
    obtain ⟨⟨firstActive, firstSockets⟩, prepare, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    obtain ⟨⟨beforeRx, beforeRxIface, beforeRxSockets⟩, firstPull, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    obtain ⟨⟨active, waiting⟩, prepareRx, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    obtain ⟨acquiring, acquire, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨received, rxIface, rxDev, rxSockets⟩, rx, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    obtain ⟨cleared, clear, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨afterRx, finalIface, finalSockets⟩, lastPull, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    obtain ⟨isIp, medium, ran⟩ := Library.bind_ok_inv ran
    obtain rfl := Library.ok_inj ran
    unfold iface.InterfaceOf.prepare_sockets_bootstrap at prepare
    rw [StackEffect.config_gen_eq, Std.bind_ok, needs, Std.bind_ok, ite_eq_left rfl, sync, Std.bind_ok] at prepare
    exact .bootstrap prepare firstPull prepareRx acquire rx clear lastPull medium

/-- The native configuration decision before the public receive and pull
path. Bootstrap checks ignore the auxiliary bit, whereas regular sync is
entered on a literal generation mismatch. -/
inductive FirstSocketSync (cfg : iface.InterfaceOf R MB) (before : Socks) : Socks → Prop where
  | matched (generation : before.config_gen = cfg.stack.config_gen) :
      FirstSocketSync cfg before before
  | regular {after : Socks}
      (generation : before.config_gen ≠ cfg.stack.config_gen)
      (bootstrap : sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp before = ok false)
      (run : iface.InterfaceOf.sync_sockets_slow tcp udp cfg before = ok after) :
      FirstSocketSync cfg before after
  | bootstrap {after : Socks} {needs : Bool}
      (generation : before.config_gen ≠ cfg.stack.config_gen)
      (bootstrap : sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp before = ok true)
      (test : facade.needs_config_sync before.config_gen cfg.stack.config_gen = ok needs)
      (run : (if needs then iface.InterfaceOf.sync_sockets_slow tcp udp cfg before else ok before) = ok after) :
      FirstSocketSync cfg before after

private theorem receiveAndPull_first_sync_to_egress
    {isIp : Bool} {start : State} {tick : time.Instant} {input : Input}
    (run : receiveAndPull driver tcp udp isIp start tick = ok input) :
    FirstSyncToEgress driver tcp udp start.ifaceState tick start.dev start.sockets input := by
  unfold receiveAndPull at run
  obtain ⟨⟨beforeRx, iface0, socket0⟩, firstPull, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨received, ifaceRx, deviceRx, socketRx⟩, receive, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨quiet, ifaceOut, socketOut⟩, pull, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  exact .regular firstPull receive pull

/-- Read the first socket phase and the continuing native path from an
arbitrary actual pre-egress run, including warm polls. -/
theorem pollBeforeEgress_first_socket_phase
    {start : State} {timestamp : time.Instant} {input : Input}
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    ∃ tick timed cfg synced,
      iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (tick, timed) ∧
      (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg ∧
      FirstSocketSync tcp udp cfg (clockedSockets start.sockets timed.stack.last_now) synced ∧
      FirstSyncToEgress driver tcp udp cfg tick start.dev synced input := by
  unfold pollBeforeEgress at run
  obtain ⟨isIp, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨tick, timed, clocked⟩, advance, run⟩ := Library.bind_ok_inv run
  obtain ⟨timeRun, rfl⟩ := advance_clocks_inv advance
  simp only [uncurry_apply_pair] at run
  obtain ⟨cfg, routes, run⟩ := Library.bind_ok_inv run
  rw [StackEffect.config_gen_eq, Std.bind_ok] at run
  by_cases generation : (clockedSockets start.sockets timed.stack.last_now).config_gen = cfg.stack.config_gen
  · rw [generation] at run
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at run
    refine ⟨tick, timed, cfg, _, timeRun, routes, .matched generation, ?_⟩
    exact receiveAndPull_first_sync_to_egress driver tcp udp run
  · rw [bne_iff_ne.mpr generation] at run
    simp only [↓reduceIte] at run
    obtain ⟨bootstrap, has, run⟩ := Library.bind_ok_inv run
    cases bootstrap with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨synced, sync, rest⟩ := Library.bind_ok_inv run
      exact ⟨tick, timed, cfg, synced, timeRun, routes, .regular generation has sync,
        receiveAndPull_first_sync_to_egress driver tcp udp rest⟩
    | true =>
      simp only [↓reduceIte] at run
      unfold acquisitionBeforeEgress at run
      obtain ⟨⟨firstActive, firstSockets⟩, prepare, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨beforeRx, beforeRxIface, beforeRxSockets⟩, firstPull, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨active, waiting⟩, prepareRx, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨acquiring, acquire, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨received, rxIface, rxDev, rxSockets⟩, rx, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨cleared, clear, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨afterRx, finalIface, finalSockets⟩, lastPull, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨isIp', medium, run⟩ := Library.bind_ok_inv run
      obtain rfl := Library.ok_inj run
      unfold iface.InterfaceOf.prepare_sockets_bootstrap at prepare
      rw [StackEffect.config_gen_eq, Std.bind_ok] at prepare
      obtain ⟨test, tested, prepare⟩ := Library.bind_ok_inv prepare
      obtain ⟨synced, sync, refresh⟩ := Library.bind_ok_inv prepare
      exact ⟨tick, timed, cfg, synced, timeRun, routes, .bootstrap generation has tested sync,
        .bootstrap refresh firstPull prepareRx acquire rx clear lastPull medium⟩

#print axioms pollBeforeEgress_first_socket_phase

#print axioms pollBeforeEgress_after_first_sync

/-- Every public pre-egress path records the actual receive and release calls.
The receive bit and device at egress entry are read from that same trace. -/
theorem poll_before_egress_observes_rx {start : State} {input : Input}
    {timestamp : time.Instant} (returned : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    ∃ frames, RxDeviceTrace driver input.now start.dev frames input.state.dev ∧
      input.received = !frames.isEmpty := by
  unfold pollBeforeEgress at returned
  obtain ⟨isIp, _, rest⟩ := Library.bind_ok_inv returned
  obtain ⟨⟨now, state, clocked⟩, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨configured, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨generation, _, rest⟩ := Library.bind_ok_inv rest
  split at rest
  · obtain ⟨bootstrap, _, rest⟩ := Library.bind_ok_inv rest
    cases bootstrap
    · obtain ⟨sockets, _, rest⟩ := Library.bind_ok_inv rest
      exact receive_and_pull_observed driver tcp udp (start := ⟨configured, start.dev, _⟩) rest
    · exact acquisition_observed driver tcp udp (start := ⟨configured, start.dev, clocked⟩) rest
  · exact receive_and_pull_observed driver tcp udp (start := ⟨configured, start.dev, _⟩) rest

#print axioms poll_before_egress_observes_rx

#print axioms public_poll_run_iff

end StackGlue.Poll
