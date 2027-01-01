import StackProofs.Top.Glue.PollEntryAddressedConfig
import StackProofs.Top.Glue.ClockedSockets
import StackProofs.Top.Glue.PollInterfaceApart

/-! The native poll retains the interface context initialized by construction. -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : fictionet_core.Time}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput lm im D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

theorem pull_phase_keeps_context {before after : ifaceOn! lm im}
    {sockets written : Sockets} {empty : Bool}
    (run : iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp before sockets = ok (empty, after, written)) :
    after.cx = before.cx :=
  congrArg (·.1) (pull_phase_keeps_apart run)

/-- Before the egress loop a poll applies the settings asked for: none is left to apply, and what was asked for is
kept. -/
theorem poll_before_egress_settles {start : State} {timestamp : fictionet_core.Time} {input : Input}
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    input.state.ifaceState.cx = start.ifaceState.cx ∧ input.state.ifaceState.changed = false := by
  have receivePull : ∀ {isIp : Bool} {ready : State} {tick : fictionet_core.Time},
      (do
        let (_, state, sockets) ← iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp ready.ifaceState ready.sockets
        let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames isIp false
          lm.mem im.mem driver tcp udp state tick ready.dev sockets
        let (udpEmpty, state, sockets) ← iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp state sockets
        ok (PollEgressInput.mk ⟨state, dev, sockets⟩ tick isIp received udpEmpty)) = ok input →
      apart input.state.ifaceState = apart ready.ifaceState := by
    intro _ _ _ run
    obtain ⟨⟨_, _, _⟩, pull0, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨_, _, _, _⟩, receive, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨_, _, _⟩, pull, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact (pull_phase_keeps_apart pull).trans ((receive_frames_keeps_apart receive).trans (pull_phase_keeps_apart pull0))
  unfold pollBeforeEgress at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, timed, _⟩, clock, run⟩ := Library.bind_ok_inv run
  have advance := (advance_clocks_inv clock).1
  obtain ⟨configured, routes, run⟩ := Library.bind_ok_inv run
  have timeContext := advance_time_keeps_context advance
  have settled : configured.cx = start.ifaceState.cx ∧ configured.changed = false := by
    refine ⟨?_, due_routes_settle routes⟩
    split at routes
    · exact (routes_due_keeps_context routes).trans timeContext
    · cases Library.ok_inj routes
      exact timeContext
  suffices entered : apart input.state.ifaceState = apart configured from
    ⟨(congrArg (·.1) entered).trans settled.1, (congrArg (·.2.1) entered).trans settled.2⟩
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨bootstrap, _, run⟩ := Library.bind_ok_inv run
    cases bootstrap with
    | false =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      exact receivePull run
    | true =>
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨_, _, _⟩, prePull, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _, _, _⟩, receive, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _, _⟩, postPull, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      have pulled := pull_phase_keeps_apart prePull
      exact (pull_phase_keeps_apart postPull).trans ((receive_frames_keeps_apart receive).trans pulled)
  · exact receivePull run

#print axioms poll_before_egress_settles

/-- The egress loop continues to use the context it started with. -/
theorem egress_loop_run_keeps_context {before after : State} {isIp udpEmpty prior changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty before after prior changed) :
    after.ifaceState.cx = before.ifaceState.cx :=
  congrArg (·.1) (egress_loop_run_keeps_apart run)

/-- A poll leaves no setting to apply, and keeps what was asked for. -/
theorem public_poll_settles {before after : State} {timestamp : fictionet_core.Time} {answer : iface.PollResult}
    (run : iface.InterfaceOf.poll lm.mem im.mem driver tcp udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)) :
    after.ifaceState.cx = before.ifaceState.cx ∧ after.ifaceState.changed = false := by
  obtain ⟨input, mid, _, _, entered, loop, _, _, final, _⟩ :=
    (public_poll_run_iff driver tcp udp before after timestamp answer).mp run
  have settled := poll_before_egress_settles entered
  have looped := egress_loop_run_keeps_apart loop
  rw [← final]
  exact ⟨(congrArg (·.1) looped).trans settled.1, (congrArg (·.2.1) looped).trans settled.2⟩

/-- A complete native poll continues to use the context from its input. -/
theorem public_poll_keeps_context {before after : State} {timestamp : fictionet_core.Time} {answer : iface.PollResult}
    (run : iface.InterfaceOf.poll lm.mem im.mem driver tcp udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)) :
    after.ifaceState.cx = before.ifaceState.cx :=
  (public_poll_settles run).1

#print axioms public_poll_settles

end StackGlue.Poll
