import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollPublicSetsStack
import StackProofs.Effect.Iface.Addresses
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Glue.PollFixedDeviceContext
import StackProofs.Acceptance.PublicCall
import StackProofs.Top.Glue.PollPublicIngressSingleRun
import StackProofs.Top.Glue.PollPublicPollEquations
import StackProofs.Top.Glue.PollPublicStandaloneEgressRun
import StackProofs.Top.Glue.PollPublicTcpLifecycleClosedOps
import StackProofs.Top.Glue.PollEntryAddressedConfig

/-! # Which public calls move the interface's context

The context holds the addresses and routes, as given and as the stack takes them, the device's IP MTU
and the ports. `set_ip_addrs` and `set_routes` write the addresses and routes. `connect` and `draw_port`
move the ports alone. No other public call writes the context, a poll included. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

private theorem prelude_keeps_context {before timed cfg : ifaceOn! lm im} {timestamp eff : time.Instant}
    (advance : iface.InterfaceOf.advance_time lm.mem im.mem before timestamp = ok (eff, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due lm.mem im.mem timed else ok timed) = ok cfg) :
    cfg.cx = before.cx := by
  have kept := advance_time_keeps_context advance
  split at routes
  · exact (routes_due_keeps_context routes).trans kept
  · cases Library.ok_inj routes; exact kept

/-- `poll_egress` keeps the context. -/
theorem public_poll_egress_keeps_context {start out : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (run : iface.egress.InterfaceOf.poll_egress lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) : out.ifaceState.cx = start.ifaceState.cx := by
  obtain ⟨_, _, _, _, _, entry, mid, _, _, native⟩ := (standalone_egress_run_iff driver tcp udp).mp run
  have entered : entry.ifaceState.cx = start.ifaceState.cx := by
    refine Eq.trans ?_ (prelude_keeps_context native.advance native.routes)
    cases native.entered with
    | matched _ pull | regular _ _ _ pull | acquiring _ _ _ _ _ pull _ => exact pull_phase_keeps_context pull
  rw [native.final]
  exact (egress_loop_run_keeps_context native.loop).trans entered

/-- `poll_ingress_single` keeps the context. -/
theorem public_poll_ingress_single_keeps_context {start out : State} {timestamp : time.Instant}
    {answer : iface.PollIngressSingleResult}
    (run : iface.ingress.InterfaceOf.poll_ingress_single lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, out.toTuple)) : out.ifaceState.cx = start.ifaceState.cx := by
  obtain ⟨_, _, _, _, _, ready, _, native⟩ := ingress_single_run_iff.mp run
  have entered : ready.ifaceState.cx = start.ifaceState.cx := by
    refine Eq.trans ?_ (prelude_keeps_context native.advance native.routes)
    cases native.entry with
    | matched _ pull | regular _ _ _ pull | acquiring _ _ _ pull _ => exact pull_phase_keeps_context pull
  refine Eq.trans ?_ entered
  cases native.receive with
  | empty _ => rfl
  | frame _ _ _ _ _ _ pull _ _ => have kept := pull_phase_keeps_context pull; exact kept

/-- What the sockets and IP hear of new addresses leaves the context. -/
theorem tell_ip_addrs_keeps_context {before after : ifaceOn! lm im}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (run : iface.InterfaceOf.tell_ip_addrs lm.mem im.mem tcp udp before ss = ok (after, ss')) :
    after.cx = before.cx := by
  obtain ⟨_, _, -, pull⟩ := tell_ip_addrs_ran run
  exact pull_phase_keeps_context pull

/-- The context after `set_ip_addrs` is the one the interface has when it took or refused the list. -/
theorem set_ip_addrs_context {before after : ifaceOn! lm im} {cidrs : Slice fictionet_core.addresses.Cidr}
    {answer : Bool} {ss told : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (run : iface.InterfaceOf.set_ip_addrs lm.mem im.mem tcp udp before cidrs ss = ok (answer, after, told)) :
    ∃ given, iface.InterfaceOf.give_ip_addrs lm.mem im.mem before cidrs = ok (answer, given) ∧ after.cx = given.cx := by
  obtain ⟨given, gives, ⟨-, rfl, -⟩ | ⟨-, tells⟩⟩ := StackEffect.set_ip_addrs_ran run
  · exact ⟨_, gives, rfl⟩
  · exact ⟨_, gives, tell_ip_addrs_keeps_context tells⟩

/-- **The context over one public call.** `set_ip_addrs` and `set_routes` aside, a call moves the ports at most, and
only `connect` moves those. -/
theorem PublicCall.context_kept {p : PublicProfile} {before after : p.State} (call : PublicCall p before after) :
    match call with
    | .setIpAddrs .. | .setRoutes .. => True
    | .connect .. => after.ifaceState.cx = { before.ifaceState.cx with ports := after.ifaceState.cx.ports }
    | _ => after.ifaceState.cx = before.ifaceState.cx := by
  have sets := call.sets_stack
  cases call with
  | setIpAddrs | setRoutes => trivial
  | poll _ _ _ ran => exact public_poll_keeps_context ran
  | pollIngressSingle _ _ _ ran => exact public_poll_ingress_single_keeps_context ran
  | pollEgress _ _ _ ran => exact public_poll_egress_keeps_context ran
  | pollAt _ _ _ ran => exact congrArg (·.cx) (StackEffect.poll_at_keeps_iface ran)
  | pollDelay _ _ _ ran => exact congrArg (·.cx) (StackEffect.poll_delay_keeps_iface ran)
  | connect _ _ _ _ _ _ _ ran =>
    exact congrArg (·.cx) (StackEffect.tcpSockets_connect_frame (StackEffect.tcp_view_connect p.tcp ▸ ran))
  | applyRoutes _ _ waits ran => exact routes_due_keeps_context (StackEffect.apply_routes_ran waits ran).1
  | setAnyIp _ _ _ ran => exact congrArg (·.cx) (StackEffect.set_any_ip_ran ran).2.1
  | joinGroup4 | joinGroup6 | leaveGroup4 | leaveGroup6 | setReceiveLimit | setReassemblyTimeout | setHardwareAddr |
    learnNeighbour4 => exact congrArg (·.cx) sets
  | _ => rfl

#print axioms PublicCall.context_kept

end StackGlue.Poll
