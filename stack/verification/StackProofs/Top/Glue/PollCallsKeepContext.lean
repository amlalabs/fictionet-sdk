import StackProofs.Top.Glue.PollFixedDeviceContext
import StackProofs.Top.Glue.PollPublicStandaloneEgressRun
import StackProofs.Top.Glue.PollPublicIngressSingleRun

/-! The other polls retain the interface context too: `poll_egress`, `poll_ingress_single` and
`poll_maintenance`. The context holds the addresses and the routes the program gave. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The clock advance and the routes that came due keep the context. -/
private theorem timed_routes_keep_context {before timed cfg : iface.InterfaceOf R MB} {timestamp eff : time.Instant}
    (advance : iface.InterfaceOf.advance_time before timestamp = ok (eff, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg) :
    cfg.cx = before.cx := by
  have timeContext := advance_time_keeps_context advance
  split at routes
  · exact (routes_due_keeps_context routes).trans timeContext
  · cases Library.ok_inj routes
    exact timeContext

/-- A complete native `poll_egress` continues to use the context from its input. -/
theorem poll_egress_keeps_context {before after : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (run : iface.egress.InterfaceOf.poll_egress driver tcp udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)) :
    after.ifaceState.cx = before.ifaceState.cx := by
  obtain ⟨eff, timed, cfg, synced, isIp, ⟨ei, ed, es⟩, mid, changed, swept, ran⟩ :=
    (standalone_egress_run_iff driver tcp udp).mp run
  have context := timed_routes_keep_context ran.advance ran.routes
  have entry : StandaloneEgressEntry tcp udp cfg _ synced ei es := ran.entered
  have entered : ei.cx = cfg.cx := by
    cases entry with
    | matched _ pull => exact pull_phase_keeps_context pull
    | regular _ _ _ pull => exact pull_phase_keeps_context pull
    | acquiring _ _ _ _ _ pull _ => exact pull_phase_keeps_context pull
  have looped := egress_loop_run_keeps_context ran.loop
  rw [ran.final]
  exact looped.trans (entered.trans context)

/-- A complete native `poll_ingress_single` continues to use the context from its input. -/
theorem poll_ingress_single_keeps_context {before after : State} {timestamp : time.Instant}
    {answer : iface.PollIngressSingleResult}
    (run : iface.ingress.InterfaceOf.poll_ingress_single driver tcp udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) :
    after.ifaceState.cx = before.ifaceState.cx := by
  obtain ⟨eff, timed, cfg, acquiring, active, ⟨ri, rd, rs⟩, frame, ran⟩ := ingress_single_run_iff.mp run
  have context := timed_routes_keep_context ran.advance ran.routes
  have entry : IngressSingleEntry tcp udp cfg _ acquiring active ri rs := ran.entry
  have entered : ri.cx = cfg.cx := by
    cases entry with
    | matched _ pull => exact pull_phase_keeps_context pull
    | regular _ _ _ pull => exact pull_phase_keeps_context pull
    | acquiring _ _ _ pull _ => exact pull_phase_keeps_context pull
  have receive : IngressSingleReceive driver tcp udp acquiring active eff ⟨ri, rd, rs⟩ frame answer after := ran.receive
  have received : after.ifaceState.cx = ri.cx := by
    cases receive with
    | empty _ => rfl
    | frame _ _ _ _ _ _ pull _ _ =>
      have kept := pull_phase_keeps_context pull
      exact kept
  exact received.trans (entered.trans context)

/-- A complete native `poll_maintenance` continues to use the context from its input. -/
theorem poll_maintenance_keeps_context {before after : iface.InterfaceOf R MB} {timestamp : time.Instant}
    {set set' : Sockets}
    (run : iface.InterfaceOf.poll_maintenance tcp udp before timestamp set = ok (after, set')) :
    after.cx = before.cx := by
  rw [poll_maintenance_eq] at run
  obtain ⟨⟨_, timed⟩, advance, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨cfg, routes, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, stack, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases Library.ok_inj run
  have kept := timed_routes_keep_context advance routes
  exact kept

#print axioms poll_egress_keeps_context
#print axioms poll_ingress_single_keeps_context
#print axioms poll_maintenance_keeps_context

end StackGlue.Poll
