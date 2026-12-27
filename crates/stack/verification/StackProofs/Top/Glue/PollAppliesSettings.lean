import StackProofs.Top.Glue.PollDeferredRouteConfig
import StackProofs.Top.Glue.PollPublicIngressSingleRun
import StackProofs.Top.Glue.PollPublicMaintenanceFields
import StackProofs.Top.Glue.PollPublicStandaloneEgressRun

/-! # After a poll no setting waits

`changed` says that `set_routes` gave settings that no poll has applied yet. Every poll applies them first. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

private theorem begun_applied {timed cfg : iface.InterfaceOf R MB}
    (routes : (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg) : cfg.changed = false := by
  cases waits : timed.changed with
  | false => rw [waits] at routes; cases Library.ok_inj routes; exact waits
  | true =>
    rw [waits] at routes
    obtain ⟨_, _, routes⟩ := Library.bind_ok_inv routes
    cases Library.ok_inj routes
    rfl

theorem public_poll_egress_applies {start out : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (run : iface.egress.InterfaceOf.poll_egress driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) : out.ifaceState.changed = false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, native⟩ := (standalone_egress_run_iff driver tcp udp).mp run
  rw [native.final]
  refine (egress_loop_keeps_installed_routes native.loop).2.2.trans (Eq.trans ?_ (begun_applied native.routes))
  cases native.entered with
  | matched _ pull | regular _ _ _ pull | acquiring _ _ _ _ _ pull _ => exact (pull_phase_keeps_installed_routes tcp udp pull).2.2

theorem public_poll_ingress_single_applies {start out : State} {timestamp : time.Instant} {answer : iface.PollIngressSingleResult}
    (run : iface.ingress.InterfaceOf.poll_ingress_single driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) : out.ifaceState.changed = false := by
  obtain ⟨_, _, _, _, _, ready, _, native⟩ := ingress_single_run_iff.mp run
  have entered : ready.ifaceState.changed = false := by
    refine Eq.trans ?_ (begun_applied native.routes)
    cases native.entry with
    | matched _ pull | regular _ _ _ pull | acquiring _ _ _ pull _ => exact (pull_phase_keeps_installed_routes tcp udp pull).2.2
  refine Eq.trans ?_ entered
  cases native.receive with
  | empty _ => rfl
  | frame _ _ _ _ _ _ pull _ _ => have kept := (pull_phase_keeps_installed_routes tcp udp pull).2.2; exact kept

theorem public_poll_maintenance_applies {before after : iface.InterfaceOf R MB} {timestamp : time.Instant}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (run : iface.InterfaceOf.poll_maintenance tcp udp before timestamp ss = ok (after, ss')) : after.changed = false := by
  obtain ⟨_, _, _, _, _, -, routes, -, pull⟩ := poll_maintenance_ran run
  exact (pull_phase_keeps_installed_routes tcp udp pull).2.2.trans (begun_applied routes)

#print axioms public_poll_egress_applies
#print axioms public_poll_ingress_single_applies
#print axioms public_poll_maintenance_applies

end StackGlue.Poll
