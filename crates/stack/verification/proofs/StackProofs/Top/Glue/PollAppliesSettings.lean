import StackProofs.Top.Glue.PollDeferredRouteConfig
import StackProofs.Top.Glue.PollPublicIngressSingleRun
import StackProofs.Top.Glue.PollPublicStandaloneEgressRun

/-! # After a poll no setting waits

`changed` says that `set_routes` gave settings that no poll has applied yet. Every poll applies them first. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

private theorem begun_applied {timed cfg : ifaceOn! lm im}
    (routes : (if timed.changed then iface.InterfaceOf.routes_due lm.mem im.mem timed else ok timed) = ok cfg) : cfg.changed = false := by
  cases waits : timed.changed with
  | false => rw [waits] at routes; cases Library.ok_inj routes; exact waits
  | true =>
    rw [waits, ite_eq_left rfl, StackEffect.routes_due_eq] at routes
    obtain ⟨_, _, routes⟩ := Library.bind_ok_inv routes
    cases Library.ok_inj routes
    rfl

theorem public_poll_egress_applies {start out : State} {timestamp : fictionet_core.Time} {answer : iface.PollResult}
    (run : iface.egress.InterfaceOf.poll_egress lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) : out.ifaceState.changed = false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, native⟩ := (standalone_egress_run_iff driver tcp udp).mp run
  rw [native.final]
  refine (egress_loop_keeps_installed_routes native.loop).2.2.trans (Eq.trans ?_ (begun_applied native.routes))
  cases native.entered with
  | matched _ pull | regular _ _ _ pull | acquiring _ _ _ _ _ pull _ => exact (pull_phase_keeps_installed_routes tcp udp pull).2.2

theorem public_poll_ingress_single_applies {start out : State} {timestamp : fictionet_core.Time} {answer : iface.PollIngressSingleResult}
    (run : iface.ingress.InterfaceOf.poll_ingress_single lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev start.sockets =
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

#print axioms public_poll_egress_applies
#print axioms public_poll_ingress_single_applies

end StackGlue.Poll
