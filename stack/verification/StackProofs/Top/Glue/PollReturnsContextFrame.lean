import StackProofs.Top.Glue.PollFixedDeviceContext
import StackProofs.Top.Glue.PollPublicIngressSingleRun
import StackProofs.Top.Glue.PollPublicMaintenanceFields
import StackProofs.Top.Glue.PollPublicReachedSettingsIpPolls

/-! # The polls beside `poll` keep the interface's context -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type} {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

private theorem any_ip : IpQuietKeeper (R := R) (MB := MB) fun _ => True := by
  constructor <;> intros <;> exact fun _ => trivial

/-- The clock and the route changes a poll begins with. -/
private theorem begun_keeps_context {before timed after : iface.InterfaceOf R MB} {timestamp effective : time.Instant}
    (advance : iface.InterfaceOf.advance_time before timestamp = ok (effective, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok after) :
    after.cx = before.cx := by
  refine Eq.trans ?_ (advance_time_keeps_context advance)
  split at routes
  · exact routes_due_keeps_context routes
  · rw [Library.ok_inj routes]

theorem poll_egress_keeps_context {before after : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (run : iface.egress.InterfaceOf.poll_egress driver tcp udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)) : after.ifaceState.cx = before.ifaceState.cx := by
  obtain ⟨_, _, _, _, _, _, _, _, _, advance, routes, entered, _, _, loop, _, _, final⟩ :=
    (standalone_egress_run_iff driver tcp udp).1 run
  rw [final]
  refine (egress_loop_keeps_ip_property any_ip (fun _ _ _ _ _ _ _ => trivial) loop).2.1.trans (Eq.trans ?_ (begun_keeps_context advance routes))
  cases entered with
  | matched _ pull => exact (pull_phase_keeps_ip_property any_ip tcp udp pull).2.1
  | regular _ _ _ pull => exact (pull_phase_keeps_ip_property any_ip tcp udp pull).2.1
  | acquiring _ _ _ _ _ pull _ => exact (pull_phase_keeps_ip_property any_ip tcp udp pull).2.1

theorem poll_ingress_single_keeps_context {before after : State} {timestamp : time.Instant}
    {answer : iface.PollIngressSingleResult}
    (run : iface.ingress.InterfaceOf.poll_ingress_single driver tcp udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) : after.ifaceState.cx = before.ifaceState.cx := by
  obtain ⟨_, _, _, _, _, asked, _, advance, routes, entry, _, receive⟩ := ingress_single_run_iff.1 run
  have first : asked.ifaceState.cx = before.ifaceState.cx := by
    refine Eq.trans ?_ (begun_keeps_context advance routes)
    cases entry with
    | matched _ pull => exact (pull_phase_keeps_ip_property any_ip tcp udp pull).2.1
    | regular _ _ _ pull => exact (pull_phase_keeps_ip_property any_ip tcp udp pull).2.1
    | acquiring _ _ _ pull _ => exact (pull_phase_keeps_ip_property any_ip tcp udp pull).2.1
  cases receive with
  | empty _ => exact first
  | frame _ _ _ _ _ _ pull _ _ => exact (pull_phase_keeps_ip_property any_ip tcp udp pull).2.1.trans first

theorem poll_maintenance_keeps_context {before after : iface.InterfaceOf R MB} {timestamp : time.Instant}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (run : iface.InterfaceOf.poll_maintenance tcp udp before timestamp set = ok (after, set')) :
    after.cx = before.cx := by
  obtain ⟨_, _, _, _, _, stages, _⟩ := public_maintenance_iff.1 run
  exact stages.fields.2.1

#print axioms poll_egress_keeps_context
#print axioms poll_ingress_single_keeps_context
#print axioms poll_maintenance_keeps_context

end StackGlue.Poll
