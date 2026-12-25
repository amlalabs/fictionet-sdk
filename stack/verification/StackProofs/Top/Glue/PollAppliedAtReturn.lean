import StackProofs.Top.Glue.PollNetTraceUdpCalls
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicRouteLifecyclePollRoutes
import StackProofs.Top.Glue.PollPublicStandaloneEgressRun
import StackProofs.Top.Glue.PollPublicIngressSingleRun
import StackProofs.Top.Glue.PollPublicMaintenanceFields
import StackProofs.Top.Glue.PollNativePublicConfigure

/-! # The addressing applied when a public poll returns -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

private theorem routes_clear {R MB : Usize} {timed configured : iface.InterfaceOf R MB}
    (run : (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok configured) :
    configured.changed = false := by
  cases pending : timed.changed with
  | false =>
    simp only [pending, Bool.false_eq_true, ↓reduceIte] at run
    obtain rfl := Library.ok_inj run
    exact pending
  | true =>
    simp only [pending, ↓reduceIte] at run
    obtain ⟨accepted, actual⟩ := native_interface_routes_due_of_run run
    have cleared := congrArg (·.changed) actual.returned
    cases accepted <;> exact cleared

/-- Each public poll clears the pending addressing flag before its transport or maintenance work.
The remaining native steps leave it cleared. -/
theorem PublicCall.poll_clears_routes {before after : p.State} (call : PublicCall p before after)
    (polls : call.isPoll = true) : after.ifaceState.changed = false := by
  cases call with
  | poll timestamp answer next ran =>
    obtain ⟨input, mid, _, _, prepared, egress, _, _, returned, _⟩ :=
      (public_poll_run_iff p.driver p.tcp p.udp _ _ _ _).mp ran
    rw [← returned]
    refine (egress_loop_keeps_installed_routes egress).2.2.trans ?_
    obtain ⟨_, _, _, _, _, routes, _, rest⟩ :=
      pollBeforeEgress_first_socket_phase p.driver p.tcp p.udp prepared
    have cleared := routes_clear routes
    cases rest with
    | regular firstPull rx pull =>
      exact (pull_phase_keeps_installed_routes p.tcp p.udp pull).2.2.trans
        ((receive_frames_keeps_installed_routes _ _ p.driver p.tcp p.udp rx).2.2.trans
          ((pull_phase_keeps_installed_routes p.tcp p.udp firstPull).2.2.trans cleared))
    | bootstrap _ firstPull _ _ rx _ lastPull _ =>
      exact (pull_phase_keeps_installed_routes p.tcp p.udp lastPull).2.2.trans
        ((receive_frames_keeps_installed_routes _ _ p.driver p.tcp p.udp rx).2.2.trans
          ((pull_phase_keeps_installed_routes p.tcp p.udp firstPull).2.2.trans cleared))
  | pollEgress _ _ _ ran =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, routes, entry, _, _, loop, _, _, returned⟩ :=
      (standalone_egress_run_iff p.driver p.tcp p.udp).mp ran
    rw [returned]
    refine (egress_loop_keeps_installed_routes loop).2.2.trans ?_
    have cleared := routes_clear routes
    cases entry with
    | matched _ pull | regular _ _ _ pull | acquiring _ _ _ _ _ pull _ =>
      exact (pull_phase_keeps_installed_routes p.tcp p.udp pull).2.2.trans cleared
  | pollIngressSingle _ _ _ ran =>
    obtain ⟨_, _, _, _, _, ready, _, native⟩ := ingress_single_run_iff.mp ran
    have cleared := routes_clear native.routes
    have readyCleared : ready.ifaceState.changed = false := by
      cases native.entry with
      | matched _ pull | regular _ _ _ pull | acquiring _ _ _ pull _ =>
        exact (pull_phase_keeps_installed_routes p.tcp p.udp pull).2.2.trans cleared
    cases native.receive with
    | empty _ => exact readyCleared
    | frame _ _ _ _ _ _ pull _ _ =>
      exact (pull_phase_keeps_installed_routes p.tcp p.udp pull).2.2.trans readyCleared
  | pollMaintenance _ _ _ ran =>
    obtain ⟨_, _, _, _, _, -, routes, -, pull⟩ := poll_maintenance_ran ran
    exact (pull_phase_keeps_installed_routes p.tcp p.udp pull).2.2.trans (routes_clear routes)
  | _ => cases polls

/-- The returned interface and its installed routes read the same addressing. -/
theorem PublicCall.poll_installed_addressing {before after : p.State} {m : PublicModel p}
    (call : PublicCall p before after) (polls : call.isPoll = true) (reached : PublicReached p after m) :
    after.ifaceState.cx.addressing = m.applied ∧ InstalledContextRoutes after.ifaceState := by
  have shown := reached.lower.held.addressing_of_clear (call.poll_clears_routes polls)
  refine ⟨shown, ?_⟩
  have installed := reached.lower.installed
  rw [← shown] at installed
  exact installed

end StackGlue.Poll
