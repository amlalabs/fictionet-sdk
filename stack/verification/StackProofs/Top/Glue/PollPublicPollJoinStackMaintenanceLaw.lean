import StackProofs.Top.Glue.PollPublicPollJoinStackMaintenance
import StackProofs.Top.Glue.PollPublicPollJoinRoutesLaw
import StackProofs.Top.Glue.PollPublicPollJoinSocketsSlowSync
import StackProofs.Top.Glue.PollPublicUdpCheckedBindSync
import StackProofs.Top.Glue.PollPublicPollEquations

/-! # A public `poll_maintenance`

The clock step (the interface's and the TCP table's), the configuration owed, the pull, and the
sync of the sockets, each at the state the one before it returned. A failed lookup the pull meets goes to no transport. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `sync_sockets` is quiet: one slow sync, or nothing when the sockets have the stack's configuration. -/
theorem public_sync_quiet {p : PublicProfile} {before : p.State} {next : p.Sockets}
    (run : iface.InterfaceOf.sync_sockets p.tcp p.udp before.ifaceState before.sockets = ok next) :
    PublicQuietStep p PublicBookStill before (before.withSockets next) := by
  obtain ⟨needs, _, sync⟩ := public_sync_sockets_of_run run
  cases needs with
  | false =>
    obtain rfl := Library.ok_inj sync
    exact fun m at_ => .still at_ ⟨rfl, rfl, rfl⟩
  | true =>
    exact fun m at_ => (public_slow_sync_law p sync m at_).weaken (fun _ h => h) fun _ _ _ h => h.2.1

theorem public_maintenance_law (p : PublicProfile) : PublicMaintenanceLaw p := by
  intro before timestamp next nextSockets run
  rw [poll_maintenance_eq] at run
  obtain ⟨⟨_, timed⟩, advance, run⟩ := Library.bind_ok_inv run
  obtain ⟨configured, routes, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, stack, _⟩, pull, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, told, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  refine PublicQuietStep.atEnd <| PublicQuietStep.then .trans (PublicQuietStep.sent (public_clock_law p advance))
    (.then .trans (b := ((before.withIface timed).withSockets (clockedSockets before.sockets timed.stack.last_now)).withIface configured) ?_
      (.then .trans (public_maintenance_pull_ran (before := ((before.withIface timed).withSockets (clockedSockets before.sockets timed.stack.last_now)).withIface configured) pull)
        (.sent (public_sync_quiet (before := (((before.withIface timed).withSockets (clockedSockets before.sockets timed.stack.last_now)).withIface configured).withStack stack) told))))
  split at routes
  · rename_i pending
    exact public_routes_law p (before := (before.withIface timed).withSockets (clockedSockets before.sockets timed.stack.last_now)) pending routes
  · cases Library.ok_inj routes
    exact fun m at_ => .still at_ ⟨rfl, rfl⟩

#print axioms public_maintenance_law

end StackGlue.Poll
