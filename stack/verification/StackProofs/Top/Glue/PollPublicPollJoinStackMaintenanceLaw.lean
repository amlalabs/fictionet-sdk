import StackProofs.Top.Glue.PollPublicPollJoinStackMaintenance
import StackProofs.Top.Glue.PollPublicPollJoinRoutesLaw
import StackProofs.Top.Glue.PollPublicPollEquations

/-! # A public `poll_maintenance`

The clock step (the interface's and the TCP table's), the configuration owed, and the pull,
each at the state the one before it returned. A failed lookup the pull meets goes to no transport. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

theorem public_maintenance_law (p : PublicProfile) : PublicMaintenanceLaw p := by
  intro before timestamp next nextSockets run
  rw [poll_maintenance_eq] at run
  obtain ⟨⟨_, timed⟩, advance, run⟩ := Library.bind_ok_inv run
  obtain ⟨configured, routes, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, stack, _⟩, pull, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  refine PublicQuietStep.atEnd <| PublicQuietStep.then .trans (PublicQuietStep.sent (public_clock_law p advance))
    (.then .trans (b := ((before.withIface timed).withSockets (clockedSockets before.sockets timed.stack.last_now)).withIface configured) ?_
      (public_maintenance_pull_ran (before := ((before.withIface timed).withSockets (clockedSockets before.sockets timed.stack.last_now)).withIface configured) pull))
  split at routes
  · rename_i pending
    exact public_routes_law p (before := (before.withIface timed).withSockets (clockedSockets before.sockets timed.stack.last_now)) pending routes
  · cases Library.ok_inj routes
    exact fun m at_ => .still at_ ⟨rfl, rfl⟩

#print axioms public_maintenance_law

end StackGlue.Poll
