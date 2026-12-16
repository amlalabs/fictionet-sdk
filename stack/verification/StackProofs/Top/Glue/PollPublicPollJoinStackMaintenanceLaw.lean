import StackProofs.Top.Glue.PollPublicPollJoinStackMaintenance
import StackProofs.Top.Glue.PollPublicPollJoinRoutesLaw

/-! # A public `poll_maintenance`

The clock step, the configuration owed, and the pull, each at the state the one before it
returned. A failed lookup the pull meets goes to no transport. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

private theorem quiet_then {p : PublicProfile} {a b c : p.State} (first : PublicQuietStep p a b)
    (next : PublicQuietStep p b c) : PublicQuietStep p a c := fun m at_ =>
  (first m at_).then (fun m' there _ => next m' there) fun _ _ ⟨x, d⟩ ⟨y, e⟩ => ⟨by rw [x, y]; rfl, e.trans d⟩

theorem public_maintenance_law (p : PublicProfile) : PublicMaintenanceLaw p := by
  intro before timestamp next run
  unfold iface.InterfaceOf.poll_maintenance at run
  obtain ⟨⟨_, timed⟩, advance, run⟩ := Library.bind_ok_inv run
  obtain ⟨configured, routes, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, stack, _⟩, pull, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  refine quiet_then (public_clock_law p advance) (quiet_then (b := before.withIface configured) ?_
    (public_maintenance_pull_ran (before := before.withIface configured) pull))
  split at routes
  · rename_i pending
    exact public_routes_law p (before := before.withIface timed) pending routes
  · cases Library.ok_inj routes
    exact fun m at_ => .still at_ trivial

#print axioms public_maintenance_law

end StackGlue.Poll
