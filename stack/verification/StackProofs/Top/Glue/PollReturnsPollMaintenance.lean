import StackProofs.Top.Glue.PollReturnsAsk
import StackProofs.Top.Glue.PollReturnsLive

/-! # `poll_maintenance` returns

It sets the clock, configures the stack when the interface owes that, gives the sockets the
configuration (`AddressesSet`), and lets each layer take what the one below owes it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p}

theorem PublicReached.pollMaintenance_returns (reached : PublicReached p before m) (routes : RoutesReturn p)
    (set : AddressesSet p) (timestamp : time.Instant) : (PublicAsk.pollMaintenance timestamp : PublicAsk p).Returns before := by
  obtain ⟨eff, timed, ready, _, clock, configured, there, _⟩ := reached.poll_enters routes timestamp
  obtain ⟨synced, told⟩ := there.pollTables.sync_sockets set ready
  obtain ⟨_, test, sync⟩ := public_sync_sockets_of_run told
  obtain ⟨_, _, _, _, seen, _⟩ := public_sync_ran (public_poll_step_laws p)
    (state := (before.withIface ready).withSockets _) test sync there
  obtain ⟨_, next, sockets, pull⟩ := seen.there.pull_phase_returns (failed_lookup_returns p) (reports_pull_returns p) set
  refine ⟨next, sockets, ?_⟩
  rw [poll_maintenance_eq]
  simp only [clock, configured, Std.bind_ok, uncurry_apply_pair]
  erw [told, Std.bind_ok, pull, Std.bind_ok]
  rfl

#print axioms PublicReached.pollMaintenance_returns

end StackGlue.Poll
