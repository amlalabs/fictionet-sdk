import StackProofs.Top.Glue.PollConfigureGivenLog
import StackProofs.Top.Glue.PollNativeUnifiedIpConfigure
import StackProofs.Top.Glue.PollPublicClockContextObservationsInstalled
import StackProofs.Top.Glue.PollReachedTables

/-! # The configuration a poll owes is accepted

`PublicPollQuiet.commitOfRoutes` says that a commit of a poll is that of `routes_due` at a reached state. At such a
state the configuration is not refused, so the reads answer the new addressing and IP holds it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

theorem PublicReached.routes_due_installed {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) {configured : p.Iface}
    (due : iface.InterfaceOf.routes_due state.ifaceState = ok configured) :
    PublicAddressingInstalled state.ifaceState configured state.ifaceState.cx.addressing := by
  obtain ⟨_, run⟩ := native_interface_routes_due_of_run due
  obtain ⟨rfl, -⟩ := reached.lower.held.routes_due reached.lower.tablesReady run
  have ⟨bounds, _, owed⟩ := ipNativeUnifiedRel_commitReadback reached.lower.lower.ip
  exact public_configure_accepted bounds owed run.accepted_configure

#print axioms PublicReached.routes_due_installed

end StackGlue.Poll
