import StackProofs.Top.Glue.PollNetTraceSettingsCopied
import StackProofs.Top.Glue.PollPublicPollJoinCalls
import StackProofs.Top.Glue.PollPublicPollJoinLaws
import StackProofs.Top.Glue.PollPublicUdpCheckedBindSync
import StackProofs.Top.Glue.PollNetTraceSaw

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `syncSockets` made a step `SettingOf` names: nothing when the sockets hold the stack's generation, else the
run of one slow sync. -/
theorem PublicCall.syncSockets_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) {next : p.Sockets}
    (ran : iface.InterfaceOf.sync_sockets p.tcp p.udp before.ifaceState before.sockets = ok next) :
    (PublicCall.syncSockets (p := p) (before := before) next ran : PublicCall p before
      (before.withSockets next)).StepsSaw model := by
  obtain ⟨needs, test, sync⟩ := public_sync_sockets_of_run ran
  cases needs with
  | false =>
    obtain rfl := Library.ok_inj sync
    exact .setting (.quiet _ rfl rfl) reached (Or.inl ⟨test, rfl, rfl⟩)
  | true =>
    obtain ⟨after, seen, valid, there, _, _, _, _, alone, shown, silent⟩ := PublicPollMade.shows_all
      (call := .syncSockets next ran) reached (((PublicPollRan.madeNone reached
        ((public_poll_step_laws p |>.slowSync sync model reached).weaken (fun _ h => h)
          fun _ _ _ h => ⟨h.2.2, h.2.1⟩)).weaken (fun _ h => h.1) fun _ _ _ h => h).map fun _ h => h)
    exact .setting valid there (Or.inr ⟨test, .of_logged valid.follows alone shown silent⟩)

#print axioms PublicCall.syncSockets_steps

end StackGlue.Poll
