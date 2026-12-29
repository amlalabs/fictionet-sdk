import StackProofs.Top.Glue.PollNetTraceSettingsCopied
import StackProofs.Top.Glue.PollPublicPollJoinCalls
import StackProofs.Top.Glue.PollPublicPollJoinLaws
import StackProofs.Top.Glue.PollPublicUdpCheckedBindSync
import StackProofs.Top.Glue.PollNetTraceSaw

/-! # `sync_sockets` moves a reached state to a reached state, by the step `SocketsTold` names -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- Nothing when the sockets hold the stack's generation, else the run of one slow sync. -/
theorem PublicReached.sockets_told {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) {next : p.Sockets}
    (ran : iface.InterfaceOf.sync_sockets p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets = ok next) :
    ∃ after seen, SocketsTold before.ifaceState.stack before model after seen ∧
      PublicStepValid p before (· = []) (· = []) model after seen ∧ PublicReached p (before.withSockets next) after := by
  obtain ⟨needs, test, sync⟩ := public_sync_sockets_of_run ran
  cases needs with
  | false =>
    obtain rfl := Library.ok_inj sync
    exact ⟨model, [], .inl ⟨test, rfl, rfl⟩, .nothing rfl rfl, reached⟩
  | true =>
    obtain ⟨after, seen, valid, there, _, _, _, _, alone, shown, silent⟩ := PublicPollMade.shows_all
      (device := (· = [])) (steps := (· = [])) reached ((PublicPollRan.madeNone reached
        ((public_poll_step_laws p |>.slowSync sync model reached).weaken (fun _ h => h)
          fun _ _ _ h => ⟨h.2.2, h.2.1⟩)).weaken (fun _ h => h.1) fun _ _ _ h => h)
    exact ⟨after, seen, .inr ⟨test, .of_logged valid.follows alone shown silent⟩, valid, there⟩

#print axioms PublicReached.sockets_told

end StackGlue.Poll
