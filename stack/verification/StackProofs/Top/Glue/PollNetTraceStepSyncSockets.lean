import StackProofs.Top.Glue.PollPublicPollJoinCalls
import StackProofs.Top.Glue.PollPublicPollJoinLaws
import StackProofs.Top.Glue.PollPublicUdpCheckedBindSync

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

open PublicObservation in
/-- `syncSockets` shows nothing and changes nothing when the sockets hold the stack's generation. When
they do not, Link and IP show nothing, TCP passes nothing, and UDP shows the run of one slow sync. -/
theorem PublicCall.syncSockets_shows {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) {next : p.Sockets}
    (ran : iface.InterfaceOf.sync_sockets p.tcp p.udp before.ifaceState before.sockets = ok next) :
    let call : PublicCall p before (before.withSockets next) := .syncSockets next ran
    let needs := facade.needs_config_sync before.sockets.config_gen before.ifaceState.stack.config_gen
    (needs = ok false ∧ before.withSockets next = before ∧ call.Valid p model model [] ∧
      PublicReached p (before.withSockets next) model) ∨
    (needs = ok true ∧ ∃ after seen, call.Valid p model after seen ∧ linkSteps seen = [] ∧ ipSteps seen = [] ∧
      tcps seen = [] ∧ SlowSyncRun before.ifaceState.stack before.sockets.udp.udp.size4_max before.sockets.udp.udp.size6_max
        (udpSteps seen) ∧ PublicReached p (before.withSockets next) after) := by
  obtain ⟨needs, test, sync⟩ := public_sync_sockets_of_run ran
  cases needs with
  | false =>
    obtain rfl := Library.ok_inj sync
    exact .inl ⟨test, rfl, .quiet _ rfl rfl, reached⟩
  | true =>
    obtain ⟨after, seen, valid, there, _, alone, shown⟩ := PublicPollMade.shows
      (call := .syncSockets next ran) reached (((PublicPollRan.madeNone reached
        ((public_poll_step_laws p |>.slowSync sync model reached).weaken (fun _ h => h)
          fun _ _ _ h => ⟨h.2.2, h.2.1⟩)).weaken (fun _ h => h.1) fun _ _ _ h => h).map fun _ h => h)
    have link := valid.follows.linkLog
    have ip := valid.follows.ipLog
    have udp := valid.follows.udpRun
    have tcp := valid.follows.tcpEvents
    rw [alone.link] at link; rw [alone.ip] at ip; rw [alone.udp] at udp; rw [alone.tcp] at tcp
    obtain rfl := List.append_cancel_left udp
    exact .inr ⟨test, after, seen, valid, List.self_eq_append_right.mp link, List.self_eq_append_right.mp ip,
      (List.append_cancel_left tcp).symm, shown, there⟩

#print axioms PublicCall.syncSockets_shows

end StackGlue.Poll
