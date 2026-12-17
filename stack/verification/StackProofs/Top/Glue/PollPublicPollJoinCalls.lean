import StackProofs.Top.Glue.PollPublicPollJoinPrefix
import StackProofs.Top.Glue.PollPublicPollJoinEgress
import StackProofs.Top.Glue.PollPublicStandaloneEgressRun
import StackProofs.Top.Glue.PollPublicUdpCheckedBindSync

/-! # The five calls that poll, from the laws of their native steps -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- A step of the model that made the device calls of the public call is its law. -/
theorem PublicPollRan.steps {before after : p.State} {call : PublicCall p before after} {m : PublicModel p}
    {extra : PublicModel p → Prop} (reached : PublicReached p before m)
    (ran : PublicPollRan p before after m call.DeviceCalls extra)
    (ipCalls : ∀ next, m.owed.GoesOn next.owed → extra next → ∃ calls, call.IpCalls calls ∧
      IpOwedCalls calls m.owed.ip m.owed.book next.owed.ip next.owed.book :=
        by exact fun _ goes _ => goes.imp fun _ chain => ⟨trivial, chain⟩) : call.Steps m := by
  obtain ⟨next, seen, follows, device, frames, bypass, read, over, _, at_, here⟩ := ran
  exact ⟨next, seen, ⟨follows, device, ipCalls next follows.owed here, frames, fun op here => reached.lower.medium.trans (bypass op here), read, over⟩, at_⟩

/-- What the sockets heard of arrivals is read by no layer. -/
theorem PublicPollAt.arrivalMark {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m) (mark : Bool) :
    PublicPollAt p (state.withSockets { state.sockets with arrived_changed := mark }) m :=
  ⟨at_.lower, at_.tcp, ⟨⟨at_.udp.carrier.rows, at_.udp.carrier.table, at_.udp.carrier.eligible,
    at_.udp.carrier.aligned⟩, at_.udp.aligned, at_.udp.ledger, at_.udp.rooms⟩, at_.crossed, at_.synced⟩

theorem public_is_ip_medium {state : p.State} {isIp : Bool}
    (run : Stack.is_ip_medium state.ifaceState.stack = ok isIp) :
    isIp = isIpMediumBool state.ifaceState.stack.link.medium :=
  Library.ok_inj (run.symm.trans (stack_is_ip_medium_spec state.ifaceState.stack).1)

variable (laws : PublicPollStepLaws p)

include laws

/-- The egress loop and the sweep after it. -/
private theorem egress_and_sweep {start mid : p.State} {after : p.Sockets} {now : time.Instant}
    {isIp udpEmpty marked changed swept : Bool}
    (medium : isIp = isIpMediumBool start.ifaceState.stack.link.medium)
    (loop : EgressLoopRun p.driver now p.tcp p.udp isIp udpEmpty start mid marked changed)
    (sweep : sockets.upper.SocketSet.finish_egress_poll p.tcp p.udp mid.sockets = ok (swept, after))
    {m : PublicModel p} (at_ : PublicPollAt p start m) (synced : PublicSynced p start m) :
    PublicSent p now start (mid.withSockets after) m (PublicSynced p (mid.withSockets after)) :=
  PublicSent.then (public_egress_loop_ran laws medium loop at_ synced) fun _ _ at_ synced =>
    .quiet (laws.sweep sweep _ at_ synced).first

theorem PublicCall.poll_joins {before : p.State} {model : PublicModel p} (reached : PublicReached p before model)
    {timestamp : time.Instant} {answer : iface.PollResult} {next : p.State}
    (ran : iface.InterfaceOf.poll p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, next.toTuple)) :
    (PublicCall.poll (p := p) (before := before) timestamp answer next ran : PublicCall p before next).Steps model := by
  obtain ⟨input, mid, changed, swept, prefix_, loop, sweep, _, sameIface, sameDev⟩ :=
    (public_poll_run_iff p.driver p.tcp p.udp before next timestamp answer).mp ran
  have state : mid.withSockets next.sockets = next := by
    cases next; cases sameIface; cases sameDev; rfl
  have medium : input.isIp = isIpMediumBool input.state.ifaceState.stack.link.medium := by
    obtain ⟨kept, selected, _⟩ := pollBeforeEgress_medium_and_isIp prefix_
    rw [kept]; exact selected
  have sent {m : PublicModel p} (at_ : PublicPollAt p input.state m) (synced : PublicSynced p input.state m) :=
    egress_and_sweep laws medium loop sweep at_ synced
  rw [state] at sent
  refine PublicPollRan.steps reached (PublicPollRan.then (public_poll_before_egress_ran laws prefix_ reached)
    (fun _ at_ synced => sent at_ synced) ?_)
  rintro _ _ ⟨frames, rx, rfl⟩ ⟨writes, tx, rfl⟩
  exact ⟨input, frames, writes, prefix_, rx, tx, rfl⟩

theorem PublicCall.pollEgress_joins {before : p.State} {model : PublicModel p} (reached : PublicReached p before model)
    {timestamp : time.Instant} {answer : iface.PollResult} {next : p.State}
    (ran : iface.egress.InterfaceOf.poll_egress p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, next.toTuple)) :
    (PublicCall.pollEgress (p := p) (before := before) timestamp answer next ran :
      PublicCall p before next).Steps model := by
  obtain ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, run⟩ :=
    (standalone_egress_run_iff p.driver p.tcp p.udp).mp ran
  have clocked := public_poll_clock_ran laws run.advance run.routes reached
  have entered : PublicQuiet p before entry model (PublicSynced p entry) := by
    obtain ⟨iface, dev, set⟩ := entry
    obtain rfl : dev = before.dev := run.device
    cases run.entered with
    | matched generation pull =>
      exact clocked.then fun _ at_ _ => public_pull_phase_ran laws (state := before.withIface cfg) pull at_
        (at_.synced_of_settled (.inr generation))
    | regular _ _ sync pull =>
      exact (clocked.then fun _ at_ _ => (laws.slowSync (before := before.withIface cfg) sync _ at_).weaken
        (fun _ h => h) fun _ _ _ h => h.1).then fun _ at_ synced_ => public_pull_phase_ran laws (state := (before.withIface cfg).withSockets synced) pull at_
          synced_
    | @acquiring _ _ _ _ _ _ first pulled _ _ _ test sync refresh pull prepare =>
      exact ((((clocked.then fun _ at_ _ => public_sync_ran laws (state := before.withIface cfg) test sync at_).then
        fun _ at_ synced_ => (laws.bootstrapRead (before := (before.withIface cfg).withSockets synced) refresh _ at_
          synced_).first).then fun _ at_ synced_ => public_pull_phase_ran laws
            (state := (before.withIface cfg).withSockets first) pull at_ synced_).then fun _ at_ _ =>
              public_prepare_ran laws (state := ⟨iface, before.dev, pulled⟩) prepare at_)
  have sent {m : PublicModel p} (at_ : PublicPollAt p entry m) (synced : PublicSynced p entry m) :=
    egress_and_sweep laws (public_is_ip_medium run.medium) run.loop run.sweep at_ synced
  rw [show mid.withSockets next.sockets = next from run.final.symm] at sent
  refine PublicPollRan.steps reached (PublicPollRan.then entered (fun _ at_ synced => sent at_ synced) ?_)
  rintro _ _ ⟨rfl, dev⟩ ⟨writes, tx, rfl⟩
  exact ⟨eff, timed, writes, run.advance, dev ▸ tx, rfl⟩

theorem PublicCall.pollMaintenance_joins {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) {timestamp : time.Instant} {next : p.Iface}
    (ran : iface.InterfaceOf.poll_maintenance before.ifaceState timestamp = ok next) :
    (PublicCall.pollMaintenance (p := p) (before := before) timestamp next ran :
      PublicCall p before (before.withIface next)).Steps model :=
  PublicPollRan.steps reached ((laws.maintenance ran model reached).weaken (fun _ h => h.1) fun _ _ _ _ => trivial)

theorem PublicCall.syncSockets_joins {before : p.State} {model : PublicModel p} (reached : PublicReached p before model)
    {next : p.Sockets}
    (ran : iface.InterfaceOf.sync_sockets p.tcp p.udp before.ifaceState before.sockets = ok next) :
    (PublicCall.syncSockets (p := p) (before := before) next ran :
      PublicCall p before (before.withSockets next)).Steps model := by
  obtain ⟨_, test, sync⟩ := public_sync_sockets_of_run ran
  exact PublicPollRan.steps reached ((public_sync_ran_alone laws test sync reached).weaken (fun _ h => h.1)
    fun _ _ _ h => h) fun last _ here => ⟨[], rfl, by rw [here.2.owed]; exact .none _ _⟩

#print axioms PublicCall.poll_joins
#print axioms PublicCall.pollEgress_joins
#print axioms PublicCall.pollMaintenance_joins
#print axioms PublicCall.syncSockets_joins

end StackGlue.Poll
