import StackProofs.Top.Glue.PollPublicPollJoinCalls
import StackProofs.Top.Glue.PollPublicIngressSingleRun

/-! # `poll_ingress_single`, from the laws of its native steps -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} (laws : PublicPollStepLaws p)

include laws

/-- The switch that lets IP take an IPv4 address, made on the acquiring path only. -/
private theorem acquiring_if {state : p.State} {acquiring active : Bool} {next : Stack p.R p.MB}
    (run : (if acquiring then Stack.set_acquiring4 state.ifaceState.stack active else ok state.ifaceState.stack) =
      ok next) {m : PublicModel p} (at_ : PublicPollAt p state m) (synced : PublicSynced p state m) :
    PublicQuiet p state (state.withStack next) m (PublicSynced p (state.withStack next)) := by
  cases acquiring with
  | true => exact (laws.acquiring run m at_ synced).first
  | false =>
    obtain rfl := Library.ok_inj run
    exact .still at_ synced

theorem PublicCall.pollIngressSingle_joins {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) {timestamp : time.Instant} {answer : iface.PollIngressSingleResult}
    {next : p.State}
    (ran : iface.ingress.InterfaceOf.poll_ingress_single p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, next.toTuple)) :
    (PublicCall.pollIngressSingle (p := p) (before := before) timestamp answer next ran :
      PublicCall p before next).Steps model := by
  obtain ⟨eff, timed, cfg, acquiring, active, ready, frame, run⟩ := ingress_single_run_iff.mp ran
  have clocked := public_poll_clock_ran laws run.advance run.routes reached
  have entered : PublicQuiet p before ready model (PublicSynced p ready) := by
    obtain ⟨iface, dev, set⟩ := ready
    obtain rfl : dev = before.dev := run.device
    cases run.entry with
    | matched generation pull =>
      exact clocked.then fun _ at_ _ => public_pull_phase_ran laws (state := before.withIface cfg) pull at_
        (at_.synced_of_settled (.inr generation))
    | @regular _ _ synced _ _ _ sync pull =>
      exact (clocked.then fun _ at_ _ => (laws.slowSync (before := before.withIface cfg) sync _ at_).weaken
        (fun _ h => h) fun _ _ _ h => h.1).then fun _ at_ synced_ => public_pull_phase_ran laws (state := (before.withIface cfg).withSockets synced) pull at_
          synced_
    | @acquiring _ _ _ _ first pulled _ _ _ prepare pull again =>
      exact ((clocked.then fun _ at_ _ => public_prepare_ran laws (state := before.withIface cfg) prepare at_).then
        fun _ at_ synced_ => public_pull_phase_ran laws (state := (before.withIface cfg).withSockets first) pull at_
          synced_).then fun _ at_ _ => public_prepare_ran laws (state := ⟨iface, before.dev, pulled⟩) again at_
  have device : ∀ events : List (PublicDeviceEvent p.D), events = frame.toList.map .received →
      (PublicCall.pollIngressSingle (p := p) (before := before) timestamp answer next ran).DeviceCalls events :=
    fun _ eq => ⟨eff, timed, cfg, acquiring, active, ready, frame, run, eq⟩
  cases received : run.receive with
  | @empty dev none_ =>
    refine PublicPollRan.steps reached (extra := fun _ => True) (PublicPollRan.then entered
      (d₂ := fun events => events = []) (fun m' at_ _ => ?_) ?_)
    · exact ⟨m', [], .refl m', rfl, rfl, (fun _ here => nomatch here), (fun _ here => nomatch here),
        (fun _ here => nomatch here), rfl,
        ⟨at_.lower, at_.tcp, at_.udp, at_.crossed, at_.synced⟩, trivial⟩
    · rintro _ _ ⟨rfl, _⟩ rfl
      exact device _ rfl
  | @frame taken dev released opened delivered cleared final arrived pulled last quiet swept _ _ receive _ enter deliver
      leave release pull finish _ =>
    have marked : PublicQuiet p before (ready.withSockets { ready.sockets with arrived_changed := false }) model
        (PublicSynced p (ready.withSockets { ready.sockets with arrived_changed := false })) :=
      entered.then fun m' at_ synced => ⟨m', [], .refl m', ⟨rfl, rfl⟩, rfl, (fun _ here => nomatch here),
        (fun _ here => nomatch here), (fun _ here => nomatch here), rfl, at_.arrivalMark false, synced⟩
    have first := marked.then fun _ at_ synced => acquiring_if laws
      (state := ready.withSockets { ready.sockets with arrived_changed := false }) enter at_ synced
    have later {m : PublicModel p} (at_ : PublicPollAt p ⟨{ ready.ifaceState with stack := delivered }, released,
          arrived⟩ m) (synced : PublicSynced p ⟨{ ready.ifaceState with stack := delivered }, released, arrived⟩ m) :
        PublicQuiet p ⟨{ ready.ifaceState with stack := delivered }, released, arrived⟩ ⟨final, released, last⟩ m
          (PublicSynced p ⟨final, released, last⟩) :=
      ((acquiring_if laws (state := ⟨{ ready.ifaceState with stack := delivered }, released, arrived⟩) leave at_
        synced).then fun _ at_ synced => public_pull_phase_ran laws
          (state := ⟨{ ready.ifaceState with stack := cleared }, released, arrived⟩) pull at_ synced).then
            fun _ at_ synced => (laws.finishPoll (before := ⟨final, released, pulled⟩) finish _ at_ synced).first
    refine PublicPollRan.steps reached (PublicPollRan.then first (d₂ := fun events => events = [.received taken])
      (fun _ at_ synced => PublicPollRan.then
        (laws.frame (before := ⟨{ ready.ifaceState with stack := opened }, ready.dev,
          { ready.sockets with arrived_changed := false }⟩) receive deliver release _ at_ synced).first
        (fun _ at_ synced => later at_ synced) ?_) ?_)
    · rintro _ _ rfl ⟨rfl, _⟩; rfl
    · rintro _ _ ⟨rfl, _⟩ rfl
      exact device _ rfl

#print axioms PublicCall.pollIngressSingle_joins

end StackGlue.Poll
