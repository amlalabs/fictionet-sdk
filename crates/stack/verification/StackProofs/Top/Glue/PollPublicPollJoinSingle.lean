import StackProofs.Top.Glue.PollPublicPollJoinArrivalMark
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
theorem public_acquiring_if_ran {state : p.State} {acquiring active : Bool} {next : Stack p.R p.MB}
    (run : (if acquiring then Stack.set_acquiring4 state.ifaceState.stack active else ok state.ifaceState.stack) =
      ok next) {m : PublicModel p} (at_ : PublicPollAt p state m) (synced : PublicSynced p state m) :
    PublicQuiet p state (state.withStack next) m
      (· = if acquiring then [acquiringStep p active state.ifaceState.stack next] else [])
      (PublicSynced p (state.withStack next)) := by
  cases acquiring with
  | true => exact public_acquiring_ran laws run at_ synced
  | false =>
    obtain rfl := Library.ok_inj run
    exact .still at_ synced

/-- The native steps of `poll_ingress_single`, with its device calls and its list of the steps of IP. An answer
that a frame was read and no socket changed tells that the transports heard nothing. -/
theorem PublicCall.pollIngressSingle_made {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) {timestamp : time.Instant} {answer : iface.PollIngressSingleResult}
    {next : p.State}
    (ran : iface.ingress.InterfaceOf.poll_ingress_single p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, next.toTuple)) :
    PublicPollMade (T := next.ifaceState.stack.last_now) (told := answer ≠ .PacketProcessed) p before next model
      (PublicCall.pollIngressSingle (p := p) (before := before) timestamp answer next ran :
        PublicCall p before next).DeviceCalls
      (PublicCall.pollIngressSingle (p := p) (before := before) timestamp answer next ran :
        PublicCall p before next).IpSteps
      (fun _ => LinkPulled next.ifaceState) := by
  obtain ⟨eff, timed, cfg, acquiring, active, ready, frame, run⟩ := ingress_single_run_iff.mp ran
  have clocked := public_poll_clock_ran laws run.advance run.routes reached
  refine PublicPollMade.atEnd (T := timed.stack.last_now) ?_
  have entered : PublicQuiet (T := timed.stack.last_now) p before ready model (fun steps => ∃ first routes pull,
      EntrySockets p cfg (clockedSockets before.sockets timed.stack.last_now timed.clockMicros) acquiring first ∧ RoutesSteps p timed cfg routes ∧ PullSteps p cfg.stack first pull ∧
        steps = routes ++ pull) (PublicPulled p ready) := by
    obtain ⟨iface, dev, set⟩ := ready
    obtain rfl : dev = before.dev := run.device
    cases run.entry with
    | matched same pull =>
      exact clocked.then (fun _ _ at_ _ => public_last_pull_ran laws (state := (before.withIface cfg).withSockets (clockedSockets before.sockets timed.stack.last_now timed.clockMicros)) pull at_
        (at_.synced_of_settled (.inr same))) fun x y a b => ⟨_, x, y, .matched same, a, b, rfl⟩
    | @regular _ _ synced _ other boot sync pull =>
      exact (clocked.thenNone fun _ _ at_ _ => public_slow_sync_ran laws (state := (before.withIface cfg).withSockets (clockedSockets before.sockets timed.stack.last_now timed.clockMicros)) sync at_).then
        (fun _ _ at_ synced_ => public_last_pull_ran laws (state := (before.withIface cfg).withSockets synced) pull at_ synced_)
        fun x y a b => ⟨_, x, y, .regular other boot sync, a, b, rfl⟩
    | @acquiring _ _ _ _ first pulled _ other boot prepare pull again =>
      exact ((clocked.thenNone fun _ _ at_ _ => public_prepare_ran laws (state := (before.withIface cfg).withSockets (clockedSockets before.sockets timed.stack.last_now timed.clockMicros)) prepare at_).then
        (made := fun steps => ∃ first routes pull, EntrySockets p cfg (clockedSockets before.sockets timed.stack.last_now timed.clockMicros) true first ∧ RoutesSteps p timed cfg routes ∧
          PullSteps p cfg.stack first pull ∧ steps = routes ++ pull)
        (fun _ _ at_ synced_ => public_last_pull_ran laws (state := (before.withIface cfg).withSockets first) pull at_ synced_)
        fun x y a b => ⟨_, x, y, .acquiring other boot prepare, a, b, rfl⟩).thenNone
          fun _ _ at_ rests => (public_prepare_ran laws (state := ⟨iface, before.dev, pulled⟩) again at_).weaken
            (fun _ h => h) fun _ _ _ synced => ⟨synced, rests.2⟩
  have device : ∀ events : List (PublicDeviceEvent p.D), events = frame.toList.map .received →
      (PublicCall.pollIngressSingle (p := p) (before := before) timestamp answer next ran).DeviceCalls events :=
    fun _ eq => ⟨eff, timed, cfg, acquiring, active, ready, frame, run, eq⟩
  have listed (x y : List (IpStepMade p.R p.MB p.TransportTurn)) : (∃ first routes pull, EntrySockets p cfg (clockedSockets before.sockets timed.stack.last_now timed.clockMicros) acquiring first ∧
        RoutesSteps p timed cfg routes ∧ PullSteps p cfg.stack first pull ∧ x = routes ++ pull) →
      SingleFrameSteps p acquiring active eff ready y →
      (PublicCall.pollIngressSingle (p := p) (before := before) timestamp answer next ran).IpSteps (x ++ y) := by
    rintro ⟨first, routes, pull, sockets_, a, b, rfl⟩ c
    exact ⟨eff, timed, cfg, acquiring, active, ready, frame, answer, next, first, routes, pull, y, run, sockets_, a, b, c, rfl⟩
  cases received : run.receive with
  | @empty dev _ _ _ _ none_ _ finish _ =>
    refine PublicPollMade.then entered
      (d₂ := fun events => events = []) (made₂ := SingleFrameSteps p acquiring active eff ready)
      (fun m' _ at_ ⟨synced, rests⟩ => ?_) ?_ listed
    · have asked : PublicPollMade p ready { ready with dev } m' (fun events => events = []) (PublicNoSteps p)
          (PublicSynced p { ready with dev }) :=
        PublicPollRan.madeNone at_ ⟨m', [], .refl m', rfl, rfl, (fun _ here => nomatch here),
          (fun _ here => nomatch here), (fun _ here => nomatch here), rfl,
          PublicPollKept.of_none (before := ready) (after := { ready with dev }) rfl rfl (.refl _),
          .same rfl rfl rfl rfl, at_.of_same_link rfl rfl rfl at_.lower at_.tcp at_.udp at_.crossed at_.synced, synced, .same⟩
      refine ((asked.then (made₂ := PublicNoSteps p) (told := True) (fun _ _ at_ synced => ((PublicPollRan.madeNone at_
        ((laws.finishPoll (before := { ready with dev }) finish rfl _ at_ synced).arrivalMark _)).weaken
          (d := fun events => events = []) (fun _ quiet => quiet.1) fun _ _ _ _ => rests).tells fun _ => trivial) ?_ ?_
            fun _ => .inr trivial).map (made₁ := PublicNoSteps p)
              fun _ none => by rw [show _ = [] from none]; exact .empty none_).tells fun _ => nofun
      · rintro _ _ rfl rfl; rfl
      · rintro _ _ rfl rfl; rfl
    · rintro _ _ ⟨rfl, _⟩ rfl
      exact device _ rfl
  | @frame taken dev released opened delivered cleared final arrived pulled last quiet swept _ _ receive _ enter deliver
      leave release pull finish _ =>
    obtain ⟨calls, made, chain⟩ := deliver_frame_calls deliver
    have enters {m : PublicModel p} (at_ : PublicPollAt p ready m) (synced : PublicSynced p ready m) :
        PublicQuiet p ready (ready.withStack opened) m
          (· = if acquiring then [acquiringStep p active ready.ifaceState.stack opened] else [])
          (PublicSynced p (ready.withStack opened)) :=
      public_acquiring_if_ran laws (state := ready) enter at_ synced
    have delivers {m : PublicModel p} (at_ : PublicPollAt p (ready.withStack opened) m)
        (synced : PublicSynced p (ready.withStack opened) m) :
        PublicPollMade p (ready.withStack opened) ⟨{ ready.ifaceState with stack := delivered }, released, arrived⟩ m
          (fun events => events = [.received taken]) (· = [⟨.frame taken, calls⟩])
          (PublicSynced p ⟨{ ready.ifaceState with stack := delivered }, released, arrived⟩) := by
      have named : ReasmNamed6 opened.ip := by
        rcases at_.lower.lower with staged | aligned
        · exact staged.ip.reasmNamed6
        · exact aligned.ip.reasmNamed6
      exact PublicPollRan.still_ (steps := [⟨.frame taken, calls⟩]) at_ (laws.frame (before := ready.withStack opened)
        receive deliver release _ at_ synced) (by rw [ipCallsOf_one]; exact chain)
        (by rw [ipCallsOf_one]; exact frameCalls_still named made) rfl (fun _ _ h => h)
        (came := .inl ⟨_, rfl, _, rfl⟩)
    have later {m : PublicModel p} (at_ : PublicPollAt p ⟨{ ready.ifaceState with stack := delivered }, released,
          arrived⟩ m) (synced : PublicSynced p ⟨{ ready.ifaceState with stack := delivered }, released, arrived⟩ m) :
        PublicQuiet (told := swept = true) p ⟨{ ready.ifaceState with stack := delivered }, released, arrived⟩
          ⟨final, released, last⟩ m
          (fun steps => ∃ z, PullSteps p cleared arrived z ∧
            steps = (if acquiring then [acquiringStep p false delivered cleared] else []) ++ z)
          (PublicPulled p ⟨final, released, last⟩) :=
      ((public_acquiring_if_ran laws (state := ⟨{ ready.ifaceState with stack := delivered }, released, arrived⟩) leave at_
        synced).then (made := fun steps => ∃ z, PullSteps p cleared arrived z ∧
            steps = (if acquiring then [acquiringStep p false delivered cleared] else []) ++ z)
          (fun _ _ at_ synced => public_last_pull_ran laws
          (state := ⟨{ ready.ifaceState with stack := cleared }, released, arrived⟩) pull at_ synced)
          fun _ y a b => ⟨y, b, by rw [a]⟩).thenNone
            fun _ _ at_ rests => (PublicPollRan.madeNone at_ (laws.finishPoll (before := ⟨final, released, pulled⟩)
              finish rfl _ at_ rests.1)).weaken (fun _ h => h) fun _ _ _ synced => ⟨synced, rests.2⟩
    refine PublicPollMade.tells (told := swept = true) ?_ fun set_ => by simp [set_]
    refine PublicPollMade.weaken (PublicPollMade.then entered (d₂ := fun events => events = [.received taken])
      (made₂ := SingleFrameSteps p acquiring active eff ready) (fun _ _ at_ synced =>
        PublicPollMade.then (d₂ := fun events => events = [.received taken])
          (made₂ := fun steps => ∃ z, PullSteps p cleared arrived z ∧ steps = ⟨.frame taken, calls⟩ ::
            (if acquiring then [acquiringStep p false delivered cleared] else []) ++ z) (enters at_ synced.1)
          (fun _ _ at_ synced => PublicPollMade.then (delivers at_ synced) (fun _ _ at_ synced => later at_ synced) ?_ ?_) ?_ ?_)
      ?_ listed) (fun _ h => h) fun _ _ _ pulled => pulled.2
    · rintro _ _ rfl ⟨rfl, _⟩; rfl
    · rintro _ _ rfl ⟨z, a, rfl⟩; exact ⟨z, a, rfl⟩
    · rintro _ _ ⟨rfl, _⟩ rfl; rfl
    · rintro _ _ rfl ⟨z, a, rfl⟩
      have listed := SingleFrameSteps.frame receive enter made deliver leave a
      rwa [List.append_assoc] at listed
    · rintro _ _ ⟨rfl, _⟩ rfl
      exact device _ rfl

theorem PublicCall.pollIngressSingle_joins {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) {timestamp : time.Instant} {answer : iface.PollIngressSingleResult}
    {next : p.State}
    (ran : iface.ingress.InterfaceOf.poll_ingress_single p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, next.toTuple)) :
    (PublicCall.pollIngressSingle (p := p) (before := before) timestamp answer next ran :
      PublicCall p before next).Steps model :=
  PublicPollMade.steps reached (PublicCall.pollIngressSingle_made laws reached ran)

#print axioms PublicCall.pollIngressSingle_joins

end StackGlue.Poll
