import StackProofs.Top.Glue.PollPublicPollJoinIngress
import StackProofs.Top.Glue.PollNetTraceIpBeforeRan
import StackProofs.Top.Glue.PollPublicRun
import StackProofs.Top.Glue.PollPullRests
import StackProofs.Top.Glue.PollConfiguredNativeHooks
import StackProofs.Effect.Stack.ConfigGen

/-! # A poll up to its egress: clock, configure, first sync, pulls and received frames -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- Sockets whose generation is the stack's, or differs in the high mark alone, have
synced before, so TCP has the device MTU. -/
theorem PublicPollAt.synced_of_settled {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m)
    (settled : facade.needs_config_sync state.sockets.config_gen state.ifaceState.stack.config_gen = ok false ∨
      state.sockets.config_gen = state.ifaceState.stack.config_gen) : PublicSynced p state m := by
  rcases at_.synced with mtu | cold
  · exact mtu
  · have fresh := cold_config_gen_needs_sync cold at_.lower.marked
    rcases settled with tested | equal
    · rw [fresh.2.2] at tested; exact Bool.noConfusion (Library.ok_inj tested)
    · exact (fresh.1 equal).elim

/-- After the last pull before egress: the sockets have synced, and no wait of Link's is over. -/
abbrev PublicPulled (p : PublicProfile) (state : p.State) (m : PublicModel p) : Prop :=
  PublicSynced p state m ∧ LinkPulled state.ifaceState ∧ PublicCalm m.base state.ifaceState

/-- The pull of a poll neither sends nor gives IP a unit. -/
theorem PullSteps.idle {s : stackOn! p.link p.ip} {set : p.Sockets} {steps : List (IpStepMade p.ip p.TransportTurn)}
    (made : PullSteps p s set steps) : ∀ call ∈ ipCallsOf steps, call.Idle := by
  obtain ⟨calls, pulled, rfl⟩ := made
  rw [ipCallsOf_one]
  exact pulled.still

variable (laws : PublicPollStepLaws p)

include laws

/-- The clocks, and the configure when the interface was marked. -/
theorem public_poll_clock_ran {before : p.State} {timestamp eff : fictionet_core.Time} {timed cfg : p.Iface}
    (advance : iface.InterfaceOf.advance_time p.link.mem p.ip.mem before.ifaceState timestamp = ok (eff, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due p.link.mem p.ip.mem timed else ok timed) = ok cfg) {m : PublicModel p}
    (at_ : PublicPollAt p before m) :
    PublicQuiet (T := ⟨timed.stack.last_now, timed.clockMicros⟩) p before
      ((before.withIface cfg).withSockets (clockedSockets before.sockets timed.stack.last_now timed.clockMicros)) m
        (RoutesSteps p timed cfg)
      fun _ => True := by
  have timedRan : PublicQuiet (T := ⟨timed.stack.last_now, timed.clockMicros⟩) p before
      ((before.withIface timed).withSockets (clockedSockets before.sockets timed.stack.last_now timed.clockMicros)) m
      (PublicNoSteps p) fun _ => True :=
    PublicPollRan.madeNone at_ ((laws.clock advance m at_).weaken (fun _ h => h) fun _ _ _ h => ⟨trivial, h⟩)
  refine timedRan.noneThen fun m' _ at_ _ => ?_
  obtain ⟨steps, made, chain⟩ := routes_steps routes
  cases marked : timed.changed with
  | false =>
    rw [marked] at routes
    obtain rfl := Library.ok_inj routes
    refine (PublicPollMade.still at_ trivial).map fun _ none_ => ?_
    unfold RoutesSteps
    rw [marked]
    exact none_
  | true =>
    have plain := made.idle
    rw [marked] at routes
    exact PublicPollRan.still_ at_ ((laws.routes (before := (before.withIface timed).withSockets (clockedSockets before.sockets timed.stack.last_now timed.clockMicros))
      marked routes m' at_).weaken (fun _ h => h)
      fun _ _ _ h => ⟨trivial, h⟩) chain plain made (fun _ _ h => h) made.others

/-- The sync a generation asks for. After it, or without it, TCP has the device MTU. -/
theorem public_slow_sync_ran {state : p.State} {next : p.Sockets}
    (run : iface.InterfaceOf.sync_sockets_slow p.link.mem p.ip.mem p.tcp p.udp state.ifaceState state.sockets = ok next) {m : PublicModel p}
    (at_ : PublicPollAt p state m) :
    PublicQuiet p state (state.withSockets next) m (PublicNoSteps p) (PublicSynced p (state.withSockets next)) :=
  PublicPollRan.madeNone at_ ((laws.slowSync run m at_).weaken (fun _ h => h) fun _ _ _ h => ⟨h.1, h.2.1⟩)

theorem public_sync_ran {state : p.State} {needs : Bool} {next : p.Sockets}
    (test : facade.needs_config_sync state.sockets.config_gen state.ifaceState.stack.config_gen = ok needs)
    (sync : (if needs then iface.InterfaceOf.sync_sockets_slow p.link.mem p.ip.mem p.tcp p.udp state.ifaceState state.sockets
      else ok state.sockets) = ok next) {m : PublicModel p} (at_ : PublicPollAt p state m) :
    PublicQuiet p state (state.withSockets next) m (PublicNoSteps p) (PublicSynced p (state.withSockets next)) := by
  cases needs with
  | true => exact public_slow_sync_ran laws sync at_
  | false =>
    obtain rfl := Library.ok_inj sync
    exact .still at_ (at_.synced_of_settled (.inl test))

theorem public_bootstrap_read_ran {state : p.State} {active : Bool} {next : p.Sockets}
    (run : sockets.upper.SocketSet.refresh_ipv4_bootstrap p.tcp p.udp state.sockets = ok (active, next))
    {m : PublicModel p} (at_ : PublicPollAt p state m) (synced : PublicSynced p state m) :
    PublicQuiet p state (state.withSockets next) m (PublicNoSteps p) (PublicSynced p (state.withSockets next)) :=
  PublicPollRan.madeNone at_ (laws.bootstrapRead run m at_ synced)

theorem public_prepare_ran {state : p.State} {active : Bool} {next : p.Sockets}
    (run : iface.InterfaceOf.prepare_sockets_bootstrap p.link.mem p.ip.mem p.tcp p.udp state.ifaceState state.sockets = ok (active, next))
    {m : PublicModel p} (at_ : PublicPollAt p state m) :
    PublicQuiet p state (state.withSockets next) m (PublicNoSteps p) (PublicSynced p (state.withSockets next)) := by
  unfold iface.InterfaceOf.prepare_sockets_bootstrap at run
  rw [StackEffect.config_gen_eq, Std.bind_ok] at run
  obtain ⟨needs, test, run⟩ := Library.bind_ok_inv run
  obtain ⟨mid, sync, refresh⟩ := Library.bind_ok_inv run
  exact (public_sync_ran laws test sync at_).noneThen fun _ _ at_ synced =>
    public_bootstrap_read_ran laws (state := state.withSockets mid) refresh at_ synced

theorem public_acquiring_ran {state : p.State} {active : Bool} {next : stackOn! p.link p.ip}
    (run : Stack.set_acquiring4 p.link.mem p.ip.mem state.ifaceState.stack active = ok next) {m : PublicModel p} (at_ : PublicPollAt p state m)
    (synced : PublicSynced p state m) :
    PublicQuiet p state (state.withStack next) m (· = [acquiringStep p active state.ifaceState.stack next])
      (PublicSynced p (state.withStack next)) :=
  PublicPollRan.still_ at_ (laws.acquiring run m at_ synced) (acquiring_steps run) (by
    intro call here
    rw [acquiringStep, ipCallsOf_one] at here
    obtain rfl := List.mem_singleton.mp here
    exact IpOp.plain.idle trivial) rfl (fun _ _ h => h) (by simp [acquiringStep])

theorem public_pull_phase_ran {state : p.State} {quiet : Bool} {next : p.Iface} {set : p.Sockets}
    (run : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp state.ifaceState state.sockets = ok (quiet, next, set))
    {m : PublicModel p} (at_ : PublicPollAt p state m) (synced : PublicSynced p state m) :
    PublicQuiet p state ⟨next, state.dev, set⟩ m (PullSteps p state.ifaceState.stack state.sockets)
      (PublicSynced p ⟨next, state.dev, set⟩) := by
  obtain ⟨steps, made, chain⟩ := pull_phase_steps run
  exact PublicPollRan.still_ at_ (laws.pullPhase run m at_ synced) chain made.idle made (fun _ _ h => h) made.others

theorem public_last_pull_ran {state : p.State} {quiet : Bool} {next : p.Iface} {set : p.Sockets}
    (run : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp state.ifaceState state.sockets = ok (quiet, next, set))
    {m : PublicModel p} (at_ : PublicPollAt p state m) (synced : PublicSynced p state m) :
    PublicQuiet p state ⟨next, state.dev, set⟩ m (PullSteps p state.ifaceState.stack state.sockets)
      (PublicPulled p ⟨next, state.dev, set⟩) :=
  PublicPollMade.weaken (public_pull_phase_ran laws run at_ synced) (fun _ h => h) fun _ base _ synced =>
    ⟨synced, at_.pull_phase_places run, base ▸ at_.pull_phase_calm run⟩

/-- The pull before frames, the frames, and the pull after them. -/
private theorem plain_ran {cfg : p.Iface} {eff : fictionet_core.Time} {dev : p.D} {set : p.Sockets}
    {isIp beforeQuiet received quiet : Bool}
    {ready final : p.Iface} {pulled0 last : p.Sockets} {rx : p.State}
    (medium : isIp = isIpMediumBool cfg.stack.link.medium)
    (firstPull : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp cfg set = ok (beforeQuiet, ready, pulled0))
    (frames : iface.ingress.InterfaceOf.receive_frames isIp false p.link.mem p.ip.mem p.driver p.tcp p.udp ready eff dev pulled0 = ok (received, rx.toTuple))
    (pulled : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp rx.ifaceState rx.sockets = ok (quiet, final, last))
    {m : PublicModel p} (at_ : PublicPollAt p ⟨cfg, dev, set⟩ m) (synced : PublicSynced p ⟨cfg, dev, set⟩ m) :
    PublicPollMade p ⟨cfg, dev, set⟩ ⟨final, rx.dev, last⟩ m (PublicDeviceTook p eff ⟨cfg, dev, set⟩ ⟨final, rx.dev, last⟩)
      (ReceiveSteps p cfg eff dev set false ⟨⟨final, rx.dev, last⟩, eff, isIp, received, quiet⟩)
      (PublicPulled p ⟨final, rx.dev, last⟩) := by
  have medium0 : isIp = isIpMediumBool ready.stack.link.medium := by
    rw [pull_phase_keeps_medium p.tcp p.udp firstPull]; exact medium
  have rest {m' : PublicModel p} (at' : PublicPollAt p ⟨ready, dev, pulled0⟩ m')
      (synced' : PublicSynced p ⟨ready, dev, pulled0⟩ m') :
      PublicPollMade p ⟨ready, dev, pulled0⟩ ⟨final, rx.dev, last⟩ m'
        (PublicDeviceTook p eff ⟨ready, dev, pulled0⟩ ⟨final, rx.dev, last⟩)
        (fun steps => ∃ x y, FrameSteps p isIp false eff ⟨ready, dev, pulled0⟩ x ∧
          PullSteps p rx.ifaceState.stack rx.sockets y ∧ steps = x ++ y)
        (PublicPulled p ⟨final, rx.dev, last⟩) :=
    (public_receive_frames_ran laws (before := ⟨ready, dev, pulled0⟩) (fun _ => medium0) frames at' synced').then
      (fun _ _ at_ synced => public_last_pull_ran laws pulled at_ synced)
      (fun _ _ ⟨taken, trace, x⟩ ⟨y, dev⟩ => ⟨taken, dev ▸ trace, by rw [x, y, List.append_nil]⟩)
      fun x y a b => ⟨x, y, a, b, rfl⟩
  refine PublicPollMade.then (public_pull_phase_ran laws (state := ⟨cfg, dev, set⟩) firstPull at_ synced)
    (fun _ _ at_ synced => rest at_ synced)
    (fun _ _ ⟨x, _⟩ y => by rw [x]; exact y) ?_
  rintro x _ a ⟨y, z, b, c, rfl⟩
  have listed := ReceiveSteps.regular (by rw [medium]; exact (stack_is_ip_medium_spec cfg.stack).1)
    firstPull a frames b pulled c
  simpa only [List.append_assoc] using listed

/-- **`poll` up to its egress loop**: what it took from the device, the state egress starts from,
and the list of the steps of IP on the branch the poll's own two tests choose. -/
theorem public_poll_before_egress_ran {start : p.State} {timestamp : fictionet_core.Time}
    {input : PollEgressInput p.link p.ip p.D p.TM p.UM p.TE p.UE p.B p.G p.C p.O p.U p.P p.Rows p.Addr}
    (run : pollBeforeEgress p.driver p.tcp p.udp start timestamp = ok input) {m : PublicModel p}
    (at_ : PublicPollAt p start m) :
    PublicPollMade (T := pollClock input.state) p start input.state m
      (PublicDeviceTook p input.now start input.state)
      (fun steps => ∃ eff timed cfg acquiring first routes receive,
        iface.InterfaceOf.advance_time p.link.mem p.ip.mem start.ifaceState timestamp = ok (eff, timed) ∧
        (if timed.changed then iface.InterfaceOf.routes_due p.link.mem p.ip.mem timed else ok timed) = ok cfg ∧
        EntrySockets p cfg (clockedSockets start.sockets timed.stack.last_now timed.clockMicros) acquiring first ∧ RoutesSteps p timed cfg routes ∧
        ReceiveSteps p cfg eff start.dev first acquiring input receive ∧ steps = routes ++ receive)
      (PublicPulled p input.state) := by
  obtain ⟨eff, timed, cfg, acquiring, first, _, advance, owed, entry, receive, _⟩ := poll_before_egress_steps run
  have clockRan := public_poll_clock_ran laws advance owed at_
  refine PublicPollMade.atEnd (T := ⟨timed.stack.last_now, timed.clockMicros⟩) ?_
  have entered : PublicQuiet (T := ⟨timed.stack.last_now, timed.clockMicros⟩) p start ⟨cfg, start.dev, first⟩ m (RoutesSteps p timed cfg)
    (PublicSynced p ⟨cfg, start.dev, first⟩) := by
    cases entry with
    | matched same =>
      exact clockRan.thenNone fun _ _ at_ _ => .still at_ (at_.synced_of_settled (.inr same))
    | regular _ _ sync =>
      exact clockRan.thenNone fun _ _ at_ _ =>
        public_slow_sync_ran laws (state := (start.withIface cfg).withSockets (clockedSockets start.sockets timed.stack.last_now timed.clockMicros)) sync at_
    | acquiring _ _ prepare =>
      exact clockRan.thenNone fun _ _ at_ _ =>
        public_prepare_ran laws (state := (start.withIface cfg).withSockets (clockedSockets start.sockets timed.stack.last_now timed.clockMicros)) prepare at_
  have whole {d : List (PublicDeviceEvent p.D) → Prop} (then_ : ∀ m', PublicPollAt p ⟨cfg, start.dev, first⟩ m' →
      PublicSynced p ⟨cfg, start.dev, first⟩ m' → PublicPollMade p ⟨cfg, start.dev, first⟩ input.state m' d
        (ReceiveSteps p cfg eff start.dev first acquiring input) (PublicPulled p input.state)) :
      PublicPollMade (T := ⟨timed.stack.last_now, timed.clockMicros⟩) p start input.state m d
        (fun steps => ∃ eff timed cfg acquiring first routes receive,
          iface.InterfaceOf.advance_time p.link.mem p.ip.mem start.ifaceState timestamp = ok (eff, timed) ∧
          (if timed.changed then iface.InterfaceOf.routes_due p.link.mem p.ip.mem timed else ok timed) = ok cfg ∧
          EntrySockets p cfg (clockedSockets start.sockets timed.stack.last_now timed.clockMicros) acquiring first ∧ RoutesSteps p timed cfg routes ∧
          ReceiveSteps p cfg eff start.dev first acquiring input receive ∧ steps = routes ++ receive)
        (PublicPulled p input.state) :=
    PublicPollMade.then entered (fun _ _ at_ synced => then_ _ at_ synced) (fun _ _ ⟨x, _⟩ y => by rw [x]; exact y)
      fun x y a b => ⟨eff, timed, cfg, acquiring, first, x, y, advance, owed, entry, a, b, rfl⟩
  cases receive with
  | regular medium firstPull _ frames _ pulled _ =>
    exact whole fun _ at_ synced => plain_ran laws
      (Library.ok_inj (medium.symm.trans (stack_is_ip_medium_spec cfg.stack).1)) firstPull frames pulled at_ synced
  | @acquiring active quiet received after_ isIp pulled waiting last ready final opened closed rx _ _ _ firstPull _ prepare
      enter frames _ leave lastPull _ medium =>
    refine whole fun _ at_ synced => ?_
    have before := ((public_pull_phase_ran laws (state := ⟨cfg, start.dev, first⟩) firstPull at_ synced).thenNone
      fun _ _ at_ _ => public_prepare_ran laws (state := ⟨ready, start.dev, pulled⟩) prepare at_).then
        (made := fun steps => ∃ x, PullSteps p cfg.stack first x ∧ steps = x ++ [acquiringStep p active ready.stack opened])
        (fun _ _ at_ synced => public_acquiring_ran laws (state := ⟨ready, start.dev, waiting⟩) enter at_ synced)
        fun x _ a b => ⟨x, a, by rw [b]⟩
    have later {m : PublicModel p} (at_ : PublicPollAt p rx m) (synced : PublicSynced p rx m) :=
      (public_acquiring_ran laws leave at_ synced).then
        (made := fun steps => ∃ y, PullSteps p closed rx.sockets y ∧ steps = acquiringStep p false rx.ifaceState.stack closed :: y)
        (fun _ _ at_ synced => public_last_pull_ran laws (state := rx.withStack closed) lastPull at_ synced)
        fun _ y a b => ⟨y, b, by rw [a]; rfl⟩
    have middle {m : PublicModel p} (at_ : PublicPollAt p ⟨{ ready with stack := opened }, start.dev, waiting⟩ m)
        (synced : PublicSynced p ⟨{ ready with stack := opened }, start.dev, waiting⟩ m) :=
      (public_receive_frames_ran laws (before := ⟨{ ready with stack := opened }, start.dev, waiting⟩) (acquiring := true)
        (by exact nofun) frames at_ synced).then (d := PublicDeviceTook p eff ⟨{ ready with stack := opened }, start.dev, waiting⟩
          ⟨final, rx.dev, last⟩)
        (made := fun steps => ∃ x y, FrameSteps p false true eff ⟨{ ready with stack := opened }, start.dev, waiting⟩ x ∧
          PullSteps p closed rx.sockets y ∧ steps = x ++ acquiringStep p false rx.ifaceState.stack closed :: y)
        (fun _ _ at_ synced => later at_ synced)
        (fun _ _ ⟨taken, trace, x⟩ ⟨y, dev⟩ => ⟨taken, dev ▸ trace, by rw [x, y, List.append_nil]⟩)
        fun x _ a ⟨y, b, same⟩ => ⟨x, y, a, b, by rw [same]⟩
    refine PublicPollMade.then before (fun _ _ at_ synced => middle at_ synced)
      (fun _ _ ⟨x, dev⟩ ⟨taken, trace, y⟩ => ⟨taken, dev ▸ trace, by rw [x, y]; rfl⟩) ?_
    rintro _ _ ⟨x, a, rfl⟩ ⟨y, z, b, c, rfl⟩
    have listed := ReceiveSteps.acquiring firstPull a prepare enter frames b leave lastPull c medium
    simpa only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using listed

#print axioms public_poll_before_egress_ran

end StackGlue.Poll
