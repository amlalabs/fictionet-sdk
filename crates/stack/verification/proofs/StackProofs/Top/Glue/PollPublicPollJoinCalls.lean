import StackProofs.Effect.Iface.PollResultOf
import StackProofs.Top.Glue.PollPublicTableClock
import StackProofs.Top.Glue.PollEndDeferral
import StackProofs.Top.Glue.PollNetTraceIpPollsRan
import StackProofs.Top.Glue.PollPublicPollJoinPrefix
import StackProofs.Top.Glue.PollPublicPollJoinEgress
import StackProofs.Top.Glue.PollPublicStandaloneEgressRun
import StackProofs.Top.Glue.PollPublicPollJoinArrivalMark
import StackProofs.Top.Glue.PollPublicUdpCheckedBindSync
import StackProofs.Top.Glue.PollAsksPoll
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderCall

/-! # The calls that poll, from the laws of their native steps -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {T : U64} {told : Prop}

/-- A run that made the device calls and the list of the steps of IP of a public call is its
law: the book went on by the calls of that very list. The one step it gives is quiet, and its TCP
events are on the clock of the run. -/
theorem PublicPollMade.shows_all {before after : p.State} {device : List (PublicDeviceEvent p.D) → Prop}
    {steps : List (IpStepMade p.R p.MB p.TransportTurn) → Prop} {m : PublicModel p}
    {extra : PublicModel p → Prop} (reached : PublicReached p before m)
    (ran : PublicPollMade (T := T) (told := told) p before after m device steps extra) :
    ∃ next seen, PublicStepValid p before device steps m next seen ∧ PublicReached p after next ∧
      PublicPollKept before after seen m told ∧ PublicOnClock after.ifaceState.stack m next T ∧
      extra next := by
  obtain ⟨rows, next, seen, made, saw, here, steps⟩ := ran
  exact ⟨next, seen, ⟨saw.follows, saw.device, ⟨rows, made, steps⟩, saw.frames,
    fun op here => reached.lower.medium.trans (saw.bypass op here), saw.read, saw.overLimit⟩,
    saw.there, saw.quiet, saw.timed, here⟩

theorem PublicPollMade.shows {before after : p.State} {call : PublicCall p before after} {m : PublicModel p}
    {extra : PublicModel p → Prop} (reached : PublicReached p before m)
    (ran : PublicPollMade (T := T) (told := told) p before after m call.DeviceCalls call.IpSteps extra) :
    ∃ next seen, call.Valid p m next seen ∧ PublicReached p after next ∧ extra next := by
  obtain ⟨next, seen, valid, there, _, _, here⟩ := ran.shows_all reached
  exact ⟨next, seen, valid, there, here⟩

theorem PublicPollMade.steps {before after : p.State} {call : PublicCall p before after} {m : PublicModel p}
    {extra : PublicModel p → Prop} (reached : PublicReached p before m)
    (ran : PublicPollMade (T := T) (told := told) p before after m call.DeviceCalls call.IpSteps extra) :
    call.Steps m :=
  let ⟨next, seen, valid, there, _⟩ := ran.shows reached
  ⟨next, seen, valid, there⟩

/-- A run of native steps of a poll leaves the receive limit of Link as it was. -/
theorem PublicPollMade.limit {a b : p.State} {m : PublicModel p} {device : List (PublicDeviceEvent p.D) → Prop}
    {made : List (IpStepMade p.R p.MB p.TransportTurn) → Prop} {extra : PublicModel p → Prop}
    (ran : PublicPollMade (T := T) (told := told) p a b m device made extra) :
    b.ifaceState.stack.link.receive_limit = a.ifaceState.stack.link.receive_limit :=
  let ⟨_, _, _, _, saw, _⟩ := ran
  saw.limit

theorem public_is_ip_medium {state : p.State} {isIp : Bool}
    (run : Stack.is_ip_medium state.ifaceState.stack = ok isIp) :
    isIp = isIpMediumBool state.ifaceState.stack.link.medium :=
  Library.ok_inj (run.symm.trans (stack_is_ip_medium_spec state.ifaceState.stack).1)

/-- The answer `None` says that neither bit was set. -/
private theorem answer_tells {answer : iface.PollResult} {bits : Bool} (read : iface.poll_result_of bits = ok answer)
    (set_ : bits = true) : answer ≠ .None := by
  rw [set_, StackEffect.poll_result_of_eq] at read
  cases Library.ok_inj read
  exact nofun

variable (laws : PublicPollStepLaws p)

include laws

/-- The egress loop, what goes on Link's record where it ends, and the sweep, told by the bits of the two. -/
theorem egress_and_sweep {start mid : p.State} {after : p.Sockets} {now : time.Instant}
    {isIp udpEmpty marked changed swept noFull : Bool} {refused : Prop}
    (medium : isIp = isIpMediumBool start.ifaceState.stack.link.medium)
    (loop : EgressLoopRun p.driver now p.tcp p.udp isIp udpEmpty start mid marked changed)
    (answered : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start mid marked changed noFull)
    (full : noFull = false → refused)
    (sweep : sockets.upper.SocketSet.end_egress_poll p.tcp p.udp mid.sockets mid.ifaceState.stack.last_now =
      ok (swept, after))
    (clocked : start.sockets.tcp.now = start.ifaceState.stack.last_now)
    {m : PublicModel p} (at_ : PublicPollAt p start m) (synced : PublicSynced p start m) :
    PublicSent (told := (changed || swept) = true) p now start (mid.withSockets after) m
      (EgressSteps p isIp udpEmpty now start marked)
      (fun next => PublicSynced p (mid.withSockets after) next ∧ LinkRestsOnRecord refused (mid.withSockets after) next) :=
  have midClock := egress_loop_table_clock loop at_.lower.maxTime clocked
  have here : PublicLoopState p isIp start := ⟨m, at_, synced, medium.trans (by rw [at_.lower.medium])⟩
  (public_egress_loop_ran laws medium loop at_ synced).thenNone (fun _ _ at_ synced =>
    .quiet (PublicQuiet.thenNone (public_link_rested laws answered full here at_ synced) fun _ _ at_ ⟨⟨synced, rests⟩, _⟩ =>
      (PublicPollRan.madeNone at_ ((laws.sweep sweep midClock _ at_ synced).weaken (fun _ h => h)
        fun _ base _ ⟨synced, book, log⟩ => ⟨⟨synced, rests.frame rfl base log⟩, book⟩)).tells fun h => by simp [h]))
      (Or.imp_right fun h => by simp [h])

/-- The native steps of `poll`, with its device calls and its list of the steps of IP. Its answer tells of
what the transports heard. -/
theorem PublicCall.poll_made {before : p.State} {model : PublicModel p} (reached : PublicReached p before model)
    {timestamp : time.Instant} {answer : iface.PollResult} {next : p.State}
    (ran : iface.InterfaceOf.poll p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, next.toTuple)) :
    PublicPollMade (T := next.ifaceState.stack.last_now) (told := answer ≠ .None) p before next model
      (PublicCall.poll (p := p) (before := before) timestamp answer next ran : PublicCall p before next).DeviceCalls
      (PublicCall.poll (p := p) (before := before) timestamp answer next ran : PublicCall p before next).IpSteps
      (fun model => PublicSynced p next model ∧ LinkRestsOnRecord
        (PublicCall.poll (p := p) (before := before) timestamp answer next ran : PublicCall p before next).Refused
        next model) := by
  obtain ⟨input, mid, changed, swept, noFull, _, _, _, _, prefix_, loop, answered, sweep, read, state, clear, _, rxOrder,
    loopOrder, _, _, again⟩ := poll_answered ran 0#usize
  have refused (full : noFull = false) :
      (PublicCall.poll (p := p) (before := before) timestamp answer next ran : PublicCall p before next).Refused :=
    ⟨_, _, again, rxOrder.append loopOrder, fun none_ =>
      Bool.eq_false_iff.mp full (clear.mp (PublicDeviceCall.noneRefused_append.mp none_).2)⟩
  have medium : input.isIp = isIpMediumBool input.state.ifaceState.stack.link.medium := by
    obtain ⟨kept, selected, _⟩ := pollBeforeEgress_medium_and_isIp prefix_
    rw [kept]; exact selected
  have sent {m : PublicModel p} (at_ : PublicPollAt p input.state m) (synced : PublicSynced p input.state m) :=
    (egress_and_sweep laws medium loop answered refused sweep (reached.poll_entry_clock prefix_) at_ synced).tells
      (answer_tells read)
  rw [state] at sent
  refine PublicPollMade.atEnd (PublicPollMade.then (public_poll_before_egress_ran laws prefix_ reached)
    (fun _ _ at_ pulled => sent at_ pulled.1) ?_ ?_)
  · rintro _ _ ⟨frames, rx, rfl⟩ ⟨writes, tx, rfl⟩
    exact ⟨input, frames, writes, prefix_, rx, tx, rfl⟩
  · rintro _ egress ⟨eff, timed, cfg, acquiring, first, routes, receive, advance, owed, entry, a, b, rfl⟩ c
    exact ⟨eff, timed, cfg, acquiring, first, input, routes, receive, egress, advance, owed, entry, prefix_, a, b, c, rfl⟩

theorem PublicCall.poll_joins {before : p.State} {model : PublicModel p} (reached : PublicReached p before model)
    {timestamp : time.Instant} {answer : iface.PollResult} {next : p.State}
    (ran : iface.InterfaceOf.poll p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, next.toTuple)) :
    (PublicCall.poll (p := p) (before := before) timestamp answer next ran : PublicCall p before next).Steps model :=
  PublicPollMade.steps reached (PublicCall.poll_made laws reached ran)

/-- What `poll_egress` does before its egress loop: the clock, the routes that are due, the sockets
synced and the reports pulled. None of it takes the device. -/
theorem public_standalone_egress_entered {before next : p.State} {model : PublicModel p} (reached : PublicReached p before model)
    {timestamp eff : time.Instant} {timed cfg : p.Iface} {synced : p.Sockets} {isIp changed swept : Bool} {entry mid : p.State}
    {answer : iface.PollResult} (run : StandaloneEgressRun p.driver p.tcp p.udp timestamp before eff timed cfg synced isIp entry
      mid changed swept answer next) :
    PublicQuiet (T := timed.stack.last_now) p before entry model (fun steps => ∃ acquiring first routes pull,
      EntrySockets p cfg (clockedSockets before.sockets timed.stack.last_now timed.clockMicros) acquiring first ∧ RoutesSteps p timed cfg routes ∧ PullSteps p cfg.stack first pull ∧
        steps = routes ++ pull) (PublicPulled p entry) := by
  have clocked := public_poll_clock_ran laws run.advance run.routes reached
  obtain ⟨iface, dev, set⟩ := entry
  obtain rfl : dev = before.dev := run.device
  cases run.entered with
  | matched same pull =>
    exact clocked.then (fun _ _ at_ _ => public_last_pull_ran laws (state := (before.withIface cfg).withSockets (clockedSockets before.sockets timed.stack.last_now timed.clockMicros)) pull at_
      (at_.synced_of_settled (.inr same))) fun x y a b => ⟨_, _, x, y, .matched same, a, b, rfl⟩
  | regular other boot sync pull =>
    exact (clocked.thenNone fun _ _ at_ _ => public_slow_sync_ran laws (state := (before.withIface cfg).withSockets (clockedSockets before.sockets timed.stack.last_now timed.clockMicros)) sync at_).then
      (fun _ _ at_ synced_ => public_last_pull_ran laws (state := (before.withIface cfg).withSockets synced) pull at_ synced_)
      fun x y a b => ⟨_, _, x, y, .regular other boot sync, a, b, rfl⟩
  | @acquiring _ _ _ _ _ _ first pulled _ other boot test sync refresh pull prepare =>
    exact (((clocked.thenNone fun _ _ at_ _ => public_sync_ran laws (state := (before.withIface cfg).withSockets (clockedSockets before.sockets timed.stack.last_now timed.clockMicros)) test sync at_).thenNone
      fun _ _ at_ synced_ => public_bootstrap_read_ran laws (state := (before.withIface cfg).withSockets synced) refresh at_
        synced_).then (made := fun steps => ∃ acquiring first routes pull, EntrySockets p cfg (clockedSockets before.sockets timed.stack.last_now timed.clockMicros) acquiring first ∧
          RoutesSteps p timed cfg routes ∧ PullSteps p cfg.stack first pull ∧ steps = routes ++ pull)
        (fun _ _ at_ synced_ => public_last_pull_ran laws (state := (before.withIface cfg).withSockets first) pull at_ synced_)
        fun x y a b => ⟨_, _, x, y, .acquiring other boot (prepared_of_parts test sync refresh), a, b, rfl⟩).thenNone
          fun _ _ at_ rests => (public_prepare_ran laws (state := ⟨iface, before.dev, pulled⟩) prepare at_).weaken
            (fun _ h => h) fun _ _ _ synced => ⟨synced, rests.2⟩

/-- The native steps of `poll_egress`, with its device calls and its list of the steps of IP. Its answer tells
of what the transports heard. -/
theorem PublicCall.pollEgress_made {before : p.State} {model : PublicModel p} (reached : PublicReached p before model)
    {timestamp : time.Instant} {answer : iface.PollResult} {next : p.State}
    (ran : iface.egress.InterfaceOf.poll_egress p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, next.toTuple)) :
    PublicPollMade (T := next.ifaceState.stack.last_now) (told := answer ≠ .None) p before next model
      (PublicCall.pollEgress (p := p) (before := before) timestamp answer next ran :
        PublicCall p before next).DeviceCalls
      (PublicCall.pollEgress (p := p) (before := before) timestamp answer next ran :
        PublicCall p before next).IpSteps
      (fun model => PublicSynced p next model ∧ LinkRestsOnRecord
        (PublicCall.pollEgress (p := p) (before := before) timestamp answer next ran : PublicCall p before next).Refused
        next model) := by
  obtain ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, noFull, _, _, run, answered, clear, order, _, _,
    again⟩ := poll_egress_answered ran
  have refused (full : noFull = false) :
      (PublicCall.pollEgress (p := p) (before := before) timestamp answer next ran : PublicCall p before next).Refused :=
    ⟨_, _, again, order, mt clear.mp (Bool.eq_false_iff.mp full)⟩
  have entered := public_standalone_egress_entered laws reached run
  have sent {m : PublicModel p} (at_ : PublicPollAt p entry m) (synced : PublicSynced p entry m) :=
    (egress_and_sweep laws (public_is_ip_medium run.medium) run.loop answered refused run.sweep
      (reached.standalone_entry_clock run) at_ synced).tells (answer_tells run.answer)
  rw [show mid.withSockets next.sockets = next from run.final.symm] at sent
  refine PublicPollMade.atEnd (PublicPollMade.then entered (fun _ _ at_ pulled => sent at_ pulled.1) ?_ ?_)
  · rintro _ _ ⟨rfl, dev⟩ ⟨writes, tx, rfl⟩
    exact ⟨eff, timed, writes, run.advance, dev ▸ tx, rfl⟩
  · rintro _ egress ⟨acquiring, first, routes, pull, sockets_, a, b, rfl⟩ c
    exact ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, answer, next, acquiring, first, routes, pull, egress,
      run, sockets_, a, b, c, rfl⟩

theorem PublicCall.pollEgress_joins {before : p.State} {model : PublicModel p} (reached : PublicReached p before model)
    {timestamp : time.Instant} {answer : iface.PollResult} {next : p.State}
    (ran : iface.egress.InterfaceOf.poll_egress p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, next.toTuple)) :
    (PublicCall.pollEgress (p := p) (before := before) timestamp answer next ran :
      PublicCall p before next).Steps model :=
  PublicPollMade.steps reached (PublicCall.pollEgress_made laws reached ran)

/-- The native steps of `tell_ip_addrs`: TCP is given the interface's clock, the sockets sync, and each layer hands up
what it owes. No transport asks IP to send in them. -/
theorem public_told_ran {before : p.State} {m : PublicModel p} (at_ : PublicPollAt p before m) {next : p.Iface}
    {told : p.Sockets}
    (ran : iface.InterfaceOf.tell_ip_addrs p.tcp p.udp before.ifaceState before.sockets = ok (next, told)) :
    PublicPollMade p before ((before.withIface next).withSockets told) m
      (PublicNoDevice before ((before.withIface next).withSockets told)) (TellSteps p before.ifaceState before.sockets)
      fun last => PublicPulled p ((before.withIface next).withSockets told) last ∧ PublicUnasked m last := by
  obtain ⟨synced, _, syncs, pull⟩ := tell_ip_addrs_ran ran
  obtain ⟨needs, test, sync⟩ := public_sync_sockets_of_run syncs
  obtain ⟨steps, made, chain⟩ := pull_phase_steps pull
  have device {a b c : p.State} : ∀ x y, PublicNoDevice a b x → PublicNoDevice b c y → PublicNoDevice a c (x ++ y) :=
    fun _ _ ⟨x, d⟩ ⟨y, e⟩ => ⟨by simp [x, y], e.trans d⟩
  have heard : PublicPollRan p before (before.withSockets synced) m (PublicNoDevice before (before.withSockets synced))
      fun last => PublicSynced p (before.withSockets synced) last ∧ PublicBookStill m last := by
    refine (laws.clock (before := before) (advance_time_still rfl) m at_).then (fun m' at' still => ?_) device
    cases needs with
    | false =>
      obtain rfl := Library.ok_inj sync
      exact .still at' ⟨at'.synced_of_settled (.inl test), still⟩
    | true =>
      exact (laws.slowSync (before := before.withSockets
        (clockedSockets before.sockets before.ifaceState.stack.last_now before.ifaceState.clockMicros)) sync m' at').weaken (fun _ h => h) fun _ _ _ h => ⟨h.1, still.trans h.2.1⟩
  have pulled := heard.then (e₂ := fun last => (PublicPulled p ((before.withIface next).withSockets told) last ∧
      PublicUnasked m last) ∧ PublicReceived m last)
    (fun m' at' here => (laws.pullPhase pull m' at' here.1).weaken (fun _ h => h) fun _ _ _ h =>
      have all := here.2.received.trans h.2
      ⟨⟨⟨h.1, at'.pull_phase_places pull⟩, all.unasked⟩, all⟩) device
  exact PublicPollRan.still_ at_ pulled chain made.idle ⟨synced, syncs, made⟩ (fun _ _ h => h) made.others

#print axioms PublicCall.poll_joins
#print axioms PublicCall.pollEgress_joins
#print axioms public_told_ran

end StackGlue.Poll
