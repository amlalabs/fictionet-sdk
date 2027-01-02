import StackProofs.Top.Glue.PollBetween
import StackProofs.Top.Glue.PollPublicPollJoinStackDrain
import StackProofs.Top.Glue.PollPublicPollJoinPrefix
import StackProofs.Top.Glue.PollPublicPollJoinEnd
import StackProofs.Top.Glue.PollPublicPollJoinSettled

/-! # The egress loop of a poll, by one induction over its native run

What the layers heard in it is told by the marks of the sockets. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

section Loop

variable (laws : PublicPollStepLaws p) {now : fictionet_core.Time} {isIp udpEmpty tcpIdle : Bool}

include laws

private theorem lower_step_sent {start : p.State} {dev : p.D} {stack : stackOn! p.link p.ip} {went : iface.Went}
    (run : iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver start.ifaceState.stack now start.dev = ok (went, stack, dev))
    {m : PublicModel p} (at_ : PublicPollAt p start m) (here : PublicInPhase p isIp start m) :
    ∃ calls, lowerStepCalls p.driver now start.ifaceState.stack start.dev = ok calls ∧
      PublicSent p now start ⟨{ start.ifaceState with stack }, dev, start.sockets⟩ m (· = [lowerStep p start stack calls])
        (PublicInPhase p isIp ⟨{ start.ifaceState with stack }, dev, start.sockets⟩) := by
  obtain ⟨calls, made, chain⟩ := lowerStepCalls_ran run
  have none_ : ipCallsUnits (ipCallsOf [lowerStep p start stack calls]) = [] := by
    rw [ipCallsOf_one]; exact ipCallsUnits_none (lowerStepCalls_no_unit made)
  refine ⟨calls, made, PublicPollRan.booked (w := PublicUnasked m) (steps := [lowerStep p start stack calls]) at_
    ((laws.lowerStep run here.settled m at_).weaken (fun _ h => h)
      fun _ base _ sent => ⟨⟨here.keep rfl base, laws.lower_settled run at_ here.settled⟩, ?_, sent.2⟩)
      (by rw [ipCallsOf_one]; exact chain) rfl
    (fun _ _ h => ⟨⟨⟨h.1.synced, h.1.medium⟩, h.1.settled⟩, h.2⟩)
    fun saw unasked sent => ⟨_, rfl, .one saw.follows
      (state_stands at_ rfl rfl (fun _ is_ => by cases is_; exact here.settled) sent unasked)
      (.inl (NoFrameCame.sent.unread saw.device saw.frames)),
      .none (by rw [List.map_singleton, unasked.units, none_, List.append_nil])
        (by rw [saw.follows.ended]; exact List.prefix_append ..)
        (at_.accepted_grows saw.there saw.follows) (at_.none_sent saw.there saw.follows unasked.units) (by simp)⟩⟩
  unfold PublicSentBy
  rw [ipCallsOf_one]
  exact sent.1 _ (lowerStepCalls_sent made)

/-- Every clock is set before the transports' turn between two frames. -/
private theorem clocks_sent {start clocked : p.State} (run : BetweenClocked start clocked) {m : PublicModel p}
    (at_ : PublicPollAt p start m) (here : PublicInPhase p isIp start m) :
    PublicSent p now start clocked m (· = [⟨.clocks, [stackCall .clocks start.ifaceState.stack clocked.ifaceState.stack]⟩])
      (PublicAtTurn p isIp clocked) := by
  refine .quiet (PublicPollRan.still_ at_ ((laws.between run here.settled m at_ here.synced).weaken (fun _ h => h)
    fun _ base _ ⟨synced, received, ready⟩ => ⟨⟨synced, ready, by rw [base]; exact here.medium⟩, received⟩) ?_ ?_ rfl
    fun _ _ h => ⟨h.synced, { h.ready with }, h.medium⟩)
  · obtain ⟨_, ticks, drops⟩ := run
    rw [ipCallsOf_one]; exact .one (.clocks ticks drops)
  · rw [ipCallsOf_one]; exact List.forall_mem_singleton.mpr (IpOp.plain.idle trivial)

omit laws in
/-- The model says nothing of which side had the last frame. -/
theorem PublicReached.gaveBetween {s : p.State} {m : PublicModel p} (reached : PublicReached p s m) :
    PublicReached p s.gaveBetween m :=
  { reached with lower := { reached.lower with
      lower := reached.lower.lower.imp (fun staged => { staged with }) fun aligned => { aligned with }
      ready := { reached.lower.ready with }
      sources := { reached.lower.sources with }
      held := { reached.lower.held with } } }

/-- The transports' turn between two frames of the layers below. -/
private theorem between_sent {start out : p.State} {went : iface.Went}
    (run : betweenFrames isIp p.driver now p.tcp p.udp start = ok (went, out)) {m : PublicModel p}
    (at_ : PublicPollAt p start m) (here : PublicInPhase p isIp start m) :
    PublicSent p now start out m (BetweenSteps p isIp now start) (PublicInPhase p isIp out) := by
  cases between_ran.mp run with
  | still asks none_ => exact (PublicSent.still at_ here).map fun _ nothing => (show _ = [] from nothing) ▸ .still asks none_
  | @turn _ _ mid _ sent asks some_ left clocked turned =>
    have turn : PublicSent p now start mid m (BetweenSteps p isIp now start) (PublicInPhase p isIp mid) :=
      (PublicSent.then (clocks_sent laws clocked at_ here) (fun _ _ at_ turn => public_turn_sent laws turned at_ turn)
        fun _ _ one made => one ▸ .turn asks some_ left clocked made).weaken (fun _ h => h) fun _ _ _ h => h.inPhase
    cases sent with
    | false => exact turn
    | true =>
      exact turn.thenNone fun m _ at_ here => .quiet (PublicPollRan.madeNone at_ ⟨m, [], .refl m, ⟨rfl, rfl⟩, rfl,
        (fun _ here => nomatch here), (fun _ here => nomatch here), (fun _ here => nomatch here), rfl, .of_none rfl rfl (.refl _),
        .same rfl rfl rfl rfl, PublicReached.gaveBetween at_, ⟨⟨here.synced, here.medium⟩, here.settled⟩, .same⟩)

/-- One step of the drain. -/
private theorem drain_step_sent {start out : p.State} {went : iface.Went}
    (run : drainStep isIp p.driver now p.tcp p.udp start = ok (went, out)) {m : PublicModel p}
    (at_ : PublicPollAt p start m) (here : PublicInPhase p isIp start m) :
    PublicSent p now start out m (DrainStepMade p isIp now start) fun next =>
      PublicInPhase p isIp out next ∧ (went = .Nothing → Eased out.ifaceState.stack → PublicDrained p now out) := by
  obtain ⟨⟨gave, mid⟩, first, second⟩ := Library.bind_ok_inv run
  have between : PublicSent p now start mid m
      (StepsWhen (start.ifaceState.stack.own_last = true) (BetweenSteps p isIp now start)) (PublicInPhase p isIp mid) := by
    have asked := first
    unfold transportsFirst at asked
    split at asked
    · exact (between_sent laws asked at_ here).map fun _ made => ⟨fun _ => made, fun no => absurd ‹_› no⟩
    · cases Library.ok_inj asked
      exact (PublicSent.still at_ here).map fun _ none_ => ⟨fun yes => absurd yes ‹_›, fun _ => none_⟩
  refine between.then (made₂ := StepsWhen (gave = .Nothing) (LowerStepMade p now mid)) (fun _ _ at_ here => ?_)
    fun _ _ a b => ⟨_, _, _, _, first, a, b, rfl⟩
  cases gave with
  | Nothing =>
    have frame : lowerFrame p.driver now mid = ok (went, out) := second
    obtain ⟨⟨_, _, _⟩, step, same⟩ := Library.bind_ok_inv frame
    cases Library.ok_inj same
    obtain ⟨_, made, ran⟩ := lower_step_sent laws step at_ here
    exact (ran.map fun _ one => ⟨fun _ => ⟨_, _, _, _, step, made, one⟩, fun no => (no rfl).elim⟩).weaken (fun _ h => h)
      fun _ _ _ after => ⟨after, fun none_ eased => ⟨_, _, at_, here.settled, none_ ▸ frame, eased⟩⟩
  | _ => cases Library.ok_inj second; exact (PublicSent.still at_ ⟨here, nofun⟩).map fun _ none_ => ⟨nofun, fun _ => none_⟩

/-- **The drain**, up to its first step that sent nothing. -/
theorem lower_drain_sent {start out : p.State} {before changed : Bool} {went : iface.Went}
    (run : LowerDrain isIp p.driver now p.tcp p.udp start before went out changed) {m : PublicModel p}
    (at_ : PublicPollAt p start m) (here : PublicInPhase p isIp start m) :
    PublicSent p now start out m (DrainSteps p isIp now start) fun next =>
      PublicInPhase p isIp out next ∧ (went = .Nothing → PublicDrained p now out) := by
  induction run generalizing m with
  | idle step eased =>
    exact ((drain_step_sent laws step at_ here).weaken (fun _ h => h) fun _ _ _ h => ⟨h.1, fun none_ => h.2 none_ eased⟩).map
      fun _ made => .last step (by simp [GoesOn, eased.not_pressed]) made
  | stop step none_ some_ =>
    exact ((drain_step_sent laws step at_ here).weaken (fun _ h => h) fun _ _ _ h => ⟨h.1, fun yes => absurd yes some_⟩).map
      fun _ made => .last step (by simp [GoesOn, none_, some_]) made
  | sent step _ ih | dropped step _ _ ih =>
    exact (drain_step_sent laws step at_ here).then (fun _ _ at_ after => ih at_ after.1)
      fun _ _ made then_ => .next step (by simp [GoesOn, *]) made then_

/-- What IP owes the host itself, settled at the head of a phase. -/
private theorem inside_sent {start settled : p.State} (run : PhaseSettles p.tcp p.udp start settled) {m : PublicModel p}
    (at_ : PublicPollAt p start m) (here : PublicInLoop p isIp start m) :
    PublicSent p now start settled m (· = [settleStep p start settled]) (PublicInPhase p isIp settled) := by
  have chain : IpCallsRan (ipCallsOf [settleStep p start settled]) start.ifaceState.stack.ip settled.ifaceState.stack.ip := by
    cases run with
    | mk call => rw [ipCallsOf_one]; exact .one (.settles call)
  refine .quiet (PublicPollRan.idle_ at_ ((laws.inside run m at_ here.synced).weaken (fun _ h => h)
    fun _ base _ h => ⟨⟨⟨h.1, by rw [base]; exact here.medium⟩, h.2.2.1⟩, h.2.1.toPublicNoneSent⟩) chain ?_ rfl
    (fun _ _ h => ⟨⟨h.synced, h.medium⟩, h.settled⟩) fun saw _ unasked units sent unsent => ⟨_, rfl,
      .one saw.follows (state_stands at_ rfl rfl (fun _ is_ => by cases is_) sent unasked)
      (.inl (NoFrameCame.noDevice.unread saw.device saw.frames)),
      .none units (by rw [saw.follows.ended]; exact List.prefix_append ..) (at_.accepted_grows saw.there saw.follows) unsent
        (by simp)⟩)
  rw [ipCallsOf_one]
  intro call listed
  obtain rfl := List.mem_singleton.mp listed
  exact IpOp.plain.idle trivial

/-- One native round, with its list. It starts ready for a turn, and is ready again when it goes on. -/
private theorem round_sent {start : p.State} {prior : Bool} {result : EgressAdvance p.State}
    (run : egressRound isIp udpEmpty tcpIdle p.driver now p.tcp p.udp start prior = ok result) {m : PublicModel p}
    (at_ : PublicPollAt p start m) (turn : PublicAtTurn p isIp start m) :
    match result with
    | .next next _ => PublicSent p now start next m
        (RoundSteps p isIp udpEmpty tcpIdle now start prior) (PublicAtTurn p isIp next)
    | .stop out _ _ => PublicSent p now start out m
        (RoundSteps p isIp udpEmpty tcpIdle now start prior) (PublicInLoop p isIp out) := by
  unfold egressRound egressRoundBody at run
  obtain ⟨tick, clock, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj clock
  obtain ⟨due, asked, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨udpState, waits⟩, waiting, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨rfl, read⟩ : udpState = start.sockets.udp ∧
      (if udpEmpty then ok false else if core.option.Option.is_none start.sockets.udp.udp.send_error then
        sockets.udp.UdpSockets.waiting p.udp start.sockets.udp else ok false) = ok waits := by
    cases udpEmpty with
    | true =>
      simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at waiting ⊢
      exact ⟨waiting.1.symm, waiting.2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at waiting ⊢
      obtain ⟨_, read, waiting⟩ := Library.bind_ok_inv waiting
      simp only [ok.injEq, Prod.mk.injEq] at waiting
      exact ⟨waiting.1.symm, waiting.2 ▸ read⟩
  have asks : RoundDue p udpEmpty tcpIdle start due waits := ⟨asked, read⟩
  let clockedState := start.withTcp { start.sockets.tcp with now := start.ifaceState.stack.last_now }
  have clocked : PublicSent p now start clockedState m (PublicNoSteps p) (PublicAtTurn p isIp clockedState) :=
    .quiet (at_.tcpFacade_ran (next := { start.sockets.tcp with now := start.ifaceState.stack.last_now }) rfl
      ⟨turn.synced, { turn.ready with }, turn.medium⟩)
  by_cases active : (due || waits) = true
  · rw [ite_eq_left active] at run
    obtain ⟨⟨went, face, dev, set, _⟩, turned, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have after : PublicSent p now start ⟨face, dev, set⟩ m (RoundSteps p isIp udpEmpty tcpIdle now start prior)
        (PublicAtTurn p isIp ⟨face, dev, set⟩) :=
      (clocked.noneThen fun _ _ at_ turn =>
        public_turn_sent laws (start := clockedState) (after := ⟨face, dev, set⟩) turned at_ turn).map
          fun _ made => .turn asks active made
    cases went with
    | Sent => cases Library.ok_inj run; exact after
    | _ => cases Library.ok_inj run; exact after.weaken (fun _ h => h) fun _ _ _ h => h.inPhase.toPublicInLoop
  · rw [ite_eq_right active] at run
    cases Library.ok_inj run
    obtain ⟨rfl, rfl⟩ : due = false ∧ waits = false := by simpa using active
    exact (clocked.weaken (fun _ h => h) fun _ _ _ h => h.inPhase.toPublicInLoop).map fun _ none_ =>
      (show _ = [] from none_) ▸ .idle asks

private theorem rounds_sent {start out : p.State} {before changed : Bool} {ended : EgressEnd}
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle p.driver now p.tcp p.udp) start before out changed ended)
    {m : PublicModel p} (at_ : PublicPollAt p start m) (turn : PublicAtTurn p isIp start m) :
    PublicSent p now start out m
      (RoundsSteps p isIp udpEmpty tcpIdle now start before) (PublicInLoop p isIp out) := by
  induction run generalizing m with
  | stop done => exact PublicPollMade.map (round_sent laws done at_ turn) fun _ h => .stop done h
  | next advanced _ ih =>
    exact PublicSent.then (round_sent laws advanced at_ turn) (fun _ _ at_ turn => ih at_ turn)
      fun _ _ a b => .next advanced a b

private theorem phase_sent {start out : p.State} {before changed resume : Bool}
    (run : PhaseRun p.driver now p.tcp p.udp isIp udpEmpty tcpIdle start before out changed resume)
    {m : PublicModel p} (at_ : PublicPollAt p start m) (here : PublicInLoop p isIp start m) :
    PublicSent p now start out m
      (PhaseSteps p isIp udpEmpty tcpIdle now start before) (PublicInLoop p isIp out) := by
  obtain ⟨settled, mid, marked, ended, settles, run, ends⟩ := run
  suffices first : ∀ {m : PublicModel p}, PublicPollAt p settled m → PublicInPhase p isIp settled m →
      PublicSent p now settled mid m
        (UntilBlockedSteps p isIp udpEmpty tcpIdle now settled before) (PublicInLoop p isIp mid) by
    exact (inside_sent laws settles at_ here).then (made₂ := fun steps => ∃ first calls,
        UntilBlockedSteps p isIp udpEmpty tcpIdle now settled before first ∧ ended.ipCalls p.udp mid = ok calls ∧
          steps = first ++ [lookupsStep p mid out calls])
      (fun _ _ at_ here => (first at_ here).then (fun _ _ at_ here => public_end_sent laws ends at_ here)
        fun x _ made ⟨calls, listed, same⟩ => ⟨x, calls, made, listed, by rw [same]⟩)
      (fun _ _ one ⟨_, _, made, listed, same⟩ =>
        ⟨_, _, _, _, _, _, _, _, settles, run, made, ends, listed, by rw [one, same]; rfl⟩)
  intro m at_ here
  cases run with
  | full drain | again drain =>
    exact ((lower_drain_sent laws drain at_ here).weaken (fun _ h => h) fun _ _ _ h => h.1.toPublicInLoop).map fun steps made =>
      ⟨_, _, _, steps, [], drain, made, ⟨nofun, fun _ => rfl⟩, (List.append_nil _).symm⟩
  | @ready mid _ _ _ _ _ drain turns =>
    have drained := (lower_drain_sent laws drain at_ here).weaken (e := PublicAtTurn p isIp mid) (fun _ h => h)
      fun _ _ at_ h => ⟨h.1.synced, (h.2 rfl).ready laws at_, h.1.medium⟩
    exact PublicSent.then drained (fun _ _ at_ turn => rounds_sent laws turns at_ turn)
      fun _ _ a b => ⟨_, _, _, _, _, drain, a, ⟨fun _ => b, fun no => (no rfl).elim⟩, rfl⟩

private theorem resume_sent {start out : p.State} (run : ResumeRun p.driver now p.tcp p.udp isIp start out)
    {m : PublicModel p} (at_ : PublicPollAt p start m) (here : PublicInLoop p isIp start m) :
    PublicSent p now start out m (ResumeSteps p isIp now start) (PublicInLoop p isIp out) := by
  have pulled_sent {s : p.State} {face : p.Iface} {set : p.Sockets} {quiet : Bool}
      (pulled : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp s.ifaceState s.sockets = ok (quiet, face, set))
      {m : PublicModel p} (at_ : PublicPollAt p s m) (here : PublicInLoop p isIp s m) :
      PublicSent p now s ⟨face, s.dev, set⟩ m (PullSteps p s.ifaceState.stack s.sockets)
        (PublicInLoop p isIp ⟨face, s.dev, set⟩) :=
    .quiet ((public_pull_phase_ran laws pulled at_ here.synced).weaken (fun _ h => h) fun _ base _ synced =>
      ⟨synced, by rw [base]; exact here.medium⟩)
  induction run generalizing m with
  | stop pulled phase =>
    exact (pulled_sent pulled at_ here).then (fun _ _ at_ here => phase_sent laws phase at_ here)
      fun _ _ listed made => .stop pulled listed phase made
  | again pulled phase _ ih =>
    exact ((pulled_sent pulled at_ here).then (made := fun steps => ∃ pull made, PullSteps p _ _ pull ∧
      PhaseSteps p isIp false false now _ true made ∧ steps = pull ++ made)
      (fun _ _ at_ here => phase_sent laws phase at_ here)
        fun x y listed made => ⟨x, y, listed, made, rfl⟩).then (fun _ _ at_ here => ih at_ here)
          fun _ _ ⟨_, _, listed, made, same⟩ rest => same ▸ .again pulled listed phase made rest

/-- The whole egress loop: each frame written, in order, what each layer did, and its list of
the steps of IP with the owed messages they sent. -/
theorem public_egress_loop_ran {before after : p.State} {marked changed : Bool}
    (medium : isIp = isIpMediumBool before.ifaceState.stack.link.medium)
    (run : EgressLoopRun p.driver now p.tcp p.udp isIp udpEmpty before after marked changed) {m : PublicModel p}
    (at_ : PublicPollAt p before m) (synced : PublicSynced p before m) :
    PublicSent p now before after m (EgressSteps p isIp udpEmpty now before marked) (PublicSynced p after) := by
  have here : PublicInLoop p isIp before m := ⟨synced, medium.trans (by rw [at_.lower.medium])⟩
  obtain ⟨idle, middle, resume, choice, phase, rest⟩ := run
  have begun : PublicSent p now before before.begun m (PublicNoSteps p) (PublicInLoop p isIp before.begun) :=
    .quiet (at_.withTurns_ran _ _ ⟨here.synced, here.medium⟩)
  have first := begun.noneThen fun _ _ at_ here => phase_sent laws phase at_ here
  have whole : PublicSent p now before after m (EgressSteps p isIp udpEmpty now before marked) (PublicInLoop p isIp after) := by
    cases resume with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at rest
      subst rest
      exact first.map fun steps h => ⟨idle, _, _, _, steps, [], choice, phase, h, ⟨nofun, fun _ => rfl⟩, (List.append_nil _).symm⟩
    | true =>
      simp only [↓reduceIte] at rest
      exact first.then (fun _ _ at_ here => resume_sent laws rest at_ here) fun x y a b =>
        ⟨idle, _, _, _, x, y, choice, phase, a, ⟨fun _ => b, fun no => (no rfl).elim⟩, rfl⟩
  exact whole.weaken (fun _ h => h) fun _ _ _ h => h.synced

end Loop

#print axioms public_egress_loop_ran

end StackGlue.Poll
