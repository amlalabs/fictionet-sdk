import StackProofs.Top.Glue.PollPublicPollJoinPrefix
import StackProofs.Top.Glue.PollPublicPollJoinSent
import StackProofs.Top.Glue.PollReportMarksEgress

/-! # The egress loop of a poll, by one induction over its native run

The answers of the pulls inside the loop are not read; its bit is set where one is made. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- What holds between two rounds, besides the state. -/
structure PublicInLoop (p : PublicProfile) (isIp : Bool) (state : p.State) (m : PublicModel p) : Prop where
  synced : PublicSynced p state m
  medium : isIp = isIpMediumBool m.base.medium

theorem PublicAtTurn.inLoop {isIp : Bool} {state : p.State} {m : PublicModel p} (turn : PublicAtTurn p isIp state m) :
    PublicInLoop p isIp state m := ⟨turn.synced, turn.medium⟩

/-- A step of the stack and the device keeps what the loop knows of the sockets. -/
private theorem PublicInLoop.keep {isIp : Bool} {a b : p.State} {m next : PublicModel p}
    (here : PublicInLoop p isIp a m) (sockets : b.sockets = a.sockets) (base : next.base = m.base) : PublicInLoop p isIp b next :=
  ⟨by unfold PublicSynced; rw [sockets, base]; exact here.synced, by rw [base]; exact here.medium⟩

/-- The turn of the lookups starts with the model of the state it started from. -/
private theorem lookups_stand {start : p.State} {face : p.Iface} {set : p.Sockets} {calls : List (IpCallAt p.ip)}
    {m next : PublicModel p} (at_ : PublicPollAt p start m) (unasked : PublicUnasked m next) :
    PublicStepRow.Stands ⟨⟨.lookups ⟨start.ifaceState, start.sockets, face, set⟩, calls⟩, m, next⟩ where
  starts _ is_ := Option.some.inj is_ ▸ ⟨start.dev, at_⟩
  transport _ is_ := nomatch is_
  alone _ is_ := nomatch is_
  still := nofun
  unasked _ := unasked

/-- What the turn of the lookups calls IP with sends nothing and gives it no unit. -/
private theorem settle_idle {ended : EgressEnd} {start : p.State} {calls : List (IpCallAt p.ip)}
    (listed : ended.ipCalls p.udp start = ok calls) : ∀ call ∈ calls, call.Idle := by
  intro call mem
  obtain rfl | ⟨_, rfl⟩ := EgressEnd.ipCalls_told listed
  · cases mem
  · obtain rfl := List.mem_singleton.mp mem; exact IpOp.plain.idle trivial

section Loop

variable (laws : PublicPollStepLaws p) {now : time.Instant} {isIp udpEmpty tcpIdle : Bool}

include laws

private theorem lower_step_sent {s : p.Iface} {dev dev' : p.D} {set : p.Sockets} {stack : stackOn! p.link p.ip}
    {went : iface.Went} (run : iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver s.stack now dev = ok (went, stack, dev'))
    {m : PublicModel p} (at_ : PublicPollAt p ⟨s, dev, set⟩ m) (here : PublicInLoop p isIp ⟨s, dev, set⟩ m) :
    ∃ calls, lowerStepCalls p.driver now s.stack dev = ok calls ∧
      PublicSent p now ⟨s, dev, set⟩ ⟨{ s with stack }, dev', set⟩ m (· = [lowerStep p ⟨s, dev, set⟩ stack calls])
        (PublicInLoop p isIp ⟨{ s with stack }, dev', set⟩) := by
  obtain ⟨calls, made, chain⟩ := lowerStepCalls_ran run
  have none_ : ipCallsUnits (ipCallsOf [lowerStep p ⟨s, dev, set⟩ stack calls]) = [] := by
    rw [ipCallsOf_one]; exact ipCallsUnits_none fun call here => (lowerStepCalls_fit made call here).2
  refine ⟨calls, made, PublicPollRan.booked (w := PublicUnasked m)
    (steps := [lowerStep p ⟨s, dev, set⟩ stack calls]) at_ ((laws.lowerStep (before := ⟨s, dev, set⟩) run m at_).weaken (fun _ h => h)
      fun _ base _ sent => ⟨here.keep rfl base, ?_, sent.2⟩) (by rw [ipCallsOf_one]; exact chain) rfl
    (fun _ _ h => ⟨⟨h.1.synced, h.1.medium⟩, h.2⟩)
    fun saw unasked => ⟨_, rfl, .one saw.follows
      ⟨fun _ is_ => by cases is_; exact ⟨dev, at_⟩, fun _ is_ => (by cases is_), fun _ is_ => (by cases is_), nofun, fun _ => unasked⟩
      (NoFrameCame.sent.unread saw.device saw.frames),
      .none (by rw [List.map_singleton, unasked.units, none_, List.append_nil]) (by rw [saw.follows.ended]; exact List.prefix_append ..)
        (at_.accepted_grows saw.there saw.follows) (at_.none_sent saw.there saw.follows unasked.units) (by simp)⟩⟩
  unfold PublicSentBy
  rw [ipCallsOf_one]
  exact sent.1 _ (lowerStepCalls_sent made)

private theorem lower_drain_sent {s : p.Iface} {stack stack' : stackOn! p.link p.ip} {dev dev' : p.D} {set : p.Sockets}
    {marked continues changed : Bool} (run : LowerDrain p.driver now stack dev marked stack' dev' continues changed)
    {m : PublicModel p} (at_ : PublicPollAt p ⟨{ s with stack }, dev, set⟩ m)
    (here : PublicInLoop p isIp ⟨{ s with stack }, dev, set⟩ m) :
    PublicSent p now ⟨{ s with stack }, dev, set⟩ ⟨{ s with stack := stack' }, dev', set⟩ m
      (LowerSteps p now ⟨{ s with stack }, dev, set⟩)
      (PublicInLoop p isIp ⟨{ s with stack := stack' }, dev', set⟩) := by
  induction run generalizing m with
  | idle step | retry step | blocked step =>
    obtain ⟨_, made, ran⟩ := lower_step_sent laws (s := { s with stack := _ }) step at_ here
    exact ran.map fun _ h => h ▸ .last step (by exact nofun) made
  | sent step _ ih =>
    obtain ⟨_, made, ran⟩ := lower_step_sent laws (s := { s with stack := _ }) step at_ here
    refine ran.then (fun _ _ at_ here => ih at_ here) ?_
    rintro _ _ rfl then_
    exact .sent step made then_

/-- A drain that goes on is ready for a turn. -/
private theorem lower_drain_ready {start : p.State} {stack : stackOn! p.link p.ip} {dev : p.D} {marked changed : Bool}
    (run : LowerDrain p.driver now start.ifaceState.stack start.dev marked stack dev true changed)
    {m : PublicModel p} (at_ : PublicPollAt p start m) (here : PublicInLoop p isIp start m) :
    PublicSent p now start ⟨{ start.ifaceState with stack }, dev, start.sockets⟩ m
      (LowerSteps p now start)
      (PublicAtTurn p isIp ⟨{ start.ifaceState with stack }, dev, start.sockets⟩) :=
  (lower_drain_sent laws (s := start.ifaceState) (set := start.sockets) run at_ here).weaken (fun _ h => h)
    fun _ _ after here => ⟨here.synced, laws.drainReady at_.lower.ready at_.lower.maxTime run after, here.medium⟩

private theorem pull_quiet {start : p.State} {tick : U64} {next : p.UdpTable}
    (clock : Stack.impl.last_now p.link.mem p.ip.mem start.ifaceState.stack = ok tick)
    {handed : Bool} (run : sockets.udp.UdpSockets.pull_all p.udp start.sockets.udp tick = ok (handed, next)) {m : PublicModel p}
    (at_ : PublicPollAt p start m) (here : PublicInLoop p isIp start m) {e : PublicModel p → Prop}
    (keeps : ∀ next', next'.base = m.base → PublicPollAt p (start.withUdp next) next' →
      PublicInLoop p isIp (start.withUdp next) next' → e next') :
    PublicSent (told := True) p now start (start.withUdp next) m (PublicNoSteps p) e := by
  obtain rfl := Library.ok_inj clock
  exact .quiet (((PublicPollRan.madeNone at_ (laws.udpPull run m at_ here.synced)).weaken (fun _ h => h)
    fun n base at_ synced => keeps n base at_ ⟨synced, by rw [base]; exact here.medium⟩).tells fun _ => trivial)

/-- What a phase does last, with the call on IP it makes. -/
private theorem settle_sent {start out : p.State} {ended : EgressEnd} {marked : Bool} {answer : Bool × Bool}
    (run : ended.settle p.tcp p.udp start marked = ok (answer, out)) {m : PublicModel p} (at_ : PublicPollAt p start m)
    (here : PublicInLoop p isIp start m) :
    PublicSent p now start out m
      (fun steps => ∃ calls, ended.ipCalls p.udp start = ok calls ∧
        steps = [⟨.lookups ⟨start.ifaceState, start.sockets, out.ifaceState, out.sockets⟩, calls⟩])
      (PublicInLoop p isIp out) := by
  obtain ⟨calls, listed, ran⟩ := EgressEnd.settle_calls run
  refine .quiet (PublicPollRan.idle_
    (steps := [⟨.lookups ⟨start.ifaceState, start.sockets, out.ifaceState, out.sockets⟩, calls⟩]) at_
    ((laws.settle run m at_ here.synced).weaken (fun _ h => h)
    fun _ base _ h => ⟨⟨h.1, by rw [base]; exact here.medium⟩, h.2⟩)
    (by rw [ipCallsOf_one]; exact ran) (by rw [ipCallsOf_one]; exact settle_idle listed) ⟨_, listed, rfl⟩
    (fun _ _ h => ⟨h.synced, h.medium⟩) fun saw _ unasked units unsent => ⟨_, rfl, .one saw.follows (lookups_stand at_ unasked)
      (NoFrameCame.noDevice.unread saw.device saw.frames),
      .none units (by rw [saw.follows.ended]; exact List.prefix_append ..) (at_.accepted_grows saw.there saw.follows) unsent
        (by simp)⟩)

/-- UDP's pull after a retry. -/
private theorem pulled_sent {start : p.State} {set : p.Sockets} (run : udpPulled p.udp start = ok set)
    {m : PublicModel p} (at_ : PublicPollAt p start m) (here : PublicInLoop p isIp start m) :
    PublicSent (told := True) p now start (start.withSockets set) m (PublicNoSteps p)
      (PublicInLoop p isIp (start.withSockets set)) := by
  obtain ⟨_, _, _, clock, pulled, rfl⟩ := udpPulled_ran run
  exact pull_quiet laws clock pulled at_ here fun _ _ _ h => h

/-- The pull after a retry, made or left out. -/
private theorem retry_pull_sent {start : p.State} {set : p.Sockets} (run : pullAfterRetry p.udp start = ok set)
    {m : PublicModel p} (at_ : PublicPollAt p start m) (here : PublicInLoop p isIp start m) :
    PublicSent (told := True) p now start (start.withSockets set) m (PublicNoSteps p)
      (PublicInLoop p isIp (start.withSockets set)) := by
  obtain ⟨_, rfl⟩ | ⟨_, pulled⟩ := pullAfterRetry_pulled run
  · exact .quiet (PublicPollMade.tells (.still at_ here) fun _ => trivial)
  · exact pulled_sent laws pulled at_ here

private theorem expire_sent {start : p.State} {ip : StackEffect.StackIp p.ip}
    (ended : fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem p.ip) start.ifaceState.stack.ip
      start.ifaceState.stack.last_now = ok ip) {m : PublicModel p}
    (at_ : PublicPollAt p start m) (here : PublicInLoop p isIp start m) :
    PublicSent p now start (start.withIp ip) m
      (· = [⟨.expire, [⟨.expire, start.ifaceState.stack.last_now, start.ifaceState.stack.ip, ip⟩]⟩])
      (PublicInLoop p isIp (start.withIp ip)) := by
  refine .quiet (PublicPollRan.still_ at_ ((laws.expire ended m at_).weaken (fun _ h => h)
    fun _ base _ sent => ⟨here.keep rfl base, sent⟩) (by rw [ipCallsOf_one]; exact .one (.expire ended)) ?_ rfl
    fun _ _ h => ⟨h.synced, h.medium⟩)
  intro call listed
  rw [ipCallsOf_one] at listed
  obtain rfl := List.mem_singleton.mp listed
  exact IpOp.plain.idle trivial

/-- One native round, with its list. It starts ready for a turn, and is ready again when it goes on. What was
heard in it is told by the marks or by its bit. -/
private theorem round_sent {start : p.State} {prior : Bool} {result : EgressAdvance p.State}
    (run : egressRound isIp udpEmpty tcpIdle p.driver now p.tcp p.udp start prior = ok result) {m : PublicModel p}
    (at_ : PublicPollAt p start m) (turn : PublicAtTurn p isIp start m) :
    match result with
    | .next next bit => PublicSent (told := SocketsMarked next.sockets ∨ bit = true) p now start next m
        (RoundSteps p isIp udpEmpty tcpIdle now start prior) (PublicAtTurn p isIp next)
    | .stop out bit _ => PublicSent (told := SocketsMarked out.sockets ∨ bit = true) p now start out m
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
      ⟨turn.synced, turn.ready, turn.medium⟩)
  by_cases active : (due || waits) = true
  · rw [ite_eq_left active] at run
    obtain ⟨⟨went, iface1, dev1, sockets1, _⟩, turned, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have afterTurn : PublicSent p now start ⟨iface1, dev1, sockets1⟩ m (TurnSteps p isIp now due waits prior clockedState)
        (PublicAtTurn p isIp ⟨iface1, dev1, sockets1⟩) :=
      clocked.noneThen fun _ _ at_ turn =>
        public_turn_sent laws (start := clockedState) (after := ⟨iface1, dev1, sockets1⟩) turned at_ turn
    have stopped : PublicSent p now start ⟨iface1, dev1, sockets1⟩ m (TurnSteps p isIp now due waits prior clockedState)
        (PublicInLoop p isIp ⟨iface1, dev1, sockets1⟩) :=
      afterTurn.weaken (fun _ h => h) fun _ _ _ h => h.inLoop
    have alone (no : went ≠ .Retry) (steps : List (IpStepMade p.ip p.TransportTurn))
        (made : TurnSteps p isIp now due waits prior clockedState steps) :
        RoundSteps p isIp udpEmpty tcpIdle now start prior steps := by
      have whole := RoundSteps.turn (after := ⟨iface1, dev1, sockets1⟩) asks active turned made (lower := [])
        ⟨fun yes => (no yes).elim, fun _ => rfl⟩
      rwa [List.append_nil] at whole
    cases went with
    | Sent => cases Library.ok_inj run; exact (afterTurn.map (alone (by exact nofun))).tells .inl
    | Full | Nothing => cases Library.ok_inj run; exact (stopped.map (alone (by exact nofun))).tells .inl
    | Retry =>
      have joined (x y : List (IpStepMade p.ip p.TransportTurn)) (made : TurnSteps p isIp now due waits prior clockedState x)
          (low : LowerSteps p now ⟨iface1, dev1, sockets1⟩ y) : RoundSteps p isIp udpEmpty tcpIdle now start prior (x ++ y) :=
        .turn (after := ⟨iface1, dev1, sockets1⟩) asks active turned made ⟨fun _ => low, fun no => (no rfl).elim⟩
      obtain ⟨⟨lower, stack2, dev2⟩, lowerRun, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      cases lower with
      | Retry | Nothing =>
        cases Library.ok_inj run
        refine (stopped.then (made₂ := LowerSteps p now ⟨iface1, dev1, sockets1⟩) (fun _ _ at_ here => ?_) joined).tells .inl
        obtain ⟨_, made, ran⟩ := lower_step_sent laws (s := iface1) lowerRun at_ here
        exact ran.map fun _ h => h ▸ .last lowerRun (by exact nofun) made
      | Full =>
        obtain ⟨_, pulled, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        refine ((stopped.then (told := SocketsMarked sockets1) (made₂ := LowerSteps p now ⟨iface1, dev1, sockets1⟩)
          (fun _ _ at_ here => ?_) joined).thenNone
          fun _ _ at_ here => retry_pull_sent laws pulled at_ here).tells fun _ => .inr rfl
        obtain ⟨_, made, ran⟩ := lower_step_sent laws (s := iface1) lowerRun at_ here
        exact ran.map fun _ h => h ▸ .last lowerRun (by exact nofun) made
      | Sent =>
        obtain ⟨⟨continues, iface3, dev3, _⟩, drained, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        have native := lower_drain_to_run drained
        have bit := lower_drain_bit native rfl
        have frame : { iface1 with stack := iface3.stack } = iface3 := by
          have eq := Library.ok_inj ((lower_drain_of_run native).symm.trans drained)
          exact congrArg (fun r => r.2.1) eq
        have afterLower : PublicSent p now start ⟨{ iface1 with stack := stack2 }, dev2, sockets1⟩ m
            (fun steps => ∃ x calls, TurnSteps p isIp now due waits prior clockedState x ∧
              lowerStepCalls p.driver now iface1.stack dev1 = ok calls ∧ steps = x ++ [lowerStep p ⟨iface1, dev1, sockets1⟩ stack2 calls])
            (PublicInLoop p isIp ⟨{ iface1 with stack := stack2 }, dev2, sockets1⟩) := by
          refine stopped.then (made₂ := fun y => ∃ calls, lowerStepCalls p.driver now iface1.stack dev1 = ok calls ∧
            y = [lowerStep p ⟨iface1, dev1, sockets1⟩ stack2 calls]) (fun _ _ at_ here => ?_) fun x _ made ⟨calls, listed, same⟩ => ⟨x, calls, made, listed, by rw [same]⟩
          obtain ⟨calls, made, ran⟩ := lower_step_sent laws (s := iface1) lowerRun at_ here
          exact ran.map fun _ h => ⟨calls, made, h⟩
        have whole (x y : List (IpStepMade p.ip p.TransportTurn)) : (∃ t calls, TurnSteps p isIp now due waits prior clockedState t ∧
              lowerStepCalls p.driver now iface1.stack dev1 = ok calls ∧ x = t ++ [lowerStep p ⟨iface1, dev1, sockets1⟩ stack2 calls]) →
            LowerSteps p now ⟨{ iface1 with stack := stack2 }, dev2, sockets1⟩ y → RoundSteps p isIp udpEmpty tcpIdle now start prior (x ++ y) := by
          rintro ⟨t, calls, made, listed, rfl⟩ rest
          rw [List.append_assoc]
          exact joined _ _ made (.sent lowerRun listed rest)
        obtain ⟨_, pulled, run⟩ := Library.bind_ok_inv run
        cases continues with
        | false =>
          cases Library.ok_inj run
          have done := afterLower.then (fun _ _ at_ here => lower_drain_sent laws (s := iface1) native at_ here) whole
          rw [frame] at done
          exact (done.thenNone fun _ _ at_ here => retry_pull_sent laws pulled at_ here).tells fun _ => .inr bit
        | true =>
          cases Library.ok_inj run
          have ready := afterLower.then (fun _ _ at_ here =>
            lower_drain_ready laws (start := ⟨{ iface1 with stack := stack2 }, dev2, sockets1⟩) native at_ here) whole
          rw [show ({ ({ iface1 with stack := stack2 } : p.Iface) with stack := iface3.stack } : p.Iface) = iface3 from
            frame] at ready
          obtain ⟨stackReady, maxTime⟩ : LowerStackReady stack2 ∧ stack2.last_now ≤ facade.MAX_INSTANT_MS := by
            obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, _, _, _, there⟩, _⟩ := afterLower
            exact ⟨there.lower.ready, there.lower.maxTime⟩
          rcases pullAfterRetry_cases pulled with ⟨_, rfl⟩ | ⟨_, _, after, _, clock, pull, rfl⟩
          · exact ready.tells .inl
          · refine (ready.thenNone fun _ _ at_ turn => pull_quiet laws (start := ⟨iface3, dev3, sockets1⟩) clock pull
              at_ turn.inLoop fun next _ at_ here => ⟨here.synced, ?_, here.medium⟩).tells fun _ => .inr bit
            have state : (⟨{ iface1 with stack := iface3.stack }, dev3, { sockets1 with udp := after }⟩ : p.State) =
                ⟨iface3, dev3, { sockets1 with udp := after }⟩ := by rw [frame]
            have ready := laws.drainReady (m := next)
              (before := ⟨{ iface1 with stack := stack2 }, dev2, { sockets1 with udp := after }⟩) stackReady
              maxTime native (state ▸ at_)
            exact state ▸ ready
  · rw [ite_eq_right active] at run
    cases Library.ok_inj run
    obtain ⟨rfl, rfl⟩ : due = false ∧ waits = false := by simpa using active
    exact ((clocked.weaken (fun _ h => h) fun _ _ _ h => h.inLoop).map fun _ none_ =>
      (show _ = [] from none_) ▸ .idle asks).tells .inl

private theorem rounds_sent {start out : p.State} {before changed : Bool} {ended : EgressEnd}
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle p.driver now p.tcp p.udp) start before out changed ended)
    {m : PublicModel p} (at_ : PublicPollAt p start m) (turn : PublicAtTurn p isIp start m) :
    PublicSent (told := SocketsMarked out.sockets ∨ changed = true) p now start out m
      (RoundsSteps p isIp udpEmpty tcpIdle now start before) (PublicInLoop p isIp out) := by
  induction run generalizing m with
  | stop done => exact PublicPollMade.map (round_sent laws done at_ turn) fun _ h => .stop done h
  | next advanced more ih =>
    exact PublicSent.then (round_sent laws advanced at_ turn) (fun _ _ at_ turn => ih at_ turn)
      (fun _ _ a b => .next advanced a b) (Or.imp_right fun bit => .inr (until_run_bit more bit))

private theorem phase_sent {start out : p.State} {before changed resume : Bool}
    (run : PhaseRun p.driver now p.tcp p.udp isIp udpEmpty tcpIdle start before out changed resume)
    {m : PublicModel p} (at_ : PublicPollAt p start m) (here : PublicInLoop p isIp start m) :
    PublicSent (told := SocketsMarked out.sockets ∨ changed = true) p now start out m
      (PhaseSteps p isIp udpEmpty tcpIdle now start before) (PublicInLoop p isIp out) := by
  obtain ⟨mid, marked, ended, run, settled⟩ := run
  have marks : marked = true → changed = true := by
    obtain ⟨-, same⟩ | same := EgressEnd.settle_answer settled <;> cases same <;> simp
  suffices first : PublicSent (told := SocketsMarked mid.sockets ∨ marked = true) p now start mid m
      (UntilBlockedSteps p isIp udpEmpty tcpIdle now start before) (PublicInLoop p isIp mid) by
    exact first.then (fun _ _ at_ here => (settle_sent laws settled at_ here).tells .inl)
      (fun _ _ made ⟨_, listed, same⟩ => ⟨_, _, _, _, _, _, _, run, made, settled, listed, by rw [same]⟩)
      (Or.imp_right fun bit => .inr (marks bit))
  cases run with
  | full drain ended =>
    exact ((lower_drain_sent laws (s := start.ifaceState) drain at_ here).then
      (fun _ _ at_ here => expire_sent laws ended at_ here) fun _ _ a b => b ▸ .full drain a ended).tells .inl
  | ready drain turns =>
    exact (lower_drain_ready laws drain at_ here).then (fun _ _ at_ turn => rounds_sent laws turns at_ turn)
      fun _ _ a b => .ready drain a b

private theorem resume_sent {start out : p.State} (run : ResumeRun p.driver now p.tcp p.udp isIp start out)
    {m : PublicModel p} (at_ : PublicPollAt p start m) (here : PublicInLoop p isIp start m) :
    PublicSent (told := True) p now start out m (ResumeSteps p isIp now start) (PublicInLoop p isIp out) := by
  have pulled_sent {s : p.State} {face : p.Iface} {set : p.Sockets} {quiet : Bool}
      (pulled : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp s.ifaceState s.sockets = ok (quiet, face, set))
      {m : PublicModel p} (at_ : PublicPollAt p s m) (here : PublicInLoop p isIp s m) :
      PublicSent p now s ⟨face, s.dev, set⟩ m (PullSteps p s.ifaceState.stack s.sockets)
        (PublicInLoop p isIp ⟨face, s.dev, set⟩) :=
    .quiet ((public_pull_phase_ran laws pulled at_ here.synced).weaken (fun _ h => h) fun _ base _ synced =>
      ⟨synced, by rw [base]; exact here.medium⟩)
  induction run generalizing m with
  | stop pulled phase =>
    exact (pulled_sent pulled at_ here).then (fun _ _ at_ here => (phase_sent laws phase at_ here).tells fun _ => trivial)
      fun _ _ listed made => .stop pulled listed phase made
  | again pulled phase _ ih =>
    exact ((pulled_sent pulled at_ here).then (made := fun steps => ∃ pull made, PullSteps p _ _ pull ∧
      PhaseSteps p isIp false false now _ true made ∧ steps = pull ++ made)
      (fun _ _ at_ here => (phase_sent laws phase at_ here).tells fun _ => trivial)
        fun x y listed made => ⟨x, y, listed, made, rfl⟩).then (fun _ _ at_ here => ih at_ here)
          (fun _ _ ⟨_, _, listed, made, same⟩ rest => same ▸ .again pulled listed phase made rest) .inr

/-- The whole egress loop: each frame written, in order, what each layer did, and its list of
the steps of IP with the owed messages they sent. What was heard in it is told by the marks or by its bit. -/
theorem public_egress_loop_ran {before after : p.State} {marked changed : Bool}
    (medium : isIp = isIpMediumBool before.ifaceState.stack.link.medium)
    (run : EgressLoopRun p.driver now p.tcp p.udp isIp udpEmpty before after marked changed) {m : PublicModel p}
    (at_ : PublicPollAt p before m) (synced : PublicSynced p before m) :
    PublicSent (told := SocketsMarked after.sockets ∨ changed = true) p now before after m
      (EgressSteps p isIp udpEmpty now before marked) (PublicSynced p after) := by
  have here : PublicInLoop p isIp before m := ⟨synced, medium.trans (by rw [at_.lower.medium])⟩
  obtain ⟨idle, middle, resume, choice, phase, rest⟩ := run
  have first := phase_sent laws phase at_ here
  have whole : PublicSent (told := SocketsMarked after.sockets ∨ changed = true) p now before after m
      (EgressSteps p isIp udpEmpty now before marked) (PublicInLoop p isIp after) := by
    cases resume with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at rest
      subst rest
      exact first.map fun steps h => ⟨idle, _, _, _, steps, [], choice, phase, h, ⟨nofun, fun _ => rfl⟩, (List.append_nil _).symm⟩
    | true =>
      simp only [↓reduceIte] at rest
      exact (first.then (fun _ _ at_ here => resume_sent laws rest at_ here) (fun x y a b =>
        ⟨idle, _, _, _, x, y, choice, phase, a, ⟨fun _ => b, fun no => (no rfl).elim⟩, rfl⟩)
          fun _ => .inr trivial).tells fun _ => .inr (until_blocked_resumed phase)
  exact whole.weaken (fun _ h => h) fun _ _ _ h => h.synced

end Loop

#print axioms public_egress_loop_ran

end StackGlue.Poll
