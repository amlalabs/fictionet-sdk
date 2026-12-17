import StackProofs.Top.Glue.PollPublicPollJoinSent
import StackProofs.Top.Glue.PollEgressPhase

/-! # The egress loop of a poll, by one induction over its native run -/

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
    (here : PublicInLoop p isIp a m) (sockets : b.sockets.tcp.host.device_mtu = a.sockets.tcp.host.device_mtu)
    (base : next.base = m.base) : PublicInLoop p isIp b next :=
  ⟨by unfold PublicSynced; rw [sockets, base]; exact here.synced, by rw [base]; exact here.medium⟩

section Loop

variable (laws : PublicPollStepLaws p) {now : time.Instant} {isIp udpEmpty tcpIdle : Bool}

include laws

private theorem lower_step_sent {s : p.Iface} {dev dev' : p.D} {set : p.Sockets} {stack : Stack p.R p.MB}
    {went : iface.Went} (run : iface.egress.InterfaceOf.lower_step p.driver s.stack now dev = ok (went, stack, dev'))
    {m : PublicModel p} (at_ : PublicPollAt p ⟨s, dev, set⟩ m) (here : PublicInLoop p isIp ⟨s, dev, set⟩ m) :
    PublicSent p now ⟨s, dev, set⟩ ⟨{ s with stack }, dev', set⟩ m
      (PublicInLoop p isIp ⟨{ s with stack }, dev', set⟩) :=
  (laws.lowerStep (before := ⟨s, dev, set⟩) run m at_).weaken (fun _ h => h) fun _ base _ _ => here.keep rfl base

private theorem lower_drain_sent {s : p.Iface} {stack stack' : Stack p.R p.MB} {dev dev' : p.D} {set : p.Sockets}
    {marked continues changed : Bool} (run : LowerDrain p.driver now stack dev marked stack' dev' continues changed)
    {m : PublicModel p} (at_ : PublicPollAt p ⟨{ s with stack }, dev, set⟩ m)
    (here : PublicInLoop p isIp ⟨{ s with stack }, dev, set⟩ m) :
    PublicSent p now ⟨{ s with stack }, dev, set⟩ ⟨{ s with stack := stack' }, dev', set⟩ m
      (PublicInLoop p isIp ⟨{ s with stack := stack' }, dev', set⟩) := by
  induction run generalizing m with
  | idle step | retry step | blocked step =>
    exact lower_step_sent laws (s := { s with stack := _ }) step at_ here
  | sent step _ ih =>
    exact (lower_step_sent laws (s := { s with stack := _ }) step at_ here).then fun _ _ at_ here => ih at_ here

/-- A drain that goes on is ready for a turn. -/
private theorem lower_drain_ready {start : p.State} {stack : Stack p.R p.MB} {dev : p.D} {marked changed : Bool}
    (run : LowerDrain p.driver now start.ifaceState.stack start.dev marked stack dev true changed)
    {m : PublicModel p} (at_ : PublicPollAt p start m) (here : PublicInLoop p isIp start m) :
    PublicSent p now start ⟨{ start.ifaceState with stack }, dev, start.sockets⟩ m
      (PublicAtTurn p isIp ⟨{ start.ifaceState with stack }, dev, start.sockets⟩) :=
  (lower_drain_sent laws (s := start.ifaceState) (set := start.sockets) run at_ here).weaken (fun _ h => h)
    fun _ _ after here => ⟨here.synced, laws.drainReady at_.lower.ready at_.lower.maxTime run after, here.medium⟩

private theorem pull_quiet {start : p.State} {tick : U64} {next : p.UdpTable}
    (clock : Stack.impl.last_now start.ifaceState.stack = ok tick)
    (run : sockets.udp.UdpSockets.pull_all p.udp start.sockets.udp tick = ok next) {m : PublicModel p}
    (at_ : PublicPollAt p start m) (here : PublicInLoop p isIp start m) {e : PublicModel p → Prop}
    (keeps : ∀ next', next'.base = m.base → PublicPollAt p (start.withUdp next) next' →
      PublicInLoop p isIp (start.withUdp next) next' → e next') :
    PublicSent p now start (start.withUdp next) m e := by
  obtain rfl := Library.ok_inj clock
  exact .quiet ((laws.udpPull run m at_ here.synced).first.weaken (fun _ h => h) fun n base at_ synced =>
    keeps n base at_ ⟨synced, by rw [base]; exact here.medium⟩)

/-- One native round. It starts ready for a turn, and is ready again when it goes on. -/
private theorem round_sent {start : p.State} {prior : Bool} {result : EgressAdvance p.State}
    (run : egressRound isIp udpEmpty tcpIdle p.driver now p.tcp p.udp start prior = ok result) {m : PublicModel p}
    (at_ : PublicPollAt p start m) (turn : PublicAtTurn p isIp start m) :
    match result with
    | .next next _ => PublicSent p now start next m (PublicAtTurn p isIp next)
    | .stop out _ _ => PublicSent p now start out m (PublicInLoop p isIp out) := by
  unfold egressRound egressRoundBody at run
  obtain ⟨tick, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨due, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨udpState, waits⟩, waiting, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have udpEq : udpState = start.sockets.udp := by
    cases udpEmpty with
    | true =>
      simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at waiting
      exact waiting.1.symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at waiting
      obtain ⟨_, _, waiting⟩ := Library.bind_ok_inv waiting
      simp only [ok.injEq, Prod.mk.injEq] at waiting
      exact waiting.1.symm
  subst udpState
  have clocked : PublicSent p now start (start.withTcp { start.sockets.tcp with now := tick }) m
      (PublicAtTurn p isIp (start.withTcp { start.sockets.tcp with now := tick })) :=
    .quiet (at_.tcpFacade_ran (next := { start.sockets.tcp with now := tick }) rfl
      ⟨turn.synced, turn.ready, turn.medium⟩)
  by_cases active : (due || waits) = true
  · rw [ite_eq_left active] at run
    obtain ⟨⟨went, iface1, dev1, sockets1, _⟩, turned, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have afterTurn : PublicSent p now start ⟨iface1, dev1, sockets1⟩ m (PublicAtTurn p isIp ⟨iface1, dev1, sockets1⟩) :=
      clocked.then fun _ _ at_ turn => public_turn_sent (after := ⟨iface1, dev1, sockets1⟩) laws turned at_ turn
    have stopped : PublicSent p now start ⟨iface1, dev1, sockets1⟩ m (PublicInLoop p isIp ⟨iface1, dev1, sockets1⟩) :=
      afterTurn.weaken (fun _ h => h) fun _ _ _ h => h.inLoop
    cases went with
    | Sent => cases Library.ok_inj run; exact afterTurn
    | Nothing | Full => cases Library.ok_inj run; exact stopped
    | Retry =>
      obtain ⟨⟨lower, stack2, dev2⟩, lowerRun, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      have afterLower := stopped.then fun _ _ at_ here => lower_step_sent laws (s := iface1) lowerRun at_ here
      cases lower with
      | Retry | Nothing | Full => cases Library.ok_inj run; exact afterLower
      | Sent =>
        obtain ⟨⟨continues, iface3, dev3, _⟩, drained, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        have native := lower_drain_to_run drained
        have frame : { iface1 with stack := iface3.stack } = iface3 := by
          have eq := Library.ok_inj ((lower_drain_of_run native).symm.trans drained)
          exact congrArg (fun r => r.2.1) eq
        cases continues with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at run
          cases Library.ok_inj run
          have done := afterLower.then fun _ _ at_ here => lower_drain_sent laws (s := iface1) native at_ here
          rw [frame] at done
          exact done
        | true =>
          simp only [↓reduceIte] at run
          have ready := afterLower.then fun _ _ at_ here =>
            lower_drain_ready laws (start := ⟨{ iface1 with stack := stack2 }, dev2, sockets1⟩) native at_ here
          rw [show ({ ({ iface1 with stack := stack2 } : p.Iface) with stack := iface3.stack } : p.Iface) = iface3 from
            frame] at ready
          obtain ⟨stackReady, maxTime⟩ : LowerStackReady stack2 ∧ stack2.last_now ≤ facade.MAX_INSTANT_MS := by
            obtain ⟨_, _, _, _, _, _, _, _, _, there, _⟩ := afterLower
            exact ⟨there.lower.ready, there.lower.maxTime⟩
          obtain ⟨tcpFirst, _, run⟩ := Library.bind_ok_inv run
          cases tcpFirst with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at run
            cases Library.ok_inj run
            exact ready
          | true =>
            simp only [↓reduceIte] at run
            obtain ⟨tick, readClock, run⟩ := Library.bind_ok_inv run
            obtain ⟨after, pulled, run⟩ := Library.bind_ok_inv run
            cases Library.ok_inj run
            refine ready.then fun _ _ at_ turn => pull_quiet laws (start := ⟨iface3, dev3, sockets1⟩) readClock pulled
              at_               turn.inLoop fun next _ at_ here => ⟨here.synced, ?_, here.medium⟩
            have state : (⟨{ iface1 with stack := iface3.stack }, dev3, { sockets1 with udp := after }⟩ : p.State) =
                ⟨iface3, dev3, { sockets1 with udp := after }⟩ := by rw [frame]
            have ready := laws.drainReady (m := next)
              (before := ⟨{ iface1 with stack := stack2 }, dev2, { sockets1 with udp := after }⟩) stackReady
              maxTime native (state ▸ at_)
            exact state ▸ ready
  · rw [ite_eq_right active] at run
    cases Library.ok_inj run
    exact clocked.weaken (fun _ h => h) fun _ _ _ h => h.inLoop

private theorem rounds_sent {start out : p.State} {before changed resume : Bool}
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle p.driver now p.tcp p.udp) start before out changed resume)
    {m : PublicModel p} (at_ : PublicPollAt p start m) (turn : PublicAtTurn p isIp start m) :
    PublicSent p now start out m (PublicInLoop p isIp out) := by
  induction run generalizing m with
  | stop done => exact round_sent laws done at_ turn
  | next advanced _ ih => exact (round_sent laws advanced at_ turn).then fun _ _ at_ turn => ih at_ turn

private theorem phase_sent {start out : p.State} {before changed resume : Bool}
    (run : UntilBlockedRun p.driver now p.tcp p.udp isIp udpEmpty tcpIdle start before out changed resume)
    {m : PublicModel p} (at_ : PublicPollAt p start m) (here : PublicInLoop p isIp start m) :
    PublicSent p now start out m (PublicInLoop p isIp out) := by
  cases run with
  | full drain => exact lower_drain_sent laws (s := start.ifaceState) drain at_ here
  | ready drain turns =>
    exact (lower_drain_ready laws drain at_ here).then fun _ _ at_ turn => rounds_sent laws turns at_ turn

private theorem retry_pull_sent {start : p.State} {set : p.Sockets} (run : pullAfterRetry p.udp start = ok set)
    {m : PublicModel p} (at_ : PublicPollAt p start m) (here : PublicInLoop p isIp start m) :
    PublicSent p now start (start.withSockets set) m (PublicInLoop p isIp (start.withSockets set)) := by
  unfold pullAfterRetry at run
  obtain ⟨tcpFirst, _, run⟩ := Library.bind_ok_inv run
  cases tcpFirst with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    cases Library.ok_inj run
    exact .still at_ here
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨tick, readClock, run⟩ := Library.bind_ok_inv run
    obtain ⟨after, pulled, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact pull_quiet laws readClock pulled at_ here fun _ _ _ h => h

private theorem resume_sent {start out : p.State}
    (run : ResumeRun p.driver now p.tcp p.udp isIp udpEmpty tcpIdle start out) {m : PublicModel p}
    (at_ : PublicPollAt p start m) (here : PublicInLoop p isIp start m) :
    PublicSent p now start out m (PublicInLoop p isIp out) := by
  induction run generalizing m with
  | @stop start finish set changed pulled phase =>
    exact (retry_pull_sent laws pulled at_ here).then fun _ _ at_ here =>
      phase_sent laws (start := start.withSockets set) (egress_phase_to_run phase) at_ here
  | @again start middle finish set changed pulled phase _ ih =>
    exact ((retry_pull_sent laws pulled at_ here).then fun _ _ at_ here =>
      phase_sent laws (start := start.withSockets set) (egress_phase_to_run phase) at_ here).then
        fun _ _ at_ here => ih at_ here

/-- The whole egress loop: each frame written, in order, and what each layer did. -/
theorem public_egress_loop_ran {before after : p.State} {marked changed : Bool}
    (medium : isIp = isIpMediumBool before.ifaceState.stack.link.medium)
    (run : EgressLoopRun p.driver now p.tcp p.udp isIp udpEmpty before after marked changed) {m : PublicModel p}
    (at_ : PublicPollAt p before m) (synced : PublicSynced p before m) :
    PublicPollRan p before after m (PublicDeviceSent p now before after) (PublicSynced p after) := by
  have here : PublicInLoop p isIp before m := ⟨synced, medium.trans (by rw [at_.lower.medium])⟩
  obtain ⟨idle, middle, resume, _, phase, rest⟩ := run
  have first := phase_sent laws phase at_ here
  have whole : PublicSent p now before after m (PublicInLoop p isIp after) := by
    cases resume with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at rest
      subst rest
      exact first
    | true =>
      simp only [↓reduceIte] at rest
      exact first.then fun _ _ at_ here => resume_sent laws rest at_ here
  exact whole.weaken (fun _ h => h) fun _ _ _ h => h.synced

end Loop

#print axioms public_egress_loop_ran

end StackGlue.Poll
