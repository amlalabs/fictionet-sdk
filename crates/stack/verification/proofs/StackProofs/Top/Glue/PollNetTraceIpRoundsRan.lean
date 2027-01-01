import StackProofs.Top.Glue.PollNetTraceIpEgressRan

/-! # The rounds of the egress loop make the calls listed for them -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- The state a round returns, whether the loop goes on or stops. -/
def roundOut {p : PublicProfile} : EgressAdvance p.State → p.State
  | .next s _ => s
  | .stop s _ _ => s

variable {p : PublicProfile} {isIp udpEmpty tcpIdle : Bool} {now : fictionet_core.Time}

theorem round_steps {start : p.State} {before : Bool} {result : EgressAdvance p.State}
    (run : egressRound isIp udpEmpty tcpIdle p.driver now p.tcp p.udp start before = ok result) :
    ∃ steps, RoundSteps p isIp udpEmpty tcpIdle now start before steps ∧
      IpCallsRan (ipCallsOf steps) start.ifaceState.stack.ip (roundOut result).ifaceState.stack.ip := by
  unfold egressRound egressRoundBody at run
  obtain ⟨tick, clock, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj clock
  obtain ⟨due, asked, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨udpState, waits⟩, waiting, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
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
  by_cases active : (due || waits) = true
  swap
  · simp only [ite_eq_right active] at run
    obtain rfl := Library.ok_inj run
    obtain ⟨rfl, rfl⟩ : due = false ∧ waits = false := by simpa using active
    exact ⟨[], .idle asks, .none _⟩
  simp only [ite_eq_left active] at run
  obtain ⟨⟨went, iface1, dev1, sockets1, _⟩, turned, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨a, made, ran⟩ := turn_steps
    (s := start.withTcp { start.sockets.tcp with now := start.ifaceState.stack.last_now }) (s' := ⟨iface1, dev1, sockets1⟩) turned
  have alone (no : went ≠ .Retry) (same : (roundOut result).ifaceState = iface1) :
      ∃ steps, RoundSteps p isIp udpEmpty tcpIdle now start before steps ∧
        IpCallsRan (ipCallsOf steps) start.ifaceState.stack.ip (roundOut result).ifaceState.stack.ip :=
    ⟨a ++ [], .turn (after := ⟨iface1, dev1, sockets1⟩) asks active turned made ⟨fun yes => (no yes).elim, fun _ => rfl⟩,
      by rw [List.append_nil, same]; exact ran⟩
  cases went with
  | Sent | Full | Nothing => cases Library.ok_inj run; exact alone (by exact nofun) rfl
  | Retry =>
    obtain ⟨⟨lower, stack2, dev2⟩, lowerRun, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have whole {l : List (IpStepMade p.ip p.TransportTurn)} (low : RetrySteps p now ⟨iface1, dev1, sockets1⟩ l)
        (after : IpCallsRan (ipCallsOf l) iface1.stack.ip (roundOut result).ifaceState.stack.ip) :
        ∃ steps, RoundSteps p isIp udpEmpty tcpIdle now start before steps ∧
          IpCallsRan (ipCallsOf steps) start.ifaceState.stack.ip (roundOut result).ifaceState.stack.ip :=
      ⟨a ++ l, .turn (after := ⟨iface1, dev1, sockets1⟩) asks active turned made ⟨fun _ => low, fun no => (no rfl).elim⟩,
        ran.steps after⟩
    cases lower with
    | Retry | Nothing =>
      cases Library.ok_inj run
      obtain ⟨_, listed, after⟩ := lowerStepCalls_ran lowerRun
      exact whole (.last (s := ⟨iface1, dev1, sockets1⟩) lowerRun (by exact nofun) listed) after.step
    | Full =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      obtain ⟨_, listed, after⟩ := lowerStepCalls_ran lowerRun
      exact whole (.last (s := ⟨iface1, dev1, sockets1⟩) lowerRun (by exact nofun) listed) after.step
    | Sent =>
      obtain ⟨⟨continues, iface3, dev3, _⟩, drained, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨l, low, after⟩ := lower_step_then sockets1 lowerRun (lower_drain_to_run drained)
      have same : (roundOut result).ifaceState = iface3 := by
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        cases continues <;> (cases Library.ok_inj run; rfl)
      exact whole low (by rw [same]; exact after)

theorem rounds_steps {start out : p.State} {before changed : Bool} {ended : EgressEnd}
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle p.driver now p.tcp p.udp) start before out changed ended) :
    ∃ steps, RoundsSteps p isIp udpEmpty tcpIdle now start before steps ∧
      IpCallsRan (ipCallsOf steps) start.ifaceState.stack.ip out.ifaceState.stack.ip := by
  induction run with
  | stop done =>
    obtain ⟨_, made, ran⟩ := round_steps done
    exact ⟨_, .stop done made, ran⟩
  | next advanced _ ih =>
    obtain ⟨_, made, ran⟩ := round_steps advanced
    obtain ⟨_, then_, after⟩ := ih
    exact ⟨_, .next advanced made then_, ran.steps after⟩

private theorem until_blocked_steps {start mid : p.State} {before marked : Bool} {ended : EgressEnd}
    (run : UntilBlockedRun p.driver now p.tcp p.udp isIp udpEmpty tcpIdle start before mid marked ended) :
    ∃ steps, UntilBlockedSteps p isIp udpEmpty tcpIdle now start before steps ∧
      IpCallsRan (ipCallsOf steps) start.ifaceState.stack.ip mid.ifaceState.stack.ip := by
  cases run with
  | full drain =>
    obtain ⟨_, made, ran⟩ := lower_drain_steps start.ifaceState start.sockets drain
    exact ⟨_, .full drain made, ran⟩
  | ready drain turns =>
    obtain ⟨_, made, ran⟩ := lower_drain_steps start.ifaceState start.sockets drain
    obtain ⟨_, then_, after⟩ := rounds_steps turns
    exact ⟨_, .ready drain made then_, ran.steps after⟩

theorem phase_steps {start out : p.State} {before changed resume : Bool}
    (run : PhaseRun p.driver now p.tcp p.udp isIp udpEmpty tcpIdle start before out changed resume) :
    ∃ steps, PhaseSteps p isIp udpEmpty tcpIdle now start before steps ∧
      IpCallsRan (ipCallsOf steps) start.ifaceState.stack.ip out.ifaceState.stack.ip := by
  obtain ⟨_, _, _, _, settles, run, ends⟩ := run
  obtain ⟨_, made, ran⟩ := until_blocked_steps run
  obtain ⟨_, listed, told⟩ := EgressEnd.settle_calls ends
  refine ⟨_, ⟨_, _, _, _, _, _, _, _, settles, run, made, ends, listed, rfl⟩, ?_⟩
  cases settles with
  | mk call => exact ((IpCallsRan.one (.settles call)).step (kind := .settle _)).steps (ran.steps told.step)

theorem resume_steps {start out : p.State} (run : ResumeRun p.driver now p.tcp p.udp isIp start out) :
    ∃ steps, ResumeSteps p isIp now start steps ∧
      IpCallsRan (ipCallsOf steps) start.ifaceState.stack.ip out.ifaceState.stack.ip := by
  induction run with
  | stop pulled phase =>
    obtain ⟨_, listed, first⟩ := pull_phase_steps pulled
    obtain ⟨_, made, ran⟩ := phase_steps phase
    exact ⟨_, .stop pulled listed phase made, first.steps ran⟩
  | again pulled phase _ ih =>
    obtain ⟨_, listed, first⟩ := pull_phase_steps pulled
    obtain ⟨_, made, ran⟩ := phase_steps phase
    obtain ⟨_, then_, after⟩ := ih
    exact ⟨_, .again pulled listed phase made then_, (first.steps ran).steps after⟩

theorem egress_steps {start out : p.State} {before changed : Bool}
    (run : EgressLoopRun p.driver now p.tcp p.udp isIp udpEmpty start out before changed) :
    ∃ steps, EgressSteps p isIp udpEmpty now start before steps ∧
      IpCallsRan (ipCallsOf steps) start.ifaceState.stack.ip out.ifaceState.stack.ip := by
  obtain ⟨idle, mid, resume, choice, phase, rest⟩ := run
  obtain ⟨a, made, ran⟩ := phase_steps phase
  cases resume with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at rest
    subst rest
    exact ⟨a ++ [], ⟨idle, _, _, _, a, [], choice, phase, made, ⟨nofun, fun _ => rfl⟩, rfl⟩,
      by rw [List.append_nil]; exact ran⟩
  | true =>
    simp only [↓reduceIte] at rest
    obtain ⟨b, then_, after⟩ := resume_steps rest
    exact ⟨a ++ b, ⟨idle, _, _, _, a, b, choice, phase, made, ⟨fun _ => then_, fun no => (no rfl).elim⟩, rfl⟩,
      ran.steps after⟩

#print axioms egress_steps

end StackGlue.Poll
