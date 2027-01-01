import StackProofs.Top.Glue.PollNetTraceIpClocked
import StackProofs.Top.Glue.PollNetTraceIpEgress
import StackProofs.Top.Glue.PollEgressLowerReadiness

/-! # The time the egress loop gives IP

No step of the egress loop moves the stack's clock, so every call of IP it lists is given the clock
the loop began with. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {isIp udpEmpty tcpIdle : Bool} {now : fictionet_core.Time}

local notation "Steps" => List (IpStepMade p.ip p.TransportTurn)

theorem LowerSteps.clocked {s : p.State} {steps : Steps} (made : LowerSteps p now s steps)
    (ready : LowerStackReady s.ifaceState.stack) : IpCallsAt s.ifaceState.stack.last_now (ipCallsOf steps) := by
  induction made with
  | last _ _ made => exact .step (lowerStepCalls_clocked made) .noSteps
  | next ran _ made _ ih =>
    obtain ⟨ready', same⟩ := lower_step_keeps_ready ran ready
    exact .step (lowerStepCalls_clocked made) (by rw [← same]; exact ih ready')

theorem RetrySteps.clocked {s : p.State} {steps : Steps} (made : RetrySteps p now s steps)
    (ready : LowerStackReady s.ifaceState.stack) : IpCallsAt s.ifaceState.stack.last_now (ipCallsOf steps) := by
  cases made with
  | last _ _ made => exact .step (lowerStepCalls_clocked made) .noSteps
  | drain ran made then_ =>
    obtain ⟨ready', same⟩ := lower_step_keeps_ready ran ready
    exact .step (lowerStepCalls_clocked made) (by rw [← same]; exact then_.clocked ready')

theorem TcpTurnSteps.clocked {may : Bool} {s : p.State} {steps : Steps} (made : TcpTurnSteps p isIp now may s steps)
    (ready : LowerStackReady s.ifaceState.stack) : IpCallsAt s.ifaceState.stack.last_now (ipCallsOf steps) := by
  induction made with
  | last _ made _ => exact .step (.of_asks (tcpStepCalls_asks made)) .noSteps
  | @sent _ after _ _ _ ran made _ _ _ _ ih =>
    obtain ⟨ready', _, same⟩ := tcp_step_keeps_ready isIp p.driver p.tcp p.udp ran ready
    have next := ih ready'
    change IpCallsAt after.ifaceState.stack.last_now _ at next
    rw [same] at next
    exact .step (.of_asks (tcpStepCalls_asks made)) next

theorem UdpTurnSteps.clocked {due : Bool} {s : p.State} {steps : Steps} (made : UdpTurnSteps p isIp now due s steps)
    (ready : LowerStackReady s.ifaceState.stack) : IpCallsAt s.ifaceState.stack.last_now (ipCallsOf steps) := by
  induction made with
  | last _ made _ => exact .step (.of_asks (udpStepCalls_asks made)) .noSteps
  | sent ran made _ _ ih =>
    obtain ⟨ready', _, same⟩ := udp_step_keeps_ready isIp p.driver p.tcp p.udp ran ready
    exact .step (.of_asks (udpStepCalls_asks made)) (by rw [← same]; exact ih ready')

theorem TurnSteps.clocked {due may changed : Bool} {s : p.State} {steps : Steps}
    (made : TurnSteps p isIp now due may changed s steps) (ready : LowerStackReady s.ifaceState.stack) :
    IpCallsAt s.ifaceState.stack.last_now (ipCallsOf steps) := by
  cases made with
  | @tcpFirst mid _ _ _ _ _ ran tcp udp =>
    have ⟨ready', same⟩ : LowerStackReady mid.ifaceState.stack ∧
        mid.ifaceState.stack.last_now = s.ifaceState.stack.last_now := by
      cases due with
      | true =>
        simp only [↓reduceIte] at ran
        obtain ⟨kept, _, clock⟩ := tcp_turn_keeps_ready ran ready
        exact ⟨kept, clock⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at ran
        have whole : s.ifaceState = mid.ifaceState := (Prod.mk.inj (Prod.mk.inj (Library.ok_inj ran)).2).1
        rw [← whole]; exact ⟨ready, rfl⟩
    exact .steps (tcp.clocked fun made => made.clocked ready)
      (udp.clocked fun made => by rw [← same]; exact made.clocked ready')
  | @udpFirst mid _ _ _ _ _ ran udp tcp =>
    have ⟨ready', same⟩ : LowerStackReady mid.ifaceState.stack ∧
        mid.ifaceState.stack.last_now = s.ifaceState.stack.last_now := by
      cases may with
      | true =>
        simp only [↓reduceIte] at ran
        obtain ⟨kept, _, clock⟩ := udp_turn_keeps_ready ran ready
        exact ⟨kept, clock⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at ran
        have whole : s.ifaceState = mid.ifaceState := (Prod.mk.inj (Prod.mk.inj (Library.ok_inj ran)).2).1
        rw [← whole]; exact ⟨ready, rfl⟩
    exact .steps (udp.clocked fun made => made.clocked ready)
      (tcp.clocked fun made => by rw [← same]; exact made.clocked ready')

theorem RoundSteps.clocked {s : p.State} {before : Bool} {steps : Steps}
    (made : RoundSteps p isIp udpEmpty tcpIdle now s before steps) (ready : LowerStackReady s.ifaceState.stack) :
    IpCallsAt s.ifaceState.stack.last_now (ipCallsOf steps) := by
  cases made with
  | idle => exact .noSteps
  | @turn _ _ _ _ after _ _ _ _ ran made waited =>
    obtain ⟨ready', _, same⟩ : LowerStackReady after.ifaceState.stack ∧ after.ifaceState.now = s.ifaceState.now ∧
        after.ifaceState.stack.last_now = s.ifaceState.stack.last_now := turn_keeps_ready ran ready
    exact .steps (made.clocked ready) (waited.clocked fun lower => by rw [← same]; exact lower.clocked ready')

theorem RoundsSteps.clocked {s : p.State} {before : Bool} {steps : Steps}
    (made : RoundsSteps p isIp udpEmpty tcpIdle now s before steps) (ready : LowerStackReady s.ifaceState.stack) :
    IpCallsAt s.ifaceState.stack.last_now (ipCallsOf steps) := by
  induction made with
  | stop _ made => exact made.clocked ready
  | next advanced made _ ih =>
    obtain ⟨ready', _, same⟩ := egress_round_keeps_ready advanced ready
    exact .steps (made.clocked ready) (by rw [← same]; exact ih ready')

theorem UntilBlockedSteps.clocked {s : p.State} {before : Bool} {steps : Steps}
    (made : UntilBlockedSteps p isIp udpEmpty tcpIdle now s before steps) (ready : LowerStackReady s.ifaceState.stack) :
    IpCallsAt s.ifaceState.stack.last_now (ipCallsOf steps) := by
  cases made with
  | full _ made => exact made.clocked ready
  | @ready stack _ _ _ _ drained made then_ =>
    obtain ⟨ready', same⟩ := lower_drain_keeps_ready drained ready
    have rounds := then_.clocked (s := ⟨{ s.ifaceState with stack }, _, s.sockets⟩) ready'
    exact .steps (made.clocked ready) (by rw [← same]; exact rounds)

theorem PhaseSteps.clocked {s : p.State} {before : Bool} {steps : Steps}
    (made : PhaseSteps p isIp udpEmpty tcpIdle now s before steps) (ready : LowerStackReady s.ifaceState.stack) :
    IpCallsAt s.ifaceState.stack.last_now (ipCallsOf steps) := by
  obtain ⟨_, _, _, _, _, _, _, _, settles, run, first, -, calls, rfl⟩ := made
  cases settles with
  | mk call =>
    obtain ⟨ready', same⟩ := ready.settles (.of_due call)
    refine .step (.cons rfl (.none _)) ?_
    rw [← same]
    refine .steps (first.clocked ready') (.step ?_ .noSteps)
    obtain rfl | ⟨_, rfl⟩ := EgressEnd.ipCalls_told calls
    · exact .none _
    · exact .cons (until_blocked_run_keeps_ready run ready').2.2 (.none _)

theorem PullSteps.clocked {s : stackOn! p.link p.ip} {set : p.Sockets} {steps : Steps} (made : PullSteps p s set steps) :
    IpCallsAt s.last_now (ipCallsOf steps) := by
  obtain ⟨_, calls, rfl⟩ := made
  exact .step calls.clocked .noSteps

theorem ResumeSteps.clocked {s : p.State} {steps : Steps} (made : ResumeSteps p isIp now s steps)
    (ready : LowerStackReady s.ifaceState.stack) : IpCallsAt s.ifaceState.stack.last_now (ipCallsOf steps) := by
  induction made with
  | stop pulled listed _ made =>
    obtain ⟨ready', same, _⟩ := pull_phase_keeps_ready p.tcp p.udp pulled ready
    exact .steps listed.clocked (by rw [← same]; exact made.clocked ready')
  | again pulled listed phase made _ ih =>
    obtain ⟨ready₁, same₁, _⟩ := pull_phase_keeps_ready p.tcp p.udp pulled ready
    obtain ⟨ready₂, _, same₂⟩ := until_blocked_keeps_ready phase ready₁
    exact .steps (.steps listed.clocked (by rw [← same₁]; exact made.clocked ready₁))
      (by rw [← same₁, ← same₂]; exact ih ready₂)

/-- **Every call of IP in the egress loop is given the clock the loop began with.** -/
theorem EgressSteps.clocked {s : p.State} {before : Bool} {steps : Steps}
    (made : EgressSteps p isIp udpEmpty now s before steps) (ready : LowerStackReady s.ifaceState.stack) :
    IpCallsAt s.ifaceState.stack.last_now (ipCallsOf steps) := by
  obtain ⟨idle, mid, changed, resume, first, rest, _, run, phase, resumed, rfl⟩ := made
  obtain ⟨ready', _, same⟩ := until_blocked_keeps_ready run ready
  exact .steps (phase.clocked ready) (resumed.clocked fun made => by rw [← same]; exact made.clocked ready')

#print axioms EgressSteps.clocked

end StackGlue.Poll
