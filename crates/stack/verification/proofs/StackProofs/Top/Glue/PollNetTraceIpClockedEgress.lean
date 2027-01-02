import StackProofs.Top.Glue.PollNetTraceIpClocked
import StackProofs.Top.Glue.PollNetTraceIpEgress
import StackProofs.Top.Glue.PollEgressLowerReadiness

/-! # The time the egress loop gives IP

No step of the egress loop moves the stack's clock, so every call of IP it lists is given the clock
the loop began with. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {isIp udpEmpty tcpIdle : Bool} {now : fictionet_core.Time} {began : p.Iface} {s : p.State}
  {steps : List (IpStepMade p.ip p.TransportTurn)}

/-- Every step of the loop keeps the clock it began with. -/
private abbrev keep (now : fictionet_core.Time) (began : p.Iface) := ready_since_kept p.driver now p.tcp p.udp began

private theorem LowerStepMade.clocked (made : LowerStepMade p now s steps) (since : ReadySince began s.ifaceState) :
    IpCallsAt began.stack.last_now (ipCallsOf steps) := by
  obtain ⟨_, _, _, _, -, calls, rfl⟩ := made
  exact .step (since.last_now ▸ lowerStepCalls_clocked calls) .noSteps

private theorem TcpTurnSteps.clocked {may : Bool} (made : TcpTurnSteps p isIp now may s steps) :
    ReadySince began s.ifaceState → IpCallsAt began.stack.last_now (ipCallsOf steps) := by
  induction made with
  | last _ made _ => exact fun since => .step (since.last_now ▸ .of_asks (tcpStepCalls_asks made)) .noSteps
  | sent ran made _ _ _ _ ih =>
    exact fun since => .step (since.last_now ▸ .of_asks (tcpStepCalls_asks made)) (ih ((keep now began).tcp_step ran since))

private theorem UdpTurnSteps.clocked {due : Bool} (made : UdpTurnSteps p isIp now due s steps) :
    ReadySince began s.ifaceState → IpCallsAt began.stack.last_now (ipCallsOf steps) := by
  induction made with
  | last _ made _ => exact fun since => .step (since.last_now ▸ .of_asks (udpStepCalls_asks made)) .noSteps
  | sent ran made _ _ ih =>
    exact fun since => .step (since.last_now ▸ .of_asks (udpStepCalls_asks made)) (ih ((keep now began).udp_step ran since))

private theorem TurnSteps.clocked {one due may changed : Bool} (made : TurnSteps p isIp one now due may changed s steps)
    (since : ReadySince began s.ifaceState) : IpCallsAt began.stack.last_now (ipCallsOf steps) := by
  cases made with
  | @tcpFirst mid _ _ _ _ _ ran tcp udp =>
    refine .steps (tcp.clocked (·.clocked since)) (udp.clocked (·.clocked ?_))
    split at ran
    · exact (keep now began).tcpTurn ran since
    · cases mid; cases Library.ok_inj ran; exact since
  | @udpFirst mid _ _ _ _ _ ran udp tcp =>
    refine .steps (udp.clocked (·.clocked since)) (tcp.clocked (·.clocked ?_))
    split at ran
    · exact (keep now began).udpTurn ran since
    · cases mid; cases Library.ok_inj ran; exact since

private theorem BetweenSteps.clocked (made : BetweenSteps p isIp now s steps) (since : ReadySince began s.ifaceState) :
    IpCallsAt began.stack.last_now (ipCallsOf steps) := by
  cases made with
  | still => exact .noSteps
  | turn _ _ _ clocks made =>
    exact .step (.cons since.last_now (.none _)) (made.clocked ((keep now began).clocks clocks since))

private theorem DrainSteps.clocked (made : DrainSteps p isIp now s steps) :
    ReadySince began s.ifaceState → IpCallsAt began.stack.last_now (ipCallsOf steps) := by
  have one {s : p.State} {steps} (made : DrainStepMade p isIp now s steps) (since : ReadySince began s.ifaceState) :
      IpCallsAt began.stack.last_now (ipCallsOf steps) := by
    obtain ⟨_, _, _, _, first, between, lower, rfl⟩ := made
    exact .steps (between.clocked (·.clocked since)) (lower.clocked (·.clocked ((keep now began).transports first since)))
  induction made with
  | last _ _ made => exact one made
  | next ran _ made _ ih => exact fun since => .steps (one made since) (ih ((keep now began).step ran since))

private theorem RoundsSteps.clocked {before : Bool} (made : RoundsSteps p isIp udpEmpty tcpIdle now s before steps) :
    ReadySince began s.ifaceState → IpCallsAt began.stack.last_now (ipCallsOf steps) := by
  have one {s : p.State} {before steps} (made : RoundSteps p isIp udpEmpty tcpIdle now s before steps)
      (since : ReadySince began s.ifaceState) : IpCallsAt began.stack.last_now (ipCallsOf steps) := by
    cases made with
    | idle => exact .noSteps
    | turn _ _ made => exact made.clocked since
  induction made with
  | stop _ made => exact one made
  | next advanced made _ ih => exact fun since => .steps (one made since) (ih ((keep now began).round advanced since))

private theorem PhaseSteps.clocked {before : Bool} (made : PhaseSteps p isIp udpEmpty tcpIdle now s before steps)
    (since : ReadySince began s.ifaceState) : IpCallsAt began.stack.last_now (ipCallsOf steps) := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨call⟩, run, first, -, listed, rfl⟩ := made
  obtain ⟨_, _, _, _, _, drained, drain, rounds, rfl⟩ := first
  have settled := (keep now began).settle (dev := s.dev) (.of_due call) since
  refine .step (.cons since.last_now (.none _)) (.steps (.steps (drain.clocked settled)
    (rounds.clocked (·.clocked ((keep now began).drain drained settled)))) ?_)
  refine ((keep now began).blocked run settled).last_now ▸ .step ?_ .noSteps
  obtain rfl | ⟨_, rfl⟩ := EgressEnd.ipCalls_told listed <;> simp [IpCallsAt]

theorem PullSteps.clocked {s : stackOn! p.link p.ip} {set : p.Sockets} (made : PullSteps p s set steps) :
    IpCallsAt s.last_now (ipCallsOf steps) := by
  obtain ⟨_, calls, rfl⟩ := made
  exact .step calls.clocked .noSteps

private theorem ResumeSteps.clocked (made : ResumeSteps p isIp now s steps) :
    ReadySince began s.ifaceState → IpCallsAt began.stack.last_now (ipCallsOf steps) := by
  induction made with
  | stop pulled listed _ made =>
    exact fun since => .steps (since.last_now ▸ listed.clocked) (made.clocked (since.pulled p.tcp p.udp pulled))
  | again pulled listed phase made _ ih =>
    intro since
    have pulled := since.pulled p.tcp p.udp pulled
    exact .steps (.steps (since.last_now ▸ listed.clocked) (made.clocked pulled)) (ih ((keep now began).phase phase pulled))

/-- **Every call of IP in the egress loop is given the clock the loop began with.** -/
theorem EgressSteps.clocked {before : Bool} (made : EgressSteps p isIp udpEmpty now s before steps)
    (ready : LowerStackReady s.ifaceState.stack) : IpCallsAt s.ifaceState.stack.last_now (ipCallsOf steps) := by
  obtain ⟨_, _, _, _, _, _, _, run, phase, resumed, rfl⟩ := made
  exact .steps (phase.clocked ready.begun)
    (resumed.clocked (·.clocked ((keep now s.ifaceState).phase run ready.begun)))

#print axioms EgressSteps.clocked

end StackGlue.Poll
