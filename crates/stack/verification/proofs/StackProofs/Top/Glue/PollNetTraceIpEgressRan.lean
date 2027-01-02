import StackProofs.Top.Glue.PollNetTraceIpPartsRan
import StackProofs.Top.Glue.PollNetTraceIpEgress
import StackProofs.Top.Glue.PollNetTraceIpLowerRan
import StackProofs.Top.Glue.PollNetTraceIpTransportRan

/-! # The egress loop makes the calls listed for it

From a lower step, a step of TCP and one of UDP to a drain and a turn. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {isIp udpEmpty tcpIdle : Bool} {now : fictionet_core.Time}

theorem tcp_turn_run_steps {udpMay sent finalSent : Bool} {s s' : p.Iface} {dev dev' : p.D} {set set' : p.Sockets}
    {went : iface.Went} (run : TcpTurnRun isIp p.driver p.tcp p.udp now udpMay s dev set sent s' dev' set' finalSent went) :
    ∃ steps, TcpTurnSteps p isIp now udpMay ⟨s, dev, set⟩ steps ∧ IpCallsRan (ipCallsOf steps) s.stack.ip s'.stack.ip := by
  induction run with
  | @stop s s' dev dev' set set' _ _ unsent step =>
    obtain ⟨_, made, ran⟩ := tcpStepCalls_ran step
    exact ⟨_, .last (s := ⟨s, dev, set⟩) (after := ⟨s', dev', set'⟩) step made (.inl unsent), ran.step⟩
  | @sentIdle s s' dev dev' set set' _ _ step idle later =>
    obtain ⟨_, made, ran⟩ := tcpStepCalls_ran step
    exact ⟨_, .last (s := ⟨s, dev, set⟩) (after := ⟨s', dev', set'⟩) step made (.inr (.inr ⟨_, idle, later⟩)), ran.step⟩
  | @sentYield s s' dev dev' set set' _ _ step _ _ yield =>
    obtain ⟨_, made, ran⟩ := tcpStepCalls_ran step
    exact ⟨_, .last (s := ⟨s, dev, set⟩) (after := ⟨s', dev', set'⟩) step made (.inr (.inl yield)), ran.step⟩
  | @sentMore s mid _ dev midDev _ set midSet _ _ _ _ _ step idle due alone _ ih =>
    obtain ⟨_, made, ran⟩ := tcpStepCalls_ran step
    obtain ⟨_, then_, after⟩ := ih
    exact ⟨_, .sent (s := ⟨s, dev, set⟩) (after := ⟨mid, midDev, midSet⟩) step made idle due alone then_,
      (ran.step (kind := .tcp _)).steps after⟩

theorem udp_turn_run_steps {tcpDue sent finalSent : Bool} {s s' : p.Iface} {dev dev' : p.D} {set set' : p.Sockets}
    {went : iface.Went} (run : UdpTurnRun isIp p.driver p.tcp p.udp now tcpDue s dev set sent s' dev' set' finalSent went) :
    ∃ steps, UdpTurnSteps p isIp now tcpDue ⟨s, dev, set⟩ steps ∧ IpCallsRan (ipCallsOf steps) s.stack.ip s'.stack.ip := by
  induction run with
  | @stop s s' dev dev' set set' _ _ unsent step =>
    obtain ⟨_, made, ran⟩ := udpStepCalls_ran step
    exact ⟨_, .last (s := ⟨s, dev, set⟩) (after := ⟨s', dev', set'⟩) step made (.inl unsent), ran.step⟩
  | @sentYield s s' dev dev' set set' _ step yield =>
    obtain ⟨_, made, ran⟩ := udpStepCalls_ran step
    exact ⟨_, .last (s := ⟨s, dev, set⟩) (after := ⟨s', dev', set'⟩) step made (.inr yield), ran.step⟩
  | @sentMore s mid _ dev midDev _ set midSet _ _ _ _ step alone _ ih =>
    obtain ⟨_, made, ran⟩ := udpStepCalls_ran step
    obtain ⟨_, then_, after⟩ := ih
    exact ⟨_, .sent (s := ⟨s, dev, set⟩) (after := ⟨mid, midDev, midSet⟩) step made alone then_,
      (ran.step (kind := .udp _)).steps after⟩

private theorem tcp_turn_steps {udpMay changed changed' : Bool} {s s' : p.State} {went : iface.Went}
    (run : iface.egress.InterfaceOf.tcp_turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets udpMay changed =
      ok (went, s'.ifaceState, s'.dev, s'.sockets, changed')) :
    ∃ steps, TcpTurnSteps p isIp now udpMay s steps ∧
      IpCallsRan (ipCallsOf steps) s.ifaceState.stack.ip s'.ifaceState.stack.ip := by
  obtain ⟨_, _, _⟩ := s'
  obtain ⟨_, _, _, run, _⟩ := tcp_turn_to_run run
  exact have ⟨_, made, ran⟩ := tcp_turn_run_steps run; ⟨_, made, ran⟩

private theorem udp_turn_steps {tcpDue changed changed' : Bool} {s s' : p.State} {went : iface.Went}
    (run : iface.egress.InterfaceOf.udp_turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets tcpDue changed =
      ok (went, s'.ifaceState, s'.dev, s'.sockets, changed')) :
    ∃ steps, UdpTurnSteps p isIp now tcpDue s steps ∧
      IpCallsRan (ipCallsOf steps) s.ifaceState.stack.ip s'.ifaceState.stack.ip := by
  obtain ⟨_, _, _⟩ := s'
  obtain ⟨_, run, _⟩ := udp_turn_to_run run
  exact have ⟨_, made, ran⟩ := udp_turn_run_steps run; ⟨_, made, ran⟩

/-- A leg of a turn makes its steps where it is asked. -/
private theorem leg_steps {asked changed marked : Bool} {leg} {s out : p.State} {went : iface.Went}
    {Made : List (IpStepMade p.ip p.TransportTurn) → Prop}
    (run : (if asked then leg else ok (.Nothing, s.ifaceState, s.dev, s.sockets, changed)) =
      ok (went, out.ifaceState, out.dev, out.sockets, marked))
    (steps : leg = ok (went, out.ifaceState, out.dev, out.sockets, marked) →
      ∃ steps, Made steps ∧ IpCallsRan (ipCallsOf steps) s.ifaceState.stack.ip out.ifaceState.stack.ip) :
    ∃ steps, StepsWhen (asked = true) Made steps ∧
      IpCallsRan (ipCallsOf steps) s.ifaceState.stack.ip out.ifaceState.stack.ip := by
  cases asked with
  | true =>
    obtain ⟨_, made, ran⟩ := steps run
    exact ⟨_, ⟨fun _ => made, fun no => (no rfl).elim⟩, ran⟩
  | false =>
    have same : s.ifaceState = out.ifaceState := congrArg (·.2.1) (Library.ok_inj run)
    exact ⟨[], ⟨nofun, fun _ => rfl⟩, same ▸ .none _⟩

/-- The second leg goes where the first gave nothing. -/
private theorem second_steps {first went : iface.Went} {asked changed marked : Bool} {leg} {s out : p.State}
    {Made : List (IpStepMade p.ip p.TransportTurn) → Prop}
    (run : (match first with
      | .Nothing => if asked then leg else ok (.Nothing, s.ifaceState, s.dev, s.sockets, changed)
      | other => ok (other, s.ifaceState, s.dev, s.sockets, changed)) = ok (went, out.ifaceState, out.dev, out.sockets, marked))
    (steps : leg = ok (went, out.ifaceState, out.dev, out.sockets, marked) →
      ∃ steps, Made steps ∧ IpCallsRan (ipCallsOf steps) s.ifaceState.stack.ip out.ifaceState.stack.ip) :
    ∃ steps, StepsWhen (first = .Nothing ∧ asked = true) Made steps ∧
      IpCallsRan (ipCallsOf steps) s.ifaceState.stack.ip out.ifaceState.stack.ip := by
  cases first with
  | Nothing =>
    obtain ⟨_, made, ran⟩ := leg_steps run steps
    exact ⟨_, ⟨fun yes => made.1 yes.2, fun no => made.2 fun yes => no ⟨rfl, yes⟩⟩, ran⟩
  | _ =>
    have same : s.ifaceState = out.ifaceState := congrArg (·.2.1) (Library.ok_inj run)
    exact ⟨[], ⟨nofun, fun _ => rfl⟩, same ▸ .none _⟩

theorem turn_steps {one due may changed marked : Bool} {s s' : p.State} {went : iface.Went}
    (run : iface.egress.InterfaceOf.turn isIp one p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets (due, may) changed =
      ok (went, s'.ifaceState, s'.dev, s'.sockets, marked)) :
    ∃ steps, TurnSteps p isIp one now due may changed s steps ∧
      IpCallsRan (ipCallsOf steps) s.ifaceState.stack.ip s'.ifaceState.stack.ip := by
  cases order : s.ifaceState.stack.turn with
  | First =>
    rw [turn_tcp_first _ _ _ _ _ _ _ _ _ _ _ _ order] at run
    obtain ⟨⟨gave, face, dev, set, _⟩, first, second⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at second
    obtain ⟨_, tcp, ranTcp⟩ := leg_steps (out := ⟨face, dev, set⟩) first tcp_turn_steps
    obtain ⟨_, udp, ranUdp⟩ := second_steps (s := ⟨face, dev, set⟩) (first := gave) (by cases gave <;> exact second) udp_turn_steps
    exact ⟨_, .tcpFirst (mid := ⟨face, dev, set⟩) order first tcp udp, ranTcp.steps ranUdp⟩
  | Second =>
    rw [turn_udp_first _ _ _ _ _ _ _ _ _ _ _ _ order] at run
    obtain ⟨⟨gave, face, dev, set, _⟩, first, second⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at second
    obtain ⟨_, udp, ranUdp⟩ := leg_steps (out := ⟨face, dev, set⟩) first udp_turn_steps
    obtain ⟨_, tcp, ranTcp⟩ := second_steps (s := ⟨face, dev, set⟩) (first := gave) (by cases gave <;> exact second) tcp_turn_steps
    exact ⟨_, .udpFirst (mid := ⟨face, dev, set⟩) order first udp tcp, ranUdp.steps ranTcp⟩

private theorem between_steps {s out : p.State} {went : iface.Went}
    (run : betweenFrames isIp p.driver now p.tcp p.udp s = ok (went, out)) :
    ∃ steps, BetweenSteps p isIp now s steps ∧ IpCallsRan (ipCallsOf steps) s.ifaceState.stack.ip out.ifaceState.stack.ip := by
  cases between_ran.mp run with
  | still asks none_ => exact ⟨[], .still asks none_, .none _⟩
  | @turn _ _ _ _ sent asks some_ left clocked turned =>
    obtain ⟨_, made, ran⟩ := turn_steps turned
    refine ⟨_, .turn asks some_ left clocked made, ?_⟩
    obtain ⟨_, ticks, drops⟩ := clocked
    have ran := ((IpCallsRan.one (.clocks ticks drops)).step (kind := .clocks)).steps ran
    cases sent <;> exact ran

private theorem drain_step_steps {s out : p.State} {went : iface.Went}
    (run : drainStep isIp p.driver now p.tcp p.udp s = ok (went, out)) :
    ∃ steps, DrainStepMade p isIp now s steps ∧
      IpCallsRan (ipCallsOf steps) s.ifaceState.stack.ip out.ifaceState.stack.ip := by
  obtain ⟨⟨gave, mid⟩, first, second⟩ := Library.bind_ok_inv run
  obtain ⟨_, between, ran⟩ : ∃ steps, StepsWhen (s.ifaceState.stack.own_last = true) (BetweenSteps p isIp now s) steps ∧
      IpCallsRan (ipCallsOf steps) s.ifaceState.stack.ip mid.ifaceState.stack.ip := by
    have asked := first
    unfold transportsFirst at asked
    split at asked
    · obtain ⟨_, made, ran⟩ := between_steps asked
      exact ⟨_, ⟨fun _ => made, fun no => absurd ‹_› no⟩, ran⟩
    · cases Library.ok_inj asked; exact ⟨[], ⟨fun yes => absurd yes ‹_›, fun _ => rfl⟩, .none _⟩
  obtain ⟨_, lower, after⟩ : ∃ steps, StepsWhen (gave = .Nothing) (LowerStepMade p now mid) steps ∧
      IpCallsRan (ipCallsOf steps) mid.ifaceState.stack.ip out.ifaceState.stack.ip := by
    cases gave with
    | Nothing =>
      obtain ⟨⟨_, _, _⟩, step, same⟩ := Library.bind_ok_inv second
      cases Library.ok_inj same
      obtain ⟨_, made, ran⟩ := lowerStepCalls_ran step
      exact ⟨_, ⟨fun _ => ⟨_, _, _, _, step, made, rfl⟩, fun no => (no rfl).elim⟩, ran.step⟩
    | _ => cases Library.ok_inj second; exact ⟨[], ⟨nofun, fun _ => rfl⟩, .none _⟩
  exact ⟨_, ⟨_, _, _, _, first, between, lower, rfl⟩, ran.steps after⟩

theorem lower_drain_steps {s out : p.State} {before changed : Bool} {went : iface.Went}
    (run : LowerDrain isIp p.driver now p.tcp p.udp s before went out changed) :
    ∃ steps, DrainSteps p isIp now s steps ∧ IpCallsRan (ipCallsOf steps) s.ifaceState.stack.ip out.ifaceState.stack.ip := by
  induction run with
  | idle step | stop step =>
    obtain ⟨_, made, ran⟩ := drain_step_steps step
    exact ⟨_, .last step (by simp [GoesOn, Eased.not_pressed, *]) made, ran⟩
  | sent step _ ih | dropped step _ _ ih =>
    obtain ⟨_, made, ran⟩ := drain_step_steps step
    obtain ⟨_, then_, after⟩ := ih
    exact ⟨_, .next step (by simp [GoesOn, *]) made then_, ran.steps after⟩

#print axioms lower_drain_steps

end StackGlue.Poll
