import StackProofs.Top.Glue.PollNetTraceIpPartsRan
import StackProofs.Top.Glue.PollNetTraceIpEgress
import StackProofs.Top.Glue.PollNetTraceIpLowerRan
import StackProofs.Top.Glue.PollNetTraceIpTransportRan

/-! # The egress loop makes the calls listed for it

From a lower step, a step of TCP and one of UDP to a drain and a turn. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {isIp udpEmpty tcpIdle : Bool} {now : time.Instant}

theorem lower_drain_steps (i : p.Iface) (set : p.Sockets) {s s' : stackOn! p.link p.ip} {dev dev' : p.D}
    {marked continues changed : Bool} (run : LowerDrain p.driver now s dev marked s' dev' continues changed) :
    ∃ steps, LowerSteps p now ⟨{ i with stack := s }, dev, set⟩ steps ∧ IpCallsRan (ipCallsOf steps) s.ip s'.ip := by
  induction run with
  | idle step | retry step | blocked step =>
    obtain ⟨_, made, ran⟩ := lowerStepCalls_ran step
    exact ⟨_, .last (s := ⟨{ i with stack := _ }, _, set⟩) step (by exact nofun) made, ran.step⟩
  | sent step _ ih =>
    obtain ⟨_, made, ran⟩ := lowerStepCalls_ran step
    obtain ⟨_, then_, after⟩ := ih
    exact ⟨_, .sent (s := ⟨{ i with stack := _ }, _, set⟩) step made then_, (ran.step (kind := .lower _)).steps after⟩

/-- A lower step, and the drain after it if it sent. -/
theorem lower_step_then (set : p.Sockets) {i : p.Iface} {s' s'' : stackOn! p.link p.ip} {dev dev' dev'' : p.D}
    {continues changed : Bool}
    (step : iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver i.stack now dev = ok (.Sent, s', dev'))
    (drain : LowerDrain p.driver now s' dev' true s'' dev'' continues changed) :
    ∃ steps, LowerSteps p now ⟨i, dev, set⟩ steps ∧ IpCallsRan (ipCallsOf steps) i.stack.ip s''.ip := by
  obtain ⟨_, made, ran⟩ := lowerStepCalls_ran step
  obtain ⟨_, then_, after⟩ := lower_drain_steps i set drain
  exact ⟨_, .sent (s := ⟨i, dev, set⟩) step made then_, (ran.step (kind := .lower _)).steps after⟩

theorem tcp_turn_run_steps {udpMay sent finalSent : Bool} {s s' : p.Iface} {dev dev' : p.D} {set set' : p.Sockets}
    {went : iface.Went} (run : TcpTurnRun isIp p.driver p.tcp p.udp now udpMay s dev set sent s' dev' set' finalSent went) :
    ∃ steps, TcpTurnSteps p isIp now udpMay ⟨s, dev, set⟩ steps ∧ IpCallsRan (ipCallsOf steps) s.stack.ip s'.stack.ip := by
  induction run with
  | @stop s s' dev dev' set set' _ _ unsent step =>
    obtain ⟨_, made, ran⟩ := tcpStepCalls_ran step
    exact ⟨_, .last (s := ⟨s, dev, set⟩) (after := ⟨s', dev', set'⟩) step made (.inl unsent), ran.step⟩
  | @sentIdle s s' dev dev' set set' _ _ step idle some_ later =>
    obtain ⟨_, made, ran⟩ := tcpStepCalls_ran step
    exact ⟨_, .last (s := ⟨s, dev, set⟩) (after := ⟨s', dev', set'⟩) step made (.inr (.inr ⟨_, idle, some_, later⟩)), ran.step⟩
  | @sentYieldWake s s' dev dev' set set' _ _ step _ _ _ yield
  | @sentYield s s' dev dev' set set' _ step _ yield =>
    obtain ⟨_, made, ran⟩ := tcpStepCalls_ran step
    exact ⟨_, .last (s := ⟨s, dev, set⟩) (after := ⟨s', dev', set'⟩) step made (.inr (.inl yield)), ran.step⟩
  | @sentMoreWake s mid _ dev midDev _ set midSet _ _ _ wake _ step idle some_ due alone _ ih =>
    obtain ⟨_, made, ran⟩ := tcpStepCalls_ran step
    obtain ⟨_, then_, after⟩ := ih
    exact ⟨_, .sent (s := ⟨s, dev, set⟩) (after := ⟨mid, midDev, midSet⟩) step made idle (.inr due) alone
      (by rw [ite_eq_right some_]; exact then_), (ran.step (kind := .tcp _)).steps after⟩
  | @sentMore s mid _ dev midDev _ set midSet _ _ _ _ step idle alone _ ih =>
    obtain ⟨_, made, ran⟩ := tcpStepCalls_ran step
    obtain ⟨_, then_, after⟩ := ih
    exact ⟨_, .sent (s := ⟨s, dev, set⟩) (after := ⟨mid, midDev, midSet⟩) step made idle (.inl rfl) alone
      (by rw [ite_eq_left rfl]; exact then_), (ran.step (kind := .tcp _)).steps after⟩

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
  obtain ⟨_, _, _, run, _⟩ := tcp_turn_to_run run
  exact tcp_turn_run_steps run

private theorem udp_turn_steps {tcpDue changed changed' : Bool} {s s' : p.State} {went : iface.Went}
    (run : iface.egress.InterfaceOf.udp_turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets tcpDue changed =
      ok (went, s'.ifaceState, s'.dev, s'.sockets, changed')) :
    ∃ steps, UdpTurnSteps p isIp now tcpDue s steps ∧
      IpCallsRan (ipCallsOf steps) s.ifaceState.stack.ip s'.ifaceState.stack.ip := by
  obtain ⟨_, run, _⟩ := udp_turn_to_run run
  exact udp_turn_run_steps run

theorem turn_steps {due may changed marked : Bool} {s s' : p.State} {went : iface.Went}
    (run : iface.egress.InterfaceOf.turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets (due, may) changed =
      ok (went, s'.ifaceState, s'.dev, s'.sockets, marked)) :
    ∃ steps, TurnSteps p isIp now due may changed s steps ∧
      IpCallsRan (ipCallsOf steps) s.ifaceState.stack.ip s'.ifaceState.stack.ip := by
  unfold iface.egress.InterfaceOf.turn at run
  simp only [uncurry_apply_pair] at run
  obtain ⟨first, order, run⟩ := Library.bind_ok_inv run
  cases first with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨i, d, set, ch, went₁⟩, one, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨a, whenA, ranA, half⟩ : ∃ a, StepsWhen (due = true) (TcpTurnSteps p isIp now may s) a ∧
        IpCallsRan (ipCallsOf a) s.ifaceState.stack.ip i.stack.ip ∧
        (if due then iface.egress.InterfaceOf.tcp_turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets may
          changed else ok (.Nothing, s.ifaceState, s.dev, s.sockets, changed)) = ok (went₁, i, d, set, ch) := by
      cases due with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at one ⊢
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := one
        exact ⟨[], ⟨nofun, fun _ => rfl⟩, .none _, rfl, rfl, rfl, rfl, rfl⟩
      | true =>
        simp only [↓reduceIte] at one ⊢
        obtain ⟨⟨_, _, _, _, _⟩, ran, one⟩ := Library.bind_ok_inv one
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at one
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := one
        obtain ⟨a, made, after⟩ := tcp_turn_steps (s' := ⟨_, _, _⟩) ran
        exact ⟨a, ⟨fun _ => made, fun no => (no trivial).elim⟩, after, ran⟩
    obtain ⟨b, whenB, ranB⟩ : ∃ b, StepsWhen (went₁ = .Nothing ∧ may = true) (UdpTurnSteps p isIp now false ⟨i, d, set⟩) b ∧
        IpCallsRan (ipCallsOf b) i.stack.ip s'.ifaceState.stack.ip := by
      have stays (no : ¬ (went₁ = .Nothing ∧ may = true)) (same : i = s'.ifaceState) :
          ∃ b, StepsWhen (went₁ = .Nothing ∧ may = true) (UdpTurnSteps p isIp now false ⟨i, d, set⟩) b ∧
            IpCallsRan (ipCallsOf b) i.stack.ip s'.ifaceState.stack.ip :=
        ⟨[], ⟨fun yes => (no yes).elim, fun _ => rfl⟩, same ▸ .none _⟩
      cases went₁ with
      | Nothing =>
        cases may with
        | true =>
          simp only [↓reduceIte] at run
          obtain ⟨b, made, after⟩ := udp_turn_steps (s := ⟨i, d, set⟩) run
          exact ⟨b, ⟨fun _ => made, fun no => (no ⟨rfl, rfl⟩).elim⟩, after⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
          exact stays (by exact nofun) run.2.1
      | Sent | Retry | Full =>
        simp only [ok.injEq, Prod.mk.injEq] at run
        exact stays (by exact nofun) run.2.1
    exact ⟨_, .tcpFirst (mid := ⟨i, d, set⟩) order half whenA whenB, ranA.steps ranB⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨⟨i, d, set, ch, went₁⟩, one, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨a, whenA, ranA, half⟩ : ∃ a, StepsWhen (may = true) (UdpTurnSteps p isIp now due s) a ∧
        IpCallsRan (ipCallsOf a) s.ifaceState.stack.ip i.stack.ip ∧
        (if may then iface.egress.InterfaceOf.udp_turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets due
          changed else ok (.Nothing, s.ifaceState, s.dev, s.sockets, changed)) = ok (went₁, i, d, set, ch) := by
      cases may with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at one ⊢
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := one
        exact ⟨[], ⟨nofun, fun _ => rfl⟩, .none _, rfl, rfl, rfl, rfl, rfl⟩
      | true =>
        simp only [↓reduceIte] at one ⊢
        obtain ⟨⟨_, _, _, _, _⟩, ran, one⟩ := Library.bind_ok_inv one
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at one
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := one
        obtain ⟨a, made, after⟩ := udp_turn_steps (s' := ⟨_, _, _⟩) ran
        exact ⟨a, ⟨fun _ => made, fun no => (no trivial).elim⟩, after, ran⟩
    obtain ⟨b, whenB, ranB⟩ : ∃ b, StepsWhen (went₁ = .Nothing ∧ due = true) (TcpTurnSteps p isIp now false ⟨i, d, set⟩) b ∧
        IpCallsRan (ipCallsOf b) i.stack.ip s'.ifaceState.stack.ip := by
      have stays (no : ¬ (went₁ = .Nothing ∧ due = true)) (same : i = s'.ifaceState) :
          ∃ b, StepsWhen (went₁ = .Nothing ∧ due = true) (TcpTurnSteps p isIp now false ⟨i, d, set⟩) b ∧
            IpCallsRan (ipCallsOf b) i.stack.ip s'.ifaceState.stack.ip :=
        ⟨[], ⟨fun yes => (no yes).elim, fun _ => rfl⟩, same ▸ .none _⟩
      cases went₁ with
      | Nothing =>
        cases due with
        | true =>
          simp only [↓reduceIte] at run
          obtain ⟨b, made, after⟩ := tcp_turn_steps (s := ⟨i, d, set⟩) run
          exact ⟨b, ⟨fun _ => made, fun no => (no ⟨rfl, rfl⟩).elim⟩, after⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
          exact stays (by exact nofun) run.2.1
      | Sent | Retry | Full =>
        simp only [ok.injEq, Prod.mk.injEq] at run
        exact stays (by exact nofun) run.2.1
    exact ⟨_, .udpFirst (mid := ⟨i, d, set⟩) order half whenA whenB, ranA.steps ranB⟩

#print axioms turn_steps

end StackGlue.Poll
