import StackProofs.Top.Glue.PollNetTraceWriteProducerSteps
import StackProofs.Top.Glue.PollNetTraceWriteProducerLower
import StackProofs.Top.Glue.PollNetTraceWriteProducerTurn
import StackProofs.Top.Glue.PollNetTraceWriteProducerMedium
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderLoop
import StackProofs.Effect.Tx.TcpFirst

/-! # The walk of a turn

Each native run beside its listed steps gives the walk, and the same run on the recording
device leaves exactly the walk's entries behind what was there. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {now : time.Instant}

local notation "Steps" => List (IpStepMade p.ip p.TransportTurn)
local notation "Entries" => List (PublicDeviceEntry p.D)

variable (p now) in
/-- The steps walked from `dev` to `next`, and the same run on the recorder. `again a b` is the recorded
run that begins with the list `a` and ends with `b`. -/
def ProducedRun (steps : Steps) (dev next : p.D)
    (again : Entries → Entries → Prop) : Prop :=
  ∃ entries device, StepsProduced p now steps dev entries device next ∧ ∀ l, again l (l ++ entries)

theorem StepsProduced.append {a b : Steps} {x y z : p.D} {entries more : Entries}
    {device calls : List (PublicDeviceCall p.D)} (one : StepsProduced p now a x entries device y)
    (two : StepsProduced p now b y more calls z) :
    StepsProduced p now (a ++ b) x (entries ++ more) (device ++ calls) z := by
  induction one with
  | done => exact two
  | nothing receive _ ih => exact .nothing receive (ih two)
  | step made _ ih => rw [List.append_assoc, List.append_assoc]; exact .step made (ih two)

theorem StepsProduced.one {step : IpStepMade p.ip p.TransportTurn} {x y : p.D} {entries : Entries}
    {device : List (PublicDeviceCall p.D)} (made : StepProduced p now step x entries device y) :
    StepsProduced p now [step] x entries device y := by
  have whole := StepsProduced.step made (.done y)
  rwa [List.append_nil, List.append_nil] at whole

theorem ProducedRun.still {dev : p.D} {again : Entries → Entries → Prop} (same : ∀ l, again l l) :
    ProducedRun p now [] dev dev again :=
  ⟨[], [], .done _, fun l => by rw [List.append_nil]; exact same l⟩

theorem ProducedRun.imp {steps : Steps} {dev next : p.D} {again other : Entries → Entries → Prop}
    (run : ProducedRun p now steps dev next again) (so : ∀ a b, again a b → other a b) :
    ProducedRun p now steps dev next other := by
  obtain ⟨entries, device, walk, all⟩ := run
  exact ⟨entries, device, walk, fun l => so _ _ (all l)⟩

/-- One run after the other. -/
theorem ProducedRun.then {a b : Steps} {x y z : p.D} {first second whole : Entries → Entries → Prop}
    (one : ProducedRun p now a x y first) (two : ProducedRun p now b y z second)
    (join : ∀ u v w, first u v → second v w → whole u w) : ProducedRun p now (a ++ b) x z whole := by
  obtain ⟨entries, device, walk, all⟩ := one
  obtain ⟨more, calls, walk', all'⟩ := two
  refine ⟨entries ++ more, device ++ calls, walk.append walk', fun l => ?_⟩
  rw [← List.append_assoc]; exact join _ _ _ (all l) (all' _)

theorem lower_step_walked {s : p.State} {after : stackOn! p.link p.ip} {dev' : p.D} {went : iface.Went}
    {calls : List (IpCallAt p.ip)}
    (ran : iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver s.ifaceState.stack now s.dev = ok (went, after, dev'))
    (made : lowerStepCalls p.driver now s.ifaceState.stack s.dev = ok calls) :
    ProducedRun p now [lowerStep p s after calls] s.dev dev' fun a b =>
      iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem (recordingDevice p.driver) s.ifaceState.stack now (s.dev, a) =
        ok (went, after, dev', b) := by
  obtain ⟨entries, device, order, all, wrote⟩ := lower_step_produced ran made
  exact ⟨entries, device, .one (.lower ran order wrote), all⟩

theorem lower_drain_walked {i : p.Iface} {set : p.Sockets} {s s' : stackOn! p.link p.ip} {dev dev' : p.D}
    {before continues changed : Bool} {steps : Steps} (run : LowerDrain p.driver now s dev before s' dev' continues changed)
    (made : LowerSteps p now ⟨{ i with stack := s }, dev, set⟩ steps) :
    ProducedRun p now steps dev dev' fun a b =>
      LowerDrain (recordingDevice p.driver) now s (dev, a) before s' (dev', b) continues changed := by
  have last {s after : stackOn! p.link p.ip} {dev dev' : p.D} {went : iface.Went} {steps : Steps}
      (step : iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver s now dev = ok (went, after, dev')) (ends : went ≠ .Sent)
      (made : LowerSteps p now ⟨{ i with stack := s }, dev, set⟩ steps) : ProducedRun p now steps dev dev' fun a b =>
        iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem (recordingDevice p.driver) s now (dev, a) = ok (went, after, dev', b) := by
    cases made with
    | last ran _ made => cases Library.ok_inj (step.symm.trans ran); exact lower_step_walked ran made
    | sent ran => exact (ends (Library.ok_pair_inj (step.symm.trans ran)).1).elim
  induction run generalizing steps with
  | idle step => exact (last step nofun made).imp fun _ _ => .idle
  | retry step => exact (last step nofun made).imp fun _ _ => .retry
  | blocked step => exact (last step nofun made).imp fun _ _ => .blocked
  | sent step _ ih =>
    cases made with
    | last ran ends => exact (ends (Library.ok_pair_inj (ran.symm.trans step)).1).elim
    | sent ran made then_ =>
      cases Library.ok_inj (step.symm.trans ran)
      exact (lower_step_walked ran made).then (ih then_) fun _ _ _ => .sent

variable {isIp : Bool}

theorem tcp_step_walked {state state' : p.Iface} {dev dev' : p.D} {set set' : p.Sockets} {went : iface.Went}
    {calls : List (IpCallAt p.ip)} (medium : isIp = isIpMediumBool state.stack.link.medium)
    (ran : iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp state now dev set =
      ok (went, state', dev', set'))
    (made : tcpStepCalls p.driver p.tcp isIp now state.stack dev set.tcp.host = ok calls) :
    ProducedRun p now [⟨.tcp ⟨state, set, state', set'⟩, calls⟩] dev dev' (fun a b =>
      iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem (recordingDevice p.driver) p.tcp p.udp state now (dev, a) set =
        ok (went, state', (dev', b), set')) ∧ isIp = isIpMediumBool state'.stack.link.medium := by
  obtain ⟨entries, device, order, all, host, wrote⟩ := tcp_step_produced medium ran made
  exact ⟨⟨entries, device, .one (.transport (.tcp medium ran order wrote)), all⟩,
    by rw [tcp_step_keeps_medium ran]; exact medium⟩

theorem udp_step_walked {state state' : p.Iface} {dev dev' : p.D} {set set' : p.Sockets} {went : iface.Went}
    {calls : List (IpCallAt p.ip)} (medium : isIp = isIpMediumBool state.stack.link.medium)
    (ran : iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp state now dev set =
      ok (went, state', dev', set'))
    (made : udpStepCalls p.driver p.udp isIp now state.stack dev set.udp.udp = ok calls) :
    ProducedRun p now [⟨.udp ⟨state, set, state', set'⟩, calls⟩] dev dev' (fun a b =>
      iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem (recordingDevice p.driver) p.tcp p.udp state now (dev, a) set =
        ok (went, state', (dev', b), set')) ∧ isIp = isIpMediumBool state'.stack.link.medium := by
  obtain ⟨entries, device, order, all, host, wrote⟩ := udp_step_produced medium ran made
  exact ⟨⟨entries, device, .one (.transport (.udp medium ran order wrote)), all⟩,
    by rw [udp_step_keeps_medium ran]; exact medium⟩

private theorem tcp_turn_run_walked {state state' : p.Iface} {dev dev' : p.D} {set set' : p.Sockets}
    {udpMay before after : Bool} {went : iface.Went} {steps : Steps}
    (run : TcpTurnRun isIp p.driver p.tcp p.udp now udpMay state dev set before state' dev' set' after went)
    (medium : isIp = isIpMediumBool state.stack.link.medium)
    (made : TcpTurnSteps p isIp now udpMay ⟨state, dev, set⟩ steps) :
    ProducedRun p now steps dev dev' (fun a b =>
      TcpTurnRun isIp (recordingDevice p.driver) p.tcp p.udp now udpMay state (dev, a) set before state' (dev', b) set'
        after went) ∧ isIp = isIpMediumBool state'.stack.link.medium := by
  induction run generalizing steps with
  | stop notSent step =>
    cases made with
    | last ran made _ =>
      cases Library.ok_inj (step.symm.trans ran)
      have one := tcp_step_walked medium step made
      exact ⟨one.1.imp fun _ _ => .stop notSent, one.2⟩
    | sent ran => exact (notSent (Library.ok_pair_inj (step.symm.trans ran)).1).elim
  | sentIdle step idle nz future =>
    cases made with
    | last ran made _ =>
      cases Library.ok_inj (step.symm.trans ran)
      have one := tcp_step_walked medium step made
      exact ⟨one.1.imp fun _ _ h => .sentIdle h idle nz future, one.2⟩
    | sent ran _ idle' due =>
      cases Library.ok_inj (step.symm.trans ran)
      obtain rfl := Library.ok_inj (idle.symm.trans idle')
      exact (due.elim nz (· future)).elim
  | sentYieldWake step idle nz due yield =>
    cases made with
    | last ran made _ =>
      cases Library.ok_inj (step.symm.trans ran)
      have one := tcp_step_walked medium step made
      exact ⟨one.1.imp fun _ _ h => .sentYieldWake h idle nz due yield, one.2⟩
    | sent _ _ _ _ alone => rw [yield] at alone; cases alone
  | sentYield step idle yield =>
    cases made with
    | last ran made _ =>
      cases Library.ok_inj (step.symm.trans ran)
      have one := tcp_step_walked medium step made
      exact ⟨one.1.imp fun _ _ h => .sentYield h idle yield, one.2⟩
    | sent _ _ _ _ alone => rw [yield] at alone; cases alone
  | sentMoreWake step idle nz due noYield _ ih =>
    cases made with
    | last ran _ ends =>
      obtain ⟨rfl, same⟩ := Library.ok_pair_inj (step.symm.trans ran)
      cases same
      rcases ends with no | yield | ⟨wake, idle', nz', future⟩
      · exact (no rfl).elim
      · rw [noYield] at yield; cases yield
      · obtain rfl := Library.ok_inj (idle.symm.trans idle'); exact (due future).elim
    | sent ran made idle' _ _ then_ =>
      cases Library.ok_inj (step.symm.trans ran)
      obtain rfl := Library.ok_inj (idle.symm.trans idle')
      rw [ite_eq_right nz] at then_
      have one := tcp_step_walked medium step made
      have rest := ih one.2 then_
      exact ⟨one.1.then rest.1 fun _ _ _ h more => .sentMoreWake h idle nz due noYield more, rest.2⟩
  | sentMore step idle noYield _ ih =>
    cases made with
    | last ran _ ends =>
      obtain ⟨rfl, same⟩ := Library.ok_pair_inj (step.symm.trans ran)
      cases same
      rcases ends with no | yield | ⟨wake, idle', nz', _⟩
      · exact (no rfl).elim
      · rw [noYield] at yield; cases yield
      · exact (nz' (Library.ok_inj (idle'.symm.trans idle))).elim
    | sent ran made idle' _ _ then_ =>
      cases Library.ok_inj (step.symm.trans ran)
      obtain rfl := Library.ok_inj (idle.symm.trans idle')
      rw [ite_eq_left rfl] at then_
      have one := tcp_step_walked medium step made
      have rest := ih one.2 then_
      exact ⟨one.1.then rest.1 fun _ _ _ h more => .sentMore h idle noYield more, rest.2⟩

private theorem udp_turn_run_walked {state state' : p.Iface} {dev dev' : p.D} {set set' : p.Sockets}
    {tcpDue before after : Bool} {went : iface.Went} {steps : Steps}
    (run : UdpTurnRun isIp p.driver p.tcp p.udp now tcpDue state dev set before state' dev' set' after went)
    (medium : isIp = isIpMediumBool state.stack.link.medium)
    (made : UdpTurnSteps p isIp now tcpDue ⟨state, dev, set⟩ steps) :
    ProducedRun p now steps dev dev' (fun a b =>
      UdpTurnRun isIp (recordingDevice p.driver) p.tcp p.udp now tcpDue state (dev, a) set before state' (dev', b) set'
        after went) ∧ isIp = isIpMediumBool state'.stack.link.medium := by
  induction run generalizing steps with
  | stop notSent step =>
    cases made with
    | last ran made _ =>
      cases Library.ok_inj (step.symm.trans ran)
      have one := udp_step_walked medium step made
      exact ⟨one.1.imp fun _ _ => .stop notSent, one.2⟩
    | sent ran => exact (notSent (Library.ok_pair_inj (step.symm.trans ran)).1).elim
  | sentYield step yield =>
    cases made with
    | last ran made _ =>
      cases Library.ok_inj (step.symm.trans ran)
      have one := udp_step_walked medium step made
      exact ⟨one.1.imp fun _ _ h => .sentYield h yield, one.2⟩
    | sent _ _ alone => rw [yield] at alone; cases alone
  | sentMore step noYield _ ih =>
    cases made with
    | last ran _ ends =>
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj (step.symm.trans ran)
      rcases ends with no | yield
      · exact (no rfl).elim
      · rw [noYield] at yield; cases yield
    | sent ran made _ then_ =>
      cases Library.ok_inj (step.symm.trans ran)
      have one := udp_step_walked medium step made
      have rest := ih one.2 then_
      exact ⟨one.1.then rest.1 fun _ _ _ h more => .sentMore h noYield more, rest.2⟩

private theorem tcp_leg_walked {state state' : p.Iface} {dev dev' : p.D} {set set' : p.Sockets}
    {eligible udpMay before after : Bool} {went : iface.Went} {steps : Steps}
    (returned : (if eligible then iface.egress.InterfaceOf.tcp_turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp state now dev set udpMay
      before else ok (.Nothing, state, dev, set, before)) = ok (went, state', dev', set', after))
    (medium : isIp = isIpMediumBool state.stack.link.medium)
    (made : StepsWhen (eligible = true) (TcpTurnSteps p isIp now udpMay ⟨state, dev, set⟩) steps) :
    ProducedRun p now steps dev dev' (fun a b =>
      (if eligible then iface.egress.InterfaceOf.tcp_turn isIp p.link.mem p.ip.mem (recordingDevice p.driver) p.tcp p.udp state now (dev, a)
        set udpMay before else ok (.Nothing, state, (dev, a), set, before)) =
          ok (went, state', (dev', b), set', after)) ∧
      isIp = isIpMediumBool state'.stack.link.medium := by
  cases eligible with
  | false => cases Library.ok_inj returned; rw [made.2 nofun]; exact ⟨.still fun _ => rfl, medium⟩
  | true =>
    obtain ⟨_, _, _, run, done, rfl, rfl⟩ := tcp_turn_to_run returned
    have walked := tcp_turn_run_walked run medium (made.1 rfl)
    exact ⟨walked.1.imp fun _ _ again => tcp_turn_of_run again done, walked.2⟩

private theorem udp_leg_walked {state state' : p.Iface} {dev dev' : p.D} {set set' : p.Sockets}
    {eligible tcpDue before after : Bool} {went : iface.Went} {steps : Steps}
    (returned : (if eligible then iface.egress.InterfaceOf.udp_turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp state now dev set tcpDue
      before else ok (.Nothing, state, dev, set, before)) = ok (went, state', dev', set', after))
    (medium : isIp = isIpMediumBool state.stack.link.medium)
    (made : StepsWhen (eligible = true) (UdpTurnSteps p isIp now tcpDue ⟨state, dev, set⟩) steps) :
    ProducedRun p now steps dev dev' (fun a b =>
      (if eligible then iface.egress.InterfaceOf.udp_turn isIp p.link.mem p.ip.mem (recordingDevice p.driver) p.tcp p.udp state now (dev, a)
        set tcpDue before else ok (.Nothing, state, (dev, a), set, before)) =
          ok (went, state', (dev', b), set', after)) ∧
      isIp = isIpMediumBool state'.stack.link.medium := by
  cases eligible with
  | false => cases Library.ok_inj returned; rw [made.2 nofun]; exact ⟨.still fun _ => rfl, medium⟩
  | true =>
    obtain ⟨_, run, rfl⟩ := udp_turn_to_run returned
    have walked := udp_turn_run_walked run medium (made.1 rfl)
    exact ⟨walked.1.imp fun _ _ again => udp_turn_of_run again, walked.2⟩

/-- One turn, with any number of steps of both transports. -/
theorem turn_walked {state state' : p.Iface} {dev dev' : p.D} {set set' : p.Sockets} {tcpDue udpMay before after : Bool}
    {went : iface.Went} {steps : Steps}
    (returned : iface.egress.InterfaceOf.turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp state now dev set (tcpDue, udpMay) before =
      ok (went, state', dev', set', after)) (medium : isIp = isIpMediumBool state.stack.link.medium)
    (made : TurnSteps p isIp now tcpDue udpMay before ⟨state, dev, set⟩ steps) :
    ProducedRun p now steps dev dev' (fun a b =>
      iface.egress.InterfaceOf.turn isIp p.link.mem p.ip.mem (recordingDevice p.driver) p.tcp p.udp state now (dev, a) set (tcpDue, udpMay)
        before = ok (went, state', (dev', b), set', after)) ∧ isIp = isIpMediumBool state'.stack.link.medium := by
  have when {asked : Prop} {made : Steps → Prop} {steps : Steps} {w : iface.Went} (here : w = .Nothing)
      (x : StepsWhen (w = .Nothing ∧ asked) made steps) : StepsWhen asked made steps :=
    ⟨fun h => x.1 ⟨here, h⟩, fun h => x.2 fun both => h both.2⟩
  cases turn : state.stack.turn with
  | First =>
    rw [turn_tcp_first_eq _ _ _ _ _ _ _ _ _ _ _ turn] at returned
    simp only [turn_tcp_first_eq _ _ _ _ _ _ _ _ _ _ _ turn]
    cases made with
    | udpFirst order => simp [StackEffect.Tx.tcp_first_eq, turn] at order
    | @tcpFirst _ first _ _ _ _ ran' tcp udp =>
      obtain ⟨⟨_, _, _, _, _⟩, ran, rest⟩ := Library.bind_ok_inv returned
      cases Library.ok_inj (ran.symm.trans ran')
      have leg := tcp_leg_walked ran medium tcp
      cases first with
      | Sent | Retry | Full =>
        cases Library.ok_inj rest
        have none_ := udp.2 (by simp)
        subst none_
        rw [List.append_nil]
        exact ⟨leg.1.imp fun _ _ again => by rw [again, Std.bind_ok]; rfl, leg.2⟩
      | Nothing =>
        have next := udp_leg_walked (tcpDue := false) rest leg.2 (when rfl udp)
        exact ⟨leg.1.then next.1 fun _ _ _ again more => by rw [again, Std.bind_ok]; exact more, next.2⟩
  | Second =>
    rw [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ turn] at returned
    simp only [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ turn]
    cases made with
    | tcpFirst order => simp [StackEffect.Tx.tcp_first_eq, turn] at order
    | @udpFirst _ first _ _ _ _ ran' udp tcp =>
      obtain ⟨⟨_, _, _, _, _⟩, ran, rest⟩ := Library.bind_ok_inv returned
      cases Library.ok_inj (ran.symm.trans ran')
      have leg := udp_leg_walked ran medium udp
      cases first with
      | Sent | Retry | Full =>
        cases Library.ok_inj rest
        have none_ := tcp.2 (by simp)
        subst none_
        rw [List.append_nil]
        exact ⟨leg.1.imp fun _ _ again => by rw [again, Std.bind_ok]; rfl, leg.2⟩
      | Nothing =>
        have next := tcp_leg_walked (udpMay := false) rest leg.2 (when rfl tcp)
        exact ⟨leg.1.then next.1 fun _ _ _ again more => by rw [again, Std.bind_ok]; exact more, next.2⟩

#print axioms lower_drain_walked
#print axioms turn_walked

end StackGlue.Poll
