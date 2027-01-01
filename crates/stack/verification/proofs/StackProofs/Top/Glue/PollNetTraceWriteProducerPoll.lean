import Batteries.Tactic.OpenPrivate
import StackProofs.Top.Glue.PollNetTraceWriteProducerReceive
import StackProofs.Top.Glue.PollNetTraceWriteProducerLoop
import StackProofs.Top.Glue.PollNetTraceIpSteps
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderCall

/-! # Every frame of a public call has one producer

The steps that a public call made (`PublicCall.IpSteps`), walked beside the raw calls that the
very same call leaves on the recording device. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

open private receive_run from StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderReceive

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

local notation "Steps" => List (IpStepMade p.ip p.TransportTurn)

private theorem poll_walked {start out : p.State} {timestamp : fictionet_core.Time} {answer : iface.PollResult} {steps : Steps}
    (returned : iface.InterfaceOf.poll p.link.mem p.ip.mem p.driver p.tcp p.udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) (made : PollSteps p start timestamp steps) :
    ∃ now timed, iface.InterfaceOf.advance_time p.link.mem p.ip.mem start.ifaceState timestamp = ok (now, timed) ∧
      ProducedRun p now steps start.dev out.dev fun a b =>
        iface.InterfaceOf.poll p.link.mem p.ip.mem (recordingDevice p.driver) p.tcp p.udp start.ifaceState timestamp (start.dev, a)
          start.sockets = ok (answer, (out.recorded b).toTuple) := by
  obtain ⟨input, mid, changed, swept, prepared, loop, sweep, result, sameIface, sameDev⟩ :=
    (public_poll_run_iff p.driver p.tcp p.udp start out timestamp answer).1 returned
  obtain ⟨eff, timed, cfg, acquiring, first, input', routes, receive, egress, advance, owed, entry, before, routes_,
    receive_, egress_, rfl⟩ := made
  obtain rfl := Library.ok_inj (prepared.symm.trans before)
  obtain ⟨same, entered⟩ := poll_before_egress_walked prepared advance owed entry routes_ receive_
  have kinds := pollBeforeEgress_medium_and_isIp prepared
  rw [same] at loop egress_
  have looped := (egress_loop_walked loop (by rw [kinds.1]; exact kinds.2.1) egress_).1
  refine ⟨eff, timed, advance, entered.then (sameDev ▸ looped) fun a b c first second => ?_⟩
  exact (public_poll_run_iff (recordingDevice p.driver) p.tcp p.udp (start.recorded a) (out.recorded c) timestamp
    answer).2 ⟨input.recorded b, mid.recorded c, changed, swept, first, by rw [← same] at second; exact second, sweep,
      result, sameIface, congrArg (·, c) sameDev⟩

private theorem poll_egress_walked {start out : p.State} {timestamp : fictionet_core.Time} {answer : iface.PollResult}
    {steps : Steps}
    (returned : iface.egress.InterfaceOf.poll_egress p.link.mem p.ip.mem p.driver p.tcp p.udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, out.toTuple)) (made : PollEgressSteps p start timestamp steps) :
    ∃ now timed, iface.InterfaceOf.advance_time p.link.mem p.ip.mem start.ifaceState timestamp = ok (now, timed) ∧
      ProducedRun p now steps start.dev out.dev fun a b =>
        iface.egress.InterfaceOf.poll_egress p.link.mem p.ip.mem (recordingDevice p.driver) p.tcp p.udp start.ifaceState timestamp
          (start.dev, a) start.sockets = ok (answer, (out.recorded b).toTuple) := by
  obtain ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, answer', out', acquiring, first, routes, pull,
    egress, run, _, routes_, pull_, egress_, rfl⟩ := made
  obtain ⟨rfl, again⟩ := Library.ok_pair_inj (returned.symm.trans ((standalone_egress_run_iff p.driver p.tcp p.udp).2
    ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, run⟩))
  obtain rfl := EgressState.toTuple_inj again
  have medium : isIp = isIpMediumBool entry.ifaceState.stack.link.medium :=
    Library.ok_inj (run.medium.symm.trans (stack_is_ip_medium_spec _).1)
  have loop := (egress_loop_walked run.loop medium egress_).1
  have same : out.dev = mid.dev := by rw [run.final]
  rw [run.device, ← same] at loop
  have still : StillSteps (routes ++ pull) := fun dev now =>
    (routes_.no_device dev now).append (pull_.no_device dev now)
  have whole := loop.within still StillSteps.nil
  rw [List.append_nil] at whole
  refine ⟨eff, timed, run.advance, whole.imp fun a b again => ?_⟩
  refine (standalone_egress_run_iff (recordingDevice p.driver) p.tcp p.udp (start := start.recorded a)
    (out := out.recorded b)).2 ⟨eff, timed, cfg, synced, isIp, entry.recorded a, mid.recorded b, changed, swept, ?_⟩
  exact ⟨run.advance, run.routes, run.entered, congrArg (·, a) run.device, run.medium, again, run.sweep, run.answer,
    by rw [run.final]⟩

/-- The one frame of `poll_ingress_single`, or none. -/
private theorem single_walked {acquiring active : Bool} {eff : fictionet_core.Time} {ready out : p.State}
    {frame : Option (Slice U8)} {answer : iface.PollIngressSingleResult} {steps : Steps}
    (run : IngressSingleReceive p.driver p.tcp p.udp acquiring active eff ready frame answer out)
    (made : SingleFrameSteps p acquiring active eff ready steps) :
    ProducedRun p eff steps ready.dev out.dev fun a b =>
      IngressSingleReceive (recordingDevice p.driver) p.tcp p.udp acquiring active eff (ready.recorded a) frame answer
        (out.recorded b) := by
  cases run with
  | empty receive total finish totalAfter =>
    cases made with
    | empty =>
      exact ⟨_, _, .nothing receive (.done _), fun l =>
        .empty (ready := ready.recorded l) (receive_run receive l) total finish totalAfter⟩
    | frame receive' => cases (Library.ok_pair_inj (receive.symm.trans receive')).1
  | frame receive total enter deliver leave release pull' finish totalAfter =>
    cases made with
    | empty receive' => cases (Library.ok_pair_inj (receive'.symm.trans receive)).1
    | @frame frame' _ entered' delivered' cleared' arrived' calls pull receive' enter' made' _ _ pulled =>
      obtain ⟨same, _⟩ := Library.ok_pair_inj (receive.symm.trans receive')
      cases same
      have marks (on : Bool) (x y : stackOn! p.link p.ip) :
          StillSteps (if acquiring then [acquiringStep p on x y] else []) := by
        cases acquiring with
        | true => exact acquiringStep_still on x y
        | false => exact StillSteps.nil
      have back : StillSteps ((if acquiring then [acquiringStep p false delivered' cleared'] else []) ++ pull) :=
        fun dev now => (marks false delivered' cleared' dev now).append (pulled.no_device dev now)
      have one := (frame_walked (turn := ⟨{ ready.ifaceState with stack := entered' }, ready.sockets,
        { ready.ifaceState with stack := delivered' }, arrived'⟩) receive release (frameCalls_quiet made')).within
        (marks active ready.ifaceState.stack entered') back
      rw [List.append_assoc, List.singleton_append] at one
      rw [List.append_assoc, List.cons_append]
      exact one.imp fun a _ ⟨_, taken, released⟩ =>
        .frame (ready := ready.recorded a) taken total enter deliver leave released pull' finish totalAfter

private theorem poll_ingress_single_walked {start out : p.State} {timestamp : fictionet_core.Time}
    {answer : iface.PollIngressSingleResult} {steps : Steps}
    (returned : iface.ingress.InterfaceOf.poll_ingress_single p.link.mem p.ip.mem p.driver p.tcp p.udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, out.toTuple)) (made : PollIngressSingleSteps p start timestamp steps) :
    ∃ now timed, iface.InterfaceOf.advance_time p.link.mem p.ip.mem start.ifaceState timestamp = ok (now, timed) ∧
      ProducedRun p now steps start.dev out.dev fun a b =>
        iface.ingress.InterfaceOf.poll_ingress_single p.link.mem p.ip.mem (recordingDevice p.driver) p.tcp p.udp start.ifaceState timestamp
          (start.dev, a) start.sockets = ok (answer, (out.recorded b).toTuple) := by
  obtain ⟨eff, timed, cfg, acquiring, active, ready, frame, answer', out', first, routes, pull, single, run, _, routes_,
    pull_, single_, rfl⟩ := made
  obtain ⟨rfl, again⟩ := Library.ok_pair_inj (returned.symm.trans (ingress_single_run_iff.2
    ⟨eff, timed, cfg, acquiring, active, ready, frame, run⟩))
  obtain rfl := EgressState.toTuple_inj again
  have still : StillSteps (routes ++ pull) := fun dev now =>
    (routes_.no_device dev now).append (pull_.no_device dev now)
  have received := (single_walked run.receive single_).within still StillSteps.nil
  rw [List.append_nil] at received
  rw [run.device] at received
  refine ⟨eff, timed, run.advance, received.imp fun a b again => ?_⟩
  exact (ingress_single_run_iff (start := start.recorded a) (out := out.recorded b)).2
    ⟨eff, timed, cfg, acquiring, active, ready.recorded a, frame, run.advance, run.routes, run.entry,
      congrArg (·, a) run.device, again⟩

/-- The walk of a whole public call: its steps beside the raw entries that the same call leaves on the
recording device, and their calls, all at the time the interface gave them. -/
structure PublicCall.Walked {before after : p.State} (call : PublicCall p before after) (steps : Steps)
    (entries : List (PublicDeviceEntry p.D)) (device : List (PublicDeviceCall p.D)) : Prop where
  order : call.DeviceOrder entries
  walk : ∃ now, StepsProduced p now steps before.dev entries device after.dev ∧ (device = [] ∨ call.DeviceTime now)

/-- Every public call walks. This asks for no law and no reached state. -/
theorem PublicCall.walked {before after : p.State} (call : PublicCall p before after) {steps : Steps}
    (made : call.IpSteps steps) : ∃ entries device, call.Walked steps entries device := by
  have whole {now : fictionet_core.Time} {again : _ → _ → Prop} (run : ProducedRun p now steps before.dev after.dev again)
      (order : ∀ entries, again [] entries → call.DeviceOrder entries) (time : call.DeviceTime now) :
      ∃ entries device, call.Walked steps entries device := by
    obtain ⟨entries, device, walk, all⟩ := run
    exact ⟨entries, device, order _ (by simpa only [List.nil_append] using all []), now, walk, .inr time⟩
  have still (same : after.dev = before.dev) (none_ : call.DeviceOrder []) (walk : StillSteps steps) :
      ∃ entries device, call.Walked steps entries device :=
    ⟨[], [], none_, ⟨0#u64⟩, by rw [same]; exact walk before.dev _, .inl rfl⟩
  cases call with
  | poll _ _ _ ran =>
    obtain ⟨now, timed, advance, run⟩ := poll_walked ran made
    exact whole run (fun _ again => again) ⟨timed, advance⟩
  | pollEgress _ _ _ ran =>
    obtain ⟨now, timed, advance, run⟩ := poll_egress_walked ran made
    exact whole run (fun _ again => again) ⟨timed, advance⟩
  | pollIngressSingle _ _ _ ran =>
    obtain ⟨now, timed, advance, run⟩ := poll_ingress_single_walked ran made
    exact whole run (fun _ again => again) ⟨timed, advance⟩
  | setIpAddrs =>
    obtain ⟨_, taken, heard, -, taking, telling, rfl⟩ := made
    have first : StillSteps taken := by
      rcases taking with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
      · exact StillSteps.nil
      · exact StillSteps.nil
      · exact StillSteps.one (.inl rfl) rfl
    have later : StillSteps heard := by
      rcases telling with ⟨-, rfl⟩ | ⟨-, _, -, pull⟩
      · exact StillSteps.nil
      · exact pull.no_device
    exact still rfl rfl fun dev now => (first dev now).append (later dev now)
  | _ =>
    first
    | (obtain rfl : steps = [] := made; exact still rfl rfl StillSteps.nil)
    | (obtain rfl : steps = [_] := made; exact still rfl rfl (StillSteps.one (.inl rfl) rfl))

#print axioms PublicCall.walked

end StackGlue.Poll
