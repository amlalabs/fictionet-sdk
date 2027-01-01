import StackProofs.Top.Accept.PollSettlement
import StackProofs.Top.Glue.LoopBegun
import StackProofs.Top.Glue.PollNetTraceTurnStarts

/-! # The egress loop of a poll whose frames the device all took

`RunStepOf.egress_ran`: of such a poll, where its egress loop started, the steps of the loop, and where it ended. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State}

/-- The egress loop of a poll ran from `start` to `out`, and no step of it answered Full. `steps` are those of the poll. -/
structure EgressRan (before after : p.State) (steps : List (IpStepMade p.ip p.TransportTurn)) (timestamp : fictionet_core.Time)
    (isIp udpEmpty : Bool) (now : fictionet_core.Time) (start out : p.State) : Prop where
  loop : ∃ received changed first egress, LoopBegun p before timestamp isIp udpEmpty received now start ∧
    steps = first ++ egress ∧ NoTurns first ∧ EgressSteps p isIp udpEmpty now start received egress ∧
    EgressLoopRun p.driver now p.tcp p.udp isIp udpEmpty start out received changed ∧
    EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out received changed true
  sweep : ∃ swept, sockets.upper.SocketSet.end_egress_poll p.tcp p.udp out.sockets out.ifaceState.stack.last_now =
    ok (swept, after.sockets)
  iface : after.ifaceState = out.ifaceState

/-- `poll_egress` enters its loop in one way. -/
private theorem entered_once {cfg one two : p.Iface} {first synced synced' last last' : p.Sockets}
    (a : StandaloneEgressEntry p.tcp p.udp cfg first synced one last)
    (b : StandaloneEgressEntry p.tcp p.udp cfg first synced' two last') : one = two ∧ last = last' := by
  cases a <;> cases b <;> simp_all

private theorem egress_once {timestamp eff eff' : fictionet_core.Time} {timed cfg timed' cfg' : p.Iface} {synced synced' : p.Sockets}
    {isIp isIp' changed changed' swept swept' : Bool} {start start' mid mid' out out' : p.State} {answer answer' : iface.PollResult}
    (a : StandaloneEgressRun p.driver p.tcp p.udp timestamp before eff timed cfg synced isIp start mid changed swept answer out)
    (b : StandaloneEgressRun p.driver p.tcp p.udp timestamp before eff' timed' cfg' synced' isIp' start' mid' changed' swept'
      answer' out') : eff = eff' ∧ isIp = isIp' ∧ start = start' := by
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (a.advance.symm.trans b.advance)
  obtain rfl := Library.ok_inj (a.routes.symm.trans b.routes)
  obtain ⟨face, set⟩ := entered_once a.entered b.entered
  have dev := a.device.trans b.device.symm
  obtain rfl : start = start' := by cases start; cases start'; simp_all
  exact ⟨rfl, Library.ok_inj (a.medium.symm.trans b.medium), rfl⟩

/-- **The egress loop of a poll whose frames the device all took.** -/
theorem RunStepOf.egress_ran {call : PublicCall p before after} {step : Step} (run : RunStepOf call step)
    (sending : sends step.call = true) (took : step.refused = []) {steps : List (IpStepMade p.ip p.TransportTurn)}
    (made : call.IpSteps steps) :
    ∃ timestamp isIp udpEmpty now start out, EgressRan before after steps timestamp isIp udpEmpty now start out := by
  rw [run.shown.said] at sending
  cases call with
  | poll =>
    obtain ⟨_, _, _, _, _, clear, entry, loop, answered, sweep, same⟩ := answered_loop_after_poll run
    obtain rfl := clear.mp took
    obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, entry', routes, receive, egress, rfl⟩ := made
    obtain rfl := Library.ok_inj (entry.symm.trans entry')
    exact ⟨_, _, _, _, _, _, ⟨_, _, _, _, .poll entry, rfl, routes.no_turns.append receive.no_turns, egress, loop, answered⟩,
      ⟨_, sweep⟩, congrArg (·.ifaceState) same.symm⟩
  | pollEgress =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, clear, run, answered⟩ := answered_loop_after_poll_egress run
    obtain rfl := clear.mp took
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, run', -, routes, pull, egress, rfl⟩ := made
    obtain ⟨rfl, rfl, rfl⟩ := egress_once run run'
    exact ⟨_, _, _, _, _, _, ⟨_, _, _, _, .egress run, rfl, routes.no_turns.append pull.no_turns, egress, run.loop, answered⟩,
      ⟨_, run.sweep⟩, congrArg (·.ifaceState) run.final⟩
  | _ => cases sending

#print axioms RunStepOf.egress_ran

end StackAccept
