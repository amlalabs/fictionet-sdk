import StackProofs.Top.Accept.RunSteps
import StackProofs.Top.Accept.SettledPollDue

/-! A sending poll has an answered native egress loop and its actual sweep. No step of the loop answered Full when the
poll refused no frame. The returned TCP table and the lower stack can be read from that same settlement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {timestamp : time.Instant}

private theorem none_refused {D : Type} {calls : List (PublicDeviceCall D)} (none_ : refusedIn calls = []) :
    PublicDeviceCall.NoneRefused calls := fun _ _ here => by
  have : _ ∈ refusedIn calls := List.mem_filterMap.mpr ⟨_, here, rfl⟩
  rw [none_] at this
  cases this

/-- The native loop of a poll and its final sweep. -/
theorem answered_loop_after_poll {answer : iface.PollResult}
    {ran : iface.InterfaceOf.poll p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)} {step : Step}
    (run : RunStepOf (PublicCall.poll (p := p) (before := before) timestamp answer after ran) step) :
    ∃ input mid changed swept noFull, (step.refused = [] → noFull = true) ∧
      pollBeforeEgress p.driver p.tcp p.udp before timestamp = ok input ∧
      EgressLoopRun p.driver input.now p.tcp p.udp input.isIp input.udpEmpty input.state mid input.received changed ∧
      EgressLoopAnswered p.driver input.now p.tcp p.udp input.isIp input.udpEmpty input.state mid input.received changed noFull ∧
      sockets.upper.SocketSet.finish_egress_poll p.tcp p.udp mid.sockets = ok (swept, after.sockets) ∧
      mid.withSockets after.sockets = after := by
  obtain ⟨_, _, order, native, _, _, refused⟩ := run.run
  obtain ⟨input, mid, changed, swept, noFull, _, _, _, _, entry, loop, answered, sweep, same, clear, _, rxOrder, loopOrder, _, _,
    again⟩ := poll_answered ran 0#usize
  obtain rfl := order.unique again
  refine ⟨input, mid, changed, swept, noFull, fun took => ?_, entry, loop, answered, sweep, same⟩
  have free := (native.noneRefused_same (rxOrder.append loopOrder)).mp (none_refused (refused.symm.trans took))
  exact clear.mp (PublicDeviceCall.noneRefused_append.mp free).2

/-- The standalone egress poll has the same settlement on its own returned state. -/
theorem answered_loop_after_poll_egress {answer : iface.PollResult}
    {ran : iface.egress.InterfaceOf.poll_egress p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)} {step : Step}
    (run : RunStepOf (PublicCall.pollEgress (p := p) (before := before) timestamp answer after ran) step) :
    ∃ eff timed cfg synced isIp entry mid changed swept noFull, (step.refused = [] → noFull = true) ∧
      StandaloneEgressRun p.driver p.tcp p.udp timestamp before eff timed cfg synced isIp entry mid changed swept answer after ∧
      EgressLoopAnswered p.driver eff p.tcp p.udp isIp false entry mid false changed noFull := by
  obtain ⟨_, _, order, native, _, _, refused⟩ := run.run
  obtain ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, noFull, _, _, egress, answered, clear, loopOrder, _, _,
    again⟩ := poll_egress_answered ran
  obtain rfl := order.unique again
  exact ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, noFull,
    fun took => clear.mp ((native.noneRefused_same loopOrder).mp (none_refused (refused.symm.trans took))), egress, answered⟩

private theorem loop_tcp_wakes_later {start mid : p.State} {next : p.Sockets} {now : time.Instant}
    {isIp udpEmpty received changed swept : Bool}
    (loop : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start mid received changed true)
    (sweep : sockets.upper.SocketSet.finish_egress_poll p.tcp p.udp mid.sockets = ok (swept, next))
    (start_ : PublicLoopState p isIp start ∧ TcpDueCovers p start.sockets.tcp start.ifaceState.stack.last_now)
    {wake : U64} (read : tcpHostWake p.tcp next = ok wake) :
    mid.ifaceState.stack.last_now.val < wake.val := by
  have laws := public_poll_step_laws p
  obtain ⟨here, covers⟩ := start_
  obtain ⟨_, at_, synced, _⟩ := (loop.last_round laws rfl here .nothing fun _ _ => trivial).1
  have midRests := egress_loop_tcp_rests laws loop rfl here covers
  have rests := sweep_tcp_rests at_ synced midRests sweep
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, swept_, synced_, _⟩ := laws.sweep sweep midRests.1 _ at_ synced
  exact TcpAtRest.wake_later swept_ synced_ rests read

/-- The returned TCP table wakes after the clock of a sending poll whose frames were all taken. -/
theorem tcp_wake_after_sending_poll {m n : PublicModel p} {call : PublicCall p before after} {step : Step}
    (kept : TcpDueKept before) (reached : PublicReached p before m) (there : PublicReached p after n)
    (run : RunStepOf call step) (sending : sends step.call = true) (took : step.refused = [])
    {wake : U64} (read : tcpHostWake p.tcp after.sockets = ok wake) :
    after.ifaceState.stack.last_now.val < wake.val := by
  rw [run.shown.said] at sending
  cases call with
  | poll _ _ _ ran =>
    obtain ⟨_, _, _, _, _, clear, entry, loop, answered, sweep, same⟩ := answered_loop_after_poll run
    obtain rfl := clear took
    have iface := congrArg (·.ifaceState) same
    rw [← iface]
    exact loop_tcp_wakes_later answered sweep (kept.at_loop reached there ran entry loop same) read
  | pollEgress _ _ _ ran =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, clear, egress, answered⟩ := answered_loop_after_poll_egress run
    obtain rfl := clear took
    have iface := congrArg (·.ifaceState) egress.final
    rw [iface]
    exact loop_tcp_wakes_later answered egress.sweep (kept.at_egress_loop reached there egress) read
  | _ => cases sending

#print axioms answered_loop_after_poll
#print axioms answered_loop_after_poll_egress
#print axioms tcp_wake_after_sending_poll

end StackAccept
