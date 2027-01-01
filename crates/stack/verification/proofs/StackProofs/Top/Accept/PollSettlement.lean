import StackProofs.Top.Accept.RunSteps
import StackProofs.Top.Accept.SettledPollDue
import StackProofs.Top.Glue.PollPublicTcpClock
import TcpLayer.Top.Calls.NoneOver

/-! A sending poll has an answered native egress loop and its actual sweep. No step of the loop answered Full exactly
when the device refused no frame of the poll. The returned TCP table and the lower stack can be read from that same
settlement: TCP wakes after the clock, or the device was full and no connection is over (`tcp_after_sending_poll`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {timestamp : fictionet_core.Time}

private theorem none_refused {D : Type} {calls : List (PublicDeviceCall D)} :
    refusedIn calls = [] ↔ PublicDeviceCall.NoneRefused calls := by
  refine List.filterMap_eq_nil_iff.trans ⟨fun none_ _ _ here => (nomatch none_ _ here), fun none_ call here => ?_⟩
  cases call with
  | noRoom => exact (none_ _ _ here).elim
  | _ => rfl

/-- A call in which the device refused a frame is a step that says so. -/
theorem RunStepOf.refused_of_call {call : PublicCall p before after} {step : Step} (run : RunStepOf call step)
    (refused : call.Refused) : step.refused ≠ [] := by
  obtain ⟨_, _, order, native, _, _, same⟩ := run.run
  obtain ⟨_, _, again, native', refused⟩ := refused
  obtain rfl := order.unique again
  rwa [same, ne_eq, none_refused, native.noneRefused_same native']

/-- The native loop of a poll and its final sweep. -/
theorem answered_loop_after_poll {answer : iface.PollResult}
    {ran : iface.InterfaceOf.poll p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)} {step : Step}
    (run : RunStepOf (PublicCall.poll (p := p) (before := before) timestamp answer after ran) step) :
    ∃ input mid changed swept noFull, (step.refused = [] ↔ noFull = true) ∧
      pollBeforeEgress p.driver p.tcp p.udp before timestamp = ok input ∧
      EgressLoopRun p.driver input.now p.tcp p.udp input.isIp input.udpEmpty input.state mid input.received changed ∧
      EgressLoopAnswered p.driver input.now p.tcp p.udp input.isIp input.udpEmpty input.state mid input.received changed noFull ∧
      sockets.upper.SocketSet.end_egress_poll p.tcp p.udp mid.sockets mid.ifaceState.stack.last_now = ok (swept, after.sockets) ∧
      mid.withSockets after.sockets = after := by
  obtain ⟨_, _, order, native, _, _, refused⟩ := run.run
  obtain ⟨input, mid, changed, swept, noFull, _, _, _, _, entry, loop, answered, sweep, _, same, clear, _, rxOrder, loopOrder, _, _,
    again⟩ := poll_answered ran 0#usize
  obtain rfl := order.unique again
  refine ⟨input, mid, changed, swept, noFull, ?_, entry, loop, answered, sweep, same⟩
  rw [refused, none_refused, native.noneRefused_same (rxOrder.append loopOrder), PublicDeviceCall.noneRefused_append,
    ← clear]
  refine and_iff_right fun _ _ here => ?_
  simp at here

/-- The standalone egress poll has the same settlement on its own returned state. -/
theorem answered_loop_after_poll_egress {answer : iface.PollResult}
    {ran : iface.egress.InterfaceOf.poll_egress p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)} {step : Step}
    (run : RunStepOf (PublicCall.pollEgress (p := p) (before := before) timestamp answer after ran) step) :
    ∃ eff timed cfg synced isIp entry mid changed swept noFull, (step.refused = [] ↔ noFull = true) ∧
      StandaloneEgressRun p.driver p.tcp p.udp timestamp before eff timed cfg synced isIp entry mid changed swept answer after ∧
      EgressLoopAnswered p.driver eff p.tcp p.udp isIp false entry mid false changed noFull := by
  obtain ⟨_, _, order, native, _, _, refused⟩ := run.run
  obtain ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, noFull, _, _, egress, answered, clear, loopOrder, _, _,
    again⟩ := poll_egress_answered ran
  obtain rfl := order.unique again
  exact ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, noFull,
    by rw [refused, none_refused, native.noneRefused_same loopOrder, clear], egress, answered⟩

/-- A TCP at rest where the loop ended wakes after the clock once the sweep is done. -/
private theorem swept_tcp_wakes_later {mid : p.State} {m : PublicModel p} {next : p.Sockets} {swept : Bool}
    (at_ : PublicPollAt p mid m) (synced : PublicSynced p mid m)
    (rests : TcpAtRest p mid.sockets.tcp mid.ifaceState.stack.last_now)
    (sweep : sockets.upper.SocketSet.end_egress_poll p.tcp p.udp mid.sockets mid.ifaceState.stack.last_now = ok (swept, next))
    {wake : U64} (read : tcpHostWake p.tcp next = ok wake) : mid.ifaceState.stack.last_now.val < wake.val := by
  have rested := sweep_tcp_rests at_ synced rests sweep
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, swept_, synced_, _⟩ :=
    (public_poll_step_laws p).sweep sweep rests.1 _ at_ synced
  exact TcpAtRest.wake_later swept_ synced_ rested read

private theorem loop_tcp_wakes_later {start mid : p.State} {next : p.Sockets} {now : fictionet_core.Time}
    {isIp udpEmpty received changed swept : Bool}
    (loop : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start mid received changed true)
    (left : mid.ifaceState.local_turns < iface.egress.LOCAL_TURN_LIMIT)
    (sweep : sockets.upper.SocketSet.end_egress_poll p.tcp p.udp mid.sockets mid.ifaceState.stack.last_now = ok (swept, next))
    (start_ : PublicLoopState p isIp start ∧ TcpDueCovers p start.sockets.tcp start.ifaceState.stack.last_now)
    {wake : U64} (read : tcpHostWake p.tcp next = ok wake) :
    mid.ifaceState.stack.last_now.val < wake.val := by
  have laws := public_poll_step_laws p
  obtain ⟨here, covers⟩ := start_
  obtain ⟨_, at_, synced, _⟩ := (loop.last_round laws rfl left here .nothing fun _ _ => trivial).1
  exact swept_tcp_wakes_later at_ synced (egress_loop_tcp_rests laws loop rfl left here covers) sweep read

private theorem loop_tcp_after {start mid : p.State} {next : p.Sockets} {now : fictionet_core.Time}
    {isIp udpEmpty received changed swept noFull : Bool}
    (loop : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start mid received changed noFull)
    (sweep : sockets.upper.SocketSet.end_egress_poll p.tcp p.udp mid.sockets mid.ifaceState.stack.last_now = ok (swept, next))
    (start_ : PublicLoopState p isIp start ∧ TcpDueCovers p start.sockets.tcp start.ifaceState.stack.last_now)
    (time : next.tcp.now = mid.ifaceState.stack.last_now) :
    (∀ wake, tcpHostWake p.tcp next = ok wake → mid.ifaceState.stack.last_now.val < wake.val) ∨
      TcpTop.NoneOver p.tcp.fictionet_layer_tcpmemoryMemoryInst mid.ifaceState.stack.last_now next.tcp.host := by
  have laws := public_poll_step_laws p
  obtain ⟨here, covers⟩ := start_
  obtain ⟨⟨_, at_, synced, _⟩, -⟩ := loop.keeps laws here .nothing fun _ _ => trivial
  have same := (end_egress_poll_keeps p.storage.tcpMemory (I := fun _ => True) (fun _ _ _ => trivial) (fun _ _ _ => trivial) sweep trivial).2.2
  rcases egress_loop_tcp_ends laws loop here covers (same.symm.trans time) with
    rests | ⟨_, _, ⟨_, full, there, _⟩, waits, timers⟩
  · exact .inl fun _ read => swept_tcp_wakes_later at_ synced rests sweep read
  · obtain ⟨_, rel⟩ := TcpTop.held_text_waits_keeps_rel ⟨_, full.tcp_rel there⟩ waits
    have none_ := TcpTop.run_timers_none_over rel (by have := at_.clock_early; omega) timers
    exact .inr (sweep_tcp_keeps at_ synced (fun rel none_ pull => none_.of_pull rel pull)
        (fun rel none_ settle => none_.of_settle rel settle) sweep (same.symm.trans time) none_).1

/-- The returned TCP table wakes after the clock of a sending poll whose frames were all taken, and which has turns inside the
host left. -/
theorem tcp_wake_after_sending_poll {m n : PublicModel p} {call : PublicCall p before after} {step : Step}
    (kept : TcpDueKept before) (reached : PublicReached p before m) (there : PublicReached p after n)
    (run : RunStepOf call step) (sending : sends step.call = true) (took : step.refused = [])
    (left : after.ifaceState.local_turns < iface.egress.LOCAL_TURN_LIMIT)
    {wake : U64} (read : tcpHostWake p.tcp after.sockets = ok wake) :
    after.ifaceState.stack.last_now.val < wake.val := by
  rw [run.shown.said] at sending
  cases call with
  | poll _ _ _ ran =>
    obtain ⟨_, _, _, _, _, clear, entry, loop, answered, sweep, same⟩ := answered_loop_after_poll run
    obtain rfl := clear.mp took
    have iface := congrArg (·.ifaceState) same
    rw [← iface] at left ⊢
    exact loop_tcp_wakes_later answered left sweep (kept.at_loop reached there ran entry loop same) read
  | pollEgress _ _ _ ran =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, clear, egress, answered⟩ := answered_loop_after_poll_egress run
    obtain rfl := clear.mp took
    have iface := congrArg (·.ifaceState) egress.final
    rw [iface] at left ⊢
    exact loop_tcp_wakes_later answered left egress.sweep (kept.at_egress_loop reached there egress) read
  | _ => cases sending

/-- **After a poll that sends**, TCP wakes later than the poll, or no connection is over at it. -/
theorem tcp_after_sending_poll {m n : PublicModel p} {call : PublicCall p before after} {step : Step}
    (kept : TcpDueKept before) (reached : PublicReached p before m) (there : PublicReached p after n)
    (run : RunStepOf call step) (sending : sends step.call = true) :
    (∀ wake, tcpHostWake p.tcp after.sockets = ok wake → after.ifaceState.stack.last_now.val < wake.val) ∨
      TcpTop.NoneOver p.tcp.fictionet_layer_tcpmemoryMemoryInst after.ifaceState.stack.last_now after.sockets.tcp.host := by
  rw [run.shown.said] at sending
  cases call with
  | poll _ _ _ ran =>
    obtain ⟨_, _, _, _, _, _, entry, loop, answered, sweep, same⟩ := answered_loop_after_poll run
    have time := reached.poll_sets_tcp_clock ran
    rw [← congrArg (·.ifaceState) same] at time ⊢
    have after := loop_tcp_after answered sweep (kept.at_loop reached there ran entry loop same) time
    exact after
  | pollEgress _ _ _ ran =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, egress, answered⟩ := answered_loop_after_poll_egress run
    have time := reached.poll_egress_sets_tcp_clock ran
    rw [congrArg (·.ifaceState) egress.final] at time ⊢
    have after := loop_tcp_after answered egress.sweep (kept.at_egress_loop reached there egress) time
    exact after
  | _ => cases sending

#print axioms answered_loop_after_poll
#print axioms answered_loop_after_poll_egress
#print axioms tcp_wake_after_sending_poll
end StackAccept
