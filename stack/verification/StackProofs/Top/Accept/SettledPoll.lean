import StackProofs.Top.Accept.PollSettlement
import StackProofs.Top.Accept.SettledKept
import StackProofs.Top.Glue.PollEndWakeIp
import StackProofs.Top.Glue.PollEndWakeUdp
import StackProofs.Top.Glue.PollPublicUdpRefusalTold

/-! # `ProgramOf.settled` after a poll that sends

`settledOf_after_sending_poll`: after `poll` or `poll_egress`, when the device refused no frame, the step of the
native run is at the time of the interface, and the wake the stack selects is after the clock of the stack.

NOT PROVED: Link's wake, the one `sorry` of `loop_wakes_later`. It is false of the code until #1448: a neighbour
evicted by the last send leaves a notice for IP, and Link's wake is then 0. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m n : PublicModel p}

/-- After a loop in which no step answered Full, and the sweep, Link, IP and UDP wake after the clock. -/
private theorem loop_wakes_later {start mid : p.State} {next : p.Sockets} {now : time.Instant}
    {isIp udpEmpty received changed swept : Bool}
    (run : EgressLoopRun p.driver now p.tcp p.udp isIp udpEmpty start mid received changed)
    (loop : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start mid received changed true)
    (sweep : sockets.upper.SocketSet.finish_egress_poll p.tcp p.udp mid.sockets = ok (swept, next))
    (here : PublicLoopState p isIp start)
    (leftOut : udpEmpty = true → ∃ us, sockets.udp.UdpSockets.waiting p.udp us = ok false ∧
      UdpSocketsPollFrame p.udp us start.sockets.udp)
    (told : next.udp.udp.send_error = none) {lower udp : U64}
    (lowerRun : Stack.lower_wake mid.ifaceState.stack = ok lower) (udpRun : udpLayerWake p.udp next = ok udp) :
    mid.ifaceState.stack.last_now.val < lower.val ∧ mid.ifaceState.stack.last_now.val < udp.val := by
  have laws := public_poll_step_laws p
  have same := udpFinishEgress_same sweep
  refine ⟨?_, egress_loop_udp_later laws run loop here leftOut (same ▸ told)
    (by simpa only [udpLayerWake, same] using udpRun)⟩
  rw [StackEffect.lower_wake_eq] at lowerRun
  obtain ⟨link, linkRun, lowerRun⟩ := Library.bind_ok_inv lowerRun
  obtain ⟨ip, ipRun, lowerRun⟩ := Library.bind_ok_inv lowerRun
  have ipLater := egress_loop_ip_later laws loop rfl here ipRun
  have linkLater : mid.ifaceState.stack.last_now.val < link.val := sorry -- #1448
  split at lowerRun <;> cases Library.ok_inj lowerRun <;> assumption

/-- **`ProgramOf.settled` after `poll` and `poll_egress`.** -/
theorem settledOf_after_sending_poll {call : PublicCall p before after} {step : Step} (kept : TcpDueKept before)
    (reached : PublicReached p before m) (there : PublicReached p after n) (run : RunStepOf call step)
    (sending : sends step.call = true) {o : Offsets} {s : Settings} {told : Program} {r more : Records} {tcpNow : Nat} :
    SettledOf after (told.after o s step r more tcpNow) := by
  intro polled last
  obtain ⟨took, now⟩ : step.refused = [] ∧ step.now = polled := by
    cases said : step.call <;> simp_all [Program.after, sends]
  refine ⟨now ▸ run.shown.clock_after, fun wake selected => ?_⟩
  obtain ⟨lower, tcp, udp, _, lowerRun, tcpRun, udpRun, -, -, value⟩ := selected.layers
  have tcpLater := tcp_wake_after_sending_poll kept reached there run sending took tcpRun
  suffices rest : after.ifaceState.stack.last_now.val < lower.val ∧ after.ifaceState.stack.last_now.val < udp.val by omega
  rw [run.shown.said] at sending
  cases call with
  | poll _ _ _ ran =>
    obtain ⟨_, _, _, _, entry, loop, answered, sweep, same⟩ := answered_loop_after_poll run took
    rw [← congrArg (·.ifaceState) same] at lowerRun ⊢
    exact loop_wakes_later loop answered sweep (kept.at_loop reached there ran entry loop same).1
      (poll_before_egress_leaves_udp_out reached entry) (poll_told ran) lowerRun udpRun
  | pollEgress _ _ _ ran =>
    obtain ⟨_, _, _, _, _, _, _, _, _, egress, answered⟩ := answered_loop_after_poll_egress run took
    rw [congrArg (·.ifaceState) egress.final] at lowerRun ⊢
    exact loop_wakes_later egress.loop answered egress.sweep (kept.at_egress_loop reached there egress).1 nofun
      (poll_egress_told ran) lowerRun udpRun
  | _ => cases sending

end StackAccept
