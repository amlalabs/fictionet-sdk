import StackProofs.Top.Accept.PollSettlement
import StackProofs.Top.Accept.SettledKept
import StackProofs.Top.Glue.InsideNone
import StackProofs.Top.Glue.PollEndRestLink
import StackProofs.Top.Glue.PollEndWakeIp
import StackProofs.Top.Glue.PollEndWakeUdp
import StackProofs.Top.Glue.PollPublicUdpRefusalTold
import StackProofs.Top.Glue.PollWakeInTime

/-! # `ProgramOf.settled` after a poll that sends

`settledOf_after_sending_poll`: after `poll` or `poll_egress`, when the device refused no frame and the poll sent less inside the
host than one has to, the step of the native run is at the time of the interface, and the wake the stack selects is after the clock
of the stack. Of Link and IP that holds whatever went inside (`lower_wake_after_sending_poll`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m n : PublicModel p}

/-- After a loop in which no step answered Full, Link and IP wake after the clock, and IP owes the host itself no message. -/
private theorem loop_lower_wakes_later {start mid : p.State} {now : fictionet_core.Time} {isIp udpEmpty received changed : Bool}
    (loop : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start mid received changed true)
    (here : PublicLoopState p isIp start) (there : PublicReached p after n) (same : after.ifaceState = mid.ifaceState) {lower : U64}
    (lowerRun : Stack.lower_wake p.link.mem p.ip.mem after.ifaceState.stack = ok lower) : after.ifaceState.stack.last_now.val <
        lower.val := by
  have laws := public_poll_step_laws p
  obtain ⟨link, linkRun, -⟩ := there.link_wake_before
  obtain ⟨ip, ipRun, -⟩ := there.ip_wake_before
  have ipLater := egress_loop_ip_later laws loop rfl here (same ▸ ipRun)
  have linkLater := egress_loop_link_later laws loop rfl here (same ▸ linkRun)
  have settled := egress_loop_inside_settled laws loop here
  rw [← same] at ipLater linkLater settled
  obtain ⟨_, _, _, _, _, _, atSt⟩ := there.lower.lower.ip
  obtain ⟨_, _, first, -, run, least⟩ := there.lower_wake linkRun ipRun
  cases Library.ok_inj (first.symm.trans (settled.first atSt.routedAt))
  cases Library.ok_inj (lowerRun.symm.trans run)
  rw [ite_eq_right (lt_irrefl _)] at least
  omega

/-- The returned Link and IP wake after the clock of a sending poll whose frames were all taken. -/
theorem lower_wake_after_sending_poll {call : PublicCall p before after} {step : Step} (kept : TcpDueKept before)
    (reached : PublicReached p before m) (there : PublicReached p after n) (run : RunStepOf call step)
    (sending : sends step.call = true) (took : step.refused = []) {lower : U64}
    (lowerRun : Stack.lower_wake p.link.mem p.ip.mem after.ifaceState.stack = ok lower) : after.ifaceState.stack.last_now.val <
        lower.val := by
  rw [run.shown.said] at sending
  cases call with
  | poll _ _ _ ran =>
    obtain ⟨_, _, _, _, _, clear, entry, loop, answered, _, same⟩ := answered_loop_after_poll run
    obtain rfl := clear.mp took
    exact loop_lower_wakes_later answered (kept.at_loop reached there ran entry loop same).1 there
        (congrArg (·.ifaceState) same).symm lowerRun
  | pollEgress _ _ _ ran =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, clear, egress, answered⟩ := answered_loop_after_poll_egress run
    obtain rfl := clear.mp took
    exact loop_lower_wakes_later answered (kept.at_egress_loop reached there egress).1 there (congrArg (·.ifaceState) egress.final)
        lowerRun
  | _ => cases sending

/-- So does UDP, when turns inside the host are left. -/
private theorem udp_wake_after_sending_poll {call : PublicCall p before after} {step : Step} (kept : TcpDueKept before)
    (reached : PublicReached p before m) (there : PublicReached p after n) (run : RunStepOf call step)
    (sending : sends step.call = true) (took : step.refused = [])
    (left : after.ifaceState.local_turns < iface.egress.LOCAL_TURN_LIMIT) {udp : U64}
    (udpRun : udpLayerWake p.udp after.sockets = ok udp) : after.ifaceState.stack.last_now.val < udp.val := by
  have laws := public_poll_step_laws p
  rw [run.shown.said] at sending
  cases call with
  | poll _ _ _ ran =>
    obtain ⟨_, _, _, _, _, clear, entry, loop, answered, sweep, same⟩ := answered_loop_after_poll run
    obtain rfl := clear.mp took
    rw [← congrArg (·.ifaceState) same] at left ⊢
    exact egress_loop_udp_later laws loop answered left (kept.at_loop reached there ran entry loop same).1
      (poll_before_egress_leaves_udp_out entry) (udpEndEgress_swept sweep)
      (poll_told p.storage.udpLayer p.storage.udpEntries p.storage.udpMemory ran) udpRun
  | pollEgress _ _ _ ran =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, clear, egress, answered⟩ := answered_loop_after_poll_egress run
    obtain rfl := clear.mp took
    rw [congrArg (·.ifaceState) egress.final] at left ⊢
    exact egress_loop_udp_later laws egress.loop answered left (kept.at_egress_loop reached there egress).1 nofun
      (udpEndEgress_swept egress.sweep)
      (poll_egress_told p.storage.udpLayer p.storage.udpEntries p.storage.udpMemory ran) udpRun
  | _ => cases sending

/-- **`ProgramOf.settled` after `poll` and `poll_egress`.** -/
theorem settledOf_after_sending_poll {call : PublicCall p before after} {step : Step} (kept : TcpDueKept before)
    (reached : PublicReached p before m) (there : PublicReached p after n) (run : RunStepOf call step)
    (sending : sends step.call = true) {o : Offsets} {s : Settings} {told : Program} {r more : Records} {tcpNow : Nat}
    (left : step.refused = [] → ¬ InsideFull more → after.ifaceState.local_turns < iface.egress.LOCAL_TURN_LIMIT) :
    SettledOf after (told.after o s step r more tcpNow) := by
  intro polled last
  obtain ⟨⟨took, room⟩, now⟩ : (step.refused = [] ∧ ¬ InsideFull more) ∧ step.now = polled := by
    cases said : step.call <;> simp_all [Program.after, sends]
  refine ⟨now ▸ run.shown.clock_after, fun wake selected => ?_⟩
  obtain ⟨lower, tcp, udp, _, lowerRun, tcpRun, udpRun, -, -, value⟩ := selected.layers
  have tcpLater := tcp_wake_after_sending_poll kept reached there run sending took (left took room) tcpRun
  have lowerLater := lower_wake_after_sending_poll kept reached there run sending took lowerRun
  have udpLater := udp_wake_after_sending_poll kept reached there run sending took (left took room) udpRun
  omega

end StackAccept
