import StackProofs.Top.Accept.Clocked
import StackProofs.Top.Accept.CountsFrom
import StackProofs.Top.Glue.PollPublicTcpClock
import StackProofs.Top.Glue.PollNetTraceSteps

/-! # The clause `tcpClock` of the whole-stack statement, after a poll

`StackAccept.TcpClock g step next` names the time TCP has after a call: the step's clock in
milliseconds after a poll, and the time it had before after any other call.

`tcpClock_after_poll`: after each of the four polls from a reached state, the clock of the native
TCP table is that time.

The other calls are in TcpClockKept.lean, and every call of every trace in TcpClockRun.lean. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

/-- The clause as the text types it. `Replay.next` takes the time `tcpNow` as given, and this is the
one value the clause allows: it holds by the choice of that value and says nothing of the code.
What it is worth is in `CallShows.tcp`, which puts TCP's events at this time. -/
theorem tcpClock (g : Program) (step : Step) :
    TcpClock g step (if polls step.call then msOf step.now else g.tcpNow) := rfl

/-- **The native TCP table's clock after a poll** is the time the clause names. -/
theorem tcpClock_after_poll {p : PublicProfile} {before after : p.State} {m : PublicModel p}
    (reached : PublicReached p before m) (call : PublicCall p before after) {step : Step}
    (shown : StepOf call step) (isPoll : polls (shownBy call) = true) (g : Program) :
    TcpClock g step after.sockets.tcp.now.val := by
  obtain ⟨_, _, -, there⟩ := public_call_steps call reached
  have ms := last_now_eq_msOf there.lower.maxTime there.lower.timeRead
  unfold TcpClock
  rw [shown.said, ite_eq_left isPoll, shown.clock_after, ← ms]
  cases call with
  | poll _ _ _ ran => exact congrArg (·.val) (reached.poll_sets_tcp_clock ran)
  | pollEgress _ _ _ ran => exact congrArg (·.val) (reached.poll_egress_sets_tcp_clock ran)
  | pollIngressSingle _ _ _ ran => exact congrArg (·.val) (reached.poll_ingress_single_sets_tcp_clock ran)
  | pollMaintenance _ _ _ ran => exact congrArg (·.val) (reached.poll_maintenance_sets_tcp_clock ran)
  | _ => simp [polls, shownBy] at isPoll

end StackAcceptJoin
