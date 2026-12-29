import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.ClockedPolls
import StackProofs.Top.Glue.PollSetIpAddrsClock
import StackProofs.Top.Glue.PollPublicWakeReads
import StackProofs.Acceptance.WholeStack
import StackProofs.Effect.Iface.ImplNow
import StackProofs.Effect.Sockets.TcpConnect
import StackProofs.Top.Glue.PollPublicSetsStack

/-! # The clause `Clocked` of the whole-stack statement

`StackAccept.Clocked g step`: after a poll the interface's clock is the later of the clock the
program knew and the time it asked, to the microsecond; after every other call it is the clock the
program knew.

`clocked` proves it for one public call from a reached state, for a step the call shows, when the
program's clock is the interface's before the call. `StepOf.clock_after` says the step's clock is
the interface's after the call, which is what the program knows next (`Program.after` keeps
`step.now`), so the premise holds again at the next call.

Not here: that the program's clock at the first call is the interface's (the text starts the
program at `s.started`; that is the start row). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

/-- The step's clock is the interface's after the call. -/
theorem _root_.StackAccept.StepOf.clock_after {p : PublicProfile} {before after : p.State} {call : PublicCall p before after}
    {step : Step} (shown : StepOf call step) : step.now = after.ifaceState.now.micros.val := by
  obtain ⟨clock, read, now, -⟩ := shown.device
  obtain rfl := Library.ok_inj ((StackEffect.impl_now_eq _).symm.trans read)
  exact now

/-- The interface's clock after each public call from a reached state. -/
theorem now_after {p : PublicProfile} {before after : p.State} {m : PublicModel p}
    (reached : PublicReached p before m) (call : PublicCall p before after) :
    after.ifaceState.now.micros.val = match shownBy call with
      | .poll asked _ | .pollEgress asked _ | .pollOne asked _ =>
        max before.ifaceState.now.micros.val asked.micros.val
      | _ => before.ifaceState.now.micros.val := by
  have ready := reached.lower.ready
  have most := reached.lower.maxTime
  have timeRead := reached.lower.timeRead
  have sets := call.sets_stack
  cases call with
  | poll _ _ _ ran => exact poll_now ready most timeRead ran
  | pollEgress _ _ _ ran => exact poll_egress_now ready most timeRead ran
  | pollIngressSingle _ _ _ ran => exact poll_ingress_single_now ready most timeRead ran
  | pollAt _ _ _ ran => obtain ⟨-, rfl⟩ := PollAtRead.of_run ran; rfl
  | pollDelay _ _ _ ran => obtain ⟨-, rfl⟩ := PollDelayRead.of_run ran; rfl
  | setIpAddrs _ _ _ _ ran => exact congrArg (·.micros.val) (set_ip_addrs_now ran)
  | applyRoutes _ _ waits ran =>
    exact congrArg (·.micros.val) (routes_due_keeps_ready (StackEffect.apply_routes_ran waits ran).1 ready).2.2
  | setAnyIp _ _ _ ran => exact congrArg (·.now.micros.val) (StackEffect.set_any_ip_ran ran).2.1
  | setRoutes _ _ _ ran => exact congrArg (·.micros.val) (set_routes_frame ran).2.1
  | connect _ _ _ _ _ _ _ ran =>
    exact congrArg (·.now.micros.val) (StackEffect.tcpSockets_connect_frame (StackEffect.tcp_view_connect p.tcp ▸ ran))
  | joinGroup4 | joinGroup6 | leaveGroup4 | leaveGroup6 | setReceiveLimit | setReassemblyTimeout | setHardwareAddr
  | learnNeighbour4 => exact congrArg (·.now.micros.val) sets
  | _ => rfl

/-- **`Clocked`** for one public call from a reached state. -/
theorem clocked {p : PublicProfile} {before after : p.State} {m : PublicModel p}
    (reached : PublicReached p before m) (call : PublicCall p before after) {step : Step}
    (shown : StepOf call step) {g : Program} (knew : g.now = before.ifaceState.now.micros.val) :
    Clocked g step := by
  unfold Clocked
  rw [shown.said, shown.clock_after, knew]
  exact now_after reached call

end StackAcceptJoin
