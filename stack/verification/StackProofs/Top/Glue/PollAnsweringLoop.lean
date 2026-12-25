import StackProofs.Top.Glue.PollAnsweringDevice
import StackProofs.Top.Glue.PollEgressPhase

/-! # The egress loop on a device that always answers

Round by round, over the literal `EgressLoopRun`: a run that returned on `driver` is the same run
on `answering driver`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

private theorem lower_drain_call_answering {state : iface.InterfaceOf R MB} {dev : D} {before : Bool} {r}
    (returned : iface.egress.InterfaceOf.lower_drain driver state now dev before = ok r) :
    iface.egress.InterfaceOf.lower_drain (answering driver) state now dev before = ok r := by
  obtain ⟨_, _, _, _⟩ := r
  have run := lower_drain_to_run returned
  rw [lower_drain_of_run (lower_drain_answering run), ← lower_drain_of_run run]
  exact returned

theorem egress_round_answering {start : State} {prior : Bool} {result : EgressAdvance State}
    (returned : egressRound isIp udpEmpty tcpIdle driver now tcp udp start prior = ok result) :
    egressRound isIp udpEmpty tcpIdle (answering driver) now tcp udp start prior = ok result := by
  unfold egressRound egressRoundBody at returned ⊢
  obtain ⟨tick, clock, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨due, isDue, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨⟨udpState, waits⟩, waiting, returned⟩ := Library.bind_ok_inv returned
  simp only [uncurry_apply_pair] at returned
  simp only [clock, isDue, waiting, Std.bind_ok, uncurry_apply_pair]
  by_cases enabled : (due || waits) = true
  · simp only [enabled, ↓reduceIte] at returned ⊢
    obtain ⟨⟨went, _, _, _, _⟩, turn, returned⟩ := Library.bind_ok_inv returned
    simp only [turn_answering turn, Std.bind_ok, uncurry_apply_pair] at returned ⊢
    cases went with
    | Nothing | Sent | Full => dsimp only at returned ⊢; exact returned
    | Retry =>
      dsimp only at returned ⊢
      obtain ⟨⟨lower, _, _⟩, step, returned⟩ := Library.bind_ok_inv returned
      simp only [lower_step_answering step, Std.bind_ok, uncurry_apply_pair] at returned ⊢
      cases lower with
      | Nothing | Retry | Full => dsimp only at returned ⊢; exact returned
      | Sent =>
        dsimp only at returned ⊢
        obtain ⟨⟨continues, _, _, _⟩, drain, returned⟩ := Library.bind_ok_inv returned
        simp only [lower_drain_call_answering drain, Std.bind_ok, uncurry_apply_pair] at returned ⊢
        exact returned
  · rw [ite_eq_right enabled] at returned ⊢
    exact returned

theorem egress_rounds_answering {start out : State} {before changed : Bool} {ended : EgressEnd}
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) start before out changed ended) :
    UntilRun (egressRound isIp udpEmpty tcpIdle (answering driver) now tcp udp) start before out changed ended := by
  induction run with
  | stop done => exact .stop (egress_round_answering done)
  | next advanced _ ih => exact .next (egress_round_answering advanced) ih

theorem until_blocked_answering {start out : State} {before changed resume : Bool}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume) :
    PhaseRun (answering driver) now tcp udp isIp udpEmpty tcpIdle start before out changed resume := by
  refine run.under fun run => ?_
  cases run with
  | full lower ended => exact .full (lower_drain_answering lower) ended
  | ready lower turns => exact .ready (lower_drain_answering lower) (egress_rounds_answering turns)

theorem resume_answering {start out : State} (run : ResumeRun driver now tcp udp isIp udpEmpty tcpIdle start out) :
    ResumeRun (answering driver) now tcp udp isIp udpEmpty tcpIdle start out := by
  have phased {start finish : State} {ready : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
      {changed resume : Bool}
      (phase : iface.egress.InterfaceOf.egress_until_blocked isIp udpEmpty tcpIdle driver tcp udp
        start.ifaceState now start.dev ready true = ok ((changed, resume), finish.toTuple)) :=
    egress_phase_of_run (until_blocked_answering
      (egress_phase_to_run (start := { start with sockets := ready }) phase))
  induction run with
  | stop pulled phase => exact .stop pulled (phased phase)
  | again pulled phase _ ih => exact .again pulled (phased phase) ih

theorem egress_loop_answering {start out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed) :
    EgressLoopRun (answering driver) now tcp udp isIp udpEmpty start out before changed := by
  obtain ⟨tcpIdle, mid, resume, choice, blocking, tail⟩ := run
  refine ⟨tcpIdle, mid, resume, choice, until_blocked_answering blocking, ?_⟩
  cases resume with
  | false => exact tail
  | true => exact resume_answering tail

#print axioms egress_loop_answering

end StackGlue.Poll
