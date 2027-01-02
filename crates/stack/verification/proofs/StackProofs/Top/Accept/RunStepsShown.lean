import StackProofs.Effect.Iface.AddressingRead
import StackProofs.Top.Accept.ProgramTrace
import StackProofs.Top.Accept.RefusedInCall
import StackProofs.Top.Accept.RunDevice
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderJoin
import StackProofs.Top.Glue.PollNetTraceSteps
import StackProofs.Top.Glue.PollNetTraceStartReached

/-! # The whole-stack statement, `StepOf.device` for every call, and the steps of every trace

The clause is `StepOf.device` (Acceptance/ProgramCall.lean). `run_device` has it for every public
call from a reached state, for the lists of the run: the frames read, the frames written and the
lengths refused are those of the device calls the code of the call leaves on the recording device.
A call that is not one of the three polls leaves none.

`steps_run` is the part `StepsOf (shows p) calls steps` of the whole statement, for the steps of the
run (`RunStepOf`, RunSteps.lean): a network the public constructor made and any trace of public
calls from it has such steps. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- **`StepOf.device`, every call.** -/
theorem run_device {before after : p.State} (call : PublicCall p before after) {m : PublicModel p}
    (reached : PublicReached p before m) {entries : List (PublicDeviceEntry p.D)}
    {calls : List (PublicDeviceCall p.D)} (order : call.DeviceOrder entries)
    (native : PublicDeviceOrder p.driver before.dev entries calls after.dev) :
    ∃ clock, iface.InterfaceOf.impl.now p.link.mem p.ip.mem after.ifaceState = ok clock ∧
      OnTheDevice call clock (readIn calls) (refusedIn calls) (wroteIn calls) := by
  cases call with
  | poll _ _ _ ran => exact run_poll_device reached order native
  | pollEgress _ _ _ ran => exact run_poll_egress_device reached order native
  | pollIngressSingle _ _ _ ran => exact run_poll_one_device reached order native
  | _ =>
    obtain rfl : entries = [] := order
    cases native
    exact ⟨_, StackEffect.impl_now_eq _,
      (show ([] : List (List U8)) = [] ∧ ([] : List Nat) = [] ∧ ([] : List (List U8)) = [] from ⟨rfl, rfl, rfl⟩)⟩

/-- Every call from a reached state has a step of the run, and leaves a reached state. -/
theorem run_step {before after : p.State} (call : PublicCall p before after) {m : PublicModel p}
    (reached : PublicReached p before m) :
    (∃ step, RunStepOf call step) ∧ ∃ next, PublicReached p after next := by
  obtain ⟨next, seen, entries, calls, ordered, there⟩ :=
    call.ordered reached fun _ => public_call_steps call reached
  obtain ⟨clock, read, device⟩ := run_device call reached ordered.order ordered.native
  classical
  refine ⟨⟨⟨shownBy call, clock.micros.val, readIn calls, wroteIn calls, refusedIn calls, deniedBy call,
    if p.ip.Recorded then some ((PublicObservation.ipSteps seen).filterMap refusalOf) else none, after.ifaceState.cx.asked⟩, ?_, ?_⟩, next, there⟩
  · refine ⟨rfl, ⟨clock, read, rfl, device⟩, rfl, ?_, StackEffect.addressing_eq _⟩
    by_cases recorded : p.ip.Recorded
    · simpa only [ite_eq_left recorded] using ⟨recorded, reached.refused_since there ordered.valid.follows recorded⟩
    · simpa only [ite_eq_right recorded] using recorded
  · exact ⟨entries, calls, ordered.order, ordered.native, rfl, rfl, rfl⟩

theorem steps_from {iface last : p.Iface} {sockets final : p.Sockets}
    (calls : ProgramTrace p iface sockets last final) {dev : p.D} {m : PublicModel p}
    (reached : PublicReached p ⟨iface, dev, sockets⟩ m) (table : PublicTcpTableKept p sockets.tcp) :
    ∃ steps, ProgramSteps (fun _ _ _ => RunStepOf) calls steps :=
  ProgramTrace.along (p := p) (Inv := fun _ _ _ (_ : Unit) => True)
    (Goal := fun calls _ _ => ∃ steps, ProgramSteps (fun _ _ _ => RunStepOf) calls steps)
    (fun _ _ _ => ⟨[], .nil _ _⟩)
    (fun {iface _ _ sockets _ _ _ _ _ _ call _ _ _} reached table _ ih => by
      obtain ⟨⟨step, shown⟩, next, there⟩ := run_step call reached
      obtain ⟨steps, more⟩ := ih (a' := ()) there (reached.tcpTableKept table call) trivial
      exact ⟨step :: steps, .cons shown more⟩)
    calls (a := ()) reached table trivial

/-- **The steps of the running stack.** A network the public constructor made, any program trace of
public calls from it: every call has its step of the run. -/
theorem steps_run {initial : p.State} (start : PublicNetStart p initial) {last : p.Iface}
    {final : p.Sockets} (calls : ProgramTrace p initial.ifaceState initial.sockets last final) :
    ∃ steps, ProgramSteps (fun _ _ _ => RunStepOf) calls steps := by
  obtain ⟨m, -, reached⟩ := public_net_constructed_reached start
  exact steps_from calls reached (start.tcpTableKept reached)

#print axioms run_device
#print axioms steps_run

end StackAccept
