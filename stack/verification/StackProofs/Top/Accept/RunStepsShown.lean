import StackProofs.Effect.Iface.AddressingRead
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
calls from it has such steps. A step of the run is fixed by its call (`RunStepOf.unique`,
RunStepsOnce.lean), so these are the only ones. -/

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
    ∃ clock, iface.InterfaceOf.impl.now after.ifaceState = ok clock ∧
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
  refine ⟨⟨⟨shownBy call, clock.micros.val, readIn calls, wroteIn calls, refusedIn calls,
    after.ifaceState.cx.addressing⟩, ?_, ?_⟩, next, there⟩
  · exact ⟨rfl, ⟨clock, read, rfl, device⟩, StackEffect.addressing_eq _⟩
  · exact ⟨entries, calls, ordered.order, ordered.native, rfl, rfl, rfl⟩

theorem steps_from {before after : p.State} (calls : PublicTrace p before after) :
    ∀ {m : PublicModel p}, PublicReached p before m → ∃ steps, StepsOf (fun _ _ => RunStepOf) calls steps := by
  induction calls with
  | nil state => exact fun _ => ⟨[], .nil state⟩
  | cons call rest ih =>
    intro m reached
    obtain ⟨⟨step, shown⟩, next, there⟩ := run_step call reached
    obtain ⟨steps, more⟩ := ih there
    exact ⟨step :: steps, .cons shown more⟩

/-- **The steps of the running stack.** A network the public constructor made, any trace of public
calls from it: every call has its step of the run. -/
theorem steps_run {initial final : p.State} (start : PublicNetStart p initial)
    (calls : PublicTrace p initial final) : ∃ steps, StepsOf (fun _ _ => RunStepOf) calls steps := by
  obtain ⟨m, -, reached⟩ := public_net_constructed_reached start
  exact steps_from calls reached

#print axioms run_device
#print axioms steps_run

end StackAccept
