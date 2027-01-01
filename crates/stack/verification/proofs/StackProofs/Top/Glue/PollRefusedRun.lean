import StackProofs.Top.Glue.PollRefusedCalls
import StackProofs.Top.Glue.PollAsksCalls
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderStep
import StackProofs.Top.Glue.LowerDrain

/-! # A recorded run that keeps whether a step answered Full

`PublicAnsweredRun` is the recorded run of the device with two more facts: every call of it
is an ask for room, and none is `.noRoom` exactly when `noFull` holds. Each step gives
`noFull` as its own answer: a native step answered Full exactly when its ask was refused. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {D : Type}
variable {driver : device.Device D} {now : fictionet_core.Time}

/-- A native run from `dev` to `next` at the time `now`, over the recording device.
`again before after` is the same run with these lists beside the device. Every call of it is
an ask for room, and none is `.noRoom` exactly when `noFull` holds. -/
def PublicAnsweredRun (driver : device.Device D) (now : fictionet_core.Time) (dev next : D) (noFull : Prop)
    (again : List (PublicDeviceEntry D) → List (PublicDeviceEntry D) → Prop) : Prop :=
  ∃ entries calls, PublicDeviceOrder driver dev entries calls next ∧ (∀ call ∈ calls, call.now = now) ∧
    PublicDeviceCall.AsksOnly calls ∧ (PublicDeviceCall.NoneRefused calls ↔ noFull) ∧ ∀ l, again l (l ++ entries)

/-- A run that takes no device: it has no calls, so no step of it answered Full. -/
theorem PublicAnsweredRun.stillOf {dev : D} {noFull : Prop}
    {again : List (PublicDeviceEntry D) → List (PublicDeviceEntry D) → Prop}
    (same : ∀ l, again l l) (clear : noFull) : PublicAnsweredRun driver now dev dev noFull again :=
  ⟨[], [], .done _, fun _ here => (nomatch here), .nil, ⟨fun _ => clear, fun _ => .nil⟩,
    fun l => by rw [List.append_nil]; exact same l⟩

theorem PublicAnsweredRun.imp {dev next : D} {noFull other_ : Prop}
    {again other : List (PublicDeviceEntry D) → List (PublicDeviceEntry D) → Prop}
    (run : PublicAnsweredRun driver now dev next noFull again) (same : noFull ↔ other_)
    (so : ∀ a b, again a b → other a b) : PublicAnsweredRun driver now dev next other_ other := by
  obtain ⟨entries, calls, order, times, asks, answered, all⟩ := run
  exact ⟨entries, calls, order, times, asks, answered.trans same, fun l => so _ _ (all l)⟩

/-- One run after the other: no step answered Full when none did in either. -/
theorem PublicAnsweredRun.then {a b c : D} {one_ two_ both : Prop}
    {first second whole : List (PublicDeviceEntry D) → List (PublicDeviceEntry D) → Prop}
    (one : PublicAnsweredRun driver now a b one_ first) (two : PublicAnsweredRun driver now b c two_ second)
    (same : one_ ∧ two_ ↔ both) (join : ∀ x y z, first x y → second y z → whole x z) :
    PublicAnsweredRun driver now a c both whole := by
  obtain ⟨entries, calls, order, times, asks, answered, all⟩ := one
  obtain ⟨more, next, order', times', asks', answered', all'⟩ := two
  refine ⟨entries ++ more, calls ++ next, order.append order', fun call here => ?_, asks.append asks', ?_,
    fun l => ?_⟩
  · exact (List.mem_append.mp here).elim (times call) (times' call)
  · exact PublicDeviceCall.noneRefused_append.trans ((and_congr answered answered').trans same)
  · rw [← List.append_assoc]; exact join _ _ _ (all l) (all' _)

/-- Both bits say no step answered Full exactly when their conjunction does. -/
theorem noFull_and {a b : Bool} : a = true ∧ b = true ↔ (a && b) = true := by cases a <;> cases b <;> decide

/-- A step that answers Full only of the device did so exactly when its one ask was refused. -/
theorem PublicStepOrder.answered {bareTransport : Bool} {dev next : D} {went : iface.Went}
    {entries : List (PublicDeviceEntry D)} {calls : List (PublicDeviceCall D)}
    (step : PublicStepOrder driver now bareTransport dev went entries calls next) (asked : went = .Full → calls ≠ []) :
    PublicDeviceCall.NoneRefused calls ↔ went ≠ .Full := by
  cases step with
  | idle none_ =>
    refine ⟨fun _ => ?_, fun _ => .nil⟩
    rcases none_ with rfl | rfl <;> exact fun h => (nomatch h)
  | inside => exact ⟨nofun, fun _ => .nil⟩
  | later => exact (asked rfl rfl).elim
  | full => exact ⟨fun none_ => (none_ _ _ (List.mem_cons_self ..)).elim, fun no => (no rfl).elim⟩
  | sent => exact ⟨fun _ h => (nomatch h), fun _ _ _ here => (nomatch (List.mem_singleton.mp here))⟩

theorem PublicStepOrder.answeredRun {bareTransport : Bool} {dev next : D} {went : iface.Went}
    {entries : List (PublicDeviceEntry D)} {calls : List (PublicDeviceCall D)}
    (step : PublicStepOrder driver now bareTransport dev went entries calls next) (asked : went = .Full → calls ≠ [])
    {again : List (PublicDeviceEntry D) → List (PublicDeviceEntry D) → Prop} (all : ∀ l, again l (l ++ entries)) :
    PublicAnsweredRun driver now dev next (went ≠ .Full) again :=
  ⟨entries, calls, step.order.1, step.order.2, step.asksOnly, step.answered asked, all⟩

theorem lower_step_answered {s s' : stackOn! lm im} {dev dev' : D} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev = ok (went, s', dev')) :
    PublicAnsweredRun driver now dev dev' (went ≠ .Full) fun a b =>
      iface.egress.InterfaceOf.lower_step lm.mem im.mem (recordingDevice driver) s now (dev, a) = ok (went, s', dev', b) := by
  obtain ⟨_, _, step, asked, all⟩ := lower_step_recorded returned
  exact step.answeredRun asked all

/-- A drain: no step of it answered Full exactly when it says it may continue. -/
theorem lower_drain_answered {s s' : stackOn! lm im} {dev dev' : D} {before continues changed : Bool}
    (run : LowerDrain driver now s dev before s' dev' continues changed) :
    PublicAnsweredRun driver now dev dev' (continues = true) fun a b =>
      LowerDrain (recordingDevice driver) now s (dev, a) before s' (dev', b) continues changed := by
  induction run with
  | idle step none_ =>
    exact (lower_step_answered step).imp ⟨fun _ => rfl, fun _ h => (nomatch h)⟩ fun _ _ again => .idle again none_
  | retry step => exact (lower_step_answered step).imp ⟨fun _ => rfl, fun _ h => (nomatch h)⟩ fun _ _ => .retry
  | blocked step =>
    exact (lower_step_answered step).imp ⟨fun no => (no rfl).elim, fun h => (nomatch h)⟩ fun _ _ => .blocked
  | sent step _ ih =>
    exact (lower_step_answered step).then ih ⟨fun h => h.2, fun h => ⟨fun x => (nomatch x), h⟩⟩ fun _ _ _ => .sent
  | dropped step fewer _ ih =>
    exact (lower_step_answered step).then ih ⟨fun h => h.2, fun h => ⟨fun x => (nomatch x), h⟩⟩ fun _ _ _ again => .dropped again fewer

/-- The native `lower_drain`: its run of steps, the interface it leaves, and its calls. -/
theorem lower_drain_call_answered {state state' : ifaceOn! lm im} {dev dev' : D}
    {before continues changed : Bool}
    (returned : iface.egress.InterfaceOf.lower_drain lm.mem im.mem driver state now dev before =
      ok (continues, state', dev', changed)) :
    LowerDrain driver now state.stack dev before state'.stack dev' continues changed ∧
    state' = { state with stack := state'.stack } ∧
    PublicAnsweredRun driver now dev dev' (continues = true) fun a b =>
      iface.egress.InterfaceOf.lower_drain lm.mem im.mem (recordingDevice driver) state now (dev, a) before =
        ok (continues, state', (dev', b), changed) := by
  have run := lower_drain_to_run returned
  have frame : { state with stack := state'.stack } = state' := by
    have same := Library.ok_inj ((lower_drain_of_run run).symm.trans returned)
    exact congrArg (fun result => result.2.1) same
  exact ⟨run, frame.symm, (lower_drain_answered run).imp Iff.rfl fun _ _ again => by
    rw [lower_drain_of_run again, frame]⟩

/-- The last step of a drain that may continue answered Nothing or Retry, and left the
stack and the device the drain leaves. -/
theorem lower_drain_last_step {s next : stackOn! lm im} {dev nextDev : D} {before changed : Bool}
    (run : LowerDrain driver now s dev before next nextDev true changed) :
    ∃ (stack : stackOn! lm im) (from_ : D) (went : iface.Went),
      iface.egress.InterfaceOf.lower_step lm.mem im.mem driver stack now from_ = ok (went, next, nextDev) ∧
      (went = .Nothing ∨ went = .Retry) := by
  obtain ⟨continued, continues, again⟩ : ∃ continued, true = continued ∧
      LowerDrain driver now s dev before next nextDev continued changed := ⟨_, rfl, run⟩
  clear run
  induction again with
  | idle step => exact ⟨_, _, _, step, .inl rfl⟩
  | retry step => exact ⟨_, _, _, step, .inr rfl⟩
  | blocked => cases continues
  | sent _ _ ih | dropped _ _ _ ih => exact ih continues

#print axioms PublicAnsweredRun.then
#print axioms lower_drain_answered
#print axioms lower_drain_call_answered
#print axioms lower_drain_last_step

end StackGlue.Poll
