import StackProofs.Top.Accept.ProgramTrace
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollNetTraceStepTaught

/-! # Link's log begins with the ticks of the constructor

The text's records begin empty, so they leave out the first `n` events of the model's Link log. Those are ticks, and
in what follows them each pair Link is taught comes after an event with a time. This is what it takes to leave the
ticks out (Acceptance/LinkLeftOut.lean). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerForm

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {n : Nat} {m next : PublicModel p}

structure StartsWithTicks (n : Nat) (m : PublicModel p) : Prop where
  within : n ≤ m.linkLog.length
  ticks : OnlyTicks (m.linkLog.take n)
  late : TaughtLate m.base.linkCfg (m.linkLog.drop n)

/-- Every call has a step that keeps this (`PublicCall.teaches_late`). -/
theorem StartsWithTicks.step {seen : List (PublicObservation p)} (starts : StartsWithTicks n m)
    (follows : m.Follows seen next) (late : TaughtLate m.base.linkCfg (PublicObservation.linkSteps seen)) :
    StartsWithTicks n next where
  within := by rw [follows.linkLog, List.length_append]; exact Nat.le_add_right_of_le starts.within
  ticks := by rw [follows.linkLog, List.take_append_of_le_length starts.within]; exact starts.ticks
  late := by
    rw [follows.linkLog, follows.base, List.drop_append_of_le_length starts.within]
    exact starts.late.append late

theorem StartsWithTicks.of_start {state : p.State} {start : PublicNetStart p state} (made : p.InitialModel start m) :
    StartsWithTicks m.linkLog.length m where
  within := Nat.le_refl _
  ticks := by rw [List.take_length]; exact made.linkStart.ticks
  late := by rw [List.drop_length]; exact .nil

/-- The log is the same on every device. -/
theorem StartsWithTicks.on (starts : StartsWithTicks n m) {D : Type} (driver : device.Device D) :
    StartsWithTicks n (modelOn m driver) :=
  ⟨starts.within, starts.ticks, starts.late⟩

theorem StartsWithTicks.back {D : Type} {driver : device.Device D} {m : PublicModel (p.on driver)}
    (starts : StartsWithTicks n m) : StartsWithTicks n (modelBack m) :=
  ⟨starts.within, starts.ticks, starts.late⟩

end StackAcceptJoin
