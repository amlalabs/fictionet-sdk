import StackProofs.Top.Accept.ProgramTrace
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollNetTraceStepTaught

/-! # Link's log begins with the ticks of the constructor

The text's records begin empty, so they leave out the first `n` events of the model's Link log. Those are ticks,
none later than the stack's `clock`, and in what follows them each pair Link is taught comes after an event with a
time. This is what it takes to leave the ticks out (Acceptance/LinkLeftOut.lean). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerForm

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {n : Nat} {clock : U64} {m next : PublicModel p}

structure StartsWithTicks (n : Nat) (clock : U64) (m : PublicModel p) : Prop where
  within : n ≤ m.linkLog.length
  ticks : OnlyTicks (m.linkLog.take n)
  begun : (linkConfigRfc m.base.linkCfg).latest (m.linkLog.take n) ≤ clock.val
  late : TaughtLate m.base.linkCfg (m.linkLog.drop n)

/-- What a call adds keeps this (`taught_late_of_shown`). -/
theorem StartsWithTicks.step {seen : List (PublicObservation p)} (starts : StartsWithTicks n clock m) {later : U64}
    (grows : clock ≤ later) (follows : m.Follows seen next)
    (late : TaughtLate m.base.linkCfg (PublicObservation.linkSteps seen)) :
    StartsWithTicks n later next where
  within := by rw [follows.linkLog, List.length_append]; exact Nat.le_add_right_of_le starts.within
  ticks := by rw [follows.linkLog, List.take_append_of_le_length starts.within]; exact starts.ticks
  begun := by
    rw [follows.linkLog, follows.base, List.take_append_of_le_length starts.within]
    exact Nat.le_trans starts.begun grows
  late := by
    rw [follows.linkLog, follows.base, List.drop_append_of_le_length starts.within]
    exact starts.late.append late

theorem StartsWithTicks.of_start {state : p.State} {start : PublicNetStart p state} (made : p.InitialModel start m) :
    StartsWithTicks m.linkLog.length state.ifaceState.stack.last_now m where
  within := Nat.le_refl _
  ticks := by rw [List.take_length]; exact made.linkStart.ticks
  begun := by rw [List.take_length, ← m.base.linkRfc]; exact made.linkStart.latest.le
  late := by rw [List.drop_length]; exact .nil

/-- The log is the same on every device. -/
theorem StartsWithTicks.on (starts : StartsWithTicks n clock m) {D : Type} (driver : device.Device D) :
    StartsWithTicks n clock (modelOn m driver) :=
  ⟨starts.within, starts.ticks, starts.begun, starts.late⟩

theorem StartsWithTicks.back {D : Type} {driver : device.Device D} {m : PublicModel (p.on driver)}
    (starts : StartsWithTicks n clock m) : StartsWithTicks n clock (modelBack m) :=
  ⟨starts.within, starts.ticks, starts.begun, starts.late⟩

end StackAcceptJoin
