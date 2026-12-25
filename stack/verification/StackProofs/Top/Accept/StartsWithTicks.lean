import StackProofs.Top.Accept.ProgramTrace
import StackProofs.Top.Accept.StartsAtStation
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

structure StartsWithTicks (n : Nat) (clock : U64) (m : PublicModel p) : Prop extends StartsAtStation n m where
  begun : (linkConfigRfc m.base.linkCfg).latest (m.linkLog.take n) ≤ clock.val
  late : TaughtLate m.base.linkCfg (m.linkLog.drop n)

/-- What a call adds keeps this (`taught_late_of_shown`). -/
theorem StartsWithTicks.step {seen : List (PublicObservation p)} (starts : StartsWithTicks n clock m) {later : U64}
    (grows : clock ≤ later) (follows : m.Follows seen next)
    (late : TaughtLate m.base.linkCfg (PublicObservation.linkSteps seen)) :
    StartsWithTicks n later next where
  toStartsAtStation := starts.toStartsAtStation.step follows
  begun := by
    rw [follows.linkLog, follows.base, List.take_append_of_le_length starts.within]
    exact Nat.le_trans starts.begun grows
  late := by
    rw [follows.linkLog, follows.base, List.drop_append_of_le_length starts.within]
    exact starts.late.append late

theorem StartsWithTicks.of_start {state : p.State} (start : PublicNetStart p state)
    (made : p.InitialModel start m) (reached : PublicReached p state m) :
    StartsWithTicks m.linkLog.length state.ifaceState.stack.last_now m where
  toStartsAtStation := starts_at_station start made reached
  begun := by rw [List.take_length, ← m.base.linkRfc]; exact made.linkStart.latest.le
  late := by rw [List.drop_length]; exact .nil

end StackAcceptJoin
