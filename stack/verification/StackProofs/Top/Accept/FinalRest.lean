import StackProofs.Top.Accept.AtRestAnswers
import StackProofs.Top.Accept.AtRestConnections
import StackProofs.Top.Accept.AtRestMessages
import StackProofs.Top.Accept.AtRestResets
import StackProofs.Top.Accept.AtRestStream
import StackProofs.Top.Accept.AtRestSyns
import StackProofs.Top.Accept.FinalOpenRest
import StackProofs.Top.Accept.FinalWakeArm

/-! # Nothing is left of a stack at rest

`nothing_left_at_rest` is `NothingLeft` with no frame refused. A poll that sends and in which the device took every frame
leaves the stack at rest (`Stood.left`: `PollDoes.left`), and a question for the next poll is answered with the time it
counts from, or the stack is at rest at that time (`CallRan.wakeNow`: `WakesFor.now`).

It is NOT proved: it reads the lemmas of `FinalOpenRest`, `FinalOpenSyns`, `FinalOpenStream`, `FinalOpenMessages` and `FinalOpenPutOff`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat}

theorem nothing_left_at_rest {state : p.State} {m : PublicModel p} {g : Program} {r : Records} {clock : Int}
    (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) :
    NothingLeft codeOffsets s r g False state.ifaceState.cx.addressing clock where
  syns d dialled := ⟨syn_gone_at_rest stood rest d dialled, syn_again_at_rest stood rest d dialled⟩
  stream := stream_at_rest stood rest
  connections := connections_at_rest stood rest
  resets := resets_at_rest stood rest
  datagrams := by simpa only [false_or] using FinalOpen.datagrams stood rest
  messages := by simpa only [or_false, or_assoc] using messages_at_rest stood rest
  answers := by simpa only [or_false] using answers_at_rest stood rest

variable {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)} {items : List UdpItem} {g told : Program} {r more : Records} {step : Step}
  {tcpNow : Nat}

/-- What a poll that sends left, when the device took every frame. -/
theorem Stood.left (stood : Stood codeOffsets s n after next (told.after codeOffsets s step r more tcpNow) r)
    (shown : StepOf call step) (sending : sends step.call = true) (took : step.refused = []) :
    NothingLeft codeOffsets s r (told.after codeOffsets s step r more tcpNow) step.noRoom step.addressing step.now := by
  rw [shown.addressing_eq, show step.noRoom = False by simp [Step.noRoom, took]]
  exact nothing_left_at_rest stood (atRest_of_settled stood.with_.program stood.with_.reached sending took)

variable {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)}

/-- A question for the next poll adds nothing to the records, and its answer is the time it counts from or the stack is at
rest at that time. -/
theorem CallRan.now_or_rest (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    WakeArm step fun from_ due => due = some from_ ∨
      (AtRest before (msOf from_) ∧ step.addressing = before.ifaceState.cx.addressing ∧
        r.and (recordsSeen seen items) = r) := by
  have reached := c.stood.with_.reached
  have table := c.stood.with_.table.ready
  have shown := c.ran.shown
  unfold WakeArm
  rw [shown.said]
  cases call with
  | pollAt _ _ _ ran =>
    obtain ⟨-, rfl⟩ := PollAtRead.of_run ran
    exact (wakeAt_now_or_rest reached table ran shown).imp_right (⟨·, shown.addressing_eq, c.adds_nothing rfl⟩)
  | pollDelay _ _ _ ran =>
    obtain ⟨-, rfl⟩ := PollDelayRead.of_run ran
    exact (wakeIn_now_or_rest reached table ran shown).imp_right (⟨·, shown.addressing_eq, c.adds_nothing rfl⟩)
  | _ => trivial

/-- `WakesFor.now` for one call of a program. -/
theorem CallRan.wakeNow (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    WakeArm step fun from_ due =>
      due = some from_ ∨ NothingLeft codeOffsets s (r.and (recordsSeen seen items)) g False step.addressing from_ := by
  have rested := c.now_or_rest
  unfold WakeArm at rested ⊢
  split <;> simp only [*] at rested <;> try trivial
  all_goals
    refine rested.imp_right fun ⟨rest, same, none_⟩ => ?_
    rw [same, none_]
    exact nothing_left_at_rest c.stood rest

end StackAccept
