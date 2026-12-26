import StackProofs.Top.Accept.BeforeOrRest
import StackProofs.Top.Accept.FinalWakeArm
import StackProofs.Top.Accept.LateAtRest

/-! # A poll that sends leaves nothing late, and the answer to a question is in time

A poll that sends and in which the device took every frame leaves the stack at rest, where nothing is late (`Stood.late`:
`PollDoes.late`). For what is late at a time `t` from the question on, the answer is in time or the stack is at rest at `t`
(`CallRan.wakeLate`: `WakesFor.late`).

NOT PROVED: that what was put off is held (`put_off_held`, which `FinalOpen.not_late_at_rest` reads). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g told : Program} {r more : Records} {step : Step}
  {tcpNow : Nat}

theorem Stood.late (stood : Stood codeOffsets s n after next (told.after codeOffsets s step r more tcpNow) r)
    (sending : sends step.call = true) (took : step.refused = []) :
    ¬ Late codeOffsets s r (told.after codeOffsets s step r more tcpNow).polledAt step.noRoom (msOf step.now) := by
  rw [show step.noRoom = False by simp [Step.noRoom, took]]
  exact FinalOpen.not_late_at_rest stood (atRest_of_settled stood.with_.program stood.with_.reached sending took)
    fun _ => .inl

/-- The answer to a question for the next poll is before the end of `t`, or the stack is at rest at `t` and its clock
is not past the question. The question adds nothing to the records. -/
theorem CallRan.before_or_rest (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    WakeArm step fun from_ due =>
      (∀ t, msOf from_ ≤ t → Before from_ due (t + 1) ∨
        (before.ifaceState.stack.last_now.val ≤ msOf from_ ∧ AtRest before t)) ∧ r.and (recordsSeen seen items) = r := by
  have reached := c.stood.with_.reached
  have shown := c.ran.shown
  obtain ⟨_, selected, reads, -⟩ := reached.wake_in_time c.stood.with_.table.ready
  unfold WakeArm
  rw [shown.said]
  cases call with
  | pollAt asked _ _ ran =>
    obtain ⟨_, _, atRun, -, read⟩ := (reads asked).reads
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans atRun)
    dsimp only [shownBy]
    rw [shown.clock_after, countsFrom_eq_readMicros asked reached.lower.maxTime reached.lower.timeRead]
    exact ⟨fun _ => StackAccept.before_or_rest reached selected read, c.adds_nothing rfl⟩
  | pollDelay asked _ _ ran =>
    obtain ⟨_, _, -, delayRun, read⟩ := (reads asked).reads
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans delayRun)
    dsimp only [shownBy]
    rw [shown.clock_after, countsFrom_eq_readMicros asked reached.lower.maxTime reached.lower.timeRead, delay_from read]
    exact ⟨fun _ => StackAccept.before_or_rest reached selected read, c.adds_nothing rfl⟩
  | _ => trivial

/-- `WakesFor.late` for one call of a program. -/
theorem CallRan.wakeLate (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    WakeArm step fun from_ due => ∀ t, msOf from_ ≤ t →
      Late codeOffsets s (r.and (recordsSeen seen items)) (g.polledAt ++ [(msOf from_, r.and (recordsSeen seen items))])
        False t → Before from_ due (t + 1) := by
  have answered := c.before_or_rest
  unfold WakeArm at answered ⊢
  split <;> simp only [*] at answered <;> try trivial
  all_goals
    intro t since late
    rw [answered.2] at late
    refine (answered.1 t since).resolve_right fun ⟨clock, rest⟩ => FinalOpen.not_late_at_rest c.stood rest (fun x there => ?_) late
    exact (List.mem_append.mp there).imp_right fun last => by rw [List.mem_singleton.mp last]; exact ⟨clock, rfl⟩

end StackAccept
