import LinkLayer.Top.Form.Agree
import StackProofs.Acceptance.ControlOwed
import StackProofs.Acceptance.LinkLeftOut

/-! # Frames left alone, in the link's record as the whole stack reads it

The link layer keeps `LeftOnly` of its whole log under its own form of the rules. The record of the whole-stack
statement is that log by `linkForm` and without the ticks of the start. A frame left while the one was not finished
is left while the other was not (`not_finished_left_out`), so `LeftOnly` holds of the record (`leftOnly_left_out`). -/

open Machines Machines.Rfc Machines.Calls LinkLayerForm StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {c : _root_.Link.Calls.Config} {start l : List LinkConfigEv} {h : List PollLinkEv} {cs : LinkConfigState}

/-- When the record is finished, so is the link's state after the same log. -/
theorem done_of (setters : BySetters l) (runs : Runs (fun x => x = linkConfigInit c) (LinkConfigStep c) l cs)
    (finished : (linkForm c).Finished (l.map .of)) : _root_.Link.Calls.Done (effectiveConfig c cs) cs.state := by
  obtain ⟨q, ran, done⟩ := finished
  obtain ⟨all, station, agree⟩ := runs_agree ran (runs_of setters runs)
  cases q with
  | mk broadcasts here state =>
    dsimp only at all station agree
    subst all station
    exact done_agree agree done

/-- A log that is not finished is not finished without the ticks it starts with, by the rules of the whole stack. -/
theorem not_finished_left_out (ticks : OnlyTicks start) (late : TaughtLate c l) (setters : BySetters l)
    (allowed : (linkConfigRfc c).Allowed (start ++ l)) (unfinished : ¬ (linkConfigRfc c).Finished (start ++ l)) :
    ¬ (linkForm c).Finished (l.map .of) := by
  intro finished
  obtain ⟨cs, runs⟩ := allowed
  obtain ⟨cs', runs', rfl | ⟨-, all, -⟩⟩ := ticks_left_out ticks late runs
  · exact unfinished ⟨_, runs, done_of setters runs' finished⟩
  · exact unfinished all

/-- `LeftOnly` of the link's whole log is `LeftOnly` of the record that leaves its first `n` events, ticks, out. -/
theorem leftOnly_left_out {n : Nat} (ticks : OnlyTicks (l.take n)) (late : TaughtLate c (l.drop n))
    (quiet : NoAddressCall h)
    (left : LeftOnly (linkConfigRfc c) _root_.Link.Calls.linkReading
      (fun log _ => ¬ (linkConfigRfc c).Finished log) l h) :
    LeftOnly (linkForm c) _root_.Link.Calls.linkReading (fun log _ => ¬ (linkForm c).Finished log)
      ((l.drop n).map .of) h := by
  intro before b after is
  obtain ⟨done, later, split, kept, control, unfinished⟩ := left before b after is
  have quiet' : NoAddressCall before := fun a there =>
    quiet a (by rw [is, tookAbove_append]; exact List.mem_append_left _ there)
  have parts : l.drop n = done.drop n ++ later.drop (n - done.length) := by rw [split, List.drop_append]
  have ticks' : OnlyTicks (done.take n) := fun e there =>
    ticks e (by rw [split, List.take_append]; exact List.mem_append_left _ there)
  have late' : TaughtLate c (done.drop n) := fun first address mac clock rest here =>
    late first address mac clock (rest ++ later.drop (n - done.length)) (by rw [parts, here]; simp)
  rw [← List.take_append_drop n done] at kept unfinished
  have kept' := kept_left_out ticks' late' kept
  have setters := bySetters_of_kept kept' quiet'
  exact ⟨(done.drop n).map .of, (later.drop (n - done.length)).map .of, by rw [parts, List.map_append],
    kept_of setters kept', control, not_finished_left_out ticks' late' setters kept.allowed unfinished⟩

#print axioms leftOnly_left_out

end StackAccept
