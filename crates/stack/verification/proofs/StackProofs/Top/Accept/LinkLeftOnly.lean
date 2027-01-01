import LinkLayer.Top.Form.Agree
import StackProofs.Acceptance.ControlOwed
import StackProofs.Top.Accept.LinkLeftOut

/-! # Frames left alone, in the link's record as the whole stack reads it

The link layer keeps `LeftOnly` of its whole log under its own form of the rules. The record of the whole-stack
statement is that log by `linkForm` and without the ticks of the start. What the one lets the link leave, the other does
(`leaves_left_out`), so `LeftOnly` holds of the record (`leftOnly_left_out`). -/

open Machines Machines.Rfc Machines.Calls LinkLayerForm StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {c : _root_.Link.Calls.Config} {start l : List LinkConfigEv} {h : List PollLinkEv} {cs : LinkConfigState}

/-- `LinkLeaves`, by the rules as the whole stack reads them: `LinkBusy` with eight places for answers. -/
def LeavesRead (c : _root_.Link.Calls.Config) (log : List LinkEvent) (b : _root_.Link.Calls.Below) : Prop :=
  ¬ (linkForm c).Finished log ∧ ∃ q, Runs (· = LinkHost.first c) (LinkStep c) log q ∧ q.state.NoPlaceFor 8 b

/-- When the record is finished, so is the link's state after the same log. -/
theorem done_of (runs : Runs (fun x => x = linkConfigInit c) (LinkConfigStep c) l cs)
    (finished : (linkForm c).Finished (l.map .of)) : _root_.Link.Calls.Done (effectiveConfig c cs) cs.state := by
  obtain ⟨_, read, done⟩ := finished
  obtain ⟨there, rfl, runs'⟩ := runs_back runs read
  obtain ⟨⟨all, station⟩, agree⟩ := linkConfigRuns_agree runs' runs
  cases there
  dsimp only at all station agree
  subst all station
  exact done_agree agree done

/-- What the link may leave after a log, `b` may be left after it without the ticks it starts with, by the rules of the whole
stack. -/
theorem leaves_left_out {b : _root_.Link.Calls.Below} (ticks : OnlyTicks start) (late : TaughtLate c l) (setters : BySetters l)
    (leaves : LinkLeaves c (start ++ l) b) : LeavesRead c (l.map .of) b := by
  obtain ⟨unfinished, cs, runs, full⟩ := leaves
  obtain ⟨_, runs', rfl | ⟨-, all, -⟩⟩ := ticks_left_out ticks late runs
  · exact ⟨fun finished => unfinished ⟨_, runs, done_of runs' finished⟩, _, runs_of setters runs', full⟩
  · exact absurd all unfinished

/-- `LeftOnly` of the link's whole log is `LeftOnly` of the record that leaves its first `n` events, ticks, out. -/
theorem leftOnly_left_out {n : Nat} (ticks : OnlyTicks (l.take n)) (late : TaughtLate c (l.drop n))
    (quiet : NoAddressCall h)
    (left : LeftOnly (linkConfigRfc c) _root_.Link.Calls.linkReading
      (LinkLeaves c) l h) :
    LeftOnly (linkForm c) _root_.Link.Calls.linkReading (LeavesRead c)
      ((l.drop n).map .of) h := by
  intro before b after is
  obtain ⟨done, later, split, kept, control, leaves⟩ := left before b after is
  have quiet' : NoAddressCall before := fun a there =>
    quiet a (by rw [is, tookAbove_append]; exact List.mem_append_left _ there)
  have parts : l.drop n = done.drop n ++ later.drop (n - done.length) := by rw [split, List.drop_append]
  have ticks' : OnlyTicks (done.take n) := fun e there =>
    ticks e (by rw [split, List.take_append]; exact List.mem_append_left _ there)
  have late' : TaughtLate c (done.drop n) := fun first address mac clock rest here =>
    late first address mac clock (rest ++ later.drop (n - done.length)) (by rw [parts, here]; simp)
  rw [← List.take_append_drop n done] at kept leaves
  have kept' := kept_left_out ticks' late' kept
  have setters := bySetters_of_kept kept' quiet'
  exact ⟨(done.drop n).map .of, (later.drop (n - done.length)).map .of, by rw [parts, List.map_append],
    kept_of setters kept', control, leaves_left_out ticks' late' setters leaves⟩

#print axioms leftOnly_left_out

end StackAccept
