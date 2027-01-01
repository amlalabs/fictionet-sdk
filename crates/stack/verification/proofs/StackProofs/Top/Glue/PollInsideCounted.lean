import StackProofs.Acceptance.Program
import StackProofs.Top.Glue.PollNetTraceWriteProducerLoop

/-! # The packets a poll counted inside the host are in IP's log

The limit of the packets that stay inside the host in one poll is on a count of the interface. Each packet it counts is one event of
the log of IP, so a poll that came to the limit has as many events. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

open Classical in
/-- Each step whose packet stayed inside the host has an event of its own. -/
theorem PublicStepRows.crossed_logged {rows : List (PublicStepRow p)} {m next : PublicModel p} {seen : List (PublicObservation p)}
    (made : PublicStepRows p rows m seen next) :
    turnsInside (rows.map (·.step)) ≤ (PublicObservation.ipSteps seen).countP fun e => StackAccept.SentInside e := by
  induction made with
  | done => exact Nat.zero_le _
  | @step row _ _ _ _ during _ _ between stands _ _ _ _ _ _ ih =>
    have one : (if row.step.Crossed then 1 else 0) ≤ (PublicObservation.ipSteps during).countP fun e => StackAccept.SentInside
        e := by
      split
      next crossed =>
        obtain ⟨some_, call, among, _, _, _, _, op, unit⟩ := crossed
        obtain ⟨turn, is⟩ := Option.ne_none_iff_exists'.mp some_
        obtain ⟨_, same, _, _, _, here, went⟩ := stands.inside turn is call among op unit
        obtain rfl := List.append_cancel_left (same.symm.trans between.ipLog)
        exact List.countP_pos_iff.mpr ⟨_, here, by rcases went with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [StackAccept.SentInside]⟩
      · exact Nat.zero_le _
    simp only [turnsInside, List.map_cons, List.countP_cons, decide_eq_true_eq, PublicObservation.ipSteps_append,
        List.countP_append] at ih ⊢
    omega

#print axioms PublicStepRows.crossed_logged

end StackGlue.Poll
