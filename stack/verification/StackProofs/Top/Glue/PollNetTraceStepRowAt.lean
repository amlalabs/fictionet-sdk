import StackProofs.Top.Glue.PollNetTraceStepsMade

/-! # Where a row of a run stands

A row of the steps a call made stands between what the call showed before it, in it and after it. -/

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {rows : List (PublicStepRow p)} {m next : PublicModel p}
  {seen : List (PublicObservation p)}

theorem PublicStepRows.follows (made : PublicStepRows p rows m seen next) : m.Follows seen next := by
  induction made with
  | done follows => exact follows
  | step follows made _ _ ih => exact follows.trans (made.trans ih)

/-- **A row stands** between what was seen before it, in it and after it. -/
theorem PublicStepRows.row_at (made : PublicStepRows p rows m seen next) {row : PublicStepRow p} (here : row ∈ rows) :
    ∃ first during rest, seen = first ++ (during ++ rest) ∧ m.Follows first row.before ∧
      row.before.Follows during row.after ∧ row.after.Follows rest next ∧ row.Stands := by
  induction made with
  | done => cases here
  | step follows made stands rest ih =>
    rcases List.mem_cons.mp here with rfl | here
    · exact ⟨_, _, _, rfl, follows, made, rest.follows, stands⟩
    · obtain ⟨first, during, last, rfl, before, own, after, stands'⟩ := ih here
      exact ⟨_ ++ (_ ++ first), during, last, by simp only [List.append_assoc], follows.trans (made.trans before), own,
        after, stands'⟩

#print axioms PublicStepRows.row_at

end StackGlue.Poll
