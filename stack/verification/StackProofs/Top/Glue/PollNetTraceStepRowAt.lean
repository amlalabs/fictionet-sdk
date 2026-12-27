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
  | step follows made _ _ _ ih => exact follows.trans (made.trans ih)

/-- Link read no frame in steps that took none. -/
theorem PublicStepRows.unread (made : PublicStepRows p rows m seen next)
    (none_ : ∀ row ∈ rows, ∀ octets, row.step.kind ≠ .frame octets) : PublicObservation.Unread seen := by
  induction made with
  | done _ unread => exact unread
  | step _ _ _ unread _ ih =>
    rw [← List.append_assoc]
    exact (unread.resolve_left fun ⟨_, is⟩ => none_ _ (List.mem_cons_self ..) _ is).append
      (ih fun _ here => none_ _ (List.mem_cons_of_mem _ here))

/-- The run from the model that a row starts with. -/
theorem PublicStepRows.from_row {a b : List (PublicStepRow p)} {row : PublicStepRow p}
    (made : PublicStepRows p (a ++ row :: b) m seen next) :
    ∃ first rest, seen = first ++ rest ∧ m.Follows first row.before ∧ row.Stands ∧
      PublicStepRows p (row :: b) row.before rest next := by
  induction a generalizing m seen with
  | nil =>
    cases made with
    | step follows made stands unread rest =>
      exact ⟨_, _, rfl, follows, stands, .step (until_ := []) (.refl _) made stands (unread.imp_right .right) rest⟩
  | cons _ _ ih =>
    cases made with
    | step follows made _ _ rest =>
      obtain ⟨_, _, rfl, before, stands, rest⟩ := ih rest
      exact ⟨_ ++ (_ ++ _), _, by simp only [List.append_assoc], follows.trans (made.trans before), stands, rest⟩

/-- **A row stands** between what was seen before it, in it and after it. -/
theorem PublicStepRows.row_at (made : PublicStepRows p rows m seen next) {row : PublicStepRow p} (here : row ∈ rows) :
    ∃ first during rest, seen = first ++ (during ++ rest) ∧ m.Follows first row.before ∧
      row.before.Follows during row.after ∧ row.after.Follows rest next ∧ row.Stands := by
  obtain ⟨_, _, rfl⟩ := List.append_of_mem here
  obtain ⟨_, _, rfl, before, stands, made⟩ := made.from_row
  cases made with
  | step until_ ran _ _ rest =>
    exact ⟨_ ++ _, _, _, by simp only [List.append_assoc], before.trans until_, ran, rest.follows, stands⟩

#print axioms PublicStepRows.row_at
#print axioms PublicStepRows.from_row

end StackGlue.Poll
