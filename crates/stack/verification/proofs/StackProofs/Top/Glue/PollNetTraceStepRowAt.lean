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
  | step follows made _ _ _ _ _ _ _ ih => exact follows.trans (made.trans ih)

/-- Link read no frame in steps that took none. -/
theorem PublicStepRows.unread (made : PublicStepRows p rows m seen next)
    (none_ : ∀ row ∈ rows, ∀ octets turn, row.step.kind ≠ .frame octets turn) : PublicObservation.Unread seen := by
  induction made with
  | done _ unread => exact unread
  | step _ _ _ unread read _ _ _ _ ih =>
    exact unread.append ((read.resolve_right fun ⟨⟨_, _, is⟩, _⟩ => none_ _ (List.mem_cons_self ..) _ _ is).append
      (ih fun _ here => none_ _ (List.mem_cons_of_mem _ here)))

/-- Rows after rows, with the model between them. -/
theorem PublicStepRows.split {a b : List (PublicStepRow p)} (made : PublicStepRows p (a ++ b) m seen next) :
    ∃ mid first rest, seen = first ++ rest ∧ PublicStepRows p a m first mid ∧ PublicStepRows p b mid rest next := by
  induction a generalizing m seen with
  | nil => exact ⟨m, [], seen, rfl, .done (.refl m) .nil (.same rfl) rfl (.same rfl), made⟩
  | cons _ _ ih =>
    cases made with
    | step follows made stands unread read placed silent unasked rest =>
      obtain ⟨mid, _, _, rfl, first, last⟩ := ih rest
      exact ⟨mid, _, _, by simp only [List.append_assoc], .step follows made stands unread read placed silent unasked first, last⟩

/-- The run from the model that a row starts with. Where no row before it has native states, Link gave a place away
before it only for a neighbor heard of. -/
theorem PublicStepRows.from_row {a b : List (PublicStepRow p)} {row : PublicStepRow p}
    (made : PublicStepRows p (a ++ row :: b) m seen next) :
    ∃ first rest, seen = first ++ rest ∧ m.Follows first row.before ∧ row.Stands ∧
      PublicStepRows p (row :: b) row.before rest next ∧
      ((∀ row ∈ a, row.step.kind.states = none) → LinkPlaced m row.before.linkLog) := by
  induction a generalizing m seen with
  | nil =>
    cases made with
    | step follows made stands _ read placed _ _ rest =>
      exact ⟨_, _, rfl, follows, stands, .step (until_ := []) (.refl _) made stands .nil read (.same rfl)
        rfl (.same rfl) rest, fun _ => placed⟩
  | cons _ _ ih =>
    cases made with
    | step follows made one _ _ placed _ _ rest =>
      obtain ⟨_, _, rfl, before, stands, rest, placed'⟩ := ih rest
      refine ⟨_ ++ (_ ++ _), _, by simp only [List.append_assoc], follows.trans (made.trans before), stands, rest, fun none_ => ?_⟩
      have ⟨still, none_⟩ := List.forall_mem_cons.mp none_
      refine placed.trans follows.base (LinkPlaced.trans ?_ made.base (placed' none_))
      cases kind : (‹PublicStepRow p›).step.kind with
      | frame => exact (one.took _ _ kind).2.2
      | own | routes | acquiring | pull | clocks => rw [one.still (by rw [kind]; rfl)]; exact .same rfl
      | _ => rw [kind] at still; cases still

/-- **The messages that IP's log sent before a row** are those of the calls of the rows before it. -/
theorem PublicStepRows.sent_before {a b : List (PublicStepRow p)} {row : PublicStepRow p}
    (made : PublicStepRows p (a ++ row :: b) m seen next) : PublicSentBy m row.before (a.map (·.step)) := by
  induction a generalizing m seen with
  | nil => cases made with | step _ _ _ _ _ _ silent _ _ => exact silent.no_steps
  | cons _ _ ih =>
    cases made with
    | step _ _ stands _ _ _ silent _ rest => exact silent.no_steps.trans (stands.sent.trans (ih rest))

/-- **A row stands** between what was seen before it, in it and after it. -/
theorem PublicStepRows.row_at (made : PublicStepRows p rows m seen next) {row : PublicStepRow p} (here : row ∈ rows) :
    ∃ first during rest, seen = first ++ (during ++ rest) ∧ m.Follows first row.before ∧
      row.before.Follows during row.after ∧ row.after.Follows rest next ∧ row.Stands := by
  obtain ⟨_, _, rfl⟩ := List.append_of_mem here
  obtain ⟨_, _, rfl, before, stands, made, -⟩ := made.from_row
  cases made with
  | step until_ ran _ _ _ _ _ _ rest =>
    exact ⟨_ ++ _, _, _, by simp only [List.append_assoc], before.trans until_, ran, rest.follows, stands⟩

/-- The messages that IP's log sent by the end are those of the calls of all rows. -/
theorem PublicStepRows.sent (made : PublicStepRows p rows m seen next) : PublicSentBy m next (rows.map (·.step)) := by
  induction made with
  | done _ _ _ silent => exact silent.no_steps
  | step _ _ stands _ _ _ silent _ _ ih => exact silent.no_steps.trans (stands.sent.trans ih)

#print axioms PublicStepRows.sent_before
#print axioms PublicStepRows.sent
#print axioms PublicStepRows.row_at
#print axioms PublicStepRows.from_row

end StackGlue.Poll
