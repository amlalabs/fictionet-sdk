import RfcFormTcpHost

/-! # Whether a log released its name, as a last-call reading

`releasedIn l` (a RELEASE in the log) is whether the log has a last RELEASE call. Read that
way, every lemma that keeps the last user call of a kind past appended entries
(`lastCall_append_noUser` and the step-specific forms) keeps it. -/

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

namespace TcpLayerLogReleased

/-- The RELEASE call, as a last-call reading. -/
def releaseCall : UserCall → Option Unit
  | .release => some ()
  | _ => none

theorem any_release_eq_lastCall {M : Type} (tr : List (Entry M)) :
    (tr.any fun e => match e with
      | .user _ .release => true
      | _ => false) = (lastCall tr releaseCall).isSome := by
  induction tr using List.reverseRecOn with
  | nil => rfl
  | append_singleton es e ih =>
    rw [List.any_append, lastCall_append, ih]
    cases h : lastCall es releaseCall with
    | none =>
      simp only [Option.isSome_none, Bool.false_or, Option.or_none]
      cases e with
      | user t c => cases c <;> simp [lastCall, releaseCall]
      | _ => simp [lastCall]
    | some u =>
      simp only [Option.isSome_some, Bool.true_or]
      cases e with
      | user t c => cases c <;> simp [lastCall, releaseCall]
      | _ => simp [lastCall]

/-- `releasedIn` read as the last RELEASE call. -/
theorem releasedIn_eq_lastCall {M : Type} (l : List (Ev M)) :
    releasedIn l = (lastCall (entries l) releaseCall).isSome := by
  unfold releasedIn
  exact any_release_eq_lastCall (entries l)

/-- Appending entries none of which is a RELEASE keeps whether the log released its name. -/
theorem releasedIn_append_of {M : Type} (l es : List (Ev M))
    (hes : ∀ e ∈ entries es, ∀ t, e ≠ .user t .release) :
    releasedIn (l ++ es) = releasedIn l := by
  unfold releasedIn
  rw [HostCalls.Uniq.entries_append, List.any_append]
  have none : ((entries es).any fun e => match e with
      | .user _ .release => true
      | _ => false) = false := by
    rw [List.any_eq_false]
    intro e member
    cases e with
    | user t c =>
      cases c
      all_goals first | exact absurd rfl (hes _ member t) | simp
    | _ => simp
  rw [none, Bool.or_false]

/-- One entry that is no RELEASE keeps whether the log released its name. -/
theorem releasedIn_snoc_entry {M : Type} (l : List (Ev M)) (e : Entry M)
    (he : ∀ t, e ≠ .user t .release) :
    releasedIn (l ++ [.entry e]) = releasedIn l :=
  releasedIn_append_of l [.entry e] (by
    intro x member t
    simp only [entries, List.mem_singleton] at member
    rw [member]; exact he t)

end TcpLayerLogReleased
