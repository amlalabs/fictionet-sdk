import RfcFormTcpHost
import TcpLayer.Lemmas.Log.LastCallAppendNoUser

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
  rw [releasedIn_eq_lastCall, releasedIn_eq_lastCall, HostCalls.Uniq.entries_append, lastCall_append]
  have none : lastCall (entries es) releaseCall = none := by
    unfold lastCall
    rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff]
    intro e member
    cases e with
    | user t c =>
      cases c
      all_goals first | exact absurd rfl (hes _ (List.mem_reverse.mp member) t) | rfl
    | _ => rfl
  rw [none]
  cases lastCall (entries l) releaseCall <;> rfl

/-- One entry that is no RELEASE keeps whether the log released its name. -/
theorem releasedIn_snoc_entry {M : Type} (l : List (Ev M)) (e : Entry M)
    (he : ∀ t, e ≠ .user t .release) :
    releasedIn (l ++ [.entry e]) = releasedIn l :=
  releasedIn_append_of l [.entry e] (by
    intro x member t
    simp only [entries, List.mem_singleton] at member
    rw [member]; exact he t)

/-- A log whose entries are another's followed by entries that are no user calls released a
name exactly when the other did. -/
theorem releasedIn_of_entries_noUser {M : Type} {l l' : List (Ev M)} {es : List (Entry M)}
    (ent : entries l' = entries l ++ es) (hes : ∀ e ∈ es, ∀ t c, e ≠ .user t c) :
    releasedIn l' = releasedIn l := by
  rw [releasedIn_eq_lastCall, releasedIn_eq_lastCall, ent,
    TcpLayerTopDataGeneralGoAdvCong.lastCall_append_noUser _ _ _ hes]

/-- A log whose entries are another's followed by entries that are no RELEASE released a name
exactly when the other did. -/
theorem releasedIn_of_entries_noRelease {M : Type} {l l' : List (Ev M)} {es : List (Entry M)}
    (ent : entries l' = entries l ++ es) (hes : ∀ e ∈ es, ∀ t, e ≠ .user t .release) :
    releasedIn l' = releasedIn l := by
  rw [releasedIn_eq_lastCall, releasedIn_eq_lastCall, ent, lastCall_append]
  have none : lastCall es releaseCall = none := by
    unfold lastCall
    rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff]
    intro e member
    cases e with
    | user t c =>
      cases c
      all_goals first | exact absurd rfl (hes _ (List.mem_reverse.mp member) t) | rfl
    | _ => rfl
  rw [none]
  cases lastCall (entries l) releaseCall <;> rfl

/-- A log whose user calls are those a record in LISTEN carries (the passive OPEN,
STATUS, empty RECEIVEs and settings) released no name. -/
theorem releasedIn_false_of_listen_entries {M : Type} {l : List (Ev M)}
    {bnd : Option AddressesRoutes.Address}
    (hall : ∀ e ∈ entries l,
      match e with
      | .user _ (.openPassive la) => la = bnd
      | .user _ .status => True
      | .user _ (.receive []) => True
      | .user _ c => c.isSetting = true
      | .refused _ (.openActive ..) _ => False
      | .refused _ _ _ => True
      | _ => False) :
    releasedIn l = false := by
  rw [releasedIn_eq_lastCall]
  have none : lastCall (entries l) releaseCall = none := by
    unfold lastCall
    rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff]
    intro e member
    have hok := hall e (List.mem_reverse.mp member)
    cases e with
    | user t c =>
      cases c
      all_goals first | rfl | simp [UserCall.isSetting] at hok
    | _ => rfl
  rw [none]; rfl

end TcpLayerLogReleased
