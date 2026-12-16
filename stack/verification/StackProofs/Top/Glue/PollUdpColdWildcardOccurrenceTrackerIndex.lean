import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceAlignment

set_option autoImplicit false

namespace StackGlue.Poll

/-- Number of native queued wildcard entries strictly before this immutable
ledger ID. This number is a native tracker index only if the ID is queued. -/
def coldWildcardTrackerIndex (ledger : List ColdWildcardLedgerEntry) (id : Nat) : Nat :=
  ((ledger.take id).filterMap ColdWildcardLedgerEntry.tracked).length

private theorem filterMap_at_rank {α β : Type} {project : α → Option β}
    {entries : List α} {id : Nat} {entry : α} {picked : β}
    (read : entries[id]? = some entry) (tracked : project entry = some picked) :
    (entries.filterMap project)[((entries.take id).filterMap project).length]? = some picked := by
  obtain ⟨bound, same⟩ := List.getElem?_eq_some_iff.mp read
  have split : entries = entries.take id ++ entry :: entries.drop (id + 1) := by
    conv_lhs => rw [← List.take_append_drop id entries]
    rw [List.drop_eq_getElem_cons bound, same]
  have projection := congrArg (List.filterMap project) split
  rw [List.filterMap_append, List.filterMap_cons_some tracked] at projection
  rw [projection, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

private theorem filterMap_rank_increases {α β : Type} {project : α → Option β}
    {entries : List α} {i j : Nat} {entry : α} {picked : β}
    (read : entries[i]? = some entry) (tracked : project entry = some picked) (later : i < j) :
    ((entries.take i).filterMap project).length < ((entries.take j).filterMap project).length := by
  induction entries generalizing i j with
  | nil => simp at read
  | cons first rest ih =>
      cases j with
      | zero => omega
      | succ j =>
          cases i with
          | zero =>
              obtain rfl : first = entry := Option.some.inj read
              simp [List.take_succ_cons, tracked]
          | succ i =>
              have tail : ((rest.take i).filterMap project).length < ((rest.take j).filterMap project).length :=
                ih (by simpa only [List.getElem?_cons_succ] using read) (by omega)
              cases shown : project first <;> simp [List.take_succ_cons, shown] <;> omega

/-- A queued ordinal projects to the native tracker at the exact prefix rank. -/
theorem ColdWildcardLedgerAlignment.tracker_at_id
    {ledger : List ColdWildcardLedgerEntry} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (aligned : ColdWildcardLedgerAlignment ledger tracked refusal)
    {id : Nat} {t : ColdWildcardTracked}
    (read : ledger[id]? = some ⟨t.occ, .queued t.pos t.phase⟩) :
    tracked[coldWildcardTrackerIndex ledger id]? = some t := by
  rw [← aligned.queue]
  exact filterMap_at_rank read (by cases t; rfl)

/-- Two queued entries of one ledger with the same projected rank have the
same immutable ID, even if their occurrence values repeat byte for byte. -/
theorem coldWildcardTrackerIndex_queued_unique
    {ledger : List ColdWildcardLedgerEntry} {i j : Nat} {left right : ColdWildcardTracked}
    (first : ledger[i]? = some ⟨left.occ, .queued left.pos left.phase⟩)
    (second : ledger[j]? = some ⟨right.occ, .queued right.pos right.phase⟩)
    (equal : coldWildcardTrackerIndex ledger i = coldWildcardTrackerIndex ledger j) :
    i = j := by
  by_contra different
  rcases Nat.lt_or_gt_of_ne different with before | after
  · have strict := filterMap_rank_increases (project := ColdWildcardLedgerEntry.tracked)
      (picked := left) first (by cases left; rfl) before
    exact Nat.ne_of_lt strict equal
  · have strict := filterMap_rank_increases (project := ColdWildcardLedgerEntry.tracked)
      (picked := right) second (by cases right; rfl) after
    exact Nat.ne_of_lt strict equal.symm

#print axioms ColdWildcardLedgerAlignment.tracker_at_id
#print axioms coldWildcardTrackerIndex_queued_unique

end StackGlue.Poll
