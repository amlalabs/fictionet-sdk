import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceResolvingSyncRecheck

open Aeneas Aeneas.Std fictionet_core fictionet_layer_udp UdpLayerSim UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- Reached immutable acceptance ID paired with its original indexed survivor. -/
structure ColdWildcardOccurrenceRecheckReceipt where
  picked : ColdWildcardTracked × Nat
  id : Nat

private def recheckedEntry (live : UdpLiveCfg) (drops : List ColdWildcardManyDrop)
    (t : ColdWildcardTracked) : ColdWildcardLedgerEntry :=
  ⟨t.occ, .queued (t.pos - coldWildcardGone drops t.occ.slot) (t.rechecked live.s4 live.s6).phase⟩

private def recheckEvent (live : UdpLiveCfg) (drops : List ColdWildcardManyDrop)
    (t : ColdWildcardTracked) : ColdWildcardEvent :=
  coldWildcardRecheckEvent live t (t.pos - coldWildcardGone drops t.occ.slot)

private def trackerIndex (original : List ColdWildcardLedgerEntry) (id : Nat) : Nat :=
  ((original.take id).filterMap ColdWildcardLedgerEntry.tracked).length

private theorem recheck_fold {mem : memory.Memory UM U P Rows Addr}
    {now : U64} {limits : Usize × Usize} {u uPre uSized uDrained final : UdpState} {live : UdpLiveCfg}
    {owed : List (Ab × Option ColdWildcardOccurrence)} {pre post : List ColdWildcardManyDrop}
    {tracked : List ColdWildcardTracked} {lookups : ColdWildcardLookups}
    (receipt : ColdWildcardResolvingReports mem now limits u uPre uSized uDrained final live owed pre post tracked lookups)
    {original : List ColdWildcardLedgerEntry} {report : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (aligned : ColdWildcardLedgerAlignment original tracked report)
    (wasQueued : ∀ (j : Nat) (t : ColdWildcardTracked), tracked[j]? = some t → t.phase.queuedCheck.isSome = true)
    (pending : List (ColdWildcardTracked × Nat))
    (native : ∀ q ∈ pending, tracked[q.2]? = some q.1 ∧
      q.2 ∉ (coldWildcardSyncRemoved tracked pre post).map (·.index))
    (distinct : (pending.map Prod.snd).Nodup)
    {past : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (prior : ColdWildcardOccurrenceRun past ledger) (settled : ColdWildcardLedgerSizeSettled ledger)
    (preserved : ∀ q ∈ pending, ∀ id, trackerIndex original id = q.2 →
      original[id]? = some ⟨q.1.occ, .queued q.1.pos q.1.phase⟩ →
      ledger[id]? = some ⟨q.1.occ, .queued q.1.pos q.1.phase⟩) :
    ∃ (receipts : List ColdWildcardOccurrenceRecheckReceipt)
        (moves : List ColdWildcardOccurrenceAction) (next : List ColdWildcardLedgerEntry),
      receipts.map (·.picked) = pending ∧
      moves.filterMap ColdWildcardOccurrenceAction.erase = pending.map (fun e => recheckEvent live (pre ++ post) e.1) ∧
      moves.filterMap ColdWildcardOccurrenceAction.terminalId = [] ∧
      ColdWildcardOccurrenceRun (past ++ moves) next ∧ ColdWildcardLedgerSizeSettled next ∧
      (∀ r ∈ receipts, trackerIndex original r.id = r.picked.2 ∧
        original[r.id]? = some ⟨r.picked.1.occ, .queued r.picked.1.pos r.picked.1.phase⟩ ∧
        next[r.id]? = some (recheckedEntry live (pre ++ post) r.picked.1) ∧
        ColdWildcardNativeRecheck mem live u final r.picked.1
          (r.picked.1.pos - coldWildcardGone (pre ++ post) r.picked.1.occ.slot)) ∧
      (∀ id, id ∉ receipts.map (·.id) → next[id]? = ledger[id]?) := by
  induction pending generalizing ledger past with
  | nil =>
      refine ⟨[], [], ledger, rfl, rfl, rfl, ?_, settled, by simp, by simp⟩
      simpa using prior
  | cons first rest ih =>
      obtain ⟨old, survives⟩ := native first List.mem_cons_self
      obtain ⟨id, oldRead, rank⟩ := aligned.id_at_tracker_index old
      have read := preserved first List.mem_cons_self id rank oldRead
      obtain ⟨visible, event, neverTerminal, extended, noSize, updated, untouched⟩ :=
        receipt.occurrence_recheck_item old survives (wasQueued first.2 first.1 old) prior settled read
      have differs : ∀ q ∈ rest, first.2 ≠ q.2 := by
        intro q member equal
        exact (List.nodup_cons.mp distinct).1 (List.mem_map.mpr ⟨q, member, equal.symm⟩)
      obtain ⟨later, shifts, next, ordered, projected, noTerminal, replayed, clean, stays, absence⟩ :=
        ih (fun q member => native q (List.mem_cons_of_mem _ member))
          (List.nodup_cons.mp distinct).2 extended noSize (by
            intro q member other rankOther before
            have neq : id ≠ other := fun eq => differs q member (rank.symm.trans (eq ▸ rankOther))
            exact (untouched other neq).trans (preserved q (List.mem_cons_of_mem _ member) other rankOther before))
      let r : ColdWildcardOccurrenceRecheckReceipt := ⟨first, id⟩
      let action := ColdWildcardOccurrenceAction.move id (some (recheckEvent live (pre ++ post) first.1)) false
      refine ⟨r :: later, action :: shifts, next, by simp [r, ordered], ?_, ?_, ?_, clean, ?_, ?_⟩
      · simp [action, projected, ColdWildcardOccurrenceAction.erase]
      · rw [List.filterMap_cons, noTerminal]
        rfl
      · simpa only [action, recheckEvent, List.append_assoc, List.singleton_append] using replayed
      · intro seen member
        rcases List.mem_cons.mp member with equal | laterMember
        · subst seen
          have notLater : id ∉ later.map (·.id) := by
            intro conflicting
            obtain ⟨other, member, sameId⟩ := List.mem_map.mp conflicting
            have member' : other.picked ∈ rest := by rw [← ordered]; exact List.mem_map_of_mem member
            exact differs other.picked member' (rank.symm.trans (sameId ▸ (stays other member).1))
          exact ⟨rank, oldRead, (absence id notLater).trans updated, visible⟩
        · exact stays seen laterMember
      · intro other notChanged
        have different : id ≠ other := fun same => notChanged (List.mem_cons.mpr (.inl same.symm))
        exact (absence other (fun found => notChanged (List.mem_cons_of_mem _ found))).trans
          (untouched other different)

private theorem sync_recheck_events {tracked : List ColdWildcardTracked} {live : UdpLiveCfg}
    {drops : List ColdWildcardManyDrop} {removed : List Nat}
    (split : ∀ j t, tracked[j]? = some t → (j ∈ removed ↔ t.pos < coldWildcardGone drops t.occ.slot)) :
    coldWildcardRecheckEvents live (coldWildcardGone drops) tracked =
      (tracked.zipIdx.filter fun e => decide (e.2 ∉ removed)).map (fun e => recheckEvent live drops e.1) := by
  unfold coldWildcardRecheckEvents
  conv_lhs => rw [← List.zipIdx_map_fst 0 tracked]
  rw [List.filterMap_map, ← List.filterMap_eq_map, List.filterMap_filter]
  refine List.filterMap_congr fun e member => ?_
  have index := List.mem_zipIdx_iff_getElem?.mp member
  have eq := split e.2 e.1 index
  by_cases gone : e.1.pos < coldWildcardGone drops e.1.occ.slot <;> simp [eq, gone, recheckEvent]

/-- The native retained subsequence is rechecked in input tracker order. This
runs after the exact removal fold, using its original-index keep projection. -/
theorem ColdWildcardResolvingReports.occurrence_rechecks
    {mem : memory.Memory UM U P Rows Addr} {now : U64} {limits : Usize × Usize}
    {u uPre uSized uDrained final : UdpState} {live : UdpLiveCfg}
    {owed : List (Ab × Option ColdWildcardOccurrence)} {pre post : List ColdWildcardManyDrop}
    {tracked : List ColdWildcardTracked} {lookups : ColdWildcardLookups}
    (receipt : ColdWildcardResolvingReports mem now limits u uPre uSized uDrained final live owed pre post tracked lookups)
    {original : List ColdWildcardLedgerEntry} {report : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (aligned : ColdWildcardLedgerAlignment original tracked report)
    (wasQueued : ∀ (j : Nat) (t : ColdWildcardTracked), tracked[j]? = some t → t.phase.queuedCheck.isSome = true)
    {past : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (prior : ColdWildcardOccurrenceRun past ledger) (settled : ColdWildcardLedgerSizeSettled ledger)
    (preserved : ∀ id, (∀ r ∈ coldWildcardSyncRemoved tracked pre post, trackerIndex original id ≠ r.index) →
      ledger[id]? = original[id]?) :
    let removed := (coldWildcardSyncRemoved tracked pre post).map (·.index)
    let retained := tracked.zipIdx.filter fun e => decide (e.2 ∉ removed)
    ∃ (receipts : List ColdWildcardOccurrenceRecheckReceipt)
        (moves : List ColdWildcardOccurrenceAction) (next : List ColdWildcardLedgerEntry),
      receipts.map (·.picked) = retained ∧
      moves.filterMap ColdWildcardOccurrenceAction.erase =
        coldWildcardRecheckEvents live (coldWildcardGone (pre ++ post)) tracked ∧
      moves.filterMap ColdWildcardOccurrenceAction.terminalId = [] ∧
      ColdWildcardOccurrenceRun (past ++ moves) next ∧ ColdWildcardLedgerSizeSettled next ∧
      (∀ r ∈ receipts, trackerIndex original r.id = r.picked.2 ∧
        original[r.id]? = some ⟨r.picked.1.occ, .queued r.picked.1.pos r.picked.1.phase⟩ ∧
        next[r.id]? = some (recheckedEntry live (pre ++ post) r.picked.1) ∧
        ColdWildcardNativeRecheck mem live u final r.picked.1
          (r.picked.1.pos - coldWildcardGone (pre ++ post) r.picked.1.occ.slot)) ∧
      (∀ id, id ∉ receipts.map (·.id) → next[id]? = ledger[id]?) := by
  intro removed retained
  have picked : ∀ q ∈ retained, tracked[q.2]? = some q.1 ∧ q.2 ∉ removed := by
    intro q member
    have accepted := List.mem_filter.mp member
    exact ⟨List.mem_zipIdx_iff_getElem?.mp accepted.1, of_decide_eq_true accepted.2⟩
  have distinct : (retained.map Prod.snd).Nodup :=
    ((List.filter_sublist : retained.Sublist tracked.zipIdx).map Prod.snd).nodup
      (by rw [List.zipIdx_map_snd]; exact List.nodup_range' _)
  obtain ⟨reads, moves, next, inOrder, exactLog, noTerminal, replayed, clean, states, frame⟩ :=
    recheck_fold receipt aligned wasQueued retained picked distinct prior settled (by
      intro q member id rank read
      rw [preserved id]
      · exact read
      · intro r listed eq
        exact (picked q member).2 (List.mem_map.mpr ⟨r, listed, eq.symm.trans rank⟩))
  rw [sync_recheck_events receipt.split]
  exact ⟨reads, moves, next, inOrder, exactLog, noTerminal, replayed, clean, states, frame⟩

#print axioms ColdWildcardResolvingReports.occurrence_rechecks

end StackGlue.Poll
