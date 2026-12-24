import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceResolvingSyncItem

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The actual original tracker index, actual report, and immutable acceptance
ID for one wildcard removed by a native synchronization drain. -/
structure ColdWildcardOccurrenceSyncReceipt where
  removal : ColdWildcardSyncRemoval
  tracked : ColdWildcardTracked
  id : Nat
  answer : Ab

def ColdWildcardOccurrenceSyncReceipt.events (live : UdpLiveCfg) (r : ColdWildcardOccurrenceSyncReceipt) :
    List ColdWildcardEvent :=
  r.removal.drain.pick
    [.unsentRefusal r.tracked.occ .AddressUnreachable6,
      .drainUnsentRefusal r.tracked.occ .AddressUnreachable6 r.answer]
    [.syncDropUnfit r.tracked.occ r.tracked.pos live]

private def trackerIndex (original : List ColdWildcardLedgerEntry) (id : Nat) : Nat :=
  ((original.take id).filterMap ColdWildcardLedgerEntry.tracked).length

private theorem occurrence_sync_fold {mem : memory.Memory UM U P Rows Addr}
    {now : U64} {limits : Usize × Usize} {u uPre uSized uDrained final : UdpState} {live : UdpLiveCfg}
    {owed : List (Ab × Option ColdWildcardOccurrence)} {pre post : List ColdWildcardManyDrop}
    {tracked : List ColdWildcardTracked} {lookups : ColdWildcardLookups}
    (receipt : ColdWildcardResolvingReports mem now limits u uPre uSized uDrained final live owed pre post tracked lookups)
    {original : List ColdWildcardLedgerEntry} {report : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (aligned : ColdWildcardLedgerAlignment original tracked report)
    (remaining : List ColdWildcardSyncRemoval)
    (actual : ∀ r ∈ remaining, r ∈ coldWildcardSyncRemoved tracked pre post)
    (distinct : (remaining.map (·.index)).Nodup)
    {past : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (prior : ColdWildcardOccurrenceRun past ledger) (noSize : ColdWildcardLedgerSizeSettled ledger)
    (preserved : ∀ r ∈ remaining, ∀ (id : Nat) (t : ColdWildcardTracked), trackerIndex original id = r.index →
      tracked[r.index]? = some t → original[id]? = some ⟨t.occ, .queued t.pos t.phase⟩ →
      ledger[id]? = some ⟨t.occ, .queued t.pos t.phase⟩) :
    ∃ (receipts : List ColdWildcardOccurrenceSyncReceipt)
        (moves : List ColdWildcardOccurrenceAction) (next : List ColdWildcardLedgerEntry),
      receipts.map (·.removal) = remaining ∧
      receipts.map (fun r => (r.answer, r.tracked.occ)) = coldWildcardRemovedReports tracked remaining ∧
      moves.filterMap ColdWildcardOccurrenceAction.erase = receipts.flatMap (·.events live) ∧
      moves.filterMap ColdWildcardOccurrenceAction.terminalId = receipts.map (·.id) ∧
      ColdWildcardOccurrenceRun (past ++ moves) next ∧ ColdWildcardLedgerSizeSettled next ∧
      (∀ r ∈ receipts, trackerIndex original r.id = r.removal.index ∧
        original[r.id]? = some ⟨r.tracked.occ, .queued r.tracked.pos r.tracked.phase⟩ ∧
        tracked[r.removal.index]? = some r.tracked ∧ r.answer = r.removal.drain.answer r.tracked.occ.slot ∧
        next[r.id]? = some ⟨r.tracked.occ, .refused
          (coldWildcardSyncLedgerReason r.removal.drain (udpSlotLimit limits r.tracked.occ.remote)) r.answer⟩) ∧
      (∀ id, (∀ r ∈ remaining, trackerIndex original id ≠ r.index) → next[id]? = ledger[id]?) ∧
      (∀ id, id ∉ receipts.map (·.id) → next[id]? = ledger[id]?) := by
  induction remaining generalizing past ledger with
  | nil =>
      refine ⟨[], [], ledger, rfl, rfl, rfl, rfl, ?_, noSize, by simp, by simp, by simp⟩
      simpa using prior
  | cons first rest ih =>
      have listed := actual first List.mem_cons_self
      obtain ⟨t, d, _, _, _, _, _, here, _, _, _, _, _, _, _, _, _, _⟩ := receipt.removed first listed
      obtain ⟨id, originalRead, rank⟩ := aligned.id_at_tracker_index here
      have atId := preserved first List.mem_cons_self id t rank here originalRead
      obtain ⟨drop, moves, _, _, _, answer, _, _, _, events, terminal, recorded, clear⟩ :=
        receipt.occurrence_item listed here prior noSize atId
      let updated := ledger.set id ⟨t.occ, .refused
        (coldWildcardSyncLedgerReason first.drain (udpSlotLimit limits t.occ.remote)) drop.report⟩
      have tailDiff : ∀ r ∈ rest, first.index ≠ r.index := by
        intro r member equal
        have nonmember := (List.nodup_cons.mp distinct).1
        exact nonmember (List.mem_map.mpr ⟨r, member, equal.symm⟩)
      have still : ∀ r ∈ rest, ∀ (other : Nat) (picked : ColdWildcardTracked), trackerIndex original other = r.index →
          tracked[r.index]? = some picked → original[other]? = some ⟨picked.occ, .queued picked.pos picked.phase⟩ →
          updated[other]? = some ⟨picked.occ, .queued picked.pos picked.phase⟩ := by
        intro r member other picked rankOther readOld packet
        have unequal : id ≠ other := fun same => tailDiff r member (rank.symm.trans (same ▸ rankOther))
        rw [List.getElem?_set_ne unequal]
        exact preserved r (List.mem_cons_of_mem _ member) other picked rankOther readOld packet
      obtain ⟨laterReceipts, shifts, next, inOrder, reported, projected, terminals, extended, noTransient, proof, untouched, exactFrame⟩ :=
        ih (fun r member => actual r (List.mem_cons_of_mem _ member))
          (List.nodup_cons.mp distinct).2 recorded clear still
      let r : ColdWildcardOccurrenceSyncReceipt := ⟨first, t, id, drop.report⟩
      refine ⟨r :: laterReceipts, moves ++ shifts, next, ?_, ?_, ?_, ?_, ?_, noTransient, ?_, ?_, ?_⟩
      · simp [r, inOrder]
      · simp [r, coldWildcardRemovedReports, here, answer, reported]
      · simp [r, ColdWildcardOccurrenceSyncReceipt.events, List.filterMap_append, events, projected]
      · simp [r, List.filterMap_append, terminal, terminals]
      · simpa only [List.append_assoc] using extended
      · intro target found
        rcases List.mem_cons.mp found with same | member
        · subst target
          have keeps := untouched id (fun other member => by
            change ((original.take id).filterMap ColdWildcardLedgerEntry.tracked).length ≠ other.index
            rw [rank]
            exact tailDiff other member)
          exact ⟨rank, originalRead, here, answer, keeps.trans (List.getElem?_set_self (List.getElem?_eq_some_iff.mp atId).1)⟩
        · exact proof target member
      · intro other never
        have preserved := untouched other (fun r member => never r (List.mem_cons_of_mem _ member))
        have unequal : id ≠ other := fun same => never first List.mem_cons_self (same ▸ rank)
        exact preserved.trans (List.getElem?_set_ne unequal)
      · intro other absent
        have unequal : id ≠ other := fun same => absent (List.mem_cons.mpr (.inl same.symm))
        exact (exactFrame other (fun listed => absent (List.mem_cons_of_mem _ listed))).trans
          (List.getElem?_set_ne unequal)

/-- Native removal replay with an exact frame by changed ledger identifier.
This remembers untracked entries even when their projected prefix rank happens
to equal the native tracker rank of a removed entry. -/
theorem ColdWildcardResolvingReports.occurrence_removals_with_frame
    {mem : memory.Memory UM U P Rows Addr}
    {now : U64} {limits : Usize × Usize} {u uPre uSized uDrained final : UdpState} {live : UdpLiveCfg}
    {owed : List (Ab × Option ColdWildcardOccurrence)} {pre post : List ColdWildcardManyDrop}
    {tracked : List ColdWildcardTracked} {lookups : ColdWildcardLookups}
    (receipt : ColdWildcardResolvingReports mem now limits u uPre uSized uDrained final live owed pre post tracked lookups)
    {past : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    {report : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (prior : ColdWildcardOccurrenceRun past ledger) (noSize : ColdWildcardLedgerSizeSettled ledger)
    (aligned : ColdWildcardLedgerAlignment ledger tracked report) :
    let removed := coldWildcardSyncRemoved tracked pre post
    ∃ (receipts : List ColdWildcardOccurrenceSyncReceipt)
        (moves : List ColdWildcardOccurrenceAction) (next : List ColdWildcardLedgerEntry),
      receipts.map (·.removal) = removed ∧
      receipts.map (fun r => (r.answer, r.tracked.occ)) = coldWildcardRemovedReports tracked removed ∧
      moves.filterMap ColdWildcardOccurrenceAction.erase = receipts.flatMap (·.events live) ∧
      moves.filterMap ColdWildcardOccurrenceAction.terminalId = receipts.map (·.id) ∧
      ColdWildcardOccurrenceRun (past ++ moves) next ∧ ColdWildcardLedgerSizeSettled next ∧
      (∀ r ∈ receipts, trackerIndex ledger r.id = r.removal.index ∧
        ledger[r.id]? = some ⟨r.tracked.occ, .queued r.tracked.pos r.tracked.phase⟩ ∧
        tracked[r.removal.index]? = some r.tracked ∧ r.answer = r.removal.drain.answer r.tracked.occ.slot ∧
        next[r.id]? = some ⟨r.tracked.occ, .refused
          (coldWildcardSyncLedgerReason r.removal.drain (udpSlotLimit limits r.tracked.occ.remote)) r.answer⟩) ∧
      (∀ id, (∀ r ∈ removed, trackerIndex ledger id ≠ r.index) → next[id]? = ledger[id]?) ∧
      (∀ id, id ∉ receipts.map (·.id) → next[id]? = ledger[id]?) :=
  occurrence_sync_fold receipt aligned _ (fun _ h => h) receipt.once prior noSize (fun _ _ _ _ _ _ read => read)

/-- Follow the chronological distinct removal indices (`coldWildcardSyncRemoved`). A queue
position is read from the original ledger, not from a payload match or a
reindexed tracker after a prior removal. Unremoved ledger entries stay at
their identifiers so the following source recheck can find them. -/
theorem ColdWildcardResolvingReports.occurrence_removals
    {mem : memory.Memory UM U P Rows Addr}
    {now : U64} {limits : Usize × Usize} {u uPre uSized uDrained final : UdpState} {live : UdpLiveCfg}
    {owed : List (Ab × Option ColdWildcardOccurrence)} {pre post : List ColdWildcardManyDrop}
    {tracked : List ColdWildcardTracked} {lookups : ColdWildcardLookups}
    (receipt : ColdWildcardResolvingReports mem now limits u uPre uSized uDrained final live owed pre post tracked lookups)
    {past : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    {report : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (prior : ColdWildcardOccurrenceRun past ledger) (noSize : ColdWildcardLedgerSizeSettled ledger)
    (aligned : ColdWildcardLedgerAlignment ledger tracked report) :
    let removed := coldWildcardSyncRemoved tracked pre post
    ∃ (receipts : List ColdWildcardOccurrenceSyncReceipt)
        (moves : List ColdWildcardOccurrenceAction) (next : List ColdWildcardLedgerEntry),
      receipts.map (·.removal) = removed ∧
      receipts.map (fun r => (r.answer, r.tracked.occ)) = coldWildcardRemovedReports tracked removed ∧
      moves.filterMap ColdWildcardOccurrenceAction.erase = receipts.flatMap (·.events live) ∧
      moves.filterMap ColdWildcardOccurrenceAction.terminalId = receipts.map (·.id) ∧
      ColdWildcardOccurrenceRun (past ++ moves) next ∧ ColdWildcardLedgerSizeSettled next ∧
      (∀ r ∈ receipts, trackerIndex ledger r.id = r.removal.index ∧
        ledger[r.id]? = some ⟨r.tracked.occ, .queued r.tracked.pos r.tracked.phase⟩ ∧
        next[r.id]? = some ⟨r.tracked.occ, .refused
          (coldWildcardSyncLedgerReason r.removal.drain (udpSlotLimit limits r.tracked.occ.remote)) r.answer⟩) ∧
      (∀ id, (∀ r ∈ removed, trackerIndex ledger id ≠ r.index) → next[id]? = ledger[id]?) := by
  obtain ⟨receipts, moves, next, order, answers, events, terminals, replay, settled, states, oldFrame, _⟩ :=
    receipt.occurrence_removals_with_frame prior noSize aligned
  exact ⟨receipts, moves, next, order, answers, events, terminals, replay, settled, fun r listed => by
    obtain ⟨rank, originalRead, _, _, after⟩ := states r listed
    exact ⟨rank, originalRead, after⟩, oldFrame⟩

#print axioms ColdWildcardResolvingReports.occurrence_removals
#print axioms ColdWildcardResolvingReports.occurrence_removals_with_frame

end StackGlue.Poll
