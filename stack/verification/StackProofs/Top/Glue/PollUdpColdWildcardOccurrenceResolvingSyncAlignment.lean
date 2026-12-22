import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceResolvingSyncOwed
import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceTrackerIndex

open Aeneas Aeneas.Std fictionet_core fictionet_layer_udp UdpLayerSim UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

private def projectSurvivor (live : UdpLiveCfg) (drops : List ColdWildcardManyDrop)
    (t : ColdWildcardTracked) : Option ColdWildcardTracked :=
  if t.pos < coldWildcardGone drops t.occ.slot then none
  else some (({ t with pos := t.pos - coldWildcardGone drops t.occ.slot } : ColdWildcardTracked).rechecked live.s4 live.s6)

private def syncedQueueEntry (live : UdpLiveCfg) (drops : List ColdWildcardManyDrop)
    (t : ColdWildcardTracked) : ColdWildcardLedgerEntry :=
  ⟨t.occ, .queued (t.pos - coldWildcardGone drops t.occ.slot) (t.rechecked live.s4 live.s6).phase⟩

/-- Reassemble the returned queue projection of the complete removal and
source-recheck replay. The two frames use exact changed IDs so an unrelated
nonqueued ledger entry can never get mistaken for a removed FIFO entry. -/
theorem coldWildcardOccurrence_sync_aligned
    {before removedState after : List ColdWildcardLedgerEntry} {live : UdpLiveCfg}
    {limits : Usize × Usize} {pre post : List ColdWildcardManyDrop} {tracked : List ColdWildcardTracked}
    (old : ColdWildcardLedgerAlignment before tracked none)
    (split : ∀ (index : Nat) (t : ColdWildcardTracked), tracked[index]? = some t →
      (index ∈ (coldWildcardSyncRemoved tracked pre post).map (·.index) ↔
        t.pos < coldWildcardGone (pre ++ post) t.occ.slot))
    (removals : List ColdWildcardOccurrenceSyncReceipt)
    (rechecks : List ColdWildcardOccurrenceRecheckReceipt)
    (removedOrder : removals.map (·.removal) = coldWildcardSyncRemoved tracked pre post)
    (survivorOrder : rechecks.map (·.picked) = tracked.zipIdx.filter
      (fun e => decide (e.2 ∉ (coldWildcardSyncRemoved tracked pre post).map (·.index))))
    (removedReads : ∀ r ∈ removals, coldWildcardTrackerIndex before r.id = r.removal.index ∧
      before[r.id]? = some ⟨r.tracked.occ, .queued r.tracked.pos r.tracked.phase⟩ ∧
      removedState[r.id]? = some ⟨r.tracked.occ, .refused
        (coldWildcardSyncLedgerReason r.removal.drain (udpSlotLimit limits r.tracked.occ.remote)) r.answer⟩)
    (recheckedReads : ∀ r ∈ rechecks, coldWildcardTrackerIndex before r.id = r.picked.2 ∧
      before[r.id]? = some ⟨r.picked.1.occ, .queued r.picked.1.pos r.picked.1.phase⟩ ∧
      after[r.id]? = some (syncedQueueEntry live (pre ++ post) r.picked.1))
    (removalFrame : ∀ id, id ∉ removals.map (·.id) → removedState[id]? = before[id]?)
    (recheckFrame : ∀ id, id ∉ rechecks.map (·.id) → after[id]? = removedState[id]?) :
    ColdWildcardLedgerAlignment after (coldWildcardSynced live (pre ++ post) tracked) none := by
  let removed := (coldWildcardSyncRemoved tracked pre post).map (·.index)
  let oldProjection := fun e : ColdWildcardLedgerEntry => (e.tracked.bind (projectSurvivor live (pre ++ post)),
    (none : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)))
  let newProjection := fun e : ColdWildcardLedgerEntry => (e.tracked, e.owed)
  have frame (id : Nat) (notQueued : ∀ t : ColdWildcardTracked,
      before[id]? ≠ some ⟨t.occ, .queued t.pos t.phase⟩) : after[id]? = before[id]? := by
    rw [recheckFrame, removalFrame]
    · intro listed
      obtain ⟨r, member, eq⟩ := List.mem_map.mp listed
      subst id
      exact notQueued r.tracked (removedReads r member).2.1
    · intro listed
      obtain ⟨r, member, eq⟩ := List.mem_map.mp listed
      subst id
      exact notQueued r.picked.1 (recheckedReads r member).2.1
  have same : after.map newProjection = before.map oldProjection := by
    apply List.ext_getElem?
    intro id
    simp only [List.getElem?_map]
    cases read : before[id]? with
    | none =>
        rw [frame id (fun _ eq => by rw [read] at eq; cases eq), read]
        rfl
    | some entry =>
        have noOwed : entry.owed = none := by
          cases report : entry.owed with
          | none => rfl
          | some mark =>
              have owed := List.mem_filterMap.mpr
                ⟨entry, List.mem_of_getElem? read, report⟩
              rw [old.report] at owed
              simp at owed
        cases entry with
        | mk occ disposition =>
            cases kind : disposition with
            | queued pos phase =>
                let t : ColdWildcardTracked := ⟨occ, pos, phase⟩
                have original : before[id]? = some ⟨t.occ, .queued t.pos t.phase⟩ := by
                  simpa only [kind] using read
                have index := old.tracker_at_id original
                have removedIff := split _ t index
                by_cases gone : t.pos < coldWildcardGone (pre ++ post) t.occ.slot
                · obtain ⟨r, member, rank⟩ : ∃ r ∈ removals, r.removal.index = coldWildcardTrackerIndex before id := by
                    have found := removedIff.mpr gone
                    rw [← removedOrder, List.map_map] at found
                    exact List.mem_map.mp found
                  obtain ⟨oldRank, previous, landed⟩ := removedReads r member
                  have exactId := coldWildcardTrackerIndex_queued_unique previous original (oldRank.trans rank)
                  subst id
                  have untouched : r.id ∉ rechecks.map (·.id) := by
                    intro conflicting
                    obtain ⟨later, listed, equal⟩ := List.mem_map.mp conflicting
                    have survived := List.mem_map_of_mem (f := ColdWildcardOccurrenceRecheckReceipt.picked) listed
                    rw [survivorOrder] at survived
                    have noRemoval := of_decide_eq_true (List.mem_filter.mp survived).2
                    rw [← (recheckedReads later listed).1, equal] at noRemoval
                    exact noRemoval (removedIff.mpr gone)
                  rw [recheckFrame r.id untouched, landed]
                  simp [oldProjection, newProjection, t, ColdWildcardLedgerEntry.tracked,
                    ColdWildcardLedgerEntry.owed, projectSurvivor, gone]
                · have kept : (t, coldWildcardTrackerIndex before id) ∈ rechecks.map (·.picked) := by
                    rw [survivorOrder]
                    exact List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr index,
                      decide_eq_true (fun found => gone (removedIff.mp found))⟩
                  obtain ⟨r, member, indexed⟩ := List.mem_map.mp kept
                  obtain ⟨rShadow, oldRead, landed⟩ := recheckedReads r member
                  rw [indexed] at rShadow oldRead landed
                  obtain rfl : r.id = id := coldWildcardTrackerIndex_queued_unique oldRead original rShadow
                  rw [landed]
                  simp [oldProjection, newProjection, syncedQueueEntry, t, ColdWildcardLedgerEntry.tracked,
                    ColdWildcardLedgerEntry.owed, projectSurvivor, gone, ColdWildcardTracked.rechecked]
            | owes why =>
                simp [kind, ColdWildcardLedgerEntry.owed] at noOwed
            | owesSize _ | sent _ _ | refused _ _ | doesNotFit =>
                rw [frame id (fun _ neq => by simp [read, kind] at neq), read]
                simp [newProjection, oldProjection, kind, ColdWildcardLedgerEntry.tracked, ColdWildcardLedgerEntry.owed]
  constructor
  · have queues := congrArg (List.filterMap Prod.fst) same
    simp only [List.filterMap_map] at queues
    change after.filterMap ColdWildcardLedgerEntry.tracked =
      before.filterMap (fun e => e.tracked.bind (projectSurvivor live (pre ++ post))) at queues
    rw [← List.filterMap_filterMap, old.queue] at queues
    rw [queues]
    unfold coldWildcardSynced coldWildcardAfterDrops
    rw [List.map_filterMap]
    refine List.filterMap_congr fun t _ => ?_
    by_cases gone : t.pos < coldWildcardGone (pre ++ post) t.occ.slot <;> simp [projectSurvivor, gone]
  · have reports := congrArg (List.filterMap Prod.snd) same
    simp only [List.filterMap_map] at reports
    change after.filterMap ColdWildcardLedgerEntry.owed = before.filterMap (fun _ => none) at reports
    rw [reports]
    change before.filterMap (fun _ => none) = []
    simp

#print axioms coldWildcardOccurrence_sync_aligned

end StackGlue.Poll
