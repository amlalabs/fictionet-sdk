import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceReadback
import StackProofs.Top.Glue.PollUdpColdWildcardResolvingSyncReportReceiptState

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The native reason behind this actual synchronized wildcard report. First
sends a failed IPv6 token's refusal, second reads the actual size refusal slot. -/
def coldWildcardSyncLedgerReason (kind : ColdWildcardSyncDrain) (limit : U32) :
    fictionet_interface_datagrams.SendRefusal :=
  kind.pick .AddressUnreachable6 (.TooLarge limit)

private theorem record_failed_pair {history : List ColdWildcardOccurrenceAction}
    {ledger : List ColdWildcardLedgerEntry} {occ : ColdWildcardOccurrence} {phase : ColdWildcardPhase}
    {id pos : Nat} (past : ColdWildcardOccurrenceRun history ledger)
    (settled : ColdWildcardLedgerSizeSettled ledger)
    (read : ledger[id]? = some ⟨occ, .queued pos phase⟩) :
    let report : Ab := .IpResult (some occ.slot) (.Refused .AddressUnreachable6)
    let before := ColdWildcardOccurrenceAction.move id (some (.unsentRefusal occ .AddressUnreachable6)) false
    let after := ColdWildcardOccurrenceAction.move id (some (.drainUnsentRefusal occ .AddressUnreachable6 report)) true
    let next := ledger.set id ⟨occ, .refused .AddressUnreachable6 report⟩
    ColdWildcardOccurrenceRun (history ++ [before, after]) next ∧ ColdWildcardLedgerSizeSettled next := by
  intro report before after next
  let intermediate := ledger.set id ⟨occ, .owes .AddressUnreachable6⟩
  have opening : ColdWildcardOccurrenceStep ledger before intermediate :=
    .move read (.owed pos phase .AddressUnreachable6)
  have owed : intermediate[id]? = some ⟨occ, .owes .AddressUnreachable6⟩ :=
    List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1
  have reportStep : ColdWildcardOccurrenceStep intermediate after next := by
    change ColdWildcardOccurrenceStep intermediate after (ledger.set id ⟨occ, .refused .AddressUnreachable6 report⟩)
    rw [← List.set_set (⟨occ, .owes .AddressUnreachable6⟩ : ColdWildcardLedgerEntry)]
    exact .move owed (.report .AddressUnreachable6)
  refine ⟨by simpa only [List.append_assoc, List.singleton_append] using
    ColdWildcardOccurrenceRun.step (.step past opening) reportStep, ?_⟩
  exact reportStep.preserve_size_settled (opening.preserve_size_settled settled (by intro; simp [before,
    ColdWildcardOccurrenceAction.erase])) (by intro; simp [after, ColdWildcardOccurrenceAction.erase])

/-- Apply one indexed removal from the real native resolving sync receipt to
an occurrence ledger entry whose original FIFO position is known. The caller
may have already processed other distinct removals in the same drain. -/
theorem ColdWildcardResolvingReports.occurrence_item
    {mem : memory.Memory UM U P Rows Addr} {now : U64} {limits : Usize × Usize}
    {u uPre uSized uDrained final : UdpState} {live : UdpLiveCfg}
    {owed : List (Ab × Option ColdWildcardOccurrence)} {pre post : List ColdWildcardManyDrop}
    {tracked : List ColdWildcardTracked} {lookups : ColdWildcardLookups}
    (receipt : ColdWildcardResolvingReports mem now limits u uPre uSized uDrained final live owed pre post tracked lookups)
    {removal : ColdWildcardSyncRemoval} (listed : removal ∈ coldWildcardSyncRemoved tracked pre post)
    {picked : ColdWildcardTracked} (nativeIndex : tracked[removal.index]? = some picked)
    {past : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry} {id : Nat}
    (prior : ColdWildcardOccurrenceRun past ledger) (noSize : ColdWildcardLedgerSizeSettled ledger)
    (read : ledger[id]? = some ⟨picked.occ, .queued picked.pos picked.phase⟩) :
    ∃ (drop : ColdWildcardManyDrop) (moves : List ColdWildcardOccurrenceAction),
      (removal.drain.pick pre post)[removal.rank]? = some drop ∧ drop.slot = picked.occ.slot ∧
      drop.occ = some picked.occ ∧ drop.report = removal.drain.answer picked.occ.slot ∧
      UdpReportPulled mem now (removal.drain.pick u uSized) (removal.drain.pick uPre uDrained)
        ((removal.drain.pick (owed ++ coldWildcardDropReports pre) (coldWildcardDropReports post)).map Prod.fst)
        (removal.drain.pick owed.length 0 + removal.rank) drop.report ∧
      (removal.drain = .first → ∃ hop, picked.pos = 0 ∧ lookups picked.occ.slot = .failed hop) ∧
      (removal.drain = .second → ColdWildcardSizeRefused mem now limits (some uPre) uSized uPre.rows
        (coldWildcardAfterDrops (coldWildcardGone pre) tracked) post removal.rank removal.rank drop picked.occ) ∧
      moves.filterMap ColdWildcardOccurrenceAction.erase = removal.drain.pick
        [.unsentRefusal picked.occ .AddressUnreachable6, .drainUnsentRefusal picked.occ .AddressUnreachable6 drop.report]
        [.syncDropUnfit picked.occ picked.pos live] ∧
      moves.filterMap ColdWildcardOccurrenceAction.terminalId = [id] ∧
      (let reason := coldWildcardSyncLedgerReason removal.drain (udpSlotLimit limits picked.occ.remote)
       let next := ledger.set id ⟨picked.occ, .refused reason drop.report⟩
       ColdWildcardOccurrenceRun (past ++ moves) next ∧ ColdWildcardLedgerSizeSettled next) := by
  obtain ⟨t, drop, _, _, _, _, _, there, at_, slot, occ, report, _, _, _, _, _, pulled⟩ := receipt.removed removal listed
  obtain rfl := Option.some.inj (nativeIndex.symm.trans there)
  let moves : List ColdWildcardOccurrenceAction := removal.drain.pick
    [.move id (some (.unsentRefusal picked.occ .AddressUnreachable6)) false,
      .move id (some (.drainUnsentRefusal picked.occ .AddressUnreachable6
        (.IpResult (some picked.occ.slot) (.Refused .AddressUnreachable6)))) true]
    [.move id (some (.syncDropUnfit picked.occ picked.pos live)) false, .move id none true]
  refine ⟨drop, moves, at_, slot, occ, report, pulled.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro first
    obtain ⟨other, hop, readOther, head, failed⟩ := receipt.removedFailed removal listed first
    obtain rfl := Option.some.inj (nativeIndex.symm.trans readOther)
    exact ⟨hop, head, failed⟩
  · intro second
    obtain ⟨other, d, readOther, readDrop, actual⟩ := receipt.removedUnfit removal listed second
    obtain rfl := Option.some.inj (nativeIndex.symm.trans readOther)
    have eq := at_
    rw [second] at eq
    obtain rfl := Option.some.inj (eq.symm.trans readDrop)
    exact actual
  · rw [report]
    cases drain : removal.drain <;> simp only [moves, drain, ColdWildcardSyncDrain.pick,
      ColdWildcardSyncDrain.answer, List.filterMap_cons, List.filterMap_nil, ColdWildcardOccurrenceAction.erase]
  · cases drain : removal.drain <;> simp only [moves, drain, ColdWildcardSyncDrain.pick,
      List.filterMap_cons, List.filterMap_nil, ColdWildcardOccurrenceAction.terminalId]
  · rw [report]
    cases drain : removal.drain with
    | first =>
        simpa only [moves, drain, ColdWildcardSyncDrain.pick, ColdWildcardSyncDrain.answer, coldWildcardSyncLedgerReason]
          using record_failed_pair prior noSize read
    | second =>
        simpa only [moves, drain, ColdWildcardSyncDrain.pick, ColdWildcardSyncDrain.answer, coldWildcardSyncLedgerReason]
          using prior.size_refusal_pair noSize read live (udpSlotLimit limits picked.occ.remote)

#print axioms ColdWildcardResolvingReports.occurrence_item

end StackGlue.Poll
