import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceResolvingSyncRechecks

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop Machines.Storage
open fictionet_interface_datagrams (SendRefusal)

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The exact wildcard report read first by the native sync, if one was
owed. The stable ID was allocated by the earlier acceptance. -/
structure ColdWildcardOccurrenceSyncOwed where
  id : Nat
  occ : ColdWildcardOccurrence
  why : SendRefusal

def ColdWildcardOccurrenceSyncOwed.answer (r : ColdWildcardOccurrenceSyncOwed) : Ab :=
  .IpResult (some r.occ.slot) (.Refused r.why)

/-- Deliver the actual entry-owed wildcard through the native first pull.
Ordinary entry-owed reports have no wildcard transition. The FIFO projection
stays identical because the reported wildcard has already left its queue. -/
theorem ColdWildcardResolvingReports.occurrence_owed_first
    {mem : memory.Memory UM U P Rows Addr} {now : U64} {limits : Usize × Usize}
    {u uPre uSized uDrained final : UdpState} {live : UdpLiveCfg}
    {pre post : List ColdWildcardManyDrop} {tracked : List ColdWildcardTracked} {lookups : ColdWildcardLookups}
    {ordinary : List StackBoundary.SendRefusal} {n : Usize}
    {refusal : Option (ColdWildcardOccurrence × SendRefusal)}
    (receipt : ColdWildcardResolvingReports mem now limits u uPre uSized uDrained final live
      (coldWildcardOwed u refusal) pre post tracked lookups)
    (matchOwed : ColdWildcardManyReport mem u ordinary n refusal)
    {past : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (prior : ColdWildcardOccurrenceRun past ledger) (settled : ColdWildcardLedgerSizeSettled ledger)
    (aligned : ColdWildcardLedgerAlignment ledger tracked refusal) :
    ∃ (answer : Option ColdWildcardOccurrenceSyncOwed)
        (moves : List ColdWildcardOccurrenceAction) (next : List ColdWildcardLedgerEntry),
      answer.toList.map (fun r => (r.answer, r.occ)) = coldWildcardOwnReports (coldWildcardOwed u refusal) ∧
      moves.filterMap ColdWildcardOccurrenceAction.erase = coldWildcardOwedEvents u refusal ∧
      moves.filterMap ColdWildcardOccurrenceAction.terminalId = answer.toList.map (·.id) ∧
      ColdWildcardOccurrenceRun (past ++ moves) next ∧ ColdWildcardLedgerAlignment next tracked none ∧
      ColdWildcardLedgerSizeSettled next ∧
      (∀ r ∈ answer, ledger[r.id]? = some ⟨r.occ, .owes r.why⟩ ∧
        next[r.id]? = some ⟨r.occ, .refused r.why r.answer⟩ ∧
        UdpReportPulled mem now u uPre
          ((coldWildcardOwed u refusal ++ coldWildcardDropReports pre).map Prod.fst) 0 r.answer) ∧
      (∀ id, id ∉ answer.toList.map (·.id) → next[id]? = ledger[id]?) := by
  cases refusal with
  | none =>
      refine ⟨none, [], ledger, ?_, rfl, rfl, by simpa using prior, aligned, settled, by simp, by simp⟩
      cases h : u.send_error <;> simp [coldWildcardOwed, coldWildcardOwnReports, h]
  | some pair =>
      obtain ⟨occ, why⟩ := pair
      obtain ⟨haveError, slot, _, _, _⟩ := matchOwed
      let actual : Ab := .IpResult (some occ.slot) (.Refused why)
      let native : Ab × Option ColdWildcardOccurrence :=
        ((if u.send_error_at = UNFIT then .Sent (.Refused .DoesNotFit) else actual), some occ)
      have nativeRead : coldWildcardOwed u (some (occ, why)) = [native] := by
        simp [coldWildcardOwed, haveError, native, actual, slot]
      have inList : native ∈ coldWildcardOwed u (some (occ, why)) := by simp [nativeRead]
      obtain ⟨_, ⟨_, _, addressSlot, _⟩, pulled⟩ := receipt.owedFirst native inList
      have exactNative : native = (actual, some occ) := by simp [native, addressSlot]
      obtain ⟨id, read, aligned'⟩ := aligned.deliver_report
      let r : ColdWildcardOccurrenceSyncOwed := ⟨id, occ, why⟩
      let action := ColdWildcardOccurrenceAction.move id (some (.drainUnsentRefusal occ why actual)) true
      let next := ledger.set id ⟨occ, .refused why actual⟩
      have step : ColdWildcardOccurrenceStep ledger action next := .move read (.report why)
      refine ⟨some r, [action], next, ?_, ?_, rfl, .step prior step, aligned', ?_, ?_, ?_⟩
      · simp [r, ColdWildcardOccurrenceSyncOwed.answer, actual, nativeRead, exactNative, coldWildcardOwnReports]
      · simp [action, ColdWildcardOccurrenceAction.erase, coldWildcardOwedEvents, nativeRead, exactNative]
      · exact step.preserve_size_settled settled (by intro; simp [action, ColdWildcardOccurrenceAction.erase])
      · intro found member
        obtain rfl : r = found := by simpa using member
        rw [exactNative] at pulled
        exact ⟨read, List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1, pulled⟩
      · intro other stays
        apply List.getElem?_set_ne
        simpa [r, ne_comm] using stays

#print axioms ColdWildcardResolvingReports.occurrence_owed_first

end StackGlue.Poll
