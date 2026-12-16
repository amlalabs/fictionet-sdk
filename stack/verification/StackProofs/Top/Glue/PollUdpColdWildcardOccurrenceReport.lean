import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceContinuation

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop StackEffect.StorageSliceVec
open fictionet_interface_datagrams (SendRefusal)

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

/-- Deliver the report of an identified wildcard and preserve the ledger on
both native refill exits. A failed ordinary lookup can move later wildcard
positions and create a new ordinary owed report. -/
theorem coldWildcardOccurrence_report_aligned
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {before after : UdpState}
    {ordinary : List RetainedUdpEvent} {pulls : List UdpPullHistoryItem}
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    {tracked : List ColdWildcardTracked} {occ : ColdWildcardOccurrence}
    {now : U64} {reason : SendRefusal} {answer : layer.Pulled Ab}
    (past : ColdWildcardOccurrenceRun history ledger)
    (aligned : ColdWildcardLedgerAlignment ledger tracked (some (occ, reason)))
    (queued : ColdWildcardManyRel mem cfg facts n before ordinary pulls tracked (some (occ, reason))
      (history.filterMap ColdWildcardOccurrenceAction.erase))
    (native : (UdpTakes mem).pull before now = ok (answer, after)) :
    let report : Ab := .IpResult (some occ.slot) (.Refused reason)
    answer = .Up report ∧
    ∃ (id : Nat) (moves : List ColdWildcardOccurrenceAction) (next : List ColdWildcardLedgerEntry)
        (surviving : List ColdWildcardTracked) (ordinary' : List RetainedUdpEvent),
      (moves.filterMap ColdWildcardOccurrenceAction.erase = []) ∧
      (let trace := history ++ [.move id (some (.drainUnsentRefusal occ reason report)) true] ++ moves
       ColdWildcardOccurrenceRun trace next ∧
       ColdWildcardLedgerAlignment next surviving none ∧
       ColdWildcardManyRel mem cfg facts n after ordinary' pulls surviving none
         (trace.filterMap ColdWildcardOccurrenceAction.erase)) := by
  obtain ⟨id, identity, removed⟩ := aligned.deliver_report
  obtain ⟨reported, advanced⟩ := coldWildcardOccurrence_report_of_run storage past identity queued native
  have owed : before.send_error = some reason := by
    obtain ⟨_, _, table⟩ := queued
    exact table.body.report.1
  obtain ⟨_, _, _, q, tagged, ord, h, mid, wc, _, taken, refill⟩ :=
    coldWildcardMany_pull_send_error_of_run storage queued owed native
  refine ⟨reported, ?_⟩
  cases taken
  cases refill with
  | empty _ _ state =>
      refine ⟨id, [], ledger.set id ⟨occ, .refused reason (.IpResult (some occ.slot) (.Refused reason))⟩,
        tracked, ordinary, rfl, ?_⟩
      simp only [List.append_nil, List.filterMap_append]
      exact ⟨advanced, removed, _, _, state⟩
  | lookupFailed drop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ state =>
      let gone : Usize → Nat := fun i => if i = drop.slot then 1 else 0
      obtain ⟨moves, silent, finalRun⟩ := advanced.reindex gone
      refine ⟨id, moves, _, tracked.map (·.behindHead drop.slot), ordinary ++ [coldWildcardRefillEvent],
        silent, finalRun, removed.behind_head drop.slot, ?_⟩
      simp only [List.filterMap_append, silent, List.append_nil]
      exact ⟨_, _, state⟩

#print axioms coldWildcardOccurrence_report_aligned

end StackGlue.Poll
