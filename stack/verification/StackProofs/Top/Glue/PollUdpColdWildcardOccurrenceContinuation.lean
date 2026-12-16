import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceNative
import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceReindex

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop StackEffect.StorageSliceVec
open fictionet_interface_datagrams (SendRefusal)

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The actual selected prepared emission completes exactly one acceptance.
Every other queued identity now matches its returned physical FIFO index. -/
theorem coldWildcardOccurrence_emit_prepared_aligned
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {before after : UdpState}
    {ordinary : List RetainedUdpEvent} {pulls : List UdpPullHistoryItem}
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    {older newer : List ColdWildcardTracked} {occ : ColdWildcardOccurrence} {source : addresses.Address}
    {now : U64} {grant wire : Slice U8}
    (past : ColdWildcardOccurrenceRun history ledger)
    (aligned : ColdWildcardLedgerAlignment ledger (older ++ ⟨occ, 0, .prepared source⟩ :: newer) none)
    (queued : ColdWildcardManyRel mem cfg facts n before ordinary pulls
      (older ++ ⟨occ, 0, .prepared source⟩ :: newer) none
      (history.filterMap ColdWildcardOccurrenceAction.erase))
    (size : grant.length = 8 + occ.payload.length) (small : 8 + occ.payload.length ≤ Udp.maxLength)
    (native : udpEmit mem before now grant = ok (after, wire)) :
    ∃ (id : Nat) (moves : List ColdWildcardOccurrenceAction) (next : List ColdWildcardLedgerEntry),
      (moves.filterMap ColdWildcardOccurrenceAction.erase = []) ∧
      (let trace := history ++ [.move id (some (.emitReachedSource occ source wire.val)) true] ++ moves
       ColdWildcardOccurrenceRun trace next ∧
       ColdWildcardLedgerAlignment next ((older ++ newer).map (·.behindHead occ.slot)) none ∧
       ColdWildcardManyRel mem cfg facts n after ordinary pulls
         ((older ++ newer).map (·.behindHead occ.slot)) none
         (trace.filterMap ColdWildcardOccurrenceAction.erase)) ∧
      ColdWildcardEmitted mem before after occ wire ∧ Udp.own mem before source = ok true := by
  obtain ⟨id, identity, removed⟩ :=
    aligned.remove_selected (next := .sent source wire.val) (newOwed := none) rfl rfl
  obtain ⟨emitted, reached, next⟩ :=
    coldWildcardOccurrence_emit_prepared_of_run storage past identity queued size small native
  let gone : Usize → Nat := fun i => if i = occ.slot then 1 else 0
  obtain ⟨moves, silent, finalRun⟩ := reached.reindex gone
  refine ⟨id, moves, _, silent, ⟨finalRun, removed.behind_head occ.slot, ?_⟩, emitted, coldWildcardOccurrence_preparedSource_owned queued⟩
  simp only [List.filterMap_append, silent, List.append_nil]
  simpa only [List.filterMap_append] using next

/-- Native selected unsent removes the queue head but keeps its identity in
the actual owed report slot. All surviving identifiers follow their rows. -/
theorem coldWildcardOccurrence_owe_prepared_aligned
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {before after : UdpState}
    {ordinary : List RetainedUdpEvent} {pulls : List UdpPullHistoryItem}
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    {older newer : List ColdWildcardTracked} {occ : ColdWildcardOccurrence} {source : addresses.Address}
    {now : U64} {reason : SendRefusal}
    (past : ColdWildcardOccurrenceRun history ledger)
    (aligned : ColdWildcardLedgerAlignment ledger (older ++ ⟨occ, 0, .prepared source⟩ :: newer) none)
    (queued : ColdWildcardManyRel mem cfg facts n before ordinary pulls
      (older ++ ⟨occ, 0, .prepared source⟩ :: newer) none
      (history.filterMap ColdWildcardOccurrenceAction.erase))
    (native : udpUnsent mem before now reason = ok after) :
    ∃ (id : Nat) (moves : List ColdWildcardOccurrenceAction) (next : List ColdWildcardLedgerEntry),
      (moves.filterMap ColdWildcardOccurrenceAction.erase = []) ∧
      (let trace := history ++ [.move id (some (.unsentRefusal occ reason)) false] ++ moves
       ColdWildcardOccurrenceRun trace next ∧
       ColdWildcardLedgerAlignment next ((older ++ newer).map (·.behindHead occ.slot)) (some (occ, reason)) ∧
       ColdWildcardManyRel mem cfg facts n after ordinary pulls
         ((older ++ newer).map (·.behindHead occ.slot)) (some (occ, reason))
         (trace.filterMap ColdWildcardOccurrenceAction.erase)) := by
  obtain ⟨id, identity, removed⟩ :=
    aligned.remove_selected (next := .owes reason) (newOwed := some (occ, reason)) rfl rfl
  obtain ⟨reached, next⟩ :=
    coldWildcardOccurrence_owe_prepared_of_run storage past identity queued native
  let gone : Usize → Nat := fun i => if i = occ.slot then 1 else 0
  obtain ⟨moves, silent, finalRun⟩ := reached.reindex gone
  refine ⟨id, moves, _, silent, finalRun, removed.behind_head occ.slot, ?_⟩
  simp only [List.filterMap_append, silent, List.append_nil]
  simpa only [List.filterMap_append] using next

#print axioms coldWildcardOccurrence_emit_prepared_aligned
#print axioms coldWildcardOccurrence_owe_prepared_aligned

end StackGlue.Poll
