import StackProofs.Top.Glue.PollUdpColdWildcardOccurrencePrepare

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop StackEffect.StorageSliceVec
open fictionet_interface_datagrams (IpSend)

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The actual writer also accepts the selected wildcard whose queue metadata
stayed unchecked during prepare. Actual prepare gives its fallback, selected
state and UDP length; the writer returns its exact bytes and remaining rows. -/
theorem coldWildcardOccurrence_emit_unchecked_aligned
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {before picked prepared after : UdpState}
    {ordinary : List RetainedUdpEvent} {pulls : List UdpPullHistoryItem}
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    {older newer : List ColdWildcardTracked} {occ : ColdWildcardOccurrence}
    {now : U64} {unit : layer.Header (IpSend U32 Unit)} {grant wire : Slice U8}
    (past : ColdWildcardOccurrenceRun history ledger)
    (aligned : ColdWildcardLedgerAlignment ledger (older ++ ⟨occ, 0, .unchecked⟩ :: newer) none)
    (queued : ColdWildcardManyRel mem cfg facts n prepared ordinary pulls
      (older ++ ⟨occ, 0, .unchecked⟩ :: newer) none
      (history.filterMap ColdWildcardOccurrenceAction.erase))
    (selected : ColdWildcardPrepared mem n before picked prepared now occ unit)
    (fallback : coldWildcardFallbackOk occ.family before.source4 before.source6 = true)
    (size : grant.length = unit.len.val) (native : udpEmit mem prepared now grant = ok (after, wire)) :
    let source := coldWildcardResolvedAddr occ.family before.source4 before.source6
    ∃ (id : Nat) (moves : List ColdWildcardOccurrenceAction) (next : List ColdWildcardLedgerEntry),
      (moves.filterMap ColdWildcardOccurrenceAction.erase = []) ∧
      (let trace := history ++ [.move id (some (.emitReachedSource occ source wire.val)) true] ++ moves
       ColdWildcardOccurrenceRun trace next ∧
       ColdWildcardLedgerAlignment next ((older ++ newer).map (·.behindHead occ.slot)) none ∧
       ColdWildcardManyRel mem cfg facts n after ordinary pulls
         ((older ++ newer).map (·.behindHead occ.slot)) none
         (trace.filterMap ColdWildcardOccurrenceAction.erase)) ∧
      ColdWildcardEmitted mem prepared after occ wire ∧ Udp.own mem prepared source = ok true := by
  intro source
  have frame := selected.select.frame
  unfold UdpPullFrame at frame
  have choice : prepared.chosen = occ.slot := by rw [selected.state]
  have noError : prepared.send_error = none := by
    rw [selected.state, frame]
    exact selected.noError
  have own4 : prepared.source4 = before.source4 := by rw [selected.state, frame]
  have own6 : prepared.source6 = before.source6 := by rw [selected.state, frame]
  have valid : coldWildcardFallbackOk occ.family prepared.source4 prepared.source6 = true := by
    simpa only [own4, own6] using fallback
  obtain ⟨_, emitted, _, reached⟩ :=
    coldWildcardMany_emit_unchecked_of_run storage queued choice noError (size.trans selected.len) selected.small native
  obtain ⟨id, identity, removed⟩ :=
    aligned.remove_selected (next := .sent source wire.val) (newOwed := none) rfl rfl
  let action := ColdWildcardOccurrenceAction.move id (some (.emitReachedSource occ source wire.val)) true
  have advanced : ColdWildcardOccurrenceRun (history ++ [action]) (ledger.set id ⟨occ, .sent source wire.val⟩) := by
    exact .step past (.move identity (.emit .unchecked before.source4 before.source6 wire.val fallback emitted.payload))
  let gone : Usize → Nat := fun i => if i = occ.slot then 1 else 0
  obtain ⟨moves, silent, final⟩ := advanced.reindex gone
  refine ⟨id, moves, _, silent, ⟨final, removed.behind_head occ.slot, ?_⟩, emitted, ?_⟩
  · simpa only [action, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, silent,
      List.append_nil, ColdWildcardOccurrenceAction.erase, own4, own6] using reached
  · obtain ⟨_, _, table⟩ := queued
    simpa only [source, own4, own6] using coldWildcardOccurrence_source_owned table.body.config occ valid

#print axioms coldWildcardOccurrence_emit_unchecked_aligned

end StackGlue.Poll
