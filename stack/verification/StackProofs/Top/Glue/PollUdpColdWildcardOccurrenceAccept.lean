import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceHistory
import StackProofs.Top.Glue.PollUdpColdWildcardPublicSequence

open Aeneas Aeneas.Std fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines.Storage

open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

def coldWildcardAcceptActions : Nat → List (ColdWildcardOccurrence × Nat) →
    List ColdWildcardOccurrenceAction
  | _, [] => []
  | next, (occ, pos) :: tail => .accept next occ pos :: coldWildcardAcceptActions (next + 1) tail

def coldWildcardAcceptedEntries (observed : List (ColdWildcardOccurrence × Nat)) :
    List ColdWildcardLedgerEntry :=
  observed.map fun item => ⟨item.1, .queued item.2 .unchecked⟩

theorem coldWildcardAcceptActions.erase (next : Nat) (observed : List (ColdWildcardOccurrence × Nat)) :
    (coldWildcardAcceptActions next observed).filterMap ColdWildcardOccurrenceAction.erase =
      observed.map (fun item => .enqueueUnchecked item.1 item.2) := by
  induction observed generalizing next with
  | nil => rfl
  | cons item rest ih =>
      cases item
      simp [coldWildcardAcceptActions, ColdWildcardOccurrenceAction.erase, ih]

theorem ColdWildcardOccurrenceRun.append_acceptances
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (run : ColdWildcardOccurrenceRun history ledger) (observed : List (ColdWildcardOccurrence × Nat)) :
    ColdWildcardOccurrenceRun (history ++ coldWildcardAcceptActions ledger.length observed)
      (ledger ++ coldWildcardAcceptedEntries observed) := by
  induction observed generalizing ledger history with
  | nil => simpa [coldWildcardAcceptActions, coldWildcardAcceptedEntries] using run
  | cons item rest ih =>
      obtain ⟨occ, pos⟩ := item
      have one := ColdWildcardOccurrenceRun.step run (.accept ledger occ pos)
      simpa only [coldWildcardAcceptActions, coldWildcardAcceptedEntries, List.append_assoc,
        List.singleton_append, List.length_append, List.length_singleton, List.map_cons] using ih one

section ActualAccept

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- Replay the actual finite public sends to their returned socket set. The
ledger's indices start at zero; the old log records the same native queue
positions and retained wildcard relation. -/
theorem public_cold_udp_sends_accept_occurrences
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : UdpSocks} {calls}
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {ordinary : List RetainedUdpEvent} {pulls : List UdpPullHistoryItem}
    (native : PublicColdUdpSendRun udp before calls after)
    (initial : ColdWildcardManyRel (udpMemOf udp) cfg facts n before.udp ordinary pulls [] none []) :
    ∃ observed, PublicColdUdpSendObservations udp before calls after observed ∧
      observed.length = calls.length ∧
      ColdWildcardOccurrenceRun (coldWildcardAcceptActions 0 observed) (coldWildcardAcceptedEntries observed) ∧
      (coldWildcardAcceptActions 0 observed).filterMap ColdWildcardOccurrenceAction.acceptedId =
        List.range calls.length ∧
      ColdWildcardManyRel (udpMemOf udp) cfg facts n after.udp ordinary pulls
        (observed.map fun item => ⟨item.1, item.2, .unchecked⟩) none
        ((coldWildcardAcceptActions 0 observed).filterMap ColdWildcardOccurrenceAction.erase) := by
  obtain ⟨observed, trace, length, relation⟩ := native.follow storage entries initial
  have reached : ColdWildcardOccurrenceRun (coldWildcardAcceptActions 0 observed)
      (coldWildcardAcceptedEntries observed) := by
    simpa only [List.nil_append, List.length_nil] using
      ColdWildcardOccurrenceRun.start.append_acceptances observed
  refine ⟨observed, trace, length, reached, ?_, ?_⟩
  · simpa only [coldWildcardAcceptedEntries, List.length_map, length] using reached.accepted_ids
  · rw [coldWildcardAcceptActions.erase]
    simpa only [List.nil_append] using relation

end ActualAccept

#print axioms coldWildcardAcceptActions.erase
#print axioms ColdWildcardOccurrenceRun.append_acceptances
#print axioms public_cold_udp_sends_accept_occurrences

end StackGlue.Poll
