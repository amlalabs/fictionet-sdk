import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceAlignment
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationReaches

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpQueue Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- Extend an active resolving occurrence ledger by one accepted native
unchecked wildcard. The new ID is the previous acceptance count; the actual
queue append identifies its original payload/ports and physical index. -/
theorem coldWildcardOccurrence_application_send_unchecked
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (storage : UdpStorageLaws (udpMemOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {history : ColdWildcardResolvingHistory}
    {before : Socks} {after : UdpSocks} {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P}
    {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {past : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (initial : history.At udp cfg facts n before)
    (replayed : ColdWildcardOccurrenceRun past ledger)
    (aligned : ColdWildcardLedgerAlignment ledger history.base.tracked history.base.refusal)
    (eventEq : history.base.events.wildcards = past.filterMap ColdWildcardOccurrenceAction.erase)
    (rowOf : sockets.udp.UdpSockets.row_of udp before.udp handle = ok (.Ok slot))
    (rowAt : (udpRowsOf udp).row before.udp.udp.rows slot = ok (some row))
    (everyAddress : row.address = none) (noSource : UdpNamesEvery row to_)
    (unchecked : (∀ o, to_.remote.address = .V4 o → row.checked4 = .Unchecked) ∧
      (∀ o, to_.remote.address = .V6 o → row.checked6 = .Unchecked))
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (native : sockets.udp_calls.UdpSockets.send_slice udp before.udp st handle data to_ = ok (.Ok (), after)) :
    ∃ entry occ tx es met at' waited met', ∃ pay pay' : Slice U8,
      ColdWildcardSendReadback udp before.udp after handle data to_ slot row entry occ tx ∧
      View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay ∧
      ColdWildcardQueueAppend (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst occ (Slice.len data) es pay tx at' waited met' pay' ∧
      (let next := ledger ++ [(⟨occ, .queued es.length .unchecked⟩ : ColdWildcardLedgerEntry)]
       let trace := past ++ [.accept ledger.length occ es.length]
       let out := history.next ⟨[], [], [.enqueueUnchecked occ es.length]⟩
         (history.base.tracked ++ [⟨occ, es.length, .unchecked⟩]) history.base.refusal history.lookups []
       ColdWildcardOccurrenceRun trace next ∧
       ColdWildcardLedgerAlignment next out.base.tracked out.base.refusal ∧
       out.base.events.wildcards = trace.filterMap ColdWildcardOccurrenceAction.erase ∧
       out.At udp cfg facts n { before with udp := after }) := by
  obtain ⟨entry, occ, tx, es, met, at', waited, met', pay, pay', sent, view, pushed, _, _, reached⟩ :=
    coldWildcardResolving_send_wildcard_of_run storage entries initial rowOf rowAt everyAddress noSource unchecked native
  refine ⟨entry, occ, tx, es, met, at', waited, met', pay, pay', sent, view, pushed,
    .step replayed (.accept ledger occ es.length), ?_, ?_, reached⟩
  · constructor
    · rw [List.filterMap_append, aligned.queue]
      rfl
    · rw [List.filterMap_append, aligned.report]
      change history.base.refusal.toList ++ [] = history.base.refusal.toList
      exact List.append_nil _
  · simp [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append,
      eventEq, ColdWildcardOccurrenceAction.erase]

/-- Replay one exact typed application call at the resolving sockets. Only a
native accepted unchecked wildcard allocates an identifier; receives, refused
sends, readbacks, option updates and ICMP consumption preserve the ledger. -/
theorem ColdWildcardApplicationCall.follow_occurrences
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (storage : UdpStorageLaws (udpMemOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {history : ColdWildcardResolvingHistory}
    {before : Socks} {after : UdpSocks} {past : List ColdWildcardOccurrenceAction}
    {ledger : List ColdWildcardLedgerEntry}
    (call : ColdWildcardApplicationCall udp before.udp after)
    (initial : history.At udp cfg facts n before)
    (replayed : ColdWildcardOccurrenceRun past ledger)
    (aligned : ColdWildcardLedgerAlignment ledger history.base.tracked history.base.refusal)
    (eventEq : history.base.events.wildcards = past.filterMap ColdWildcardOccurrenceAction.erase) :
    ∃ (out : ColdWildcardResolvingHistory) (accepted : Option (ColdWildcardOccurrence × Nat)),
      let births := accepted.toList
      let next := ledger ++ coldWildcardAcceptedEntries births
      let trace := past ++ coldWildcardAcceptActions ledger.length births
      out.At udp cfg facts n { before with udp := after } ∧
      out.lookups = history.lookups ∧ out.log = history.log ∧ out.base.refusal = history.base.refusal ∧
      ColdWildcardOccurrenceRun trace next ∧
      ColdWildcardLedgerAlignment next out.base.tracked out.base.refusal ∧
      out.base.events.wildcards = trace.filterMap ColdWildcardOccurrenceAction.erase := by
  let result : Prop :=
      ∃ (out : ColdWildcardResolvingHistory) (accepted : Option (ColdWildcardOccurrence × Nat)),
        let births := accepted.toList
        let next := ledger ++ coldWildcardAcceptedEntries births
        let trace := past ++ coldWildcardAcceptActions ledger.length births
        out.At udp cfg facts n { before with udp := after } ∧
        out.lookups = history.lookups ∧ out.log = history.log ∧ out.base.refusal = history.base.refusal ∧
        ColdWildcardOccurrenceRun trace next ∧
        ColdWildcardLedgerAlignment next out.base.tracked out.base.refusal ∧
        out.base.events.wildcards = trace.filterMap ColdWildcardOccurrenceAction.erase
  change result
  have unchanged : ∀ {out : ColdWildcardResolvingHistory},
      out.At udp cfg facts n { before with udp := after } →
      out.lookups = history.lookups → out.log = history.log → out.base.refusal = history.base.refusal →
      out.base.tracked = history.base.tracked → out.base.events.wildcards = history.base.events.wildcards → result := by
    intro out reached lookups logged owed tracked observations
    have current : ColdWildcardLedgerAlignment ledger out.base.tracked out.base.refusal := by rwa [tracked, owed]
    refine ⟨out, none, reached, lookups, logged, owed, ?_, ?_, ?_⟩
    · simpa only [Option.toList_none, coldWildcardAcceptActions, coldWildcardAcceptedEntries, List.map_nil, List.append_nil] using replayed
    · simpa only [Option.toList_none, coldWildcardAcceptedEntries, List.map_nil, List.append_nil] using current
    · simpa only [Option.toList_none, coldWildcardAcceptActions, List.append_nil, observations] using eventEq
  have keep : history.At udp cfg facts n { before with udp := after } → result := fun at_ =>
    unchanged at_ rfl rfl rfl rfl rfl
  have received : ∀ {handle pay m}, ColdWildcardResolvingReceived udp cfg facts n history before after handle pay m → result := by
    intro handle pay m actual
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, at_⟩ := actual
    exact unchanged at_ rfl (List.append_nil _) rfl rfl (by simp [udpReceivedEvents,
      ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append])
  cases call with
  | sendWildcard handle data to_ slot row rowOf rowAt everyAddress noSource unchecked native =>
      obtain ⟨entry, occ, tx, es, met, at', waited, met', pay, pay', _, _, _, replay, next, eq, at_⟩ :=
        coldWildcardOccurrence_application_send_unchecked storage entries initial replayed aligned eventEq
          rowOf rowAt everyAddress noSource unchecked native
      exact ⟨_, some (occ, es.length), at_, rfl, List.append_nil _, rfl, replay, next, eq⟩
  | sendRefused handle data to_ why ran => exact keep (coldWildcardResolving_send_refused_of_run storage entries initial ran).2.2
  | recv handle answer ran =>
      have native := coldWildcardResolving_recv_of_run storage initial ran
      cases answer with
      | Ok _ => obtain ⟨_, _, _, _, taken⟩ := native; exact received taken
      | Err _ => exact keep native.2.2
  | recvSlice handle out out' answer ran =>
      have native := coldWildcardResolving_recv_slice_of_run storage initial ran
      cases answer with
      | Ok _ => obtain ⟨_, _, _, _, _, _, taken⟩ := native; exact received taken
      | Err why =>
          cases why with
          | Truncated | InvalidHandle | WouldBlock => exact keep native.2.2.2
  | setOptions handle options answer ran => exact keep (coldWildcardResolving_set_options_of_run entries initial ran).2.2
  | takeIcmpError handle answer ran => exact keep (coldWildcardResolving_take_error_of_run entries initial ran).2.2
  | options _ _ _ same | status _ _ _ same => exact keep (initial.same_udp (by rw [same]) (by rw [same]))

#print axioms coldWildcardOccurrence_application_send_unchecked
#print axioms ColdWildcardApplicationCall.follow_occurrences

end StackGlue.Poll
