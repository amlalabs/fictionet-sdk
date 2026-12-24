import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceResolvingSyncRecheck
import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceResolvingSyncRechecks

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Follow the native slow sync in the occurrence ledger. Every accepted wildcard
keeps its identifier. A queued one keeps its place and is checked again, as the
native rows show; no occurrence ends, and a refusal owed before the sync is owed
after it. -/
theorem ColdWildcardResolvingSynced.follow_occurrences
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Sockets} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : ColdWildcardResolvingHistory} {oldAddrs : UdpEffect.AddressLists}
    (initial : history.At udp c₀ facts₀ n ss)
    (synced : ColdWildcardResolvingSynced tcp udp s ss ss' c₀ facts₀ n history oldAddrs)
    {past : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (prior : ColdWildcardOccurrenceRun past ledger)
    (aligned : ColdWildcardLedgerAlignment ledger history.base.tracked history.base.refusal)
    (eventEq : history.base.events.wildcards = past.filterMap ColdWildcardOccurrenceAction.erase) :
    let live := udpSyncLive s.stack
    let next := ledger.map (·.rechecked live)
    ∃ moves : List ColdWildcardOccurrenceAction,
      ColdWildcardOccurrenceRun (past ++ moves) next ∧
      ColdWildcardLedgerAlignment next (coldWildcardSynced live history.base.tracked) history.base.refusal ∧
      moves.filterMap ColdWildcardOccurrenceAction.erase = coldWildcardSyncEvents live history.base.tracked ∧
      history.base.events.wildcards ++ coldWildcardSyncEvents live history.base.tracked =
        (past ++ moves).filterMap ColdWildcardOccurrenceAction.erase ∧
      moves.filterMap ColdWildcardOccurrenceAction.terminalId = [] ∧
      ∀ t ∈ history.base.tracked, ColdWildcardNativeRecheck udp.fictionet_layer_udpmemoryMemoryInst live
        ss.udp.udp ss'.udp.udp t := by
  intro live next
  obtain ⟨moves, events, open_, run⟩ := prior.synced live aligned fun _ member =>
    ColdWildcardResolvingHistory.queued_check initial member
  exact ⟨moves, run, aligned.synced live, events, by rw [List.filterMap_append, events, eventEq], open_,
    fun _ member => synced.native_recheck initial member⟩

#print axioms ColdWildcardResolvingSynced.follow_occurrences

end StackGlue.Poll
