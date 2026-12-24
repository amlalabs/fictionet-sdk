import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingReady
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingSyncCheck
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingSyncState

/-! # Native `sync_sockets_slow` while cold wildcards wait for lookups -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {s : iface.InterfaceOf R MB}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {history : ColdWildcardResolvingHistory}

/-- The first wildcard of each row is the same one after the check. -/
theorem ColdWildcardHeadsKept.synced (live : UdpLiveCfg) (tracked : List ColdWildcardTracked)
    (lookups : ColdWildcardLookups) :
    ColdWildcardHeadsKept tracked (coldWildcardSynced live tracked) lookups :=
  fun _ _ _ ht _ pos => ⟨_, List.mem_map_of_mem ht, rfl, pos⟩

/-- Native `sync_sockets_slow` from a reached history, whatever its lookups,
phases and owed refusal are. -/
theorem coldWildcardResolving_sync_sockets_slow {ss ss' : Sockets}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (sources : StackUdpSourcesValid s.stack)
    (initial : history.At udp c₀ facts₀ n ss)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ oldAddrs, ColdWildcardResolvingSynced tcp udp s ss ss' c₀ facts₀ n history oldAddrs := by
  have rows := udpRowsOkOfLawful storage.rows
  obtain ⟨named, logged, q, tagged, st⟩ := initial
  have read := coldWildcardManySyncRead_of_run storage addresses st.body.count st.body.config.addresses run
  refine ⟨_, { read with at_ := ?_ }⟩
  obtain ⟨addrs', uChecked, tMtu, receipt, checked, _⟩ := read.stages
  -- The same table without its lookups, over the same native steps.
  obtain ⟨p, cleared, stP⟩ := st.ready rows
  have stored : UdpLookupsCleared udp.fictionet_layer_udpmemoryMemoryInst history.lookups
      (syncedUdp s ss.udp.udp addrs') (syncedUdp s p addrs') :=
    ⟨by conv_lhs => rw [cleared.frame], cleared.count, cleared.row, cleared.waits⟩
  obtain ⟨pChecked, checkedP, clearedChecked⟩ := stored.checked storage.rows st.body.count checked
  obtain ⟨_, pNext, unblockedP, clearedNext⟩ :=
    clearedChecked.unblocked rows (checked.count.trans st.body.count) receipt.udpUnblocked
  have after := stP.sync_checked storage.rows sources receipt.readsAddresses checkedP
  obtain ⟨_, _, _, ⟨sameError, _⟩, body⟩ := after.body.unblocked storage.rows unblockedP
  have sameEvents : udpSyncEvents s.stack p (cfgWithLive c₀ q.live).addrs =
      udpSyncEvents s.stack ss.udp.udp (cfgWithLive c₀ q.live).addrs := by rw [cleared.frame]; rfl
  rw [sameEvents] at after
  have kept := ColdWildcardHeadsKept.synced (udpSyncLive s.stack) history.base.tracked history.lookups
  have error : ss'.udp.udp.send_error = ss.udp.udp.send_error := by rw [read.table.fields]
  have last := ColdWildcardManyOwingState.of_ready rows
    ⟨after.run, after.kept, body, fun free => after.slotSound (sameError.symm.trans free)⟩ clearedNext
    (kept.lookupHead st.body.lookupHead) fun free => st.lookupSound (error.symm.trans free)
  refine ⟨(congrArg (·.udp.count) read.ret.fields).trans named, kept.logged logged [],
    { res := q.res, live := some (udpSyncLive s.stack) }, tagged, ?_⟩
  simpa only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append,
    List.append_nil] using last

/-- Every wildcard queued before the sync is queued after it, at its own row and
index, with the phase the check wrote and one event. -/
theorem ColdWildcardResolvingSynced.accounted {ss ss' : Sockets} {oldAddrs : UdpEffect.AddressLists}
    (synced : ColdWildcardResolvingSynced tcp udp s ss ss' c₀ facts₀ n history oldAddrs)
    {t : ColdWildcardTracked} (ht : t ∈ history.base.tracked) :
    coldWildcardOccAt (coldWildcardSynced (udpSyncLive s.stack) history.base.tracked) t.occ.slot t.pos =
      some t.occ ∧
    t.rechecked (udpSyncLive s.stack).s4 (udpSyncLive s.stack).s6 ∈
      coldWildcardSynced (udpSyncLive s.stack) history.base.tracked ∧
    coldWildcardRecheckEvent (udpSyncLive s.stack) t ∈
      coldWildcardSyncEvents (udpSyncLive s.stack) history.base.tracked := by
  obtain ⟨_, _, _, _, st⟩ := synced.at_
  exact coldWildcardSync_accounted _ (List.pairwise_map.mp st.body.ordered) ht

#print axioms coldWildcardResolving_sync_sockets_slow
#print axioms ColdWildcardResolvingSynced.accounted

end StackGlue.Poll
