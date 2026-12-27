import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenance
import StackProofs.Top.Glue.PollUdpColdWildcardManySyncOwingState
import StackProofs.Top.Glue.PollUdpColdWildcardManySyncRead

/-! # Native `InterfaceOf.sync_sockets_slow` with any number of queued cold UDP wildcards

The sync writes the settings and checks every queued source again. Every wildcard
stays at its row and index, one that no longer fits too: its pull refuses it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManySync

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

/-- The native sync carries the state on any table that differs from the socket
set's only as `UdpTableChecked` allows: the stored settings, then the check. -/
theorem ColdWildcardManyOwingState.sync_checked
    {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s : iface.InterfaceOf R MB} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u checked : Udp UM U P Rows Addr} {addrs' : Addr}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (sources : StackUdpSourcesValid s.stack)
    (reads : UdpEffect.ReadsAs mem.AddressListInst addrs' (addressListsOf s.stack.addresses))
    (st : ColdWildcardManyOwingState mem c₀ facts₀ n u l h q tagged tracked refusal)
    (table : UdpTableChecked mem (addressListsOf s.stack.addresses) (syncedUdp s u addrs') checked) :
    ColdWildcardManyOwingState mem c₀ facts₀ n checked
      (l ++ udpSyncEvents s.stack u (cfgWithLive c₀ q.live).addrs) h
      { q with live := some (udpSyncLive s.stack) } tagged
      (coldWildcardSynced (udpSyncLive s.stack) tracked) refusal := by
  have after := st.synced law (live := udpSyncLive s.stack) (v4 := s.stack.sources.1) reads rfl
    (sources.targetCfgOk st.body.config.cfg_ok.min_receive_buffer) table
  have configured : (UdpLiveCfg.ofCfg (cfgWithLive c₀ q.live)).withSizes
      (udpSyncLive s.stack).z4 (udpSyncLive s.stack).z6 =
      { s4 := u.source4, s6 := u.source6, addrs := (cfgWithLive c₀ q.live).addrs
        z4 := s.stack.sizes.1, z6 := s.stack.sizes.2 } := by
    rw [st.body.config.source4, st.body.config.source6]; rfl
  rw [configured] at after
  exact after

/-- The state over the whole call. -/
theorem ColdWildcardManySyncRead.owing
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {oldAddrs : UdpEffect.AddressLists}
    (read : ColdWildcardManySyncRead tcp udp s ss ss' oldAddrs)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sources : StackUdpSourcesValid s.stack)
    (st : ColdWildcardManyOwingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n
      ss.udp.udp l h q tagged tracked refusal) :
    ColdWildcardManyOwingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
      (l ++ udpSyncEvents s.stack ss.udp.udp (cfgWithLive c₀ q.live).addrs) h
      { q with live := some (udpSyncLive s.stack) } tagged
      (coldWildcardSynced (udpSyncLive s.stack) tracked) refusal := by
  obtain ⟨addrs', uChecked, tMtu, receipt, checked, _⟩ := read.stages
  have after := st.sync_checked storage.rows sources receipt.readsAddresses checked
  obtain ⟨_, _, _, ⟨sameError, _⟩, body⟩ := after.body.unblocked storage.rows receipt.udpUnblocked
  exact ⟨after.run, after.kept, body, fun free => after.slotSound (sameError.symm.trans free)⟩

/-- The result of one `sync_sockets_slow`: what it read, and the many-wildcard
relation after it. Each wildcard has one event. The pull history is the old one. -/
structure ColdWildcardManySynced
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : iface.InterfaceOf R MB)
    (ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem)
    (tracked : List ColdWildcardTracked)
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal))
    (wcLog : List ColdWildcardEvent) (oldAddrs : UdpEffect.AddressLists) : Prop
    extends ColdWildcardManySyncRead tcp udp s ss ss' oldAddrs where
  rel : ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
    (l ++ udpSyncEvents s.stack ss.udp.udp oldAddrs) h
    (coldWildcardSynced (udpSyncLive s.stack) tracked) refusal
    (wcLog ++ coldWildcardSyncEvents (udpSyncLive s.stack) tracked)

/-- Native `sync_sockets_slow` from the many-wildcard relation to itself, whatever
the phases of the queued wildcards are. A SEND error may be owed. -/
theorem coldWildcardMany_sync_sockets_slow
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (sources : StackUdpSourcesValid s.stack)
    (rel : ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss.udp.udp l h
      tracked refusal wcLog)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ oldAddrs, ColdWildcardManySynced tcp udp s ss ss' c₀ facts₀ n l h tracked refusal wcLog oldAddrs := by
  obtain ⟨q, tagged, st⟩ := rel
  have read := coldWildcardManySyncRead_of_run storage addresses st.body.count st.body.config.addresses run
  have after := read.owing storage sources ⟨st.run, st.kept, st.body, fun _ => st.slotSound⟩
  exact ⟨_, { read with rel := ⟨_, _, after.run, after.kept, after.body, st.slotSound⟩ }⟩

/-- With nothing tracked it is the ordinary retained relation, before and after,
and the pull history is the one before the sync. -/
theorem coldWildcardMany_sync_sockets_slow_none
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (sources : StackUdpSourcesValid s.stack)
    (rel : RetainedUdpBundleRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss.udp.udp l h)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ oldAddrs, ColdWildcardManySynced tcp udp s ss ss' c₀ facts₀ n l h [] none [] oldAddrs ∧
      RetainedUdpBundleRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
        (l ++ udpSyncEvents s.stack ss.udp.udp oldAddrs) h := by
  obtain ⟨oldAddrs, synced⟩ := coldWildcardMany_sync_sockets_slow storage addresses sources
    (coldWildcardMany_nil_iff (wcLog := []).mpr rel) run
  exact ⟨oldAddrs, synced, coldWildcardMany_nil_iff.mp synced.rel⟩

/-- The same wildcard queued twice in one row, at `p` and at `p'`: both copies stay,
each at its own index, with the phase the check wrote. -/
theorem coldWildcardMany_sync_sockets_slow_repeated
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {occ : ColdWildcardOccurrence} {p p' : Nat} {phase phase' : ColdWildcardPhase}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (sources : StackUdpSourcesValid s.stack)
    (rel : ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss.udp.udp l h
      [⟨occ, p, phase⟩, ⟨occ, p', phase'⟩] refusal wcLog)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ oldAddrs,
      ColdWildcardManySynced tcp udp s ss ss' c₀ facts₀ n l h
        [⟨occ, p, phase⟩, ⟨occ, p', phase'⟩] refusal wcLog oldAddrs ∧
      let after : ColdWildcardPhase :=
        if coldWildcardFallbackOk occ.family (udpSyncLive s.stack).s4 (udpSyncLive s.stack).s6
        then .syncedHeld else .unchecked
      p < p' ∧ coldWildcardSynced (udpSyncLive s.stack)
          [⟨occ, p, phase⟩, ⟨occ, p', phase'⟩] = [⟨occ, p, after⟩, ⟨occ, p', after⟩] := by
  have lt : p < p' := by
    obtain ⟨_, _, st⟩ := rel
    exact (List.pairwise_cons.mp st.body.ordered).1 _ (List.mem_singleton.mpr rfl) rfl
  obtain ⟨oldAddrs, synced⟩ := coldWildcardMany_sync_sockets_slow storage addresses sources rel run
  exact ⟨oldAddrs, synced, lt, rfl⟩

end ColdWildcardManySync

#print axioms coldWildcardMany_sync_sockets_slow
#print axioms coldWildcardMany_sync_sockets_slow_none
#print axioms coldWildcardMany_sync_sockets_slow_repeated

end StackGlue.Poll
