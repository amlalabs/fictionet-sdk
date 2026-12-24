import StackProofs.Top.Glue.PollUdpColdWildcardManySyncReturn
import StackProofs.Top.Glue.PollUdpColdWildcardManySyncTable
import StackProofs.Top.Glue.PollUdpRetainedBundleSync

/-! # One native `InterfaceOf.sync_sockets_slow`, read off the UDP table

The sources, the addresses and the size limits are written, every queued source is
checked, and the deferral marks are cleared. Nothing leaves a queue, no wait
changes, and a report owed stays owed. This reads no model. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The UDP configuration a sync from this stack leaves current. -/
def udpSyncLive {R MB : Usize} (st : Stack R MB) : UdpLiveCfg :=
  { s4 := UdpEffect.source4Of st.sources.1 (addressListsOf st.addresses), s6 := st.sources.2
    addrs := addressListsOf st.addresses, z4 := st.sizes.1, z6 := st.sizes.2 }

/-- The events of one sync in the ordinary run: the new limits beside the sources
`u` had, and then the whole new configuration. `oldAddrs` is what the addresses of
`u` read as. -/
def udpSyncEvents {R MB : Usize} {UM U P Rows Addr : Type} (st : Stack R MB) (u : Udp UM U P Rows Addr)
    (oldAddrs : UdpEffect.AddressLists) : List RetainedUdpEvent :=
  [.configured (.configure
      { s4 := u.source4, s6 := u.source6, addrs := oldAddrs, z4 := st.sizes.1, z6 := st.sizes.2 }),
    .refresh (udpSyncLive st)]

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

/-- What one `sync_sockets_slow` from `ss` returned in `ss'`. `oldAddrs` is what the
UDP host's addresses read as before the call. -/
structure ColdWildcardManySyncRead
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : iface.InterfaceOf R MB) (ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)
    (oldAddrs : UdpEffect.AddressLists) : Prop where
  ret : SyncSocketsSlowReturn tcp udp s ss ss'
  /-- The native stages: the settings written, the source check, the marks cleared. -/
  stages : ∃ addrs' uChecked tMtu, RetainedUdpSyncReceipt tcp udp s ss ss' addrs' uChecked tMtu ∧
    UdpTableChecked udp.fictionet_layer_udpmemoryMemoryInst (addressListsOf s.stack.addresses)
      (syncedUdp s ss.udp.udp addrs') uChecked ∧
    UdpUnblocked udp.fictionet_layer_udpmemoryMemoryInst uChecked ss'.udp.udp
  /-- Row by row: every entry in its place with its source check, and the fields no
  step writes. -/
  table : UdpSyncedTable udp.fictionet_layer_udpmemoryMemoryInst (udpSyncLive s.stack) ss.udp.udp ss'.udp.udp
  /-- Every row keeps its socket and its wait, a failed lookup too. -/
  waits : ∀ i sock,
    udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
      ss.udp.udp.rows i = ok (some sock) →
    ∃ sock', udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
      ss'.udp.udp.rows i = ok (some sock') ∧ sock'.wait_v6 = sock.wait_v6
  oldReads : UdpEffect.ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst
    ss.udp.udp.addresses oldAddrs

theorem coldWildcardManySyncRead_of_run
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {n : Usize} {oldAddrs : UdpEffect.AddressLists}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (count : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
      ss.udp.udp.rows = ok n)
    (oldReads : UdpEffect.ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst
      ss.udp.udp.addresses oldAddrs)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ColdWildcardManySyncRead tcp udp s ss ss' oldAddrs := by
  obtain ⟨addrs', uChecked, tMtu, receipt⟩ := retainedUdpSyncReceipt_of_run addresses run
  have checked := udpCheckSources_table (Lawful.of_chain storage.metas) storage.rows
    (s := syncedUdp s ss.udp.udp addrs') receipt.readsAddresses receipt.steps.checkSources
  obtain ⟨unblocked, _⟩ := udp_unblocked_of_run (udpRowsOkOfLawful storage.rows)
    (checked.count.trans count) receipt.udpUnblocked
  refine ⟨sync_sockets_slow_return run, ⟨addrs', uChecked, tMtu, receipt, checked, unblocked⟩,
    udpSyncedTable_of_steps rfl rfl receipt.readsAddresses checked unblocked, fun i sock read => ?_, oldReads⟩
  obtain ⟨one, _, there, kept⟩ := checked.row i sock read
  exact ⟨_, by rw [unblocked.row, there, Std.bind_ok, Option.map_some], by rw [kept.fields]⟩

#print axioms coldWildcardManySyncRead_of_run

end StackGlue.Poll
