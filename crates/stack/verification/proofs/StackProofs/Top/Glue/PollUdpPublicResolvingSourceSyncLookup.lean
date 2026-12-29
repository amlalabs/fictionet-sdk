import StackProofs.Top.Glue.PollUdpPublicResolvingSourceFrameLift
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupCheck
import UdpLayer.Top.Returns
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupState

/-! # Native `sync_sockets_slow` on the history of every public SEND

From any entries, lookups and owed report, and any number of rows in use. The sources, addresses
and sizes are written, every source queued is checked, and no datagram waits for the layer below any more. No
entry leaves its row, and the report owed stays owed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- The copy of the interface's settings to UDP, on the state. The ordinary queue stays as it is. -/
theorem PublicSourceState.copied {s : ifaceOn! lm im} {u checked : Udp UM U P Rows Addr} {addrs : Addr}
    {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState (udpMemOf udp) c₀ facts₀ n u l h q tagged entries refusal)
    {slots : Nat} (now : slots = (cfgWithLive c₀ q.live).slotCount)
    (storage : UdpStorageLaws (udpMemOf udp)) (addresses : UdpAddressesLawful udp)
    (sources : StackUdpSourcesValid s.stack) (stored : udp.set_addresses u.addresses s.stack.addresses = ok addrs)
    (checks : Udp.check_sources (udpMemOf udp) (syncedUdp s u addrs) = ok checked) :
    UdpEffect.ReadsAs (udpMemOf udp).AddressListInst addrs (addressListsOf s.stack.addresses) ∧
    UdpTableChecked (udpMemOf udp) (addressListsOf s.stack.addresses) (syncedUdp s u addrs) checked ∧
    PublicSourceState (udpMemOf udp) c₀ facts₀ n checked
      (l ++ [.refresh (udpSyncTold s.stack u.size4_max u.size6_max slots),
        .configured (.configure (udpSyncTold s.stack s.stack.sizes.1 s.stack.sizes.2 slots)),
        .refresh (udpSyncLive s.stack slots)])
      h { q with live := some (udpSyncLive s.stack slots) } tagged
      (entries.map
        (·.rechecked (udpSyncLive s.stack slots).s4 (udpSyncLive s.stack slots).s6 (udpSyncLive s.stack slots).addrs)) refusal := by
  have reads := addresses u.addresses s.stack.addresses addrs stored
  have installedOk : CfgOk (cfgWithLive c₀ (some (udpSyncLive s.stack slots))) := by
    have target := sources.targetCfgOk st.body.config.cfg_ok.min_receive_buffer
    unfold nativeUdpSourceTarget at target
    cases eq : q.live <;> rw [eq] at target <;> exact { target with }
  exact ⟨reads, udpCheckSources_table (Lawful.of_chain storage.metas) storage.rows reads checks,
    st.synced storage _ _ (live := udpSyncLive s.stack slots) now rfl rfl rfl rfl reads installedOk checks⟩

/-- One sync, on the state. The ordinary queue stays as it is. -/
theorem PublicSourceState.sync_sockets_slow {s : ifaceOn! lm im} {ss ss' : Sockets}
    {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState (udpMemOf udp) c₀ facts₀ n ss.udp.udp l h q tagged entries refusal)
    {slots : Nat} (now : slots = (cfgWithLive c₀ q.live).slotCount)
    (storage : UdpStorageLaws (udpMemOf udp)) (addresses : UdpAddressesLawful udp)
    (sources : StackUdpSourcesValid s.stack)
    (run : iface.InterfaceOf.sync_sockets_slow lm.mem im.mem tcp udp s ss = ok ss') :
    (∃ addrs checked acquiring generation,
      SocketsSync tcp udp s ss ss' addrs checked acquiring generation ∧
      UdpEffect.ReadsAs (udpMemOf udp).AddressListInst addrs (addressListsOf s.stack.addresses) ∧
      UdpTableChecked (udpMemOf udp) (addressListsOf s.stack.addresses) (syncedUdp s ss.udp.udp addrs) checked ∧
      ss'.udp.udp = { checked with rows := ss'.udp.udp.rows, deferred_at := core.num.U64.MAX }) ∧
    PublicSourceState (udpMemOf udp) c₀ facts₀ n ss'.udp.udp
      (l ++ [.refresh (udpSyncTold s.stack ss.udp.udp.size4_max ss.udp.udp.size6_max slots),
        .configured (.configure (udpSyncTold s.stack s.stack.sizes.1 s.stack.sizes.2 slots)),
        .refresh (udpSyncLive s.stack slots)])
      h { q with live := some (udpSyncLive s.stack slots) } tagged
      (entries.map
        (·.rechecked (udpSyncLive s.stack slots).s4 (udpSyncLive s.stack slots).s6 (udpSyncLive s.stack slots).addrs)) refusal := by
  have laws := udpRowsOkOfLawful storage.rows
  obtain ⟨addrs, checked, acquiring, generation, sync⟩ := sync_sockets_slow_iff.mp run
  obtain ⟨reads, table, next⟩ := st.copied now storage addresses sources sync.stored sync.checks
  -- UDP's part of `unblocked`.
  have pair := (pair_unblocked_socket_eq tcp udp s.stack.turn initControl.holder
    (show (socketUpper tcp udp).unblocked _ = ok ss' from sync.unblocked)).1
  change (do
    let t ← (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unblocked _
    let u ← (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unblocked checked
    ok (⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
      s.stack.turn, initControl.holder⟩ : TransportPair TM UM B G C O U P Rows Addr)) = _ at pair
  obtain ⟨_, _, pair⟩ := Library.bind_ok_inv pair
  obtain ⟨released, unblocked, pair⟩ := Library.bind_ok_inv pair
  obtain rfl : released = ss'.udp.udp :=
    congrArg (fun p : TransportPair TM UM B G C O U P Rows Addr => p.second) (Library.ok_inj pair)
  obtain ⟨_, ran, fields, count, rows⟩ := udp_unblocked_returns storage.rows (table.count.trans st.body.count)
  obtain rfl := Library.ok_inj (ran.symm.trans unblocked)
  exact ⟨⟨addrs, checked, acquiring, generation, sync, reads, table, fields⟩,
    next.framed laws ⟨by rw [fields], count.trans (table.count.trans st.body.count).symm, rows⟩⟩

end StackGlue.Poll
