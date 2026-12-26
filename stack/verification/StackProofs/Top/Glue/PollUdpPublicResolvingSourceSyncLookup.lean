import StackProofs.Top.Glue.PollUdpPublicResolvingSourceFrameLift
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupCheck
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupFailed
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupState

/-! # Native `sync_sockets_slow` on the history of every public SEND

From any entries, lookups and owed report, and any number of rows in use. The sources, addresses
and sizes are written, every source queued is checked, and the deferral marks are cleared. No
entry leaves its row, and the report owed stays owed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- The copy of the interface's settings to UDP, on the state. The ordinary queue stays as it is. -/
theorem PublicSourceState.copied {s : iface.InterfaceOf R MB} {u checked : Udp UM U P Rows Addr} {addrs : Addr}
    {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState (udpMemOf udp) c₀ facts₀ n u l h q tagged entries lookups refusal)
    (storage : UdpStorageLaws (udpMemOf udp)) (addresses : UdpAddressesLawful udp)
    (sources : StackUdpSourcesValid s.stack) (stored : udp.set_addresses u.addresses s.stack.addresses = ok addrs)
    (checks : Udp.check_sources (udpMemOf udp) (syncedUdp s u addrs) = ok checked) :
    UdpEffect.ReadsAs (udpMemOf udp).AddressListInst addrs (addressListsOf s.stack.addresses) ∧
    UdpTableChecked (udpMemOf udp) (addressListsOf s.stack.addresses) (syncedUdp s u addrs) checked ∧
    PublicSourceState (udpMemOf udp) c₀ facts₀ n checked
      (l ++ [.refresh (udpSyncTold s.stack u.size4_max u.size6_max),
        .configured (.configure (udpSyncTold s.stack s.stack.sizes.1 s.stack.sizes.2)),
        .refresh (udpSyncLive s.stack)])
      h { q with live := some (udpSyncLive s.stack) } tagged
      (entries.map
        (·.rechecked (udpSyncLive s.stack).s4 (udpSyncLive s.stack).s6 (udpSyncLive s.stack).addrs))
      lookups refusal := by
  have reads := addresses u.addresses s.stack.addresses addrs stored
  have installedOk : CfgOk (cfgWithLive c₀ (some (udpSyncLive s.stack))) := by
    have target := sources.targetCfgOk st.body.config.cfg_ok.min_receive_buffer
    unfold nativeUdpSourceTarget at target
    cases eq : q.live <;> rw [eq] at target <;> exact { target with }
  exact ⟨reads, udpCheckSources_table (Lawful.of_chain storage.metas) storage.rows reads checks,
    st.synced storage _ _ (live := udpSyncLive s.stack) rfl rfl reads installedOk checks⟩

/-- One sync, on the state. The ordinary queue stays as it is. -/
theorem PublicSourceState.sync_sockets_slow {s : iface.InterfaceOf R MB} {ss ss' : Sockets}
    {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState (udpMemOf udp) c₀ facts₀ n ss.udp.udp l h q tagged entries lookups refusal)
    (storage : UdpStorageLaws (udpMemOf udp)) (addresses : UdpAddressesLawful udp)
    (sources : StackUdpSourcesValid s.stack)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    (∃ addrs checked acquiring generation,
      SocketsSync tcp udp s ss ss' addrs checked acquiring generation ∧
      UdpEffect.ReadsAs (udpMemOf udp).AddressListInst addrs (addressListsOf s.stack.addresses) ∧
      UdpTableChecked (udpMemOf udp) (addressListsOf s.stack.addresses) (syncedUdp s ss.udp.udp addrs) checked ∧
      UdpUnblocked (udpMemOf udp) checked ss'.udp.udp) ∧
    PublicSourceState (udpMemOf udp) c₀ facts₀ n ss'.udp.udp
      (l ++ [.refresh (udpSyncTold s.stack ss.udp.udp.size4_max ss.udp.udp.size6_max),
        .configured (.configure (udpSyncTold s.stack s.stack.sizes.1 s.stack.sizes.2)),
        .refresh (udpSyncLive s.stack)])
      h { q with live := some (udpSyncLive s.stack) } tagged
      (entries.map
        (·.rechecked (udpSyncLive s.stack).s4 (udpSyncLive s.stack).s6 (udpSyncLive s.stack).addrs))
      lookups refusal := by
  have laws := udpRowsOkOfLawful storage.rows
  obtain ⟨addrs, checked, acquiring, generation, sync⟩ := sync_sockets_slow_iff.mp run
  obtain ⟨reads, table, next⟩ := st.copied storage addresses sources sync.stored sync.checks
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
  have cleared := (udp_unblocked_of_run laws (table.count.trans st.body.count) unblocked).1
  refine ⟨⟨addrs, checked, acquiring, generation, sync, reads, table, cleared⟩,
    (next.framed laws ⟨by rw [cleared.fields], cleared.count, fun i _ => ⟨fun none => ?_, fun sock some_ => ?_⟩⟩).2
      (by rw [cleared.fields])⟩
  · rw [cleared.row i, none, Std.bind_ok]; rfl
  · exact ⟨_, by rw [cleared.row i, some_, Std.bind_ok]; rfl⟩

theorem publicSource_sync_sockets_slow_on_rows {history : PublicSourceHistory}
    {s : iface.InterfaceOf R MB} {ss ss' : Sockets}
    (storage : UdpStorageLaws (udpMemOf udp)) (addresses : UdpAddressesLawful udp)
    (sources : StackUdpSourcesValid s.stack) (initial : history.OnRows udp c₀ facts₀ n ss)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    PublicSourceSynced tcp udp s ss ss' c₀ facts₀ n history := by
  obtain ⟨logged, q, tagged, st⟩ := initial
  obtain ⟨stages, next⟩ := st.sync_sockets_slow storage addresses sources run
  obtain ⟨_, _, _, _, _, reads, table, cleared⟩ := id stages
  refine ⟨sync_sockets_slow_return run, stages, udpSyncedTable_of_steps rfl rfl reads table cleared,
    PublicSourceHistory.recorded_at (q := { q with live := some (udpSyncLive s.stack) }) (tagged := tagged)
      (logged.map _ fun e => ⟨e.rechecked_occ _ _ _, e.rechecked_pos _ _ _⟩) ?_⟩
  rw [publicSourceSyncRechecks_model, List.append_nil]
  exact next

#print axioms publicSource_sync_sockets_slow_on_rows

end StackGlue.Poll
