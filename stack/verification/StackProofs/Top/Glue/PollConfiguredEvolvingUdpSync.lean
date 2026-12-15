import StackProofs.Top.Glue.PollConfiguredNativeAdmissionCore
import StackProofs.Top.Glue.PollConfiguredUdpBundle
import StackProofs.Top.Glue.PollEntryUdpConfiguredAdmission

/-! Connect native UDP socket synchronization to the evolving poll bundle. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- Source and address fields that the native synchronization installs.
The receive capacity and other fixed UDP settings come from the live relation. -/
def nativeUdpSourceTarget {R MB : Usize} (st : Stack R MB) (live : Cfg) : Cfg :=
  let addresses := addressListsOf st.addresses
  { live with
    s4 := UdpEffect.source4Of st.sources.1 addresses
    s6 := st.sources.2
    addrs := addresses }

/-- The native writeback supplies the new address validity, and the old relation
supplies the unchanged receive capacity. -/
theorem StackUdpSourcesValid.targetCfgOk
    {R MB : Usize} {st : Stack R MB} (valid : StackUdpSourcesValid st)
    {live : Cfg} (capacity : Udp.Host.minReceiveBuffer false ≤ live.cap) :
    CfgOk (nativeUdpSourceTarget st live) := by
  have primary := (valid.toCfgOk live.cap live.slotCount live.ephemeralKey live.boot capacity).1
  unfold nativeUdpSourceTarget
  dsimp only
  rw [primary]
  exact ⟨capacity, valid.s4_not_group, valid.s6_not_group, valid.addrs4,
    valid.addrs6_not_group, valid.no_any_ip⟩

/-- Supply the native whole-sync witness for the stable evolving UDP relation.
Storage readback and target configuration validity follow from their native
laws. Queue admission is required only for sends that remain in the relation
across the update. -/
theorem stagedUdpSyncBatchStep_of_evolvedUdp
    {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (layerFacts : LayerFactsOf c facts)
    (readySources : ∀ {s : iface.InterfaceOf R MB}
      {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {log history},
      LowerStackReady s.stack → PrefixUdp.socketReady udp ss →
      UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst
        c facts n ss.udp.udp log history → StackUdpSourcesValid s.stack)
    (queuedSources : ∀ {s : iface.InterfaceOf R MB}
      {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {log history q tagged},
      LowerStackReady s.stack → PrefixUdp.socketReady udp ss →
      UdpConfiguredStable udp.fictionet_layer_udpmemoryMemoryInst
        c facts n ss.udp.udp log history q tagged →
      QueueSourcesCompatible (nativeUdpSourceTarget s.stack (cfgWithLive c q.live)) q.res.udp) :
    StagedUdpSyncBatchStep (R := R) (MB := MB) tcp udp
      (UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c facts n) := by
  intro s ss ss' history ready socket ⟨log, stable⟩ returned
  have sources := readySources ready socket stable
  obtain ⟨events, reports, kept, _⟩ :=
    sync_sockets_slow_preserves_evolved_udp storage layerFacts stable
      (fun _ wrote => addresses _ _ _ wrote)
      (fun state => ⟨sources.targetCfgOk state.body.sim.config.cfg_ok.min_receive_buffer,
        queuedSources ready socket state⟩)
      initControl returned
  exact ⟨reports, log ++ events, kept⟩

#print axioms StackUdpSourcesValid.targetCfgOk
#print axioms stagedUdpSyncBatchStep_of_evolvedUdp

end StackGlue.Poll
