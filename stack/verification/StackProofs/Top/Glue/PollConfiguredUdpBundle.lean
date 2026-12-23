import StackProofs.Top.Glue.PollConfiguredBundlePacks
import StackProofs.Top.Glue.PollUdpConfiguredCalls
import StackProofs.Top.Glue.PollUdpConfiguredMeets
import StackProofs.Top.Glue.PollUdpRetainedBundleSync

/-! Assemble the evolved UDP bundle from the native constructor and storage laws.

Not covered: the link takes 1500 octets and the host has 10.0.0.1; a socket queues 1,400
octets; the link takes 1279 and the host has 10.0.0.9 instead; the link takes 1500 again. The
datagram stays queued, fits again, and its source is no longer one the settings give. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_udp
open Machines Machines.Calls StackEffect.StorageSliceVec
open UdpLayerSim UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- Build the evolving UDP pack at the actual native constructor state.
The ordinary arrival, call, and pull proofs supply the complete UDP RFC
contract together with the verified egress proofs. -/
theorem udpConfiguredBundlePack_of_new {UM U P Rows Addr : Type}
    {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem)
    {config : memory.Config} {host : memory.HostConfig}
    {arenas : memory.Arenas UM U P Rows Addr} {u₀ : Udp UM U P Rows Addr}
    (constructed : Udp.new mem config host arenas = ok (some u₀)) :
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv4 arenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv6 arenas.addresses) []
    let s4 := Udp.Host.readOr (source4_of mem.AddressListInst host.source4 arenas.addresses) host.source4
    let facts := Udp.Host.udpLayerFacts s4 host.source6 v4 v6 host.size4_max host.size6_max
      config.payload_bytes host.ephemeral_key
      (Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows) ephemeral_draw
    ∃ (c : Cfg) (n : Usize) (bundle : UdpBundlePack mem u₀ UdpConfiguredEvent),
      LayerFactsOf c facts ∧
      bundle.r₄ = udpConfiguredForm facts c ∧
      bundle.Rel₄ = UdpConfiguredStableRel mem c facts n := by
  intro v4 v6 s4 facts
  have metas := UdpLayerRfc.Lawful.of_chain storage.metas
  have payload := UdpLayerRfc.Lawful.of_chain storage.payload
  have rows := udpRowsOkOfLawful storage.rows
  obtain ⟨c, n, initialized, sameFacts, layerFacts, _, start, meets, keepsTooBig, failedV6, waitingV6, _, _⟩ :=
    udpConfigured_bundle_witness_of_new mem storage.metas storage.rows config host arenas u₀ constructed
      (fun _ _ _ lf =>
        ⟨udpConfiguredStableRel_arrive metas payload rows lf,
          udpConfiguredStableRel_call metas payload rows lf,
          udpConfiguredStableRel_pull metas rows lf.send_facts⟩)
  have factsEq : initialized = facts := sameFacts
  subst initialized
  exact ⟨c, n,
    { r₄ := udpConfiguredForm facts c
      Rel₄ := UdpConfiguredStableRel mem c facts n
      start₄ := start
      m₄ := meets
      keepsTooBig
      failedV6
      waitingV6 },
    layerFacts, rfl, rfl⟩

/-- One sync over the settings it installs. The queue and the history stay, and a refusal owed before is
owed after it. The new sources have to suit the queued sends that fit the new sizes.

Not covered: the link takes 1500 octets and the host has 10.0.0.1; a socket queues 1,400
octets; the link takes 1279 and the host has 10.0.0.9 instead; the link takes 1500 again. The
datagram stays queued, fits again, and its source is no longer one the settings give. -/
theorem sync_sockets_slow_udp_configured_survivors
    {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ifaceState : iface.InterfaceOf R MB} {before after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {log : List UdpConfiguredEvent} {history : List UdpPullHistoryItem} {addresses : UdpEffect.AddressLists}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (stable : UdpConfiguredStable udp.fictionet_layer_udpmemoryMemoryInst
      c facts n before.udp.udp log history q tagged)
    (reads : ∀ written, udp.set_addresses before.udp.udp.addresses ifaceState.stack.addresses = ok written →
      UdpEffect.ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst written addresses)
    (valid : CfgOk { cfgWithLive c q.live with
      s4 := UdpEffect.source4Of ifaceState.stack.sources.1 addresses,
      s6 := ifaceState.stack.sources.2, addrs := addresses })
    (compatible : ∀ {addrs uChecked tMtu},
      SyncSocketsSlowSteps tcp udp ifaceState before after addrs uChecked tMtu →
      FittingQueueSourcesCompatible (cfgWithLive c (some (udpSyncedLive ifaceState.stack addresses))) q.res.udp)
    (returned : iface.InterfaceOf.sync_sockets_slow tcp udp ifaceState before = ok after) :
    ∃ events,
      UdpConfiguredStable udp.fictionet_layer_udpmemoryMemoryInst c facts n after.udp.udp (log ++ events) history
        { q with live := some (udpSyncedLive ifaceState.stack addresses) } tagged ∧
      after.udp.udp.send_error = before.udp.udp.send_error := by
  obtain ⟨_, _, _, steps⟩ := sync_sockets_slow_factor returned
  obtain ⟨synced, owed, _⟩ := (RetainedUdpBundleState.of_configuredStable stable).sync_steps storage steps
    (reads _ steps.setAddresses) valid
  have configured := UdpConfiguredStable.of_synced synced (compatible steps).suit
  rw [List.append_assoc] at configured
  exact ⟨_, configured, owed⟩

/-- Apply the native synchronization replay between two steady states of the
same evolving UDP bundle, including after an earlier synchronization. -/
theorem sync_sockets_slow_preserves_evolved_udp_survivors
    {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ifaceState : iface.InterfaceOf R MB} {before after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {log : List UdpConfiguredEvent} {history : List UdpPullHistoryItem} {addresses : UdpEffect.AddressLists}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (stable : UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst
      c facts n before.udp.udp log history)
    (reads : ∀ written, udp.set_addresses before.udp.udp.addresses ifaceState.stack.addresses = ok written →
      UdpEffect.ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst written addresses)
    (validTarget : ∀ {q tagged}, UdpConfiguredStable udp.fictionet_layer_udpmemoryMemoryInst
      c facts n before.udp.udp log history q tagged →
      let target : Cfg := { cfgWithLive c q.live with
        s4 := UdpEffect.source4Of ifaceState.stack.sources.1 addresses,
        s6 := ifaceState.stack.sources.2, addrs := addresses }
      CfgOk target)
    (compatible : ∀ {q tagged addrs uChecked tMtu},
      UdpConfiguredStable udp.fictionet_layer_udpmemoryMemoryInst
        c facts n before.udp.udp log history q tagged →
      SyncSocketsSlowSteps tcp udp ifaceState before after addrs uChecked tMtu →
      FittingQueueSourcesCompatible (cfgWithLive c (some (udpSyncedLive ifaceState.stack addresses))) q.res.udp)
    (returned : iface.InterfaceOf.sync_sockets_slow tcp udp ifaceState before = ok after) :
    ∃ events,
      UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst
        c facts n after.udp.udp (log ++ events) history ∧
      after.udp.udp.send_error = before.udp.udp.send_error := by
  obtain ⟨q, tagged, ready⟩ := stable
  obtain ⟨events, configured, owed⟩ :=
    sync_sockets_slow_udp_configured_survivors storage ready reads (validTarget ready)
      (fun steps => compatible ready steps) returned
  exact ⟨events, ⟨_, tagged, configured⟩, owed⟩

theorem sync_sockets_slow_preserves_evolved_udp
    {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ifaceState : iface.InterfaceOf R MB} {before after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {log : List UdpConfiguredEvent} {history : List UdpPullHistoryItem} {addresses : UdpEffect.AddressLists}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (stable : UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst
      c facts n before.udp.udp log history)
    (reads : ∀ written, udp.set_addresses before.udp.udp.addresses ifaceState.stack.addresses = ok written →
      UdpEffect.ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst written addresses)
    (admit : ∀ {q tagged}, UdpConfiguredStable udp.fictionet_layer_udpmemoryMemoryInst
      c facts n before.udp.udp log history q tagged →
      let target : Cfg := { cfgWithLive c q.live with
        s4 := UdpEffect.source4Of ifaceState.stack.sources.1 addresses,
        s6 := ifaceState.stack.sources.2, addrs := addresses }
      CfgOk target ∧
        FittingQueueSourcesCompatible
          { target with z4 := ifaceState.stack.sizes.1, z6 := ifaceState.stack.sizes.2 } q.res.udp)
    (returned : iface.InterfaceOf.sync_sockets_slow tcp udp ifaceState before = ok after) :
    ∃ events,
      UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst
        c facts n after.udp.udp (log ++ events) history ∧
      after.udp.udp.send_error = before.udp.udp.send_error :=
  sync_sockets_slow_preserves_evolved_udp_survivors storage stable reads (fun state => (admit state).1)
    (fun {q _ _ _ _} state _ => by
      have suits := (admit state).2
      cases live : q.live <;> simpa only [live, cfgWithLive] using suits)
    returned

#print axioms udpConfiguredBundlePack_of_new
#print axioms sync_sockets_slow_udp_configured_survivors
#print axioms sync_sockets_slow_preserves_evolved_udp
#print axioms sync_sockets_slow_preserves_evolved_udp_survivors

end StackGlue.Poll
