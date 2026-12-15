import StackProofs.Top.Glue.PollConfiguredNativeAdmissionCore
import StackProofs.Top.Glue.PollConfiguredUdpBundle
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRfc
import StackProofs.Top.Glue.PollEntryUdpConfiguredAdmission

/-! Connect native UDP socket synchronization to the evolving poll bundle. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_udp fictionet_layer_ip
open UdpLayerSim UdpLayerTop StackEffect.StorageSliceVec IpLayerHost IpLayerTop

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

/-- Copying current, valid IP addresses produces the native UDP source invariant
independently of the device MTU. -/
theorem stack_copied_udpSourcesValid_of_readback
    {R MB : Usize} {before out : Stack R MB}
    (anyIpOff : before.ip.host.config.any_ip = false)
    (v4 : ∀ e ∈ liveAddrs4 before.ip, Addr4Ok (liveAddrs4 before.ip) e)
    (v6 : ∀ e ∈ liveAddrs6 before.ip, e.address.val / 2 ^ 120 ≠ 255)
    (returned : Stack.copied before = ok out) :
    StackUdpSourcesValid out := by
  apply stack_copied_udpSourcesValid anyIpOff ?_ ?_ returned
  · intro i withinArray stored _
    let entry := before.ip.host.v4.val[i]'stored
    have within : i < (before.ip.host.v4.val.take before.ip.host.v4_len.val).length := by
      rw [List.length_take]
      exact Nat.lt_min.mpr ⟨withinArray, stored⟩
    have member : entry ∈ liveAddrs4 before.ip := by
      simpa only [liveAddrs4, List.getElem_take, entry] using
        (List.getElem_mem within)
    have address := v4 entry member
    have low := address.net_ne_zero
    have high := address.net_below_multicast
    have zero : entry.address ≠ 0#u32 := by
      intro eq
      rw [eq] at low
      exact low (by decide)
    have max : entry.address ≠ core.num.U32.MAX := by
      intro eq
      rw [eq] at high
      exact (by decide : ¬ (core.num.U32.MAX.val / 16777216 < 224)) high
    have group : entry.address.val / 268435456 ≠ 14 := by omega
    refine ⟨zero, ?_⟩
    change group4 entry.address = ok false
    simp [UdpEffect.group4_eq, UdpEffect.isGroup4, group, max]
  · intro i withinArray stored _
    have within : i < (before.ip.host.v6.val.take before.ip.host.v6_len.val).length := by
      rw [List.length_take]
      exact Nat.lt_min.mpr ⟨withinArray, stored⟩
    have member : before.ip.host.v6.val[i]'stored ∈ liveAddrs6 before.ip := by
      simpa only [liveAddrs6, List.getElem_take] using (List.getElem_mem within)
    simp only [UdpEffect.group6_eq, UdpEffect.isGroup6, v6 _ member, decide_false]

/-- The native IP relation supplies the valid address readback consumed by
the stack's UDP source copy. -/
theorem IpEvolvedRel.stack_copied_udpSourcesValid
    {R MB : Usize} {c : fictionet_layer_ip.Config} {e4 : List Cidr4}
    {g4 : List U32} {g6 : List U128} {six : FictionetSpec.Ip.Host.Whole.Six}
    {ctor : FictionetSpec.Ip.Host.Whole.State → Prop}
    {before out : Stack R MB} {log : List IpEvolvedEv} {h : List IpEv}
    (related : IpEvolvedRel c e4 g4 g6 six ctor before.ip log h)
    (returned : Stack.copied before = ok out) :
    StackUdpSourcesValid out := by
  obtain ⟨_, _, _, _, _, _, atIp⟩ := related
  obtain ⟨s4, reads4, _, take4⟩ := atIp.inv.addr4
  obtain ⟨s6, reads6, _, take6⟩ := atIp.inv.addr6
  have read4 : s4 = before.ip.host.v4.to_slice := (Library.ok_inj reads4).symm
  have read6 : s6 = before.ip.host.v6.to_slice := (Library.ok_inj reads6).symm
  subst s4
  subst s6
  rw [Array.val_to_slice] at take4 take6
  exact stack_copied_udpSourcesValid_of_readback (by rw [atIp.inv.cfgEq]; exact atIp.inv.anyIpOff)
    (by simpa only [liveAddrs4, take4] using atIp.inv.cfgOk.addrs4_ok)
    (by simpa only [liveAddrs6, take6] using fun e he => (atIp.inv.cfgOk.addrs6_ok e he).2.1)
    returned

#print axioms StackUdpSourcesValid.targetCfgOk
#print axioms stagedUdpSyncBatchStep_of_evolvedUdp
#print axioms stack_copied_udpSourcesValid_of_readback
#print axioms IpEvolvedRel.stack_copied_udpSourcesValid

end StackGlue.Poll
