import StackProofs.Top.Glue.PollConfiguredNativeAdmissionCore
import StackProofs.Top.Glue.PollConfiguredUdpBundle
import StackProofs.Top.Glue.PollConfiguredIpCommit
import StackProofs.Top.Glue.PollEntryIpNativeMinMtu
import StackProofs.Top.Glue.Maintenance
import StackProofs.Top.Glue.PollEntryUdpConfiguredAdmission

/-! Connect native UDP socket synchronization to the evolving poll bundle. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_udp fictionet_layer_ip
open UdpLayerSim UdpLayerTop StackEffect.StorageSliceVec IpLayerHost IpLayerTop
open FictionetSpec.Ip.Host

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

/-- Compatibility is checked against the modeled queue reached by the two
native error drains and size update in this synchronization call. -/
def NativeUdpSyncSurvivorsCompatible
    {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c : Cfg) (facts : Udp.Host.Facts) (n : Usize) : Prop :=
  let mem := udp.fictionet_layer_udpmemoryMemoryInst
  ∀ {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {log history q tagged addrs uPre uSized uDrained uChecked tMtu log' history' q' pending},
    LowerStackReady s.stack → PrefixUdp.socketReady udp ss → StackUdpSourcesValid s.stack →
    UdpConfiguredStable mem c facts n ss.udp.udp log history q tagged →
    SyncSocketsSlowSteps tcp udp s ss ss' addrs uPre uSized uDrained uChecked tMtu →
    UdpConfiguredRel mem c facts n uDrained log' history' q' pending →
    HasPendingSources mem c uDrained q' (Machines.Calls.ups (projectUdpHistory history')) n pending
      s.stack.sources.1 s.stack.sources.2 (addressListsOf s.stack.addresses) →
    (∀ p ∈ q'.res.udp.sending, p ∈ q.res.udp.sending) →
    QueueSourcesCompatible (nativeUdpSourceTarget s.stack (cfgWithLive c q'.live)) q'.res.udp

/-- Replay the source update using the compatibility of the surviving sends. -/
theorem stagedUdpSyncBatchStep_of_evolvedUdp_survivors
    {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (layerFacts : LayerFactsOf c facts)
    (compatible : NativeUdpSyncSurvivorsCompatible (R := R) (MB := MB) tcp udp c facts n) :
    StagedUdpSyncBatchStepWhen tcp udp (StackUdpSourcesValid (R := R) (MB := MB))
      (UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c facts n) := by
  intro s ss ss' history ready socket sources ⟨log, stable⟩ returned
  obtain ⟨events, reports, kept, _⟩ :=
    sync_sockets_slow_preserves_evolved_udp_survivors storage layerFacts stable
      (fun _ wrote => addresses _ _ _ wrote)
      (fun state => sources.targetCfgOk state.body.sim.config.cfg_ok.min_receive_buffer)
      (compatible ready socket sources) initControl returned
  exact ⟨reports, log ++ events, kept⟩

/-- Use reached native source validity together with queue compatibility at the
actual socket synchronization return. -/
theorem stagedUdpSyncBatchStep_of_evolvedUdp_sources
    {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (layerFacts : LayerFactsOf c facts)
    (queuedSources : ∀ {s : iface.InterfaceOf R MB}
      {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {log history q tagged},
      LowerStackReady s.stack → PrefixUdp.socketReady udp ss → StackUdpSourcesValid s.stack →
      UdpConfiguredStable udp.fictionet_layer_udpmemoryMemoryInst
        c facts n ss.udp.udp log history q tagged →
      iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss' →
      QueueSourcesCompatible (nativeUdpSourceTarget s.stack (cfgWithLive c q.live)) q.res.udp) :
    StagedUdpSyncBatchStepWhen tcp udp (StackUdpSourcesValid (R := R) (MB := MB))
      (UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c facts n) := by
  intro s ss ss' history ready socket sources ⟨log, stable⟩ returned
  obtain ⟨events, reports, kept, _⟩ :=
    sync_sockets_slow_preserves_evolved_udp storage layerFacts stable
      (fun _ wrote => addresses _ _ _ wrote)
      (fun state => ⟨sources.targetCfgOk state.body.sim.config.cfg_ok.min_receive_buffer,
        queuedSources ready socket sources state returned⟩)
      initControl returned
  exact ⟨reports, log ++ events, kept⟩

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
  exact stagedUdpSyncBatchStep_of_evolvedUdp_sources storage addresses layerFacts
    (fun lower sockets _ state _ => queuedSources lower sockets state)
    ready socket (readySources ready socket stable) ⟨log, stable⟩ returned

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

/-- A native IP invariant supplies the valid address readback consumed by the
stack's UDP source copy, at any supported device MTU. -/
theorem IpNativeEvolvedInv.stack_copied_udpSourcesValid
    {R MB : Usize} {c : fictionet_layer_ip.Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {before out : Stack R MB} {q : Whole.State}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 before.ip q)
    (returned : Stack.copied before = ok out) :
    StackUdpSourcesValid out := by
  obtain ⟨s4, reads4, _, take4⟩ := inv.addr4
  obtain ⟨s6, reads6, _, take6⟩ := inv.addr6
  have read4 : s4 = before.ip.host.v4.to_slice := (Library.ok_inj reads4).symm
  have read6 : s6 = before.ip.host.v6.to_slice := (Library.ok_inj reads6).symm
  subst s4
  subst s6
  rw [Array.val_to_slice] at take4 take6
  exact stack_copied_udpSourcesValid_of_readback (by rw [inv.cfgEq]; exact inv.anyIpOff)
    (by simpa only [liveAddrs4, take4] using inv.cfgOk.addrs4_ok)
    (by simpa only [liveAddrs6, take6] using fun e he => (inv.cfgOk.addrs6_ok e he).2.1)
    returned

theorem IpNativeEvolvedRel.stack_copied_udpSourcesValid
    {R MB : Usize} {c : fictionet_layer_ip.Config} {e4 : List Cidr4}
    {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {log : List IpEvolvedEv} {h : List IpEv}
    (related : IpNativeEvolvedRel c e4 g4 g6 six ctor before.ip log h)
    (returned : Stack.copied before = ok out) :
    StackUdpSourcesValid out := by
  obtain ⟨_, _, _, _, _, _, atIp⟩ := related
  exact atIp.inv.stack_copied_udpSourcesValid returned

/-- The evolved relation has the same native address evidence. -/
theorem IpEvolvedRel.stack_copied_udpSourcesValid
    {R MB : Usize} {c : fictionet_layer_ip.Config} {e4 : List Cidr4}
    {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {log : List IpEvolvedEv} {h : List IpEv}
    (related : IpEvolvedRel c e4 g4 g6 six ctor before.ip log h)
    (returned : Stack.copied before = ok out) :
    StackUdpSourcesValid out := by
  obtain ⟨_, _, _, _, _, _, atIp⟩ := related
  exact atIp.inv.toNative.stack_copied_udpSourcesValid returned

/-- Refreshing the Link scheduler leaves the cached UDP sources valid. -/
theorem StackUdpSourcesValid.sync_link_due
    {R MB : Usize} {before out : Stack R MB}
    (valid : StackUdpSourcesValid before)
    (returned : Stack.sync_link_due before = ok out) : StackUdpSourcesValid out := by
  rw [StackEffect.sync_link_due_eq] at returned
  split at returned <;> cases Library.ok_inj returned <;>
    exact ⟨valid.s4_not_group, valid.s6_not_group, valid.addrs4, valid.addrs6_not_group, valid.no_any_ip⟩

/-- Preserve source validity through the exact native route-configuration
result. The successful branch reads the returned IP state before the cache
copy. Rejection preserves the previous cache. -/
theorem StackUdpSourcesValid.configure
    {R MB : Usize} {before out : Stack R MB} {applied : Bool}
    {addrs4 : Std.Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Std.Array Cidr6 8#usize} {addrs6Len : Usize} {routing : Routing}
    (valid : StackUdpSourcesValid before)
    (returned : Stack.configure before addrs4 addrs4Len addrs6 addrs6Len routing = ok (applied, out))
    (copied : ∀ {source cached : Stack R MB}, source.ip = out.ip →
      Stack.copied source = ok cached → StackUdpSourcesValid cached) :
    StackUdpSourcesValid out := by
  cases applied with
  | false =>
    rw [(stack_configure_return_fields returned).1 rfl]
    exact valid
  | true =>
    obtain ⟨⟨steps⟩, _, _, _, _⟩ := stack_configure_factor returned
    have ipEq := StackConfigureSteps.hIpEq steps
    have refresh := StackConfigureSteps.hCopied steps
    have due := StackConfigureSteps.hSyncDue steps
    exact (copied ipEq.symm refresh).sync_link_due due

/-- A generation check either retains a valid cache or refreshes it by copying
the current IP address fields. -/
theorem sync6_preserves_cache
    {R MB : Usize} {before out : Stack R MB} {changed : Bool}
    {cache : Stack R MB → Prop} (valid : cache before)
    (returned : Stack.sync6 before = ok (changed, out))
    (copied : ∀ {cached}, Stack.copied before = ok cached → cache cached) :
    cache out := by
  rw [StackGlue.sync6_readback_eq] at returned
  obtain ⟨config, _, branch⟩ := Library.bind_ok_inv returned
  by_cases same : config.changes = before.generation
  · rw [ite_eq_left same, ok.injEq, Prod.mk.injEq] at branch
    rw [← branch.2]
    exact valid
  · rw [ite_eq_right same] at branch
    obtain ⟨cached, refreshed, tail⟩ := Library.bind_ok_inv branch
    rw [ok.injEq, Prod.mk.injEq] at tail
    rw [← tail.2]
    exact copied refreshed

theorem StackUdpSourcesValid.sync6
    {R MB : Usize} {before out : Stack R MB} {changed : Bool}
    (valid : StackUdpSourcesValid before)
    (returned : Stack.sync6 before = ok (changed, out))
    (copied : ∀ {cached}, Stack.copied before = ok cached → StackUdpSourcesValid cached) :
    StackUdpSourcesValid out :=
  sync6_preserves_cache valid returned copied

/-- Source validity after a configuration batch follows from the native IP
relation on the actual returned IP state. -/
theorem IpNativeEvolvedRel.configure_udpSourcesValid
    {R MB : Usize} {c : fictionet_layer_ip.Config} {e4 : List Cidr4}
    {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {applied : Bool} {log : List IpEvolvedEv} {h : List IpEv}
    {addrs4 : Std.Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Std.Array Cidr6 8#usize} {addrs6Len : Usize} {routing : Routing}
    (relatedOut : IpNativeEvolvedRel c e4 g4 g6 six ctor out.ip log h)
    (valid : StackUdpSourcesValid before)
    (returned : Stack.configure before addrs4 addrs4Len addrs6 addrs6Len routing = ok (applied, out)) :
    StackUdpSourcesValid out := by
  apply valid.configure returned
  intro source cached same copied
  rw [← same] at relatedOut
  exact relatedOut.stack_copied_udpSourcesValid copied

/-- The evolved IP commit replay supplies the post-configuration address
evidence directly from the relation before the native call. -/
theorem IpEvolvedRel.configure_udpSourcesValid
    {R MB : Usize} {c : fictionet_layer_ip.Config} {e4 : List Cidr4}
    {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {applied : Bool} {log : List IpEvolvedEv} {h : List IpEv}
    {addrs4 : Std.Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Std.Array Cidr6 8#usize} {addrs6Len : Usize} {routing : Routing}
    (related : IpEvolvedRel c e4 g4 g6 six ctor before.ip log h)
    (valid : StackUdpSourcesValid before)
    (returned : Stack.configure before addrs4 addrs4Len addrs6 addrs6Len routing = ok (applied, out)) :
    StackUdpSourcesValid out := by
  apply valid.configure returned
  intro source cached same copied
  have relatedOut := (related.configure_result returned).2.2.2.2
  rw [← same] at relatedOut
  exact relatedOut.stack_copied_udpSourcesValid copied

theorem IpNativeEvolvedRel.sync6_udpSourcesValid
    {R MB : Usize} {c : fictionet_layer_ip.Config} {e4 : List Cidr4}
    {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {changed : Bool} {log : List IpEvolvedEv} {h : List IpEv}
    (related : IpNativeEvolvedRel c e4 g4 g6 six ctor before.ip log h)
    (valid : StackUdpSourcesValid before)
    (returned : Stack.sync6 before = ok (changed, out)) :
    StackUdpSourcesValid out :=
  valid.sync6 returned (fun copied => related.stack_copied_udpSourcesValid copied)

#print axioms StackUdpSourcesValid.targetCfgOk
#print axioms stagedUdpSyncBatchStep_of_evolvedUdp
#print axioms stagedUdpSyncBatchStep_of_evolvedUdp_sources
#print axioms stagedUdpSyncBatchStep_of_evolvedUdp_survivors
#print axioms stack_copied_udpSourcesValid_of_readback
#print axioms IpNativeEvolvedInv.stack_copied_udpSourcesValid
#print axioms IpNativeEvolvedRel.stack_copied_udpSourcesValid
#print axioms IpEvolvedRel.stack_copied_udpSourcesValid
#print axioms StackUdpSourcesValid.sync_link_due
#print axioms StackUdpSourcesValid.configure
#print axioms StackUdpSourcesValid.sync6
#print axioms IpNativeEvolvedRel.configure_udpSourcesValid
#print axioms IpEvolvedRel.configure_udpSourcesValid
#print axioms IpNativeEvolvedRel.sync6_udpSourcesValid

end StackGlue.Poll
