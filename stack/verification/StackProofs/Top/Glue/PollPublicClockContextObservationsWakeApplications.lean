import StackProofs.Top.Glue.PollPublicClockContextObservationsWakeReached
import StackProofs.Top.Glue.PollUdpRetainedBundleSequence

/-! # The public wake reads from the native constructors

The TCP, UDP, Link and IP layers come from their constructors, and every later
state from recorded public calls. Nothing is asked of the timestamp. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim UdpLayerRfc
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst

/-- A builder that installs the device MTU before its socket set: both wake reads are
observed after any recorded sequence of public calls. -/
theorem public_wake_observed_warm
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {IpEvent : Type}
    {ipRfc : Rfc IpEvent Whole.Below Whole.Up Whole.FromTransport Whole.Down}
    {ipRel : StackDriven.IpState R MB → List IpEvent → List PollIpEv → Prop}
    {ipEvidence : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws TcpMem)
    (udpLaws : UdpStorageLaws UdpMem)
    (udpAddresses : UdpAddressesLawful udp)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new TcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey TcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (linkHands : ∀ {cfg : _root_.Link.Calls.Config}, cfg.deviceMtu = s.cx.device_ip_mtu.val →
      HandsOff (fun u h => ∃ l, configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium u l h)
        (evidenceOk ipEvidence))
    (ipSpec : IpAdmittedClockSpec R MB ipRfc RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp ipRel
      (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized true ipEvidence
      (some (fun st => Last6Fresh (liveRoutes6 st) st)))
    (ipStart : ipRel s.stack.ip [] [])
    (ipBoundary : IpBoundaryWitness R MB ipRel)
    (v6FromBelow : s.cx.device_ip_mtu.val < 1280 →
      ∀ {u l h pr dg a b}, ipRel u l h →
        (Ev.up (.record (.Upward (.Transport pr dg))) : PollIpEv) ∈ h →
        dg.endpoints = .V6 a b →
        ∃ bytes mc, (Ev.below (.Packet (.Ipv6 bytes mc)) : PollIpEv) ∈ h)
    (acquireEvent : Bool → IpEvent)
    (ipAcquire : IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        fictionet_layer_ip.Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip
          (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      acquireEvent RfcFormIpReading.IpCall.acquiring ipRel)
    (ipConfigure : IpConfigureCommitStep (R := R) (MB := MB) ipRel)
    (ipCommitReadback : ∀ {ip log history}, ipRel ip log history →
      IpNativeLiveBounds ip ∧ ∃ frames, IpLayerQueue.Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp frames)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      ipRel source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (ipPayload : ∀ {ip log history}, ipRel ip log history → IpPayloadFitsMtu ip)
    (ipMtu : ∀ {ip log history}, ipRel ip log history → ip.host.config.mtu.val = s.cx.device_ip_mtu.val)
    {after : State} (calls : NativeMixedDeferredCalls driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ after)
    (tagged : calls.TcpHandlesTagged) :
    PublicWakeObserved tcp udp after.ifaceState after.sockets := by
  obtain ⟨c₀, n, facts₀, udpPack, sendFacts, _, relation⟩ :=
    retainedUdpPackFromNew_of_storage UdpMem udpLaws udpCfg udpHost udpArenas udpState startUdp
  obtain ⟨cfg, link, pack, linkMtu, linkEq, _, _, related, advanced⟩ :=
    configuredLinkBundlePack_of_iface_new ifaceNew
  have hands : HandsOff (fun u h => ∃ l, pack.Rel₁ u l h) (evidenceOk ipEvidence) := by
    rw [related]
    exact linkHands linkMtu
  rw [StackHeadlineJoin.ipBackUp_eq_pairBack] at ipSpec
  obtain ⟨bundle, _, _, _, seed⟩ :=
    admitted_joined_seed_at_ip_evidence tcpLaws ifaceNew startTcp installed onDevice sockNew
      pack linkEq advanced hands ipSpec ipStart ipBoundary v6FromBelow udpPack
  have linkLaws : LinkStagedClockLaws R MB pack.Rel₁ :=
    related.symm ▸ configuredLinkStagedClockLaws R MB cfg s.cx.device_ip_mtu s.stack.link.medium
  let laws : RouteLifecycleBatchLaws R MB tcp udp s.cx.device_ip_mtu false pack.Rel₁ ipRel
      (TcpLayerTopJoin.OpenResolutionRelWithSettle TcpMem tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      udpPack.Rel₄ (fun sk => UdpSocketTableInv udp sk.udp) := by
    rw [relation]
    exact retainedUdpRouteLifecycleBatchLaws_openTcp tcpLaws linkLaws acquireEvent ipAcquire ipConfigure
      ipCommitReadback udpLaws udpAddresses sendFacts
  have table := (udpSocketTableInv_of_new udpLaws.rows entries startUdp sockNew).1
  obtain ⟨_, _, live, _, _, _⟩ := pollLiveState_of_new
    (api := openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
    (live := AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
    tcpLaws.rows udpLaws.rows ifaceNew startTcp installed onDevice startUdp sockNew
    ⟨admittedNativePollReady_of_new ifaceNew (table.toSocketReady (_tcp := tcp)), rfl,
      table, Or.inl seed.outerInv⟩
  obtain ⟨medium, bareMtu, ether⟩ :=
    configuredLink_ip_admission_at_device_mtu (ipRel := ipRel) linkMtu related ipMtu
  have sound := tcp_poll_ready_of_live (s := (⟨s, dev', ss⟩ : State)) (fun rel => tcp_host_sound_of_open_resolution rel) live
  exact (public_wake_observed_after_calls tcpLaws.rows udpLaws tcpEntriesLaw (TcpLayerTopInv.bufLaw tcpLaws) tcpBufInj
    (fun rel read => open_resolution_rows_ringWf rel read) laws entries copyValid
    header_plus_ip_max_le_usize_max configured_ipHeaderBound
    (fun ready₁ ready₂ => medium ready₁ ready₂) ipPayload
    (fun isIp linkLive ipLive => bareMtu isIp linkLive ipLive)
    (fun isEth linkLive => ether isEth linkLive) (fun rel => tcp_host_sound_of_open_resolution rel)
    live (InstalledRoutesFrom.of_context (installedContextRoutes_of_iface_new ifaceNew))
    (tcpTableReady_of_new tcpLaws.rows tcpEntriesLaw startTcp installed onDevice sockNew sound.sound) calls tagged).2

/-- A builder that installs the device MTU at its first poll: both wake reads are
observed after any TCP setup before that poll. -/
theorem public_wake_observed_cold_startup
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {IpEvent : Type}
    {ipRfc : Rfc IpEvent Whole.Below Whole.Up Whole.FromTransport Whole.Down}
    {ipRel : StackDriven.IpState R MB → List IpEvent → List PollIpEv → Prop}
    {ipEvidence : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws TcpMem)
    (udpLaws : UdpStorageLaws UdpMem)
    (udpAddresses : UdpAddressesLawful udp)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (cold : BuilderColdStart driver tcp udp address linkSources ports dev dev' now
      id tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁ tcpEntries
      udpCfg udpHost udpArenas udpState udpEntries caps s ss)
    (linkHands : ∀ {cfg : _root_.Link.Calls.Config}, cfg.deviceMtu = s.cx.device_ip_mtu.val →
      HandsOff (fun u h => ∃ l, configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium u l h)
        (evidenceOk ipEvidence))
    (ipSpec : IpAdmittedClockSpec R MB ipRfc RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp ipRel
      (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized true ipEvidence
      (some (fun st => Last6Fresh (liveRoutes6 st) st)))
    (ipStart : ipRel s.stack.ip [] [])
    (ipBoundary : IpBoundaryWitness R MB ipRel)
    (v6FromBelow : s.cx.device_ip_mtu.val < 1280 →
      ∀ {u l h pr dg a b}, ipRel u l h →
        (Ev.up (.record (.Upward (.Transport pr dg))) : PollIpEv) ∈ h →
        dg.endpoints = .V6 a b →
        ∃ bytes mc, (Ev.below (.Packet (.Ipv6 bytes mc)) : PollIpEv) ∈ h)
    (acquireEvent : Bool → IpEvent)
    (ipAcquire : IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        fictionet_layer_ip.Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip
          (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      acquireEvent RfcFormIpReading.IpCall.acquiring ipRel)
    (ipConfigure : IpConfigureCommitStep (R := R) (MB := MB) ipRel)
    (ipCommitReadback : ∀ {ip log history}, ipRel ip log history →
      IpNativeLiveBounds ip ∧ ∃ frames, IpLayerQueue.Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp frames)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      ipRel source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    {after : State} (startup : NativeMixedDeferredCalls driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ after)
    (shape : startup.IsTcpStartup) (tagged : startup.TcpHandlesTagged) :
    PublicWakeObserved tcp udp after.ifaceState after.sockets := by
  obtain ⟨c₀, n, facts₀, udpPack, sendFacts, _, relation⟩ :=
    retainedUdpPackFromNew_of_storage UdpMem udpLaws udpCfg udpHost udpArenas udpState cold.startUdp
  obtain ⟨cfg, _, pack, bundle, _, _, _, linkMtu, _, related, seed⟩ :=
    admitted_joined_seed_of_builder_cold_at_ip_evidence tcpLaws cold linkHands ipSpec ipStart
      ipBoundary v6FromBelow udpPack
  have linkLaws : LinkStagedClockLaws R MB pack.Rel₁ :=
    related.symm ▸ configuredLinkStagedClockLaws R MB cfg s.cx.device_ip_mtu s.stack.link.medium
  let laws : RouteLifecycleBatchLaws R MB tcp udp s.cx.device_ip_mtu false pack.Rel₁ ipRel
      (TcpLayerTopJoin.OpenResolutionRelWithSettle TcpMem tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      udpPack.Rel₄ (fun sk => UdpSocketTableInv udp sk.udp) := by
    rw [relation]
    exact retainedUdpRouteLifecycleBatchLaws_openTcp tcpLaws linkLaws acquireEvent ipAcquire ipConfigure
      ipCommitReadback udpLaws udpAddresses sendFacts
  have onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu =
      ok { tcp₁ with device_mtu := s.cx.device_ip_mtu } := rfl
  have sockSized := socketSet_new_with_tcp_mtu s.cx.device_ip_mtu cold.sockNew
  have table := (udpSocketTableInv_of_new udpLaws.rows entries cold.startUdp sockSized).1
  obtain ⟨_, _, live, _, _, _⟩ := pollLiveState_of_new
    (api := openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
    (live := AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
    tcpLaws.rows udpLaws.rows cold.ifaceNew cold.startTcp cold.installed onDevice cold.startUdp sockSized
    ⟨admittedNativePollReady_of_new cold.ifaceNew (table.toSocketReady (_tcp := tcp)), rfl,
      table, Or.inl seed.outerInv⟩
  have ctor := initial_sockets_of_builder_cold tcpLaws.rows udpLaws.rows entries cold
  have sized := (tcp_poll_ready_of_live (s := (⟨s, dev', withTcpMtu ss s.cx.device_ip_mtu⟩ : State))
    (fun rel => tcp_host_sound_of_open_resolution rel) live).sound
  have tcpTable := tcpTableReady_of_new (deviceMtu := tcp₁.device_mtu) tcpLaws.rows tcpEntriesLaw cold.startTcp
    cold.installed rfl cold.sockNew ⟨sized.counted, sized.clock, sized.ring, sized.order⟩
  exact (public_wake_observed_after_startup tcpLaws.rows udpLaws tcpEntriesLaw laws copyValid live
    ctor.2.2.2.2.2.1 tcpTable startup shape tagged).2

/-- The same builder after its first poll and any recorded sequence of public calls. -/
theorem public_wake_observed_cold
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {IpEvent : Type}
    {ipRfc : Rfc IpEvent Whole.Below Whole.Up Whole.FromTransport Whole.Down}
    {ipRel : StackDriven.IpState R MB → List IpEvent → List PollIpEv → Prop}
    {ipEvidence : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws TcpMem)
    (udpLaws : UdpStorageLaws UdpMem)
    (udpAddresses : UdpAddressesLawful udp)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (cold : BuilderColdStart driver tcp udp address linkSources ports dev dev' now
      id tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁ tcpEntries
      udpCfg udpHost udpArenas udpState udpEntries caps s ss)
    (linkHands : ∀ {cfg : _root_.Link.Calls.Config}, cfg.deviceMtu = s.cx.device_ip_mtu.val →
      HandsOff (fun u h => ∃ l, configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium u l h)
        (evidenceOk ipEvidence))
    (ipSpec : IpAdmittedClockSpec R MB ipRfc RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp ipRel
      (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized true ipEvidence
      (some (fun st => Last6Fresh (liveRoutes6 st) st)))
    (ipStart : ipRel s.stack.ip [] [])
    (ipBoundary : IpBoundaryWitness R MB ipRel)
    (v6FromBelow : s.cx.device_ip_mtu.val < 1280 →
      ∀ {u l h pr dg a b}, ipRel u l h →
        (Ev.up (.record (.Upward (.Transport pr dg))) : PollIpEv) ∈ h →
        dg.endpoints = .V6 a b →
        ∃ bytes mc, (Ev.below (.Packet (.Ipv6 bytes mc)) : PollIpEv) ∈ h)
    (acquireEvent : Bool → IpEvent)
    (ipAcquire : IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        fictionet_layer_ip.Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip
          (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      acquireEvent RfcFormIpReading.IpCall.acquiring ipRel)
    (ipConfigure : IpConfigureCommitStep (R := R) (MB := MB) ipRel)
    (ipCommitReadback : ∀ {ip log history}, ipRel ip log history →
      IpNativeLiveBounds ip ∧ ∃ frames, IpLayerQueue.Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp frames)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      ipRel source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (ipPayload : ∀ {ip log history}, ipRel ip log history → IpPayloadFitsMtu ip)
    (ipMtu : ∀ {ip log history}, ipRel ip log history → ip.host.config.mtu.val = s.cx.device_ip_mtu.val)
    {ready firstOut after : State} {firstTime : time.Instant} {firstAnswer : iface.PollResult}
    (startup : NativeMixedDeferredCalls driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ ready)
    (shape : startup.IsTcpStartup) (startupTagged : startup.TcpHandlesTagged)
    (first : iface.InterfaceOf.poll driver tcp udp ready.ifaceState firstTime ready.dev ready.sockets =
      ok (firstAnswer, firstOut.toTuple))
    (calls : NativeMixedDeferredCalls driver tcp udp s.cx.device_ip_mtu firstOut after)
    (tagged : calls.TcpHandlesTagged) :
    PublicWakeObserved tcp udp after.ifaceState after.sockets := by
  obtain ⟨c₀, n, facts₀, udpPack, sendFacts, _, relation⟩ :=
    retainedUdpPackFromNew_of_storage UdpMem udpLaws udpCfg udpHost udpArenas udpState cold.startUdp
  obtain ⟨cfg, _, pack, bundle, _, _, _, linkMtu, _, related, seed⟩ :=
    admitted_joined_seed_of_builder_cold_at_ip_evidence tcpLaws cold linkHands ipSpec ipStart
      ipBoundary v6FromBelow udpPack
  have linkLaws : LinkStagedClockLaws R MB pack.Rel₁ :=
    related.symm ▸ configuredLinkStagedClockLaws R MB cfg s.cx.device_ip_mtu s.stack.link.medium
  let laws : RouteLifecycleBatchLaws R MB tcp udp s.cx.device_ip_mtu false pack.Rel₁ ipRel
      (TcpLayerTopJoin.OpenResolutionRelWithSettle TcpMem tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      udpPack.Rel₄ (fun sk => UdpSocketTableInv udp sk.udp) := by
    rw [relation]
    exact retainedUdpRouteLifecycleBatchLaws_openTcp tcpLaws linkLaws acquireEvent ipAcquire ipConfigure
      ipCommitReadback udpLaws udpAddresses sendFacts
  have onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu =
      ok { tcp₁ with device_mtu := s.cx.device_ip_mtu } := rfl
  have sockSized := socketSet_new_with_tcp_mtu s.cx.device_ip_mtu cold.sockNew
  have table := (udpSocketTableInv_of_new udpLaws.rows entries cold.startUdp sockSized).1
  obtain ⟨_, _, live, _, _, _⟩ := pollLiveState_of_new
    (api := openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
    (live := AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
    tcpLaws.rows udpLaws.rows cold.ifaceNew cold.startTcp cold.installed onDevice cold.startUdp sockSized
    ⟨admittedNativePollReady_of_new cold.ifaceNew (table.toSocketReady (_tcp := tcp)), rfl,
      table, Or.inl seed.outerInv⟩
  have ctor := initial_sockets_of_builder_cold tcpLaws.rows udpLaws.rows entries cold
  have sized := (tcp_poll_ready_of_live (s := (⟨s, dev', withTcpMtu ss s.cx.device_ip_mtu⟩ : State))
    (fun rel => tcp_host_sound_of_open_resolution rel) live).sound
  have tcpTable := tcpTableReady_of_new (deviceMtu := tcp₁.device_mtu) tcpLaws.rows tcpEntriesLaw cold.startTcp
    cold.installed rfl cold.sockNew ⟨sized.counted, sized.clock, sized.ring, sized.order⟩
  obtain ⟨medium, bareMtu, ether⟩ :=
    configuredLink_ip_admission_at_device_mtu (ipRel := ipRel) linkMtu related ipMtu
  exact (public_wake_observed_after_first_poll tcpLaws.rows udpLaws tcpEntriesLaw (TcpLayerTopInv.bufLaw tcpLaws) tcpBufInj
    (fun rel read => open_resolution_rows_ringWf rel read) laws entries copyValid
    header_plus_ip_max_le_usize_max configured_ipHeaderBound
    (fun ready₁ ready₂ => medium ready₁ ready₂) ipPayload
    (fun isIp linkLive ipLive => bareMtu isIp linkLive ipLive)
    (fun isEth linkLive => ether isEth linkLive) (fun rel => tcp_host_sound_of_open_resolution rel)
    live ctor.2.2.2.2.2.1 (by rw [ctor.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; decide)
    (InstalledRoutesFrom.of_context (installedContextRoutes_of_iface_new cold.ifaceNew)) tcpTable startup shape
    startupTagged first calls tagged).2

#print axioms public_wake_observed_warm
#print axioms public_wake_observed_cold_startup
#print axioms public_wake_observed_cold

end StackGlue.Poll
