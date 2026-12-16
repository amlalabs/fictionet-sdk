import StackProofs.Top.Glue.PollPublicBuilderStartupIpEvidence
import StackProofs.Top.Glue.PollConfiguredLinkIpAdmission

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

private def routed_application_batch_laws
    {deviceMtu : U32} {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {IpEvent UdpEvent : Type}
    {linkRel : StackDriven.LinkState → List LinkConfigEv → List PollLinkEv → Prop}
    {ipRel : StackDriven.IpState R MB → List IpEvent → List PollIpEv → Prop}
    {udpRel : fictionet_layer_udp.Udp UM U P Rows Addr → List UdpEvent → List UdpPullHistoryItem → Prop}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws TcpMem)
    (linkLaws : LinkStagedClockLaws R MB linkRel)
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
    (udpSync : StagedUdpSyncBatchStepWhenSocket (R := R) (MB := MB) tcp udp
      (fun st ss => StackUdpSourcesValid st ∧ UdpSocketTableInv udp ss.udp) udpRel) :
    RouteLifecycleBatchLaws R MB tcp udp deviceMtu false linkRel ipRel
      (TcpLayerTopJoin.OpenResolutionRelWithSettle TcpMem tcpLaws tcpCfg tcpKey cookieKey deviceMtu)
      udpRel (fun sk => UdpSocketTableInv udp sk.udp) where
  event := acquireEvent
  ipAcquire := ipAcquire
  ipConfigure := ipConfigure
  ipCommitReadback := ipCommitReadback
  linkLaws := linkLaws
  udpSyncBatch := udpSync
  fixedTcp := by
    intro _ _ _ _ h
    exact open_resolution_device_mtu h
  tcpSync := by simp

/-- Assemble the native cold constructor and layered poll contracts, then
replay the same recorded public calls through the real closing poll. -/
theorem admitted_cold_recorded_routed_application
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {IpEvent UdpEvent : Type}
    {ipRfc : Rfc IpEvent Whole.Below Whole.Up Whole.FromTransport Whole.Down}
    {ipRel : StackDriven.IpState R MB → List IpEvent → List PollIpEv → Prop}
    {ipEvidence : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
    {ready firstOut tailOut out : State}
    {firstTime finalTime : time.Instant} {firstAnswer finalAnswer : iface.PollResult}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws TcpMem)
    (udpLaws : UdpStorageLaws UdpMem)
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
    (udpPack : UdpBundlePack UdpMem udpState UdpEvent)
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
    (udpSync : StagedUdpSyncBatchStepWhenSocket (R := R) (MB := MB) tcp udp
      (fun st ss => StackUdpSourcesValid st ∧ UdpSocketTableInv udp ss.udp) udpPack.Rel₄)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      ipRel source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (ipPayload : ∀ {ip log history}, ipRel ip log history → IpPayloadFitsMtu ip)
    (ipMtu : ∀ {ip log history}, ipRel ip log history → ip.host.config.mtu.val = s.cx.device_ip_mtu.val)
    (startup : NativeMixedDeferredCalls driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ ready)
    (startupShape : startup.IsTcpStartup)
    (first : iface.InterfaceOf.poll driver tcp udp ready.ifaceState firstTime ready.dev ready.sockets =
      ok (firstAnswer, firstOut.toTuple))
    (calls : NativeMixedDeferredCalls driver tcp udp s.cx.device_ip_mtu firstOut tailOut)
    (finalPoll : iface.InterfaceOf.poll driver tcp udp tailOut.ifaceState finalTime tailOut.dev tailOut.sockets =
      ok (finalAnswer, out.toTuple)) :
    ∃ (linkCfg : _root_.Link.Calls.Config) (link : StackDriven.LinkState)
      (linkPack : LinkBundlePack link s.cx.device_ip_mtu LinkConfigEv),
    ∃ bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      linkPack.r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor s.cx.device_ip_mtu)
      RfcFormIpReading.ipBack linkPack.Rel₁ _root_.Link.Calls.linkSized
      (_root_.Link.Calls.linkSizedDownFor s.cx.device_ip_mtu)
      ipRfc RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen TcpProtoSpec.HostCalls.tcpBack
      ipRel (fun rq n => n = rq.payload.val) true ipEvidence
      (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
      TcpLayerTopJoin.tcpReadingWithSettle TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle TcpMem tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      false (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence s.cx.device_ip_mtu))
      udpPack.r₄ UdpLayerTop.udpPullReading Udp.maxLength udpPack.Rel₄ false (some Udp.Host.udpArrivalEvidence)
      (preAdvanceView s (withTcpMtu ss s.cx.device_ip_mtu) link)
      (some (fun st => Last6Fresh (liveRoutes6 st) st)),
    ∃ (linkLaws : LinkStagedClockLaws R MB linkPack.Rel₁) (ctrlOut : Control) (final : Layers)
      (appliedAfter : iface.Addressing),
      dev' = dev ∧ 68 ≤ s.cx.device_ip_mtu.val ∧ s.cx.device_ip_mtu.val ≤ 65535 ∧
      linkCfg.deviceMtu = s.cx.device_ip_mtu.val ∧ linkPack.r₁ = linkConfigRfc linkCfg ∧
      linkPack.Rel₁ = configuredLinkRelForMedium linkCfg s.cx.device_ip_mtu s.stack.link.medium ∧
      (startup.append (.mixed (.poll firstTime firstAnswer first)
        (calls.append (.mixed (.poll finalTime finalAnswer finalPoll) (.nil out))))).Observations ∧
      PublicGrantPollStepObservation driver tcp udp ready firstOut firstTime firstAnswer ∧
      PublicGrantPollStepObservation driver tcp udp tailOut out finalTime finalAnswer ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp)
        ⟨s, dev', ss⟩ s.cx.addressing out appliedAfter ∧
      InstalledRoutesFrom out.ifaceState appliedAfter ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedRouteLifecycleStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        (joinedView s (withTcpMtu ss s.cx.device_ip_mtu) initControl) out.ifaceState out.sockets ctrlOut final ∧
      AdmittedLayerStatesLive bundle final := by
  obtain ⟨cfg, link, pack, bundle, devEq, minMtu, maxMtu, linkMtu, form, related, seed⟩ :=
    admitted_joined_seed_of_builder_cold_at_ip_evidence tcpLaws cold linkHands ipSpec ipStart
      ipBoundary v6FromBelow udpPack
  have linkLaws : LinkStagedClockLaws R MB pack.Rel₁ :=
    related.symm ▸ configuredLinkStagedClockLaws R MB cfg s.cx.device_ip_mtu s.stack.link.medium
  let laws := routed_application_batch_laws (deviceMtu := s.cx.device_ip_mtu)
    (tcpCfg := tcpCfg) (tcpKey := tcpKey) (cookieKey := cookieKey)
    tcpLaws linkLaws acquireEvent ipAcquire ipConfigure ipCommitReadback udpSync
  obtain ⟨medium, bareMtu, ether⟩ :=
    configuredLink_ip_admission_at_device_mtu (ipRel := ipRel) linkMtu related ipMtu
  obtain ⟨ctrlOut, final, appliedAfter, _, observed, firstObs, lastObs, history, routes, live, states⟩ :=
    builder_cold_tcp_startup_then_recorded_calls_at_reached_clock (bundle := bundle) tcpLaws.rows udpLaws
      tcpEntriesLaw (TcpLayerTopInv.bufLaw tcpLaws) tcpBufInj
      (fun rel read => open_resolution_rows_ringWf rel read) laws entries copyValid
      header_plus_ip_max_le_usize_max configured_ipHeaderBound
      (fun ready₁ ready₂ => medium ready₁ ready₂) ipPayload
      (fun isIp linkLive ipLive => bareMtu isIp linkLive ipLive)
      (fun isEth linkLive => ether isEth linkLive)
      cold seed startup startupShape first calls finalPoll
  exact ⟨cfg, link, pack, bundle, laws.linkLaws, ctrlOut, final, appliedAfter, devEq, minMtu, maxMtu, linkMtu,
    form, related, observed, firstObs, lastObs, history, routes, live, states⟩

/-- Replay a recorded sequence and a completed closing poll from the native
constructors that install the device MTU before building the socket set. -/
theorem admitted_warm_recorded_routed_application
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {IpEvent UdpEvent : Type}
    {ipRfc : Rfc IpEvent Whole.Below Whole.Up Whole.FromTransport Whole.Down}
    {ipRel : StackDriven.IpState R MB → List IpEvent → List PollIpEv → Prop}
    {ipEvidence : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
    {tailOut out : State}
    {finalTime : time.Instant} {finalAnswer : iface.PollResult}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws TcpMem)
    (udpLaws : UdpStorageLaws UdpMem)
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
    (udpPack : UdpBundlePack UdpMem udpState UdpEvent)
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
    (udpSync : StagedUdpSyncBatchStepWhenSocket (R := R) (MB := MB) tcp udp
      (fun st ss => StackUdpSourcesValid st ∧ UdpSocketTableInv udp ss.udp) udpPack.Rel₄)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      ipRel source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (ipPayload : ∀ {ip log history}, ipRel ip log history → IpPayloadFitsMtu ip)
    (ipMtu : ∀ {ip log history}, ipRel ip log history → ip.host.config.mtu.val = s.cx.device_ip_mtu.val)
    (calls : NativeMixedDeferredCalls driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ tailOut)
    (finalPoll : iface.InterfaceOf.poll driver tcp udp tailOut.ifaceState finalTime tailOut.dev tailOut.sockets =
      ok (finalAnswer, out.toTuple)) :
    ∃ (linkCfg : _root_.Link.Calls.Config) (link : StackDriven.LinkState)
      (linkPack : LinkBundlePack link s.cx.device_ip_mtu LinkConfigEv),
    ∃ bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      linkPack.r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor s.cx.device_ip_mtu)
      RfcFormIpReading.ipBack linkPack.Rel₁ _root_.Link.Calls.linkSized
      (_root_.Link.Calls.linkSizedDownFor s.cx.device_ip_mtu)
      ipRfc RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen TcpProtoSpec.HostCalls.tcpBack
      ipRel (fun rq n => n = rq.payload.val) true ipEvidence
      (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
      TcpLayerTopJoin.tcpReadingWithSettle TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle TcpMem tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      false (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence s.cx.device_ip_mtu))
      udpPack.r₄ UdpLayerTop.udpPullReading Udp.maxLength udpPack.Rel₄ false (some Udp.Host.udpArrivalEvidence)
      (preAdvanceView s ss link)
      (some (fun st => Last6Fresh (liveRoutes6 st) st)),
    ∃ (linkLaws : LinkStagedClockLaws R MB linkPack.Rel₁) (ctrlOut : Control) (final : Layers)
      (appliedAfter : iface.Addressing),
      dev' = dev ∧ 68 ≤ s.cx.device_ip_mtu.val ∧ s.cx.device_ip_mtu.val ≤ 65535 ∧
      linkCfg.deviceMtu = s.cx.device_ip_mtu.val ∧ linkPack.r₁ = linkConfigRfc linkCfg ∧
      linkPack.Rel₁ = configuredLinkRelForMedium linkCfg s.cx.device_ip_mtu s.stack.link.medium ∧
      (calls.append (.mixed (.poll finalTime finalAnswer finalPoll) (.nil out))).Observations ∧
      PublicGrantPollStepObservation driver tcp udp tailOut out finalTime finalAnswer ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp)
        ⟨s, dev', ss⟩ s.cx.addressing out appliedAfter ∧
      InstalledRoutesFrom out.ifaceState appliedAfter ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedRouteLifecycleStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        (joinedView s ss initControl) out.ifaceState out.sockets ctrlOut final ∧
      AdmittedLayerStatesLive bundle final := by
  obtain ⟨cfg, link, pack, linkMtu, linkEq, _, form, related, advanced⟩ :=
    configuredLinkBundlePack_of_iface_new ifaceNew
  have hands : HandsOff (fun u h => ∃ l, pack.Rel₁ u l h) (evidenceOk ipEvidence) := by
    rw [related]
    exact linkHands linkMtu
  rw [StackHeadlineJoin.ipBackUp_eq_pairBack] at ipSpec
  obtain ⟨bundle, devEq, minMtu, maxMtu, seed⟩ :=
    admitted_joined_seed_at_ip_evidence tcpLaws ifaceNew startTcp installed onDevice sockNew
      pack linkEq advanced hands ipSpec ipStart ipBoundary v6FromBelow udpPack
  have linkLaws : LinkStagedClockLaws R MB pack.Rel₁ :=
    related.symm ▸ configuredLinkStagedClockLaws R MB cfg s.cx.device_ip_mtu s.stack.link.medium
  let laws := routed_application_batch_laws (deviceMtu := s.cx.device_ip_mtu)
    (tcpCfg := tcpCfg) (tcpKey := tcpKey) (cookieKey := cookieKey)
    tcpLaws linkLaws acquireEvent ipAcquire ipConfigure ipCommitReadback udpSync
  have table := (udpSocketTableInv_of_new udpLaws.rows entries startUdp sockNew).1
  obtain ⟨_, _, live, _, _, _⟩ := pollLiveState_of_new
    (api := openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
    (live := AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
    tcpLaws.rows udpLaws.rows ifaceNew startTcp installed onDevice startUdp sockNew
    ⟨admittedNativePollReady_of_new ifaceNew (table.toSocketReady (_tcp := tcp)), rfl,
      table, Or.inl seed.outerInv⟩
  have initialRoutes : InstalledRoutesFrom s s.cx.addressing :=
    InstalledRoutesFrom.of_context (installedContextRoutes_of_iface_new ifaceNew)
  obtain ⟨medium, bareMtu, ether⟩ :=
    configuredLink_ip_admission_at_device_mtu (ipRel := ipRel) linkMtu related ipMtu
  obtain ⟨ctrlOut, final, appliedAfter, observed, lastObs, history, routes, finalLive, states⟩ :=
    admitted_recorded_mixed_deferred_calls_then_poll_at_reached_clock (bundle := bundle) tcpLaws.rows udpLaws
      tcpEntriesLaw (TcpLayerTopInv.bufLaw tcpLaws) tcpBufInj
      (fun rel read => open_resolution_rows_ringWf rel read) laws entries copyValid
      header_plus_ip_max_le_usize_max configured_ipHeaderBound
      (fun ready₁ ready₂ => medium ready₁ ready₂) ipPayload
      (fun isIp linkLive ipLive => bareMtu isIp linkLive ipLive)
      (fun isEth linkLive => ether isEth linkLive)
      live initialRoutes calls finalPoll
  exact ⟨cfg, link, pack, bundle, laws.linkLaws, ctrlOut, final, appliedAfter, devEq, minMtu, maxMtu, linkMtu,
    form, related, observed, lastObs, history, routes, finalLive, states⟩

#print axioms admitted_cold_recorded_routed_application
#print axioms admitted_warm_recorded_routed_application

end StackGlue.Poll
