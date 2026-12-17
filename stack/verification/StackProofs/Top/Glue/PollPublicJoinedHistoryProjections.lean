import StackProofs.Top.Glue.PollPublicBuilderRoutedApplication
import StackProofs.Top.Glue.PollPublicJoinedHistoryCompose

/-! Warm and cold builder consumers of the composed public history. Both start
at the state the native constructors returned, split the recorded calls at
one reached middle state, and read off the ordered call records, the route
provenance on both sides of the middle, the native poll observations and
the joined layer history at the closing poll. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackHeadlineJoin (ipUpRouted)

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

/-- Warm builder: split the recorded calls at one reached state. -/
theorem warm_builder_joined_history_at_middle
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
    {middle tailOut out : State}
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
    (prefixCalls : NativeMixedDeferredCalls driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ middle)
    (suffixCalls : NativeMixedDeferredCalls driver tcp udp s.cx.device_ip_mtu middle tailOut)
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
      (appliedMid appliedAfter : iface.Addressing),
      dev' = dev ∧ 68 ≤ s.cx.device_ip_mtu.val ∧ s.cx.device_ip_mtu.val ≤ 65535 ∧
      linkCfg.deviceMtu = s.cx.device_ip_mtu.val ∧ linkPack.r₁ = linkConfigRfc linkCfg ∧
      linkPack.Rel₁ = configuredLinkRelForMedium linkCfg s.cx.device_ip_mtu s.stack.link.medium ∧
      prefixCalls.Observations ∧
      (suffixCalls.append (.mixed (.poll finalTime finalAnswer finalPoll) (.nil out))).Observations ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp)
        ⟨s, dev', ss⟩ s.cx.addressing middle appliedMid ∧
      InstalledRoutesFrom middle.ifaceState appliedMid ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp)
        middle appliedMid out appliedAfter ∧
      InstalledRoutesFrom out.ifaceState appliedAfter ∧
      (prefixCalls.append
          (suffixCalls.append (.mixed (.poll finalTime finalAnswer finalPoll) (.nil out)))).records =
        prefixCalls.records ++ suffixCalls.records ++
          [.mixed (.poll finalTime finalAnswer finalPoll)] ∧
      (prefixCalls.append
          (suffixCalls.append (.mixed (.poll finalTime finalAnswer finalPoll) (.nil out)))).polls =
        prefixCalls.polls ++ suffixCalls.polls ++ [(finalTime, finalAnswer)] ∧
      (∀ record ∈ (prefixCalls.append
          (suffixCalls.append (.mixed (.poll finalTime finalAnswer finalPoll) (.nil out)))).records,
        record.PollObserved) ∧
      PublicGrantPollStepObservation driver tcp udp tailOut out finalTime finalAnswer ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedRouteLifecycleStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        (joinedView s ss initControl) out.ifaceState out.sockets ctrlOut final ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        linkPack.Rel₁ final.lower.lower g₁ h₁ ∧ ipRel final.lower.upper g₂ h₂ ∧
        TcpLayerTopJoin.OpenResolutionRelWithSettle TcpMem tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu
          final.upper.first g₃ h₃ ∧
        udpPack.Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined linkPack.r₁ _root_.Link.Calls.linkReading ipRfc RfcFormIpReading.ipReading
          g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer ipRfc RfcFormIpReading.ipReading
          (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
          TcpLayerTopJoin.tcpReadingWithSettle udpPack.r₄ UdpLayerTop.udpPullReading ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  obtain ⟨cfg, link, pack, bundle, linkLaws, ctrlOut, final, _, devEq, minMtu, maxMtu, linkMtu,
    form, related, observed, lastObs, _, _, finalLive, states⟩ :=
    admitted_warm_recorded_routed_application tcpLaws udpLaws tcpEntriesLaw tcpBufInj entries ifaceNew
      startTcp installed onDevice startUdp sockNew linkHands ipSpec ipStart ipBoundary v6FromBelow udpPack
      acquireEvent ipAcquire ipConfigure ipCommitReadback udpSync copyValid ipPayload ipMtu
      (prefixCalls.append suffixCalls) finalPoll
  rw [NativeMixedDeferredCalls.append_assoc] at observed
  obtain ⟨prefixObs, suffixObs⟩ := observed.split
  obtain ⟨appliedMid, prefixHist⟩ := prefixObs.toDeferred.appliedRoutesHistory s.cx.addressing
  obtain ⟨appliedAfter, suffixHist⟩ := suffixObs.toDeferred.appliedRoutesHistory appliedMid
  have initialRoutes : InstalledRoutesFrom s s.cx.addressing :=
    InstalledRoutesFrom.of_context (installedContextRoutes_of_iface_new ifaceNew)
  have midRoutes := prefixHist.keeps_routes_from initialRoutes
  obtain ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, rel₁, rel₂, rel₃, rel₄, joined, pair⟩ := states.unpacked
  refine ⟨cfg, link, pack, bundle, linkLaws, ctrlOut, final, appliedMid, appliedAfter, devEq, minMtu, maxMtu,
    linkMtu, form, related, prefixObs, suffixObs, prefixHist, midRoutes, suffixHist,
    suffixHist.keeps_routes_from midRoutes, ?_, ?_, NativeMixedDeferredCalls.pollsObserved _, lastObs,
    finalLive, states, g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, rel₁, rel₂, rel₃, rel₄, joined, pair⟩
  · simp only [NativeMixedDeferredCalls.records_append, List.append_assoc]
    rfl
  · simp only [NativeMixedDeferredCalls.polls_append, List.append_assoc]
    rfl

/-- Cold builder: the TCP startup calls and the first poll precede the middle. -/
theorem cold_builder_joined_history_at_middle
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
    {ready firstOut middle tailOut out : State}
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
    (prefixCalls : NativeMixedDeferredCalls driver tcp udp s.cx.device_ip_mtu firstOut middle)
    (suffixCalls : NativeMixedDeferredCalls driver tcp udp s.cx.device_ip_mtu middle tailOut)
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
      (appliedMid appliedAfter : iface.Addressing),
      dev' = dev ∧ 68 ≤ s.cx.device_ip_mtu.val ∧ s.cx.device_ip_mtu.val ≤ 65535 ∧
      linkCfg.deviceMtu = s.cx.device_ip_mtu.val ∧ linkPack.r₁ = linkConfigRfc linkCfg ∧
      linkPack.Rel₁ = configuredLinkRelForMedium linkCfg s.cx.device_ip_mtu s.stack.link.medium ∧
      (startup.append (.mixed (.poll firstTime firstAnswer first) prefixCalls)).Observations ∧
      (suffixCalls.append (.mixed (.poll finalTime finalAnswer finalPoll) (.nil out))).Observations ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp)
        ⟨s, dev', ss⟩ s.cx.addressing middle appliedMid ∧
      InstalledRoutesFrom middle.ifaceState appliedMid ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp)
        middle appliedMid out appliedAfter ∧
      InstalledRoutesFrom out.ifaceState appliedAfter ∧
      ((startup.append (.mixed (.poll firstTime firstAnswer first) prefixCalls)).append
          (suffixCalls.append (.mixed (.poll finalTime finalAnswer finalPoll) (.nil out)))).records =
        (startup.append (.mixed (.poll firstTime firstAnswer first) prefixCalls)).records ++ suffixCalls.records ++
          [.mixed (.poll finalTime finalAnswer finalPoll)] ∧
      ((startup.append (.mixed (.poll firstTime firstAnswer first) prefixCalls)).append
          (suffixCalls.append (.mixed (.poll finalTime finalAnswer finalPoll) (.nil out)))).polls =
        startup.polls ++ (firstTime, firstAnswer) :: prefixCalls.polls ++ suffixCalls.polls ++
          [(finalTime, finalAnswer)] ∧
      (∀ record ∈ ((startup.append (.mixed (.poll firstTime firstAnswer first) prefixCalls)).append
          (suffixCalls.append (.mixed (.poll finalTime finalAnswer finalPoll) (.nil out)))).records,
        record.PollObserved) ∧
      PublicGrantPollStepObservation driver tcp udp ready firstOut firstTime firstAnswer ∧
      PublicGrantPollStepObservation driver tcp udp tailOut out finalTime finalAnswer ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedRouteLifecycleStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        (joinedView s (withTcpMtu ss s.cx.device_ip_mtu) initControl) out.ifaceState out.sockets ctrlOut final ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        linkPack.Rel₁ final.lower.lower g₁ h₁ ∧ ipRel final.lower.upper g₂ h₂ ∧
        TcpLayerTopJoin.OpenResolutionRelWithSettle TcpMem tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu
          final.upper.first g₃ h₃ ∧
        udpPack.Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined linkPack.r₁ _root_.Link.Calls.linkReading ipRfc RfcFormIpReading.ipReading
          g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer ipRfc RfcFormIpReading.ipReading
          (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
          TcpLayerTopJoin.tcpReadingWithSettle udpPack.r₄ UdpLayerTop.udpPullReading ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  obtain ⟨cfg, link, pack, bundle, linkLaws, ctrlOut, final, _, devEq, minMtu, maxMtu, linkMtu,
    form, related, observed, firstObs, lastObs, _, _, finalLive, states⟩ :=
    admitted_cold_recorded_routed_application tcpLaws udpLaws tcpEntriesLaw tcpBufInj entries cold
      linkHands ipSpec ipStart ipBoundary v6FromBelow udpPack acquireEvent ipAcquire ipConfigure
      ipCommitReadback udpSync copyValid ipPayload ipMtu startup startupShape first
      (prefixCalls.append suffixCalls) finalPoll
  have split : startup.append (.mixed (.poll firstTime firstAnswer first)
        ((prefixCalls.append suffixCalls).append (.mixed (.poll finalTime finalAnswer finalPoll) (.nil out)))) =
      (startup.append (.mixed (.poll firstTime firstAnswer first) prefixCalls)).append
        (suffixCalls.append (.mixed (.poll finalTime finalAnswer finalPoll) (.nil out))) := by
    rw [NativeMixedDeferredCalls.append_assoc startup, NativeMixedDeferredCalls.append_assoc prefixCalls]
    rfl
  rw [split] at observed
  obtain ⟨prefixObs, suffixObs⟩ := observed.split
  obtain ⟨appliedMid, prefixHist⟩ := prefixObs.toDeferred.appliedRoutesHistory s.cx.addressing
  obtain ⟨appliedAfter, suffixHist⟩ := suffixObs.toDeferred.appliedRoutesHistory appliedMid
  have initialRoutes : InstalledRoutesFrom s s.cx.addressing :=
    InstalledRoutesFrom.of_context (installedContextRoutes_of_iface_new cold.ifaceNew)
  have midRoutes := prefixHist.keeps_routes_from initialRoutes
  obtain ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, rel₁, rel₂, rel₃, rel₄, joined, pair⟩ := states.unpacked
  refine ⟨cfg, link, pack, bundle, linkLaws, ctrlOut, final, appliedMid, appliedAfter, devEq, minMtu, maxMtu,
    linkMtu, form, related, prefixObs, suffixObs, prefixHist, midRoutes, suffixHist,
    suffixHist.keeps_routes_from midRoutes, ?_, ?_, NativeMixedDeferredCalls.pollsObserved _, firstObs, lastObs,
    finalLive, states, g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, rel₁, rel₂, rel₃, rel₄, joined, pair⟩
  · simp only [NativeMixedDeferredCalls.records_append, List.append_assoc]
    rfl
  · simp only [NativeMixedDeferredCalls.polls_append, List.append_assoc]
    rfl

#print axioms warm_builder_joined_history_at_middle
#print axioms cold_builder_joined_history_at_middle

end StackGlue.Poll
