import StackProofs.Top.Glue.PollUdpRetainedBundleSequence
import StackProofs.Top.Glue.PollConfiguredPublicApplicationsStorage

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim UdpLayerRfc
open TcpLayerTopJoin (tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D : Type} {driver : device.Device D}
variable (boot : Bootstrap)

local notation "TcpSockets" => vecTcpSocketsMemory
local notation "UdpSockets" => vecUdpSocketsMemory boot
local notation "TcpMem" => vecTcpMemory
local notation "UdpMem" => vecUdpMemory boot
local notation "State" => AppVecState R MB D
local notation "Layers" => Joined R MB Unit Unit (alloc.vec.Vec U8)
  (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
  (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)))
  (alloc.vec.Vec fictionet_layer_tcp.Owed) (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)
  (alloc.vec.Vec (fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8))) UdpAddresses

/-- Replay the cold public builder and its actual reached calls with owned socket storage. -/
theorem admitted_cold_recorded_routed_application_owned
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {IpEvent : Type}
    {ipRfc : Rfc IpEvent Whole.Below Whole.Up Whole.FromTransport Whole.Down}
    {ipRel : StackDriven.IpState R MB → List IpEvent → List PollIpEv → Prop}
    {ipEvidence : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
    {ready firstOut tailOut out : State}
    {firstTime finalTime : time.Instant} {firstAnswer finalAnswer : iface.PollResult}
    (cold : BuilderColdStart driver TcpSockets UdpSockets address linkSources ports dev dev' now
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
    (startup : NativeMixedDeferredCalls driver TcpSockets UdpSockets s.cx.device_ip_mtu ⟨s, dev', ss⟩ ready)
    (startupShape : startup.IsTcpStartup)
    (first : iface.InterfaceOf.poll driver TcpSockets UdpSockets ready.ifaceState firstTime ready.dev ready.sockets =
      ok (firstAnswer, firstOut.toTuple))
    (calls : NativeMixedDeferredCalls driver TcpSockets UdpSockets s.cx.device_ip_mtu firstOut tailOut)
    (finalPoll : iface.InterfaceOf.poll driver TcpSockets UdpSockets tailOut.ifaceState finalTime tailOut.dev tailOut.sockets =
      ok (finalAnswer, out.toTuple)) :
    ∃ (c₀ : Cfg) (n : Usize) (facts₀ : Udp.Host.Facts)
      (linkCfg : _root_.Link.Calls.Config) (link : StackDriven.LinkState)
      (linkPack : LinkBundlePack link s.cx.device_ip_mtu LinkConfigEv),
    ∃ bundle : AdmittedClockJoinedBundle R MB TcpSockets UdpSockets
      (tcpHostApiWithSettleOn TcpMem s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      linkPack.r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor s.cx.device_ip_mtu)
      RfcFormIpReading.ipBack linkPack.Rel₁ _root_.Link.Calls.linkSized
      (_root_.Link.Calls.linkSizedDownFor s.cx.device_ip_mtu)
      ipRfc RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen TcpProtoSpec.HostCalls.tcpBack
      ipRel (fun rq n => n = rq.payload.val) true ipEvidence
      (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
      TcpLayerTopJoin.tcpReadingWithSettle TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle TcpMem vecTcpStorageLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      false (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence s.cx.device_ip_mtu))
      (retainedUdpForm facts₀ c₀) UdpLayerTop.udpPullReading Udp.maxLength
      (RetainedUdpBundleRel UdpMem c₀ facts₀ n) false (some Udp.Host.udpArrivalEvidence)
      (preAdvanceView s (withTcpMtu ss s.cx.device_ip_mtu) link)
      (some (fun st => Last6Fresh (liveRoutes6 st) st)),
    ∃ (linkLaws : LinkStagedClockLaws R MB linkPack.Rel₁) (ctrlOut : Control) (final : Layers)
      (appliedAfter : iface.Addressing),
      dev' = dev ∧ 68 ≤ s.cx.device_ip_mtu.val ∧ s.cx.device_ip_mtu.val ≤ 65535 ∧
      linkCfg.deviceMtu = s.cx.device_ip_mtu.val ∧ linkPack.r₁ = linkConfigRfc linkCfg ∧
      linkPack.Rel₁ = configuredLinkRelForMedium linkCfg s.cx.device_ip_mtu s.stack.link.medium ∧
      (startup.append (.mixed (.poll firstTime firstAnswer first)
        (calls.append (.mixed (.poll finalTime finalAnswer finalPoll) (.nil out))))).Observations ∧
      PublicGrantPollStepObservation driver TcpSockets UdpSockets ready firstOut firstTime firstAnswer ∧
      PublicGrantPollStepObservation driver TcpSockets UdpSockets tailOut out finalTime finalAnswer ∧
      AppliedRoutesHistory (driver := driver) (tcp := TcpSockets) (udp := UdpSockets)
        ⟨s, dev', ss⟩ s.cx.addressing out appliedAfter ∧
      InstalledRoutesFrom out.ifaceState appliedAfter ∧
      PollLiveStateByRows TcpSockets UdpSockets (openPollAddressedConfigApi TcpSockets UdpSockets s.cx.device_ip_mtu false)
        (AdmittedRouteLifecycleStagedLive bundle linkLaws (fun sk => UdpSocketTableInv UdpSockets sk.udp))
        (joinedView s (withTcpMtu ss s.cx.device_ip_mtu) initControl) out.ifaceState out.sockets ctrlOut final ∧
      AdmittedLayerStatesLive bundle final :=
  admitted_cold_recorded_routed_application_of_retained_new vecTcpStorageLaws (vecUdpStorageLaws boot)
    (vecUdpSocketsMemory_addressesLawful boot) vecTcpEntriesLawful
    vecBufferAsRefInjective (vecUdpEntriesLawful boot)
    cold
    (retainedUdpPackFromNew_of_storage UdpMem (vecUdpStorageLaws boot) udpCfg udpHost udpArenas udpState) linkHands ipSpec ipStart ipBoundary v6FromBelow
    acquireEvent ipAcquire ipConfigure ipCommitReadback copyValid ipPayload ipMtu
    startup startupShape first calls finalPoll

/-- Replay the warm public builder and its actual reached calls with owned socket storage. -/
theorem admitted_warm_recorded_routed_application_owned
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {IpEvent : Type}
    {ipRfc : Rfc IpEvent Whole.Below Whole.Up Whole.FromTransport Whole.Down}
    {ipRel : StackDriven.IpState R MB → List IpEvent → List PollIpEv → Prop}
    {ipEvidence : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
    {tailOut out : State} {finalTime : time.Instant} {finalAnswer : iface.PollResult}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new TcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey TcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new TcpSockets UdpSockets id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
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
    (calls : NativeMixedDeferredCalls driver TcpSockets UdpSockets s.cx.device_ip_mtu ⟨s, dev', ss⟩ tailOut)
    (finalPoll : iface.InterfaceOf.poll driver TcpSockets UdpSockets tailOut.ifaceState finalTime tailOut.dev tailOut.sockets =
      ok (finalAnswer, out.toTuple)) :
    ∃ (c₀ : Cfg) (n : Usize) (facts₀ : Udp.Host.Facts)
      (linkCfg : _root_.Link.Calls.Config) (link : StackDriven.LinkState)
      (linkPack : LinkBundlePack link s.cx.device_ip_mtu LinkConfigEv),
    ∃ bundle : AdmittedClockJoinedBundle R MB TcpSockets UdpSockets
      (tcpHostApiWithSettleOn TcpMem s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      linkPack.r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor s.cx.device_ip_mtu)
      RfcFormIpReading.ipBack linkPack.Rel₁ _root_.Link.Calls.linkSized
      (_root_.Link.Calls.linkSizedDownFor s.cx.device_ip_mtu)
      ipRfc RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen TcpProtoSpec.HostCalls.tcpBack
      ipRel (fun rq n => n = rq.payload.val) true ipEvidence
      (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
      TcpLayerTopJoin.tcpReadingWithSettle TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle TcpMem vecTcpStorageLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      false (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence s.cx.device_ip_mtu))
      (retainedUdpForm facts₀ c₀) UdpLayerTop.udpPullReading Udp.maxLength
      (RetainedUdpBundleRel UdpMem c₀ facts₀ n) false (some Udp.Host.udpArrivalEvidence)
      (preAdvanceView s ss link)
      (some (fun st => Last6Fresh (liveRoutes6 st) st)),
    ∃ (linkLaws : LinkStagedClockLaws R MB linkPack.Rel₁) (ctrlOut : Control) (final : Layers)
      (appliedAfter : iface.Addressing),
      dev' = dev ∧ 68 ≤ s.cx.device_ip_mtu.val ∧ s.cx.device_ip_mtu.val ≤ 65535 ∧
      linkCfg.deviceMtu = s.cx.device_ip_mtu.val ∧ linkPack.r₁ = linkConfigRfc linkCfg ∧
      linkPack.Rel₁ = configuredLinkRelForMedium linkCfg s.cx.device_ip_mtu s.stack.link.medium ∧
      (calls.append (.mixed (.poll finalTime finalAnswer finalPoll) (.nil out))).Observations ∧
      PublicGrantPollStepObservation driver TcpSockets UdpSockets tailOut out finalTime finalAnswer ∧
      AppliedRoutesHistory (driver := driver) (tcp := TcpSockets) (udp := UdpSockets)
        ⟨s, dev', ss⟩ s.cx.addressing out appliedAfter ∧
      InstalledRoutesFrom out.ifaceState appliedAfter ∧
      PollLiveStateByRows TcpSockets UdpSockets (openPollAddressedConfigApi TcpSockets UdpSockets s.cx.device_ip_mtu false)
        (AdmittedRouteLifecycleStagedLive bundle linkLaws (fun sk => UdpSocketTableInv UdpSockets sk.udp))
        (joinedView s ss initControl) out.ifaceState out.sockets ctrlOut final ∧
      AdmittedLayerStatesLive bundle final :=
  admitted_warm_recorded_routed_application_of_retained_new vecTcpStorageLaws (vecUdpStorageLaws boot)
    (vecUdpSocketsMemory_addressesLawful boot) vecTcpEntriesLawful
    vecBufferAsRefInjective (vecUdpEntriesLawful boot)
    ifaceNew startTcp installed onDevice startUdp sockNew
    (retainedUdpPackFromNew_of_storage UdpMem (vecUdpStorageLaws boot) udpCfg udpHost udpArenas udpState) linkHands ipSpec ipStart ipBoundary v6FromBelow
    acquireEvent ipAcquire ipConfigure ipCommitReadback copyValid ipPayload ipMtu
    calls finalPoll

#print axioms admitted_cold_recorded_routed_application_owned
#print axioms admitted_warm_recorded_routed_application_owned

end StackGlue.Poll
