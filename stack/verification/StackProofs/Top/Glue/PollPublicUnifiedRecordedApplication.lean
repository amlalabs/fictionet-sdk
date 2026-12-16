import StackProofs.Top.Glue.PollUdpRetainedBundleSequence
import StackProofs.Top.Glue.PollNativeUnifiedIpAdmitted
import StackProofs.Top.Glue.PollNativeUnifiedIpConfigure

/-! Public constructor wiring for recorded routed applications. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim UdpLayerRfc
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

section UnifiedRecordedApplication

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ : Type}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {B₄ U₄ W₄ D₄ : Type}
variable {r₄ : Rfc RetainedUdpEvent B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
variable {b₄ : Nat}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Native configure and owed storage are available at every reached unified cursor. -/
theorem IpNativeUnifiedRel.commit_readback
    {cfg e4₀ g4 g6 six₀ ctor s l h}
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) cfg e4₀ g4 g6 six₀ ctor s l h) :
    IpNativeLiveBounds s ∧ ∃ frames, IpLayerQueue.Owes (StackEffect.Tx.ipMem R MB) s.host.icmp frames := by
  obtain ⟨_, _, _, _, _, st, atSt⟩ := rel
  exact ⟨atSt.inv.nativeBounds, st.q.owed, atSt.inv.shadowRouted.owed⟩

theorem ipNativeUnifiedRel_configureStep
    {cfg e4₀ g4 g6 six₀ ctor} :
    IpConfigureCommitStep (R := R) (MB := MB) (IpNativeUnifiedRel cfg e4₀ g4 g6 six₀ ctor) := by
  intro before out a4 n4 a6 n6 routes l h rel actual
  obtain ⟨es, reached, _⟩ := ipNativeUnifiedRel_configure_commit rel actual
  exact ⟨es, reached⟩

theorem admitted_cold_recorded_routed_application_of_unified_seed
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks}
    {ready firstOut tailOut out : State}
    {firstTime finalTime : time.Instant} {firstAnswer finalAnswer : iface.PollResult}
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
    (ipOps : ∀ cfg six ctor, cfg.mtu.val = s.cx.device_ip_mtu.val →
      IpAdmittedClockSpec R MB (ipNativeRoutedRfc cfg [] [] [] six) RfcFormIpReading.ipReading
        RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp
        (IpNativeUnifiedRel cfg [] [] [] six ctor)
        (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized true
        (some (linkSixNoticeMtuOk s.cx.device_ip_mtu)) (some (fun ip => Last6Fresh (liveRoutes6 ip) ip)))
    (startup : NativeMixedDeferredCalls driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ ready)
    (startupShape : startup.IsTcpStartup)
    (first : iface.InterfaceOf.poll driver tcp udp ready.ifaceState firstTime ready.dev ready.sockets =
      ok (firstAnswer, firstOut.toTuple))
    (calls : NativeMixedDeferredCalls driver tcp udp s.cx.device_ip_mtu firstOut tailOut)
    (finalPoll : iface.InterfaceOf.poll driver tcp udp tailOut.ifaceState finalTime tailOut.dev tailOut.sockets =
      ok (finalAnswer, out.toTuple)) :
    ∃ (cfg : fictionet_layer_ip.Config) (six : Whole.Six) (ctor : Whole.State → Prop),
    IpNativeUnifiedRel (R := R) (MB := MB) cfg [] [] [] six ctor s.stack.ip [] [] ∧
    ∃ (c₀ : Cfg) (n : Usize) (facts₀ : Udp.Host.Facts)
      (linkCfg : _root_.Link.Calls.Config) (link : StackDriven.LinkState)
      (linkPack : LinkBundlePack link s.cx.device_ip_mtu LinkConfigEv),
    ∃ bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      linkPack.r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor s.cx.device_ip_mtu)
      RfcFormIpReading.ipBack linkPack.Rel₁ _root_.Link.Calls.linkSized
      (_root_.Link.Calls.linkSizedDownFor s.cx.device_ip_mtu)
      (ipNativeRoutedRfc cfg [] [] [] six) RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen TcpProtoSpec.HostCalls.tcpBack
      (IpNativeUnifiedRel cfg [] [] [] six ctor) (fun rq n => n = rq.payload.val) true
      (some (linkSixNoticeMtuOk s.cx.device_ip_mtu))
      (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
      TcpLayerTopJoin.tcpReadingWithSettle TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle TcpMem tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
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
      PublicGrantPollStepObservation driver tcp udp ready firstOut firstTime firstAnswer ∧
      PublicGrantPollStepObservation driver tcp udp tailOut out finalTime finalAnswer ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp)
        ⟨s, dev', ss⟩ s.cx.addressing out appliedAfter ∧
      InstalledRoutesFrom out.ifaceState appliedAfter ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedRouteLifecycleStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        (joinedView s (withTcpMtu ss s.cx.device_ip_mtu) initControl) out.ifaceState out.sockets ctrlOut final ∧
      AdmittedLayerStatesLive bundle final := by
  obtain ⟨mtu, loopback, mtuEq, _, _, _, _, _, start⟩ :=
    ipNativeUnifiedRel_start_of_iface_new driver address linkSources ports dev dev' now s cold.ifaceNew
  let cfg := initStackIpConfig mtu loopback
  let six := RfcFormIpReading.ipSixOf 0#u128 []
  let ctor : Whole.State → Prop := fun q =>
    q = IpLayerBuild.initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
      s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
      (some s.stack.ip.reasm.data_max.val) six
  have cfgMtu : cfg.mtu.val = s.cx.device_ip_mtu.val := mtuEq.symm
  have retained := retainedUdpPackFromNew_of_storage UdpMem udpLaws udpCfg udpHost udpArenas udpState
  refine ⟨cfg, six, ctor, start, ?_⟩
  exact admitted_cold_recorded_routed_application_of_retained_new tcpLaws udpLaws udpAddresses tcpEntriesLaw tcpBufInj entries
    cold retained
    (fun mtu => configuredLinkRelForMedium_hands_six_notice_mtu _ mtu)
    (ipOps cfg six ctor cfgMtu) start ipNativeUnifiedBoundaryWitness
    (by intro _ _ _ _ _ _ _ _ live handed endpoints; exact live.v6_transport_from_below handed endpoints)
    (fun active => .evolved (.normal (.setAcquiring4 active)))
    (ipNativeUnifiedRel_acquireStep cfg [] [] [] six ctor) ipNativeUnifiedRel_configureStep
    IpNativeUnifiedRel.commit_readback IpNativeUnifiedRel.stack_copied_udpSourcesValid
    (fun rel => rel.egressMtu.payload)
    (fun rel => (congrArg UScalar.val rel.egressMtu.device).trans cfgMtu)
    startup startupShape first calls finalPoll

theorem admitted_warm_recorded_routed_application_of_unified_seed
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks}
    {tailOut out : State} {finalTime : time.Instant} {finalAnswer : iface.PollResult}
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
    (ipOps : ∀ cfg six ctor, cfg.mtu.val = s.cx.device_ip_mtu.val →
      IpAdmittedClockSpec R MB (ipNativeRoutedRfc cfg [] [] [] six) RfcFormIpReading.ipReading
        RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp
        (IpNativeUnifiedRel cfg [] [] [] six ctor)
        (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized true
        (some (linkSixNoticeMtuOk s.cx.device_ip_mtu)) (some (fun ip => Last6Fresh (liveRoutes6 ip) ip)))
    (calls : NativeMixedDeferredCalls driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ tailOut)
    (finalPoll : iface.InterfaceOf.poll driver tcp udp tailOut.ifaceState finalTime tailOut.dev tailOut.sockets =
      ok (finalAnswer, out.toTuple)) :
    ∃ (cfg : fictionet_layer_ip.Config) (six : Whole.Six) (ctor : Whole.State → Prop),
    IpNativeUnifiedRel (R := R) (MB := MB) cfg [] [] [] six ctor s.stack.ip [] [] ∧
    ∃ (c₀ : Cfg) (n : Usize) (facts₀ : Udp.Host.Facts)
      (linkCfg : _root_.Link.Calls.Config) (link : StackDriven.LinkState)
      (linkPack : LinkBundlePack link s.cx.device_ip_mtu LinkConfigEv),
    ∃ bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      linkPack.r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor s.cx.device_ip_mtu)
      RfcFormIpReading.ipBack linkPack.Rel₁ _root_.Link.Calls.linkSized
      (_root_.Link.Calls.linkSizedDownFor s.cx.device_ip_mtu)
      (ipNativeRoutedRfc cfg [] [] [] six) RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen TcpProtoSpec.HostCalls.tcpBack
      (IpNativeUnifiedRel cfg [] [] [] six ctor) (fun rq n => n = rq.payload.val) true
      (some (linkSixNoticeMtuOk s.cx.device_ip_mtu))
      (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
      TcpLayerTopJoin.tcpReadingWithSettle TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle TcpMem tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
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
      PublicGrantPollStepObservation driver tcp udp tailOut out finalTime finalAnswer ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp)
        ⟨s, dev', ss⟩ s.cx.addressing out appliedAfter ∧
      InstalledRoutesFrom out.ifaceState appliedAfter ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedRouteLifecycleStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        (joinedView s ss initControl) out.ifaceState out.sockets ctrlOut final ∧
      AdmittedLayerStatesLive bundle final := by
  obtain ⟨mtu, loopback, mtuEq, _, _, _, _, _, start⟩ :=
    ipNativeUnifiedRel_start_of_iface_new driver address linkSources ports dev dev' now s ifaceNew
  let cfg := initStackIpConfig mtu loopback
  let six := RfcFormIpReading.ipSixOf 0#u128 []
  let ctor : Whole.State → Prop := fun q =>
    q = IpLayerBuild.initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
      s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
      (some s.stack.ip.reasm.data_max.val) six
  have cfgMtu : cfg.mtu.val = s.cx.device_ip_mtu.val := mtuEq.symm
  have retained := retainedUdpPackFromNew_of_storage UdpMem udpLaws udpCfg udpHost udpArenas udpState
  refine ⟨cfg, six, ctor, start, ?_⟩
  exact admitted_warm_recorded_routed_application_of_retained_new tcpLaws udpLaws udpAddresses tcpEntriesLaw tcpBufInj entries
    ifaceNew startTcp installed onDevice startUdp sockNew retained
    (fun mtu => configuredLinkRelForMedium_hands_six_notice_mtu _ mtu)
    (ipOps cfg six ctor cfgMtu) start ipNativeUnifiedBoundaryWitness
    (by intro _ _ _ _ _ _ _ _ live handed endpoints; exact live.v6_transport_from_below handed endpoints)
    (fun active => .evolved (.normal (.setAcquiring4 active)))
    (ipNativeUnifiedRel_acquireStep cfg [] [] [] six ctor) ipNativeUnifiedRel_configureStep
    IpNativeUnifiedRel.commit_readback IpNativeUnifiedRel.stack_copied_udpSourcesValid
    (fun rel => rel.egressMtu.payload)
    (fun rel => (congrArg UScalar.val rel.egressMtu.device).trans cfgMtu)
    calls finalPoll

end UnifiedRecordedApplication

#print axioms admitted_warm_recorded_routed_application_of_unified_seed
#print axioms admitted_cold_recorded_routed_application_of_unified_seed

end StackGlue.Poll
