import StackProofs.Top.Glue.PollAdmittedClockNativeConcrete
import StackProofs.Top.Glue.PollAdmittedClockNativeGrantHeadline
import StackProofs.Top.Glue.PollEntryIpNativeHeader
import StackProofs.Top.Glue.PollEntryIpNativePrepare
import StackProofs.Top.Glue.PollUdpRetainedReachabilityAudit
import StackProofs.Top.Glue.PollDeviceGrantHistory

/-! # Full-range empty-route IP assembly and native-grant concrete poll headlines

Connects the verified full-range (`68..65535`) empty-route IP header and prepare
theorems (`ipNativeEvolvedRel_header_of_empty_routes` and
`ipNativeEvolvedRel_prepare_spec_of_routes4_empty`), the exact retained-send
exclusion equivalence (`nativeUdpSyncSurvivorsCompatible_iff_retainedExclusion`),
and the native-grant driver wrapper (`trimmedDriver` +
`PublicGrantPollSequenceObservations` / `PublicGrantPollStepObservation`) to
`admitted_native_configured_public_poll_sequence`.

Both single-call and multi-poll headlines cover all three supported media
(IPv6-capable Ethernet, IPv6-disabled Ethernet, and bare IP) across the full
native `68..65535` device MTU range while keeping the remaining open premises
(live empty routes, arrival continuation hook, and UDP survivor exclusion)
explicitly visible. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams (IpSend)
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

section EmptyRouteIpOperations

variable {R MB : Usize}

/-- Live empty-route predicate for an IP state (both IPv4 and IPv6 static route
tables empty). -/
def IpNativeEmptyRoutes (s : StackDriven.IpState R MB) : Prop :=
  liveRoutes4 s = [] ∧ liveRoutes6 s = []

/-- An empty `liveRoutes4` slice implies `routes4_len = 0#usize` because the
backed IPv4 route table has fixed capacity 8. -/
theorem routes4_len_eq_zero_of_liveRoutes4_nil {s : StackDriven.IpState R MB}
    (hEmpty : liveRoutes4 s = []) :
    s.host.routes4_len = 0#usize := by
  have hLen : s.host.routes4.val.length = 8 := s.host.routes4.property
  have hTake : (s.host.routes4.val.take s.host.routes4_len.val).length = 0 := by
    rw [← liveRoutes4, hEmpty]
    rfl
  rw [List.length_take, hLen] at hTake
  have hZero : s.host.routes4_len.val = 0 := by omega
  exact UScalar.eq_of_val_eq hZero

/-- Standalone arrival-continuation clause matching
`IpNativeAdmittedOperations.arrive` across the full native `68..65535` MTU range. -/
def IpNativeArriveClause (R MB : Usize)
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : IpLayerTop.StartSix) (ctor : Whole.State → Prop) : Prop :=
  ∀ {s l h} (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8)),
    IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
    s.host.now.val ≤ callTime now →
    let m := StackDriven.Prepare.ipTakes R MB
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    let Rel := IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
    ∃ a s', m.arrive s now b = ok (a, s') ∧ Hands RfcFormIpReading.ipBack b a ∧
      ((∃ es, (a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: answer a)) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
        (a = .Held → HeldThen m r RfcFormIpReading.ipBackUp Rel s' (l ++ es) (h ++ [.below b]) now) ∧
        ∀ u, a = .Up u → ∀ why, RfcFormIpReading.ipBackUp why u →
          ∃ s'' es', m.refused s' now why = ok s'' ∧
            Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
       (a = .Done ∧ (OwesPrepare m s now ∨ HeldBack m s now) ∧
        ∃ es, r.controlOnly (l ++ es) (RfcFormIpReading.ipReading.below (downs h) (.record b)) ∧
          Rel s' (l ++ es) (h ++ [.offered b]) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)))

/-- Full-range (`68..65535`) `IpNativeAdmittedOperations` assembly from the
verified empty-route header and prepare theorems together with the explicit live
empty-route predicate and arrival continuation hook. -/
theorem ipNativeAdmittedOperations_of_empty_routes
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : IpLayerTop.StartSix} {ctor : Whole.State → Prop}
    (arrive : IpNativeArriveClause R MB c₀ e4₀ g4 g6 six₀ ctor)
    (emptyRoutes : ∀ {s l h},
      IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
      IpNativeEmptyRoutes s) :
    IpNativeAdmittedOperations R MB c₀ e4₀ g4 g6 six₀ ctor where
  arrive := arrive
  header := fun rq rel =>
    ipNativeEvolvedRel_header_of_empty_routes rq rel (emptyRoutes rel).1 (emptyRoutes rel).2
  prepare := fun now rel hClk =>
    ipNativeEvolvedRel_prepare_spec_of_routes4_empty now rel hClk
      (routes4_len_eq_zero_of_liveRoutes4_nil (emptyRoutes rel).1)

/-- Medium specialization of `configuredLinkRelForMedium` to IPv6-capable Ethernet. -/
theorem configuredLinkRelForMedium_eth_v6
    {cfg : _root_.Link.Calls.Config} {deviceMtu : U32} {medium : fictionet_layer_link.Medium}
    (hEth : medium = .Ethernet) (h1280 : 1280 ≤ deviceMtu.val) :
    configuredLinkRelForMedium cfg deviceMtu medium = LinkConfigRel cfg := by
  subst hEth
  simp only [configuredLinkRelForMedium, h1280, ↓reduceIte]

/-- Medium specialization of `configuredLinkRelForMedium` to IPv6-disabled Ethernet. -/
theorem configuredLinkRelForMedium_eth_disabled_v6
    {cfg : _root_.Link.Calls.Config} {deviceMtu : U32} {medium : fictionet_layer_link.Medium}
    (hEth : medium = .Ethernet) (hLt : deviceMtu.val < 1280) :
    configuredLinkRelForMedium cfg deviceMtu medium = DisabledV6EthConfigRel cfg := by
  subst hEth
  have hNot : ¬ 1280 ≤ deviceMtu.val := by omega
  simp only [configuredLinkRelForMedium, hNot, ↓reduceIte]

/-- Medium specialization of `configuredLinkRelForMedium` to bare IP. -/
theorem configuredLinkRelForMedium_bare_ip
    {cfg : _root_.Link.Calls.Config} {deviceMtu : U32} {medium : fictionet_layer_link.Medium}
    (hIp : medium = .Ip) :
    configuredLinkRelForMedium cfg deviceMtu medium = BareIpConfigRel cfg := by
  subst hIp
  rfl

end EmptyRouteIpOperations

section ConcreteAdmittedOutcomes

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "initialSix" => publicInitialSix

/-- Shared four-layer configured RFC outcome produced by the constructor-selected
public poll headlines, parameterized by the per-call/per-sequence device
observation predicate `obs` and an explicit Link relation `linkRel`. -/
def AdmittedNativePublicOutcome
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (tcpCfg : fictionet_layer_tcp.memory.Config) (tcpKey : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey)
    (dev dev' : D) (s : iface.InterfaceOf R MB) (ss : Socks) (out : State)
    (linkRelOf : _root_.Link.Calls.Config → StackDriven.LinkState → List LinkConfigEv →
      List PollLinkEv → Prop)
    (obs : Prop) : Prop :=
  ∃ (linkCfg : _root_.Link.Calls.Config) (freshLink : StackDriven.LinkState)
    (linkPack : LinkBundlePack freshLink s.cx.device_ip_mtu LinkConfigEv)
    (ipCfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop)
    (udpCfgLive : UdpLayerSim.Cfg) (udpFacts : Udp.Host.Facts) (udpCount : Usize)
    (udpPack : UdpBundlePack udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp UdpConfiguredEvent),
    linkCfg.deviceMtu = s.cx.device_ip_mtu.val ∧
    linkPack.r₁ = linkConfigRfc linkCfg ∧
    linkPack.Rel₁ = linkRelOf linkCfg ∧
    udpPack.r₄ = udpConfiguredForm udpFacts udpCfgLive ∧
    udpPack.Rel₄ = UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst
      udpCfgLive udpFacts udpCount ∧
    ∃ bundle : AdmittedClockJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      linkPack.r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor s.cx.device_ip_mtu)
      RfcFormIpReading.ipBack linkPack.Rel₁ _root_.Link.Calls.linkSized
      (_root_.Link.Calls.linkSizedDownFor s.cx.device_ip_mtu)
      (ipNativeEvolvedRfc ipCfg [] [] [] initialSix) RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
      TcpProtoSpec.HostCalls.tcpBack (IpNativeEvolvedRel ipCfg [] [] [] initialSix ctor)
      (fun rq n => n = rq.payload.val) true none
      (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
      TcpLayerTopJoin.tcpReadingWithSettle TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
        tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      false (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence s.cx.device_ip_mtu))
      udpPack.r₄ UdpLayerTop.udpPullReading Udp.maxLength
      udpPack.Rel₄ false (some Udp.Host.udpArrivalEvidence)
      (preAdvanceView s ss freshLink),
    ∃ controlOut final,
      dev' = dev ∧
      obs ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedNativePollLive bundle s.cx.device_ip_mtu)
        (joinedView s ss initControl) out.ifaceState out.sockets controlOut final ∧
      RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        linkPack.Rel₁ final.lower.lower g₁ h₁ ∧
        IpNativeEvolvedRel ipCfg [] [] [] initialSix ctor final.lower.upper g₂ h₂ ∧
        TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
          tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu final.upper.first g₃ h₃ ∧
        udpPack.Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined linkPack.r₁ _root_.Link.Calls.linkReading
          (ipNativeEvolvedRfc ipCfg [] [] [] initialSix) RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer
          (ipNativeEvolvedRfc ipCfg [] [] [] initialSix) RfcFormIpReading.ipReading
          (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
          TcpLayerTopJoin.tcpReadingWithSettle udpPack.r₄ UdpLayerTop.udpPullReading ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H

/-- Rewrite the Link relation selector inside `AdmittedNativePublicOutcome` when
the interface's constructed medium and MTU pin `configuredLinkRelForMedium`. -/
theorem AdmittedNativePublicOutcome.map_linkRel
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State}
    {linkRel₁ linkRel₂ : _root_.Link.Calls.Config → StackDriven.LinkState → List LinkConfigEv →
      List PollLinkEv → Prop}
    {obs : Prop}
    (hEq : ∀ cfg, linkRel₁ cfg = linkRel₂ cfg)
    (h : AdmittedNativePublicOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      linkRel₁ obs) :
    AdmittedNativePublicOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      linkRel₂ obs := by
  obtain ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    hMtu, hForm, hRel, hUdpForm, hUdpRel, rest⟩ := h
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    hMtu, hForm, hRel.trans (hEq linkCfg), hUdpForm, hUdpRel, rest⟩

/-- Concrete multi-poll sequence headline across all three supported media and
the full native `68..65535` MTU range with ZERO `ExactTxGrant` premise,
retaining the actual driver's `PublicGrantPollSequenceObservations` and
`GrantPollSequenceTraces`. -/
theorem admitted_native_configured_public_poll_sequence_grant
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State}
    {calls : List (time.Instant × iface.PollResult)}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (udpLaws : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new tcp.fictionet_layer_tcpmemoryMemoryInst
      tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new udp.fictionet_layer_udpmemoryMemoryInst
      udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (ipOperationsOfStart : ∀ (cfg : fictionet_layer_ip.Config)
        (ctor : FictionetSpec.Ip.Host.Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeAdmittedOperations R MB cfg [] [] [] initialSix ctor)
    (queuedSources : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c facts n ss.udp.udp [] [] →
      NativeUdpSyncSurvivorsCompatible (R := R) (MB := MB) tcp udp c facts n)
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    AdmittedNativePublicOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollSequenceObservations driver tcp udp ⟨s, dev', ss⟩ calls out ∧
        GrantPollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out) := by
  have trimmedNew := (iface_new_trimmed driver address linkSources ports dev now).trans ifaceNew
  have trimmedSeq := pollSequence_trimmed_of_native seq
  obtain ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    hMtu, hForm, hRel, hUdpForm, hUdpRel, bundle, controlOut, final, hDev, _, _, hState, hRows,
    hReach, hLive, hHist⟩ :=
    admitted_native_configured_public_poll_sequence tcpLaws udpLaws entries udpAddresses
      (trimmedDriver_exactTxGrant driver) trimmedNew startTcp installed onDevice startUdp sockNew
      ipOperationsOfStart queuedSources trimmedSeq
  have hObs := public_grant_poll_sequence_observations_iff.1 seq
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    hMtu, hForm, hRel, hUdpForm, hUdpRel, bundle, controlOut, final, hDev,
    ⟨hObs, hObs.toGrantPollSequenceTraces⟩, hState, hRows, hReach, hLive, hHist⟩

/-- Direct single-call concrete public headline across all three supported media
and the full native `68..65535` MTU range with ZERO `ExactTxGrant` premise,
preserving the actual returned `answer : iface.PollResult`, chronological
`PublicGrantPollStepObservation` / `GrantPollStepTrace`, `RelatedByRows`,
`PollReach`, `AdmittedLayerStatesLive`, `Joined`, and `JoinedPairRecorded`. -/
theorem admitted_native_configured_public_poll_first_grant
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State} {answer : iface.PollResult}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (udpLaws : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new tcp.fictionet_layer_tcpmemoryMemoryInst
      tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new udp.fictionet_layer_udpmemoryMemoryInst
      udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (ipOperationsOfStart : ∀ (cfg : fictionet_layer_ip.Config)
        (ctor : FictionetSpec.Ip.Host.Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeAdmittedOperations R MB cfg [] [] [] initialSix ctor)
    (queuedSources : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c facts n ss.udp.udp [] [] →
      NativeUdpSyncSurvivorsCompatible (R := R) (MB := MB) tcp udp c facts n)
    (returned : iface.InterfaceOf.poll driver tcp udp s timestamp dev' ss = ok (answer, out.toTuple)) :
    AdmittedNativePublicOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver tcp udp ⟨s, dev', ss⟩ out timestamp answer ∧
        GrantPollStepTrace driver tcp udp ⟨s, dev', ss⟩ out timestamp) := by
  have seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ [(timestamp, answer)] out :=
    .cons returned (.nil out)
  obtain ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    hMtu, hForm, hRel, hUdpForm, hUdpRel, bundle, controlOut, final, hDev, _, hState, hRows,
    hReach, hLive, hHist⟩ :=
    admitted_native_configured_public_poll_sequence_grant tcpLaws udpLaws entries udpAddresses
      ifaceNew startTcp installed onDevice startUdp sockNew ipOperationsOfStart queuedSources seq
  have hObs := (public_grant_poll_step_observation_iff (start := ⟨s, dev', ss⟩) (out := out)).1 returned
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    hMtu, hForm, hRel, hUdpForm, hUdpRel, bundle, controlOut, final, hDev,
    ⟨hObs, hObs.toGrantPollStepTrace⟩, hState, hRows, hReach, hLive, hHist⟩

/-- Direct single-call concrete public headline for an exact-slice driver
(`ExactTxGrant`), preserving exact `PublicPollStepObservation` and
`PollStepTrace`. -/
theorem admitted_native_configured_public_poll_first
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State} {answer : iface.PollResult}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (udpLaws : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (exactGrants : ∀ ts, ExactTxGrant driver ts)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new tcp.fictionet_layer_tcpmemoryMemoryInst
      tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new udp.fictionet_layer_udpmemoryMemoryInst
      udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (ipOperationsOfStart : ∀ (cfg : fictionet_layer_ip.Config)
        (ctor : FictionetSpec.Ip.Host.Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeAdmittedOperations R MB cfg [] [] [] initialSix ctor)
    (queuedSources : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c facts n ss.udp.udp [] [] →
      NativeUdpSyncSurvivorsCompatible (R := R) (MB := MB) tcp udp c facts n)
    (returned : iface.InterfaceOf.poll driver tcp udp s timestamp dev' ss = ok (answer, out.toTuple)) :
    AdmittedNativePublicOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollStepObservation driver tcp udp ⟨s, dev', ss⟩ out timestamp answer ∧
        PollStepTrace driver tcp udp ⟨s, dev', ss⟩ out timestamp) := by
  obtain ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    hMtu, hForm, hRel, hUdpForm, hUdpRel, bundle, controlOut, final, hDev, ⟨hGrantObs, _⟩,
    hState, hRows, hReach, hLive, hHist⟩ :=
    admitted_native_configured_public_poll_first_grant tcpLaws udpLaws entries udpAddresses
      ifaceNew startTcp installed onDevice startUdp sockNew ipOperationsOfStart queuedSources returned
  have hExactObs := hGrantObs.toPublicPollStepObservation exactGrants
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    hMtu, hForm, hRel, hUdpForm, hUdpRel, bundle, controlOut, final, hDev,
    ⟨hExactObs, hExactObs.toPollStepTrace⟩, hState, hRows, hReach, hLive, hHist⟩

/-- Empty-route full-range (`68..65535`) multi-poll native-grant headline: wires
verified empty-route header and prepare plus `RetainedSyncExclusionObligation`,
leaving ONLY live empty routes, arrival continuation, and retained-send
exclusion visible. -/
theorem admitted_native_empty_routes_sequence_grant
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State}
    {calls : List (time.Instant × iface.PollResult)}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (udpLaws : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new tcp.fictionet_layer_tcpmemoryMemoryInst
      tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new udp.fictionet_layer_udpmemoryMemoryInst
      udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeArriveClause R MB cfg [] [] [] initialSix ctor)
    (emptyRoutesOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      ∀ {st l h}, IpNativeEvolvedRel (R := R) (MB := MB) cfg [] [] [] initialSix ctor st l h →
        IpNativeEmptyRoutes st)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) tcp udp c facts n)
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    AdmittedNativePublicOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollSequenceObservations driver tcp udp ⟨s, dev', ss⟩ calls out ∧
        GrantPollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out) :=
  admitted_native_configured_public_poll_sequence_grant tcpLaws udpLaws entries udpAddresses
    ifaceNew startTcp installed onDevice startUdp sockNew
    (fun cfg ctor hStart =>
      ipNativeAdmittedOperations_of_empty_routes
        (arriveOfStart cfg ctor hStart) (emptyRoutesOfStart cfg ctor hStart))
    (fun c facts n hFacts hStart =>
      (nativeUdpSyncSurvivorsCompatible_iff_retainedExclusion udpLaws).mpr
        (retainedExclusion c facts n hFacts hStart))
    seq

/-- Empty-route full-range (`68..65535`) single-call native-grant headline. -/
theorem admitted_native_empty_routes_first_grant
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State} {answer : iface.PollResult}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (udpLaws : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new tcp.fictionet_layer_tcpmemoryMemoryInst
      tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new udp.fictionet_layer_udpmemoryMemoryInst
      udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeArriveClause R MB cfg [] [] [] initialSix ctor)
    (emptyRoutesOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      ∀ {st l h}, IpNativeEvolvedRel (R := R) (MB := MB) cfg [] [] [] initialSix ctor st l h →
        IpNativeEmptyRoutes st)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) tcp udp c facts n)
    (returned : iface.InterfaceOf.poll driver tcp udp s timestamp dev' ss = ok (answer, out.toTuple)) :
    AdmittedNativePublicOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver tcp udp ⟨s, dev', ss⟩ out timestamp answer ∧
        GrantPollStepTrace driver tcp udp ⟨s, dev', ss⟩ out timestamp) :=
  admitted_native_configured_public_poll_first_grant tcpLaws udpLaws entries udpAddresses
    ifaceNew startTcp installed onDevice startUdp sockNew
    (fun cfg ctor hStart =>
      ipNativeAdmittedOperations_of_empty_routes
        (arriveOfStart cfg ctor hStart) (emptyRoutesOfStart cfg ctor hStart))
    (fun c facts n hFacts hStart =>
      (nativeUdpSyncSurvivorsCompatible_iff_retainedExclusion udpLaws).mpr
        (retainedExclusion c facts n hFacts hStart))
    returned

/-- Empty-route full-range (`68..65535`) multi-poll exact-slice headline for any
driver obeying `ExactTxGrant`. -/
theorem admitted_native_empty_routes_sequence_exact
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State}
    {calls : List (time.Instant × iface.PollResult)}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (udpLaws : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (exactGrants : ∀ ts, ExactTxGrant driver ts)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new tcp.fictionet_layer_tcpmemoryMemoryInst
      tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new udp.fictionet_layer_udpmemoryMemoryInst
      udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeArriveClause R MB cfg [] [] [] initialSix ctor)
    (emptyRoutesOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      ∀ {st l h}, IpNativeEvolvedRel (R := R) (MB := MB) cfg [] [] [] initialSix ctor st l h →
        IpNativeEmptyRoutes st)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) tcp udp c facts n)
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    AdmittedNativePublicOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollSequenceObservations driver tcp udp ⟨s, dev', ss⟩ calls out ∧
        PollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out) := by
  obtain ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    hMtu, hForm, hRel, hUdpForm, hUdpRel, bundle, controlOut, final, hDev, ⟨hGrantObs, _⟩,
    hState, hRows, hReach, hLive, hHist⟩ :=
    admitted_native_empty_routes_sequence_grant tcpLaws udpLaws entries udpAddresses
      ifaceNew startTcp installed onDevice startUdp sockNew
      arriveOfStart emptyRoutesOfStart retainedExclusion seq
  have hExactObs := hGrantObs.toPublicPollSequenceObservations exactGrants
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    hMtu, hForm, hRel, hUdpForm, hUdpRel, bundle, controlOut, final, hDev,
    ⟨hExactObs, hExactObs.toPollSequenceTraces⟩, hState, hRows, hReach, hLive, hHist⟩

/-- Empty-route full-range (`68..65535`) single-call exact-slice headline for
any driver obeying `ExactTxGrant`. -/
theorem admitted_native_empty_routes_first_exact
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State} {answer : iface.PollResult}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (udpLaws : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (exactGrants : ∀ ts, ExactTxGrant driver ts)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new tcp.fictionet_layer_tcpmemoryMemoryInst
      tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new udp.fictionet_layer_udpmemoryMemoryInst
      udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeArriveClause R MB cfg [] [] [] initialSix ctor)
    (emptyRoutesOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      ∀ {st l h}, IpNativeEvolvedRel (R := R) (MB := MB) cfg [] [] [] initialSix ctor st l h →
        IpNativeEmptyRoutes st)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) tcp udp c facts n)
    (returned : iface.InterfaceOf.poll driver tcp udp s timestamp dev' ss = ok (answer, out.toTuple)) :
    AdmittedNativePublicOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollStepObservation driver tcp udp ⟨s, dev', ss⟩ out timestamp answer ∧
        PollStepTrace driver tcp udp ⟨s, dev', ss⟩ out timestamp) :=
  admitted_native_configured_public_poll_first tcpLaws udpLaws entries udpAddresses exactGrants
    ifaceNew startTcp installed onDevice startUdp sockNew
    (fun cfg ctor hStart =>
      ipNativeAdmittedOperations_of_empty_routes
        (arriveOfStart cfg ctor hStart) (emptyRoutesOfStart cfg ctor hStart))
    (fun c facts n hFacts hStart =>
      (nativeUdpSyncSurvivorsCompatible_iff_retainedExclusion udpLaws).mpr
        (retainedExclusion c facts n hFacts hStart))
    returned

end ConcreteAdmittedOutcomes

#print axioms routes4_len_eq_zero_of_liveRoutes4_nil
#print axioms ipNativeAdmittedOperations_of_empty_routes
#print axioms configuredLinkRelForMedium_eth_v6
#print axioms configuredLinkRelForMedium_eth_disabled_v6
#print axioms configuredLinkRelForMedium_bare_ip
#print axioms AdmittedNativePublicOutcome.map_linkRel
#print axioms admitted_native_configured_public_poll_sequence_grant
#print axioms admitted_native_configured_public_poll_first_grant
#print axioms admitted_native_configured_public_poll_first
#print axioms admitted_native_empty_routes_sequence_grant
#print axioms admitted_native_empty_routes_first_grant
#print axioms admitted_native_empty_routes_sequence_exact
#print axioms admitted_native_empty_routes_first_exact

end StackGlue.Poll
