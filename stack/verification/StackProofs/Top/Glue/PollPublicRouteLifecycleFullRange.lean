import StackProofs.Top.Glue.PollPublicRouteLifecycleSequence
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuPackets
import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedCore

/-! # Full `68..65535` route-capable public `configure`/`poll` lifecycle headlines

Wires `ipNativeEvolvedRel_admittedClockSpec_full_range`, `ipConfigureCommitStep_native`,
`configuredLinkBundlePack_of_iface_new`, `OpenResolutionRelWithSettle`, and
`UdpConfiguredStableRel` into route-capable public lifecycle headlines starting from
`InterfaceOf.new` (initial empty routes) across arbitrary interleaved accepted
nonempty-route `InterfaceOf.configure`, refused `InterfaceOf.configure`, and public
`InterfaceOf.poll` calls.

All four route-use conditions remain explicitly exposed via
`IpNativeHighMtuLiveRouteObligations` (per-call routed receive readiness, IPv6
table fit, native routed header obligations, and IPv4 prepare path-cache invariant).
Configurations that install IPv6 addresses alongside nonempty static routes are
supported directly without any empty-route or zero-IPv6-address restriction. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpLayerTopJoin (tcpHostApiWithSettleOn)
open IpLayerTop
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

section RouteLifecycleFullRange

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "initialSix" => publicInitialSix

/-- Shared staged outcome for any `PublicRouteSequence` (possibly ending on a
`configure` step), carrying `InstalledContextRoutes`, `changed = false`,
`endSocketPred`, `RelatedByRows`, `PollReach`, `AdmittedRouteLifecycleStagedLive`,
and an explicit `IpNativeEvolvedAt` witness indexed by the exact installed
`liveRoutes4 out.ifaceState.stack.ip` and `liveRoutes6 out.ifaceState.stack.ip`. -/
def AdmittedRouteLifecycleStagedOutcome
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (tcpCfg : fictionet_layer_tcp.memory.Config) (tcpKey : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey)
    (dev dev' : D) (s : iface.InterfaceOf R MB) (ss : Socks) (out : State)
    (linkRelOf : _root_.Link.Calls.Config → StackDriven.LinkState → List LinkConfigEv →
      List PollLinkEv → Prop)
    (endSocketPred : Socks → Prop) (obs : Prop) : Prop :=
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
    ∃ _ : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst s.cx.device_ip_mtu)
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
      InstalledContextRoutes out.ifaceState ∧
      out.ifaceState.changed = false ∧
      endSocketPred out.sockets ∧
      RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      ∃ g₂ h₂ c e4 e6 st,
        IpNativeEvolvedAt ipCfg [] [] [] initialSix ctor c e4 e6
          (liveRoutes4 out.ifaceState.stack.ip) (liveRoutes6 out.ifaceState.stack.ip)
          final.lower.upper g₂ h₂ st

/-- Shared four-layer configured RFC outcome for any `PublicRouteSequence`
followed by a public `InterfaceOf.poll`, carrying `AdmittedLayerStatesLive`,
`Machines.Calls.Joined`, `JoinedPairRecorded`, `InstalledContextRoutes`, and an
explicit `IpNativeEvolvedAt` witness indexed by the exact installed
`liveRoutes4 out.ifaceState.stack.ip` and `liveRoutes6 out.ifaceState.stack.ip`. -/
def AdmittedRouteLifecycleOutcome
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (tcpCfg : fictionet_layer_tcp.memory.Config) (tcpKey : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey)
    (dev dev' : D) (s : iface.InterfaceOf R MB) (ss : Socks) (out : State)
    (linkRelOf : _root_.Link.Calls.Config → StackDriven.LinkState → List LinkConfigEv →
      List PollLinkEv → Prop)
    (endSocketPred : Socks → Prop) (obs : Prop) : Prop :=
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
      (tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst s.cx.device_ip_mtu)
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
      InstalledContextRoutes out.ifaceState ∧
      out.ifaceState.changed = false ∧
      endSocketPred out.sockets ∧
      RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        linkPack.Rel₁ final.lower.lower g₁ h₁ ∧
        (∃ c e4 e6 st,
          IpNativeEvolvedAt ipCfg [] [] [] initialSix ctor c e4 e6
            (liveRoutes4 out.ifaceState.stack.ip) (liveRoutes6 out.ifaceState.stack.ip)
            final.lower.upper g₂ h₂ st) ∧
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

theorem AdmittedRouteLifecycleOutcome.map_linkRel
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State}
    {linkRel₁ linkRel₂ : _root_.Link.Calls.Config → StackDriven.LinkState → List LinkConfigEv →
      List PollLinkEv → Prop}
    {endSocketPred : Socks → Prop} {obs : Prop}
    (hEq : ∀ cfg, linkRel₁ cfg = linkRel₂ cfg)
    (h : AdmittedRouteLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      linkRel₁ endSocketPred obs) :
    AdmittedRouteLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      linkRel₂ endSocketPred obs := by
  obtain ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    hMtu, hForm, hRel, hUdpForm, hUdpRel, rest⟩ := h
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    hMtu, hForm, hRel.trans (hEq linkCfg), hUdpForm, hUdpRel, rest⟩

theorem AdmittedRouteLifecycleOutcome.of_eth_v6
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State}
    {endSocketPred : Socks → Prop} {obs : Prop}
    (hEth : s.stack.link.medium = .Ethernet) (h1280 : 1280 ≤ s.cx.device_ip_mtu.val)
    (h : AdmittedRouteLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      endSocketPred obs) :
    AdmittedRouteLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      LinkConfigRel endSocketPred obs :=
  h.map_linkRel fun _ => configuredLinkRelForMedium_eth_v6 hEth h1280

theorem AdmittedRouteLifecycleOutcome.of_eth_disabled_v6
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State}
    {endSocketPred : Socks → Prop} {obs : Prop}
    (hEth : s.stack.link.medium = .Ethernet) (hLt : s.cx.device_ip_mtu.val < 1280)
    (h : AdmittedRouteLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      endSocketPred obs) :
    AdmittedRouteLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      DisabledV6EthConfigRel endSocketPred obs :=
  h.map_linkRel fun _ => configuredLinkRelForMedium_eth_disabled_v6 hEth hLt

theorem AdmittedRouteLifecycleOutcome.of_bare_ip
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State}
    {endSocketPred : Socks → Prop} {obs : Prop}
    (hIp : s.stack.link.medium = .Ip)
    (h : AdmittedRouteLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      endSocketPred obs) :
    AdmittedRouteLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      BareIpConfigRel endSocketPred obs :=
  h.map_linkRel fun _ => configuredLinkRelForMedium_bare_ip hIp

private theorem ipNativeEvolvedRel_at_live_routes
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {ip₁ ip₂ : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpLayerTop.IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor ip₁ l h) (hEq : ip₁ = ip₂) :
    ∃ c e4 e6 st,
      IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 (liveRoutes4 ip₂) (liveRoutes6 ip₂) ip₁ l h st := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  have hr4 : liveRoutes4 ip₂ = r4 := by rw [← hEq]; exact atSt.inv.routes4Take
  have hr6 : liveRoutes6 ip₂ = r6 := by rw [← hEq]; exact atSt.inv.routes6Take
  exact ⟨c, e4, e6, st, hr4.symm ▸ hr6.symm ▸ atSt⟩

private theorem ipNativeEvolvedRel_commitReadback
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpLayerTop.IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor ip l h) :
    IpNativeLiveBounds ip ∧ ∃ frames, IpLayerQueue.Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp frames := by
  obtain ⟨_, _, _, _, _, st, atSt⟩ := rel
  exact ⟨atSt.inv.nativeBounds, st.q.owed, atSt.inv.owed⟩

/-- **Full `68..65535` route-capable `PublicRouteSequence` headline** for any
native-TX driver (zero-named UDP variant), parameterized only by
`IpNativeHighMtuLiveRouteObligations` and wired to
`ipNativeEvolvedRel_admittedClockSpec_full_range`. -/
theorem public_full_range_route_lifecycle_sequence_native_tx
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
    {acts : List PublicRouteAction}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (routeObs : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeHighMtuLiveRouteObligations R MB cfg [] [] [] initialSix ctor)
    (seq : PublicRouteSequence driver tcp udp ⟨s, dev', ss⟩ acts out) :
    AdmittedRouteLifecycleStagedOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun sk => sk.udp.count = 0#usize)
      (PublicRouteSequenceObservations driver tcp udp ⟨s, dev', ss⟩ acts out) := by
  obtain ⟨linkCfg, freshLink, linkPack, linkMtu, linkEq, _, linkForm, linkRel, linkAdvance⟩ :=
    configuredLinkBundlePack_of_iface_new ifaceNew
  have hSockFields := socket_set_new_fields sockNew
  have udpEq := hSockFields.udpLayerEq
  subst udpState
  obtain ⟨udpCfgLive, udpCount, udpPack, udpFacts, udpForm, udpRel⟩ :=
    udpConfiguredBundlePack_of_new udpLaws startUdp
  obtain ⟨mtu, loopback, ifaceMtu, _, _, _, _, initMtu, ipStart, _⟩ :=
    ipNativeEvolvedRel_start_of_iface_new driver address linkSources ports dev dev' now s ifaceNew
  let ipCfg := initStackIpConfig mtu loopback
  let ipCtor : Whole.State → Prop := fun q =>
    q = { IpLayerBuild.initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
      s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
      (some s.stack.ip.reasm.data_max.val) publicInitialSix.table with
      loopback := ipCfg.loopback, timeout4 := ipCfg.reassembly_timeout_ms.val }
  have ipSpec := ipNativeEvolvedRel_admittedClockSpec_full_range ipCfg [] [] [] initialSix ipCtor
    (routeObs ipCfg ipCtor ipStart)
  rw [StackHeadlineJoin.ipBackUp_eq_pairBack] at ipSpec
  obtain ⟨bundle, _, _, _, seed⟩ :=
    admitted_joined_seed_of_new tcpLaws ifaceNew startTcp installed onDevice sockNew
      linkPack linkEq linkAdvance ipSpec ipStart ipNativeEvolvedBoundaryWitness
      (by
        intro _ _ _ _ _ _ _ _ rel handed endpoint
        exact IpNativeEvolvedRel.v6_transport_from_below rel handed endpoint)
      udpPack
  have batch : RouteLifecycleBatchLaws R MB tcp udp s.cx.device_ip_mtu false linkPack.Rel₁
      (IpNativeEvolvedRel ipCfg [] [] [] initialSix ipCtor)
      (TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      udpPack.Rel₄ (fun sk => sk.udp.count = 0#usize) :=
    { event := fun active => IpEvolvedEv.normal (.setAcquiring4 active)
      ipAcquire := ipNativeEvolvedRel_acquireStep ipCfg [] [] [] initialSix ipCtor
      ipConfigure := ipConfigureCommitStep_native
      ipCommitReadback := ipNativeEvolvedRel_commitReadback
      linkLaws := by rw [linkRel]; exact configuredLinkStagedClockLaws R MB linkCfg _ _
      udpSyncBatch := by rw [udpRel]; exact stagedUdpSyncBatchStep_of_zero_named udpLaws udpAddresses udpFacts
      fixedTcp := by
        intro _ _ _ _ related; obtain ⟨_, _, top, _, _, _, _⟩ := related
        exact top.clock_inv.device_mtu_eq
      tcpSync := by simp }
  have media {link log history} (related : linkPack.Rel₁ link log history) :=
    configuredLinkRelForMedium_media (linkRel ▸ related)
  obtain ⟨controlOut, final, devEq, obs, hInst, hChg, hZero, _, rows, reach, g₂, h₂, hIpRel⟩ :=
    admitted_route_lifecycle_sequence_native_tx (bundle := bundle)
      tcpLaws.rows udpLaws.rows ifaceNew startTcp installed onDevice startUdp sockNew batch
      udpCountInvariant_zero_named hSockFields.udpCount entries
      IpNativeEvolvedRel.stack_copied_udpSourcesValid
      header_plus_ip_max_le_usize_max configured_ipHeaderBound
      (fun before after => (media after).1.trans (media before).1.symm)
      (fun live => (IpNativeEvolvedRel.egressMtu live).payload)
      (by
        intro link ip l₁ h₁ l₂ h₂ bare linkLive ipLive
        have nativeBare : s.stack.link.medium = .Ip := (media linkLive).1.symm.trans bare
        have related : configuredLinkRelForMedium linkCfg s.cx.device_ip_mtu s.stack.link.medium link l₁ h₁ :=
          linkRel ▸ linkLive
        rw [nativeBare] at related
        obtain ⟨_, linkDevice, linkNd⟩ := BareIpConfigRel.configured_link_mtus linkMtu related
        have cfgMtu := (IpNativeEvolvedRel.egressMtu ipStart).device.symm.trans initMtu.device
        have same := (IpNativeEvolvedRel.egressMtu ipLive).device.trans cfgMtu
        rw [linkDevice, linkNd, same]; exact ⟨ifaceMtu, ifaceMtu⟩)
      (fun ethernet related => (media related).2 ethernet) seed seq
  have hIpEq : final.lower.upper = out.ifaceState.stack.ip := by rw [rows.2]; rfl
  obtain ⟨c, e4, e6, st, atSt⟩ := ipNativeEvolvedRel_at_live_routes hIpRel hIpEq
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, _, udpCount, udpPack,
    linkMtu, linkForm, linkRel, udpForm, udpRel, bundle, controlOut, final, devEq, obs,
    hInst, hChg, hZero, rows, reach, g₂, h₂, c, e4, e6, st, atSt⟩

/-- **Full `68..65535` route-capable `PublicRouteSequence` + closing `poll`
headline** for any native-TX driver (zero-named UDP variant), carrying the exact
installed IPv4/IPv6 routes into the live four-layer RFC history. -/
theorem public_full_range_route_lifecycle_then_poll_native_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {mid out : State}
    {acts : List PublicRouteAction} {answer : iface.PollResult}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (routeObs : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeHighMtuLiveRouteObligations R MB cfg [] [] [] initialSix ctor)
    (prefixSeq : PublicRouteSequence driver tcp udp ⟨s, dev', ss⟩ acts mid)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedRouteLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun sk => sk.udp.count = 0#usize)
      (PublicRouteSequenceObservations driver tcp udp ⟨s, dev', ss⟩
          (acts ++ [.poll timestamp answer]) out ∧
        PublicRouteStepObservation driver tcp udp mid (.poll timestamp answer) out) := by
  obtain ⟨linkCfg, freshLink, linkPack, linkMtu, linkEq, _, linkForm, linkRel, linkAdvance⟩ :=
    configuredLinkBundlePack_of_iface_new ifaceNew
  have hSockFields := socket_set_new_fields sockNew
  have udpEq := hSockFields.udpLayerEq
  subst udpState
  obtain ⟨udpCfgLive, udpCount, udpPack, udpFacts, udpForm, udpRel⟩ :=
    udpConfiguredBundlePack_of_new udpLaws startUdp
  obtain ⟨mtu, loopback, ifaceMtu, _, _, _, _, initMtu, ipStart, _⟩ :=
    ipNativeEvolvedRel_start_of_iface_new driver address linkSources ports dev dev' now s ifaceNew
  let ipCfg := initStackIpConfig mtu loopback
  let ipCtor : Whole.State → Prop := fun q =>
    q = { IpLayerBuild.initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
      s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
      (some s.stack.ip.reasm.data_max.val) publicInitialSix.table with
      loopback := ipCfg.loopback, timeout4 := ipCfg.reassembly_timeout_ms.val }
  have ipSpec := ipNativeEvolvedRel_admittedClockSpec_full_range ipCfg [] [] [] initialSix ipCtor
    (routeObs ipCfg ipCtor ipStart)
  rw [StackHeadlineJoin.ipBackUp_eq_pairBack] at ipSpec
  obtain ⟨bundle, _, _, _, seed⟩ :=
    admitted_joined_seed_of_new tcpLaws ifaceNew startTcp installed onDevice sockNew
      linkPack linkEq linkAdvance ipSpec ipStart ipNativeEvolvedBoundaryWitness
      (by
        intro _ _ _ _ _ _ _ _ rel handed endpoint
        exact IpNativeEvolvedRel.v6_transport_from_below rel handed endpoint)
      udpPack
  have batch : RouteLifecycleBatchLaws R MB tcp udp s.cx.device_ip_mtu false linkPack.Rel₁
      (IpNativeEvolvedRel ipCfg [] [] [] initialSix ipCtor)
      (TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      udpPack.Rel₄ (fun sk => sk.udp.count = 0#usize) :=
    { event := fun active => IpEvolvedEv.normal (.setAcquiring4 active)
      ipAcquire := ipNativeEvolvedRel_acquireStep ipCfg [] [] [] initialSix ipCtor
      ipConfigure := ipConfigureCommitStep_native
      ipCommitReadback := ipNativeEvolvedRel_commitReadback
      linkLaws := by rw [linkRel]; exact configuredLinkStagedClockLaws R MB linkCfg _ _
      udpSyncBatch := by rw [udpRel]; exact stagedUdpSyncBatchStep_of_zero_named udpLaws udpAddresses udpFacts
      fixedTcp := by
        intro _ _ _ _ related; obtain ⟨_, _, top, _, _, _, _⟩ := related
        exact top.clock_inv.device_mtu_eq
      tcpSync := by simp }
  have media {link log history} (related : linkPack.Rel₁ link log history) :=
    configuredLinkRelForMedium_media (linkRel ▸ related)
  obtain ⟨controlOut, final, devEq, obs, lastObs, hInst, hChg, hZero, rows, reach, live,
      g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, rL, rI, rT, rU, j12, jPair⟩ :=
    admitted_route_lifecycle_then_poll_native_tx (bundle := bundle)
      tcpLaws.rows udpLaws.rows ifaceNew startTcp installed onDevice startUdp sockNew batch
      udpCountInvariant_zero_named hSockFields.udpCount entries
      IpNativeEvolvedRel.stack_copied_udpSourcesValid
      header_plus_ip_max_le_usize_max configured_ipHeaderBound
      (fun before after => (media after).1.trans (media before).1.symm)
      (fun live => (IpNativeEvolvedRel.egressMtu live).payload)
      (by
        intro link ip l₁ h₁ l₂ h₂ bare linkLive ipLive
        have nativeBare : s.stack.link.medium = .Ip := (media linkLive).1.symm.trans bare
        have related : configuredLinkRelForMedium linkCfg s.cx.device_ip_mtu s.stack.link.medium link l₁ h₁ :=
          linkRel ▸ linkLive
        rw [nativeBare] at related
        obtain ⟨_, linkDevice, linkNd⟩ := BareIpConfigRel.configured_link_mtus linkMtu related
        have cfgMtu := (IpNativeEvolvedRel.egressMtu ipStart).device.symm.trans initMtu.device
        have same := (IpNativeEvolvedRel.egressMtu ipLive).device.trans cfgMtu
        rw [linkDevice, linkNd, same]; exact ⟨ifaceMtu, ifaceMtu⟩)
      (fun ethernet related => (media related).2 ethernet) seed prefixSeq returned
  have hIpEq : final.lower.upper = out.ifaceState.stack.ip := by rw [rows.2]; rfl
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, _, udpCount, udpPack,
    linkMtu, linkForm, linkRel, udpForm, udpRel, bundle, controlOut, final, devEq,
    ⟨obs, lastObs⟩, hInst, hChg, hZero, rows, reach, live,
    g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, rL, ipNativeEvolvedRel_at_live_routes rI hIpEq,
    rT, rU, j12, jPair⟩

/-- **Full `68..65535` route-capable `PublicRouteSequence` headline** for any
exact-TX driver (zero-named UDP variant). -/
theorem public_full_range_route_lifecycle_sequence_exact_tx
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
    {acts : List PublicRouteAction}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (exactTx : ∀ t, ExactTxGrant driver t)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (routeObs : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeHighMtuLiveRouteObligations R MB cfg [] [] [] initialSix ctor)
    (seq : PublicRouteSequence driver tcp udp ⟨s, dev', ss⟩ acts out) :
    AdmittedRouteLifecycleStagedOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun sk => sk.udp.count = 0#usize)
      (PublicRouteSequenceObservationsExactTx driver tcp udp ⟨s, dev', ss⟩ acts out) := by
  obtain ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, udpFacts, udpCount, udpPack,
    linkMtu, linkForm, linkRel, udpForm, udpRel, bundle, controlOut, final, devEq, obs,
    hInst, hChg, hZero, rows, reach, g₂, h₂, c, e4, e6, st, atSt⟩ :=
    public_full_range_route_lifecycle_sequence_native_tx tcpLaws udpLaws entries udpAddresses
      ifaceNew startTcp installed onDevice startUdp sockNew routeObs seq
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, udpFacts, udpCount, udpPack,
    linkMtu, linkForm, linkRel, udpForm, udpRel, bundle, controlOut, final, devEq,
    obs.toExactTx exactTx, hInst, hChg, hZero, rows, reach, g₂, h₂, c, e4, e6, st, atSt⟩

/-- **Full `68..65535` route-capable `PublicRouteSequence` + closing `poll`
headline** for any exact-TX driver (zero-named UDP variant). -/
theorem public_full_range_route_lifecycle_then_poll_exact_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {mid out : State}
    {acts : List PublicRouteAction} {answer : iface.PollResult}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (exactTx : ∀ t, ExactTxGrant driver t)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (routeObs : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeHighMtuLiveRouteObligations R MB cfg [] [] [] initialSix ctor)
    (prefixSeq : PublicRouteSequence driver tcp udp ⟨s, dev', ss⟩ acts mid)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedRouteLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun sk => sk.udp.count = 0#usize)
      (PublicRouteSequenceObservationsExactTx driver tcp udp ⟨s, dev', ss⟩
          (acts ++ [.poll timestamp answer]) out ∧
        PublicRouteStepObservationExactTx driver tcp udp mid (.poll timestamp answer) out) := by
  obtain ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, udpFacts, udpCount, udpPack,
    linkMtu, linkForm, linkRel, udpForm, udpRel, bundle, controlOut, final, devEq,
    ⟨obs, lastObs⟩, hInst, hChg, hZero, rows, reach, live, hist⟩ :=
    public_full_range_route_lifecycle_then_poll_native_tx tcpLaws udpLaws entries udpAddresses
      ifaceNew startTcp installed onDevice startUdp sockNew routeObs prefixSeq returned
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, udpFacts, udpCount, udpPack,
    linkMtu, linkForm, linkRel, udpForm, udpRel, bundle, controlOut, final, devEq,
    ⟨obs.toExactTx exactTx, lastObs.toExactTx exactTx⟩, hInst, hChg, hZero, rows, reach, live, hist⟩

/-- **Full `68..65535` route-capable `PublicRouteSequence` + closing `poll`
headline for configured UDP sockets** (under `RetainedSyncExclusionObligation`),
carrying the exact installed IPv4/IPv6 routes into the live four-layer RFC
history for any native-TX driver. -/
theorem public_full_range_route_lifecycle_configured_udp_then_poll_native_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {mid out : State}
    {acts : List PublicRouteAction} {answer : iface.PollResult}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (routeObs : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeHighMtuLiveRouteObligations R MB cfg [] [] [] initialSix ctor)
    (retainedExclusion : ∀ (c : UdpLayerSim.Cfg) (facts : Udp.Host.Facts) (n : Usize),
      UdpConfiguredStableRel Udp c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) tcp udp c facts n)
    (prefixSeq : PublicRouteSequence driver tcp udp ⟨s, dev', ss⟩ acts mid)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedRouteLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun _ => True)
      (PublicRouteSequenceObservations driver tcp udp ⟨s, dev', ss⟩
          (acts ++ [.poll timestamp answer]) out ∧
        PublicRouteStepObservation driver tcp udp mid (.poll timestamp answer) out) := by
  obtain ⟨linkCfg, freshLink, linkPack, linkMtu, linkEq, _, linkForm, linkRel, linkAdvance⟩ :=
    configuredLinkBundlePack_of_iface_new ifaceNew
  have hSockFields := socket_set_new_fields sockNew
  have udpEq := hSockFields.udpLayerEq
  subst udpState
  obtain ⟨udpCfgLive, udpCount, udpPack, udpFacts, udpForm, udpRel⟩ :=
    udpConfiguredBundlePack_of_new udpLaws startUdp
  obtain ⟨mtu, loopback, ifaceMtu, _, _, _, _, initMtu, ipStart, _⟩ :=
    ipNativeEvolvedRel_start_of_iface_new driver address linkSources ports dev dev' now s ifaceNew
  let ipCfg := initStackIpConfig mtu loopback
  let ipCtor : Whole.State → Prop := fun q =>
    q = { IpLayerBuild.initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
      s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
      (some s.stack.ip.reasm.data_max.val) publicInitialSix.table with
      loopback := ipCfg.loopback, timeout4 := ipCfg.reassembly_timeout_ms.val }
  have ipSpec := ipNativeEvolvedRel_admittedClockSpec_full_range ipCfg [] [] [] initialSix ipCtor
    (routeObs ipCfg ipCtor ipStart)
  rw [StackHeadlineJoin.ipBackUp_eq_pairBack] at ipSpec
  obtain ⟨bundle, _, _, _, seed⟩ :=
    admitted_joined_seed_of_new tcpLaws ifaceNew startTcp installed onDevice sockNew
      linkPack linkEq linkAdvance ipSpec ipStart ipNativeEvolvedBoundaryWitness
      (by
        intro _ _ _ _ _ _ _ _ rel handed endpoint
        exact IpNativeEvolvedRel.v6_transport_from_below rel handed endpoint)
      udpPack
  have hUdpStart := (congrFun (congrFun (congrFun udpRel ss.udp.udp) []) []).mp udpPack.start₄
  have batch : RouteLifecycleBatchLaws R MB tcp udp s.cx.device_ip_mtu false linkPack.Rel₁
      (IpNativeEvolvedRel ipCfg [] [] [] initialSix ipCtor)
      (TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      udpPack.Rel₄ (fun _ => True) :=
    { event := fun active => IpEvolvedEv.normal (.setAcquiring4 active)
      ipAcquire := ipNativeEvolvedRel_acquireStep ipCfg [] [] [] initialSix ipCtor
      ipConfigure := ipConfigureCommitStep_native
      ipCommitReadback := ipNativeEvolvedRel_commitReadback
      linkLaws := by rw [linkRel]; exact configuredLinkStagedClockLaws R MB linkCfg _ _
      udpSyncBatch := by
        rw [udpRel]
        intro _ _ _ _ hLow hS ⟨hValid, _⟩ hRel hSync
        exact stagedUdpSyncBatchStep_of_retainedExclusion udpLaws udpAddresses udpFacts
          (retainedExclusion udpCfgLive _ udpCount hUdpStart) hLow hS hValid hRel hSync
      fixedTcp := by
        intro _ _ _ _ related; obtain ⟨_, _, top, _, _, _, _⟩ := related
        exact top.clock_inv.device_mtu_eq
      tcpSync := by simp }
  have media {link log history} (related : linkPack.Rel₁ link log history) :=
    configuredLinkRelForMedium_media (linkRel ▸ related)
  obtain ⟨controlOut, final, devEq, obs, lastObs, hInst, hChg, hTrue, rows, reach, live,
      g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, rL, rI, rT, rU, j12, jPair⟩ :=
    admitted_route_lifecycle_then_poll_native_tx (bundle := bundle)
      tcpLaws.rows udpLaws.rows ifaceNew startTcp installed onDevice startUdp sockNew batch
      udpCountInvariant_true trivial entries
      IpNativeEvolvedRel.stack_copied_udpSourcesValid
      header_plus_ip_max_le_usize_max configured_ipHeaderBound
      (fun before after => (media after).1.trans (media before).1.symm)
      (fun live => (IpNativeEvolvedRel.egressMtu live).payload)
      (by
        intro link ip l₁ h₁ l₂ h₂ bare linkLive ipLive
        have nativeBare : s.stack.link.medium = .Ip := (media linkLive).1.symm.trans bare
        have related : configuredLinkRelForMedium linkCfg s.cx.device_ip_mtu s.stack.link.medium link l₁ h₁ :=
          linkRel ▸ linkLive
        rw [nativeBare] at related
        obtain ⟨_, linkDevice, linkNd⟩ := BareIpConfigRel.configured_link_mtus linkMtu related
        have cfgMtu := (IpNativeEvolvedRel.egressMtu ipStart).device.symm.trans initMtu.device
        have same := (IpNativeEvolvedRel.egressMtu ipLive).device.trans cfgMtu
        rw [linkDevice, linkNd, same]; exact ⟨ifaceMtu, ifaceMtu⟩)
      (fun ethernet related => (media related).2 ethernet) seed prefixSeq returned
  have hIpEq : final.lower.upper = out.ifaceState.stack.ip := by rw [rows.2]; rfl
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, _, udpCount, udpPack,
    linkMtu, linkForm, linkRel, udpForm, udpRel, bundle, controlOut, final, devEq,
    ⟨obs, lastObs⟩, hInst, hChg, hTrue, rows, reach, live,
    g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, rL, ipNativeEvolvedRel_at_live_routes rI hIpEq,
    rT, rU, j12, jPair⟩

end RouteLifecycleFullRange

#print axioms AdmittedRouteLifecycleOutcome.map_linkRel
#print axioms AdmittedRouteLifecycleOutcome.of_eth_v6
#print axioms AdmittedRouteLifecycleOutcome.of_eth_disabled_v6
#print axioms AdmittedRouteLifecycleOutcome.of_bare_ip
#print axioms public_full_range_route_lifecycle_sequence_native_tx
#print axioms public_full_range_route_lifecycle_then_poll_native_tx
#print axioms public_full_range_route_lifecycle_sequence_exact_tx
#print axioms public_full_range_route_lifecycle_then_poll_exact_tx
#print axioms public_full_range_route_lifecycle_configured_udp_then_poll_native_tx

end StackGlue.Poll
