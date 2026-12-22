import StackProofs.Top.Glue.PollNativeEmptyRoutesInductiveSequence
import StackProofs.Top.Glue.PollConfiguredPublicApplicationsStorage

/-! # Inductive empty-route public poll headlines across all media and standard storage

Discharges the live empty-route premise (`emptyRoutesOfStart`) inductively from
`InterfaceOf.new`, completed empty-route `InterfaceOf.configure`, and public
`InterfaceOf.poll` sequences across the full native `68..65535` device MTU range
and all three supported media (`LinkConfigRel`, `DisabledV6EthConfigRel`,
`BareIpConfigRel`), leaving only the distinct native arrival continuation
(`IpNativeEmptyRoutesArriveClause` / `IpNativeArriveClause`) and retained UDP
compatibility (`RetainedSyncExclusionObligation`) explicit. -/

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

section InductiveEmptyRoutesHeadlines

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "initialSix" => publicInitialSix

/-- Shared four-layer configured RFC outcome produced by the inductive empty-route
public poll headlines, explicitly carrying `IpNativeEmptyRoutesRel`,
`IpNativeEmptyRoutes final.lower.upper`, and `EmptyContextRoutes out.ifaceState.cx`. -/
def AdmittedNativeEmptyRoutesOutcome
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
      (tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      linkPack.r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor s.cx.device_ip_mtu)
      RfcFormIpReading.ipBack linkPack.Rel₁ _root_.Link.Calls.linkSized
      (_root_.Link.Calls.linkSizedDownFor s.cx.device_ip_mtu)
      (ipNativeEvolvedRfc ipCfg [] [] [] initialSix) RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
      TcpProtoSpec.HostCalls.tcpBack (IpNativeEmptyRoutesRel ipCfg [] [] [] initialSix ctor)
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
      EmptyContextRoutes out.ifaceState.cx ∧
      IpNativeEmptyRoutes final.lower.upper ∧
      RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        linkPack.Rel₁ final.lower.lower g₁ h₁ ∧
        IpNativeEmptyRoutesRel ipCfg [] [] [] initialSix ctor final.lower.upper g₂ h₂ ∧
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

theorem AdmittedNativeEmptyRoutesOutcome.map_linkRel
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State}
    {linkRel₁ linkRel₂ : _root_.Link.Calls.Config → StackDriven.LinkState → List LinkConfigEv →
      List PollLinkEv → Prop}
    {obs : Prop}
    (hEq : ∀ cfg, linkRel₁ cfg = linkRel₂ cfg)
    (h : AdmittedNativeEmptyRoutesOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      linkRel₁ obs) :
    AdmittedNativeEmptyRoutesOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      linkRel₂ obs := by
  obtain ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    hMtu, hForm, hRel, hUdpForm, hUdpRel, rest⟩ := h
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    hMtu, hForm, hRel.trans (hEq linkCfg), hUdpForm, hUdpRel, rest⟩

theorem AdmittedNativeEmptyRoutesOutcome.of_eth_v6
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State} {obs : Prop}
    (hEth : s.stack.link.medium = .Ethernet) (h1280 : 1280 ≤ s.cx.device_ip_mtu.val)
    (h : AdmittedNativeEmptyRoutesOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium) obs) :
    AdmittedNativeEmptyRoutesOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      LinkConfigRel obs :=
  h.map_linkRel fun _ => configuredLinkRelForMedium_eth_v6 hEth h1280

theorem AdmittedNativeEmptyRoutesOutcome.of_eth_disabled_v6
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State} {obs : Prop}
    (hEth : s.stack.link.medium = .Ethernet) (hLt : s.cx.device_ip_mtu.val < 1280)
    (h : AdmittedNativeEmptyRoutesOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium) obs) :
    AdmittedNativeEmptyRoutesOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      DisabledV6EthConfigRel obs :=
  h.map_linkRel fun _ => configuredLinkRelForMedium_eth_disabled_v6 hEth hLt

theorem AdmittedNativeEmptyRoutesOutcome.of_bare_ip
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State} {obs : Prop}
    (hIp : s.stack.link.medium = .Ip)
    (h : AdmittedNativeEmptyRoutesOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium) obs) :
    AdmittedNativeEmptyRoutesOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      BareIpConfigRel obs :=
  h.map_linkRel fun _ => configuredLinkRelForMedium_bare_ip hIp

/-- Full-range (`68..65535`) multi-poll sequence headline across all three supported
media with ZERO `emptyRoutesOfStart` premise and ZERO `ExactTxGrant` premise. -/
theorem inductive_empty_routes_public_poll_sequence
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
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEmptyRoutesRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeEmptyRoutesArriveClause R MB cfg [] [] [] initialSix ctor)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel Udp c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) tcp udp c facts n)
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    AdmittedNativeEmptyRoutesOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollSequenceObservations driver tcp udp ⟨s, dev', ss⟩ calls out ∧
        GrantPollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out) := by
  obtain ⟨linkCfg, freshLink, linkPack, linkMtu, linkEq, _, linkForm, linkRel, linkAdvance⟩ :=
    configuredLinkBundlePack_of_iface_new ifaceNew
  have udpEq := (socket_set_new_fields sockNew).udpLayerEq
  subst udpState
  obtain ⟨udpCfgLive, udpCount, udpPack, udpFacts, udpForm, udpRel⟩ :=
    udpConfiguredBundlePack_of_new udpLaws startUdp
  obtain ⟨mtu, loopback, ifaceMtu, _, _, _, _, initMtu, ipStart, _⟩ :=
    ipNativeEmptyRoutesRel_start_of_iface_new driver address linkSources ports dev dev' now s ifaceNew
  let ipCfg := initStackIpConfig mtu loopback
  let ipCtor : Whole.State → Prop := fun q =>
    q = { IpLayerBuild.initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
      s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
      (some s.stack.ip.reasm.data_max.val) publicInitialSix.table with
      loopback := ipCfg.loopback, timeout4 := ipCfg.reassembly_timeout_ms.val }
  have ipSpec := ipNativeEmptyRoutesRel_admittedClockSpec ipCfg [] [] [] initialSix ipCtor
    (arriveOfStart ipCfg ipCtor ipStart)
  rw [StackHeadlineJoin.ipBackUp_eq_pairBack] at ipSpec
  obtain ⟨bundle, _, _, _, seed⟩ :=
    admitted_joined_seed_of_new tcpLaws ifaceNew startTcp installed onDevice sockNew
      linkPack linkEq linkAdvance ipSpec ipStart ipNativeEmptyRoutesBoundaryWitness
      (by
        intro _ _ _ _ _ _ _ _ rel handed endpoint
        exact IpNativeEmptyRoutesRel.v6_transport_from_below rel handed endpoint)
      udpPack
  have batch : EmptyRouteConfigBatchLaws R MB tcp udp s.cx.device_ip_mtu false linkPack.Rel₁
      (IpNativeEmptyRoutesRel ipCfg [] [] [] initialSix ipCtor)
      (TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      udpPack.Rel₄ StackUdpSourcesValid :=
    { event := fun active => IpEvolvedEv.normal (.setAcquiring4 active)
      ipAcquire := ipNativeEmptyRoutesRel_acquireStep ipCfg [] [] [] initialSix ipCtor
      ipConfigureEmpty := ipNativeEmptyRoutesRel_configure_empty
      linkLaws := by rw [linkRel]; exact configuredLinkStagedClockLaws R MB linkCfg _ _
      udpSyncBatch := by
        rw [udpRel]
        exact stagedUdpSyncBatchStep_of_evolvedUdp_survivors udpLaws udpAddresses udpFacts
          ((nativeUdpSyncSurvivorsCompatible_iff_retainedExclusion udpLaws).2
            (retainedExclusion _ _ _ udpFacts (udpRel ▸ udpPack.start₄)))
      fixedTcp := by
        intro _ _ _ _ related
        obtain ⟨_, _, top, _, _, _, _⟩ := related
        exact top.clock_inv.device_mtu_eq
      tcpSync := by simp }
  have media {link log history} (related : linkPack.Rel₁ link log history) :=
    configuredLinkRelForMedium_media (linkRel ▸ related)
  obtain ⟨controlOut, final, devEq, obs, hEmptyCtx, _, rows, reach, live, hist⟩ :=
    admitted_empty_routes_public_poll_sequence (bundle := bundle)
      tcpLaws.rows udpLaws.rows ifaceNew startTcp installed onDevice startUdp sockNew batch entries
      IpNativeEmptyRoutesRel.stack_copied_udpSourcesValid header_plus_ip_max_le_usize_max
      configured_ipHeaderBound
      (fun before after => (media after).1.trans (media before).1.symm)
      (fun live => (IpNativeEmptyRoutesRel.egressMtu live).payload)
      (by
        intro link ip l₁ h₁ l₂ h₂ bare linkLive ipLive
        have nativeBare : s.stack.link.medium = .Ip := (media linkLive).1.symm.trans bare
        have related : configuredLinkRelForMedium linkCfg s.cx.device_ip_mtu s.stack.link.medium link l₁ h₁ :=
          linkRel ▸ linkLive
        rw [nativeBare] at related
        obtain ⟨_, linkDevice, linkNd⟩ := BareIpConfigRel.configured_link_mtus linkMtu related
        have cfgMtu := (IpNativeEmptyRoutesRel.egressMtu ipStart).device.symm.trans initMtu.device
        have same := (IpNativeEmptyRoutesRel.egressMtu ipLive).device.trans cfgMtu
        rw [linkDevice, linkNd, same]
        exact ⟨ifaceMtu, ifaceMtu⟩)
      (fun ethernet related => (media related).2 ethernet) seed seq
  have hHist := hist
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hIpEmptyRel, _⟩ := hist
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, _, udpCount, udpPack,
    linkMtu, linkForm, linkRel, udpForm, udpRel, bundle, controlOut, final, devEq,
    ⟨obs, obs.toGrantPollSequenceTraces⟩, hEmptyCtx, hIpEmptyRel.empty, rows, reach, live, hHist⟩

/-- Full-range (`68..65535`) single-call public poll headline with ZERO
`emptyRoutesOfStart` premise and ZERO `ExactTxGrant` premise. -/
theorem inductive_empty_routes_public_poll_first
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
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEmptyRoutesRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeEmptyRoutesArriveClause R MB cfg [] [] [] initialSix ctor)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel Udp c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) tcp udp c facts n)
    (returned : iface.InterfaceOf.poll driver tcp udp s timestamp dev' ss = ok (answer, out.toTuple)) :
    AdmittedNativeEmptyRoutesOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver tcp udp ⟨s, dev', ss⟩ out timestamp answer ∧
        GrantPollStepTrace driver tcp udp ⟨s, dev', ss⟩ out timestamp) := by
  have seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ [(timestamp, answer)] out :=
    .cons returned (.nil out)
  obtain ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    hMtu, hForm, hRel, hUdpForm, hUdpRel, bundle, controlOut, final, devEq, ⟨_, _⟩,
    hEmptyCtx, hEmptyIp, rows, reach, live, hist⟩ :=
    inductive_empty_routes_public_poll_sequence tcpLaws udpLaws entries udpAddresses
      ifaceNew startTcp installed onDevice startUdp sockNew arriveOfStart retainedExclusion seq
  have hStepObs : PublicGrantPollStepObservation driver tcp udp ⟨s, dev', ss⟩ out timestamp answer :=
    (public_grant_poll_step_observation_iff (start := ⟨s, dev', ss⟩) (out := out)).1 returned
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    hMtu, hForm, hRel, hUdpForm, hUdpRel, bundle, controlOut, final, devEq,
    ⟨hStepObs, hStepObs.toGrantPollStepTrace⟩, hEmptyCtx, hEmptyIp, rows, reach, live, hist⟩

/-- Arbitrary interleaved sequence of completed empty-route `InterfaceOf.configure`
calls (and rejected `false` returns) and public `InterfaceOf.poll` calls from
`InterfaceOf.new`, followed by a public `InterfaceOf.poll`, produces the full
four-layer `AdmittedNativeEmptyRoutesOutcome` with ZERO `emptyRoutesOfStart` premise
and ZERO `ExactTxGrant` premise. -/
theorem inductive_empty_routes_interleaved_then_poll
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {mid out : State} {answer : iface.PollResult}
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
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEmptyRoutesRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeEmptyRoutesArriveClause R MB cfg [] [] [] initialSix ctor)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel Udp c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) tcp udp c facts n)
    (prefixSeq : EmptyRoutePublicSequence driver tcp udp ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedNativeEmptyRoutesOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver tcp udp mid out timestamp answer ∧
        GrantPollStepTrace driver tcp udp mid out timestamp) := by
  obtain ⟨linkCfg, freshLink, linkPack, linkMtu, linkEq, _, linkForm, linkRel, linkAdvance⟩ :=
    configuredLinkBundlePack_of_iface_new ifaceNew
  have udpEq := (socket_set_new_fields sockNew).udpLayerEq
  subst udpState
  obtain ⟨udpCfgLive, udpCount, udpPack, udpFacts, udpForm, udpRel⟩ :=
    udpConfiguredBundlePack_of_new udpLaws startUdp
  obtain ⟨mtu, loopback, ifaceMtu, _, _, _, _, initMtu, ipStart, _⟩ :=
    ipNativeEmptyRoutesRel_start_of_iface_new driver address linkSources ports dev dev' now s ifaceNew
  let ipCfg := initStackIpConfig mtu loopback
  let ipCtor : Whole.State → Prop := fun q =>
    q = { IpLayerBuild.initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
      s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
      (some s.stack.ip.reasm.data_max.val) publicInitialSix.table with
      loopback := ipCfg.loopback, timeout4 := ipCfg.reassembly_timeout_ms.val }
  have ipSpec := ipNativeEmptyRoutesRel_admittedClockSpec ipCfg [] [] [] initialSix ipCtor
    (arriveOfStart ipCfg ipCtor ipStart)
  rw [StackHeadlineJoin.ipBackUp_eq_pairBack] at ipSpec
  obtain ⟨bundle, _, _, _, seed⟩ :=
    admitted_joined_seed_of_new tcpLaws ifaceNew startTcp installed onDevice sockNew
      linkPack linkEq linkAdvance ipSpec ipStart ipNativeEmptyRoutesBoundaryWitness
      (by
        intro _ _ _ _ _ _ _ _ rel handed endpoint
        exact IpNativeEmptyRoutesRel.v6_transport_from_below rel handed endpoint)
      udpPack
  have batch : EmptyRouteConfigBatchLaws R MB tcp udp s.cx.device_ip_mtu false linkPack.Rel₁
      (IpNativeEmptyRoutesRel ipCfg [] [] [] initialSix ipCtor)
      (TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      udpPack.Rel₄ StackUdpSourcesValid :=
    { event := fun active => IpEvolvedEv.normal (.setAcquiring4 active)
      ipAcquire := ipNativeEmptyRoutesRel_acquireStep ipCfg [] [] [] initialSix ipCtor
      ipConfigureEmpty := ipNativeEmptyRoutesRel_configure_empty
      linkLaws := by rw [linkRel]; exact configuredLinkStagedClockLaws R MB linkCfg _ _
      udpSyncBatch := by
        rw [udpRel]
        exact stagedUdpSyncBatchStep_of_evolvedUdp_survivors udpLaws udpAddresses udpFacts
          ((nativeUdpSyncSurvivorsCompatible_iff_retainedExclusion udpLaws).2
            (retainedExclusion _ _ _ udpFacts (udpRel ▸ udpPack.start₄)))
      fixedTcp := by
        intro _ _ _ _ related
        obtain ⟨_, _, top, _, _, _, _⟩ := related
        exact top.clock_inv.device_mtu_eq
      tcpSync := by simp }
  have media {link log history} (related : linkPack.Rel₁ link log history) :=
    configuredLinkRelForMedium_media (linkRel ▸ related)
  obtain ⟨controlOut, final, devEq, obs, hEmptyCtx, rows, reach, live, hist⟩ :=
    admitted_empty_routes_interleaved_then_poll (bundle := bundle)
      tcpLaws.rows udpLaws.rows ifaceNew startTcp installed onDevice startUdp sockNew batch entries
      IpNativeEmptyRoutesRel.stack_copied_udpSourcesValid header_plus_ip_max_le_usize_max
      configured_ipHeaderBound
      (fun before after => (media after).1.trans (media before).1.symm)
      (fun live => (IpNativeEmptyRoutesRel.egressMtu live).payload)
      (by
        intro link ip l₁ h₁ l₂ h₂ bare linkLive ipLive
        have nativeBare : s.stack.link.medium = .Ip := (media linkLive).1.symm.trans bare
        have related : configuredLinkRelForMedium linkCfg s.cx.device_ip_mtu s.stack.link.medium link l₁ h₁ :=
          linkRel ▸ linkLive
        rw [nativeBare] at related
        obtain ⟨_, linkDevice, linkNd⟩ := BareIpConfigRel.configured_link_mtus linkMtu related
        have cfgMtu := (IpNativeEmptyRoutesRel.egressMtu ipStart).device.symm.trans initMtu.device
        have same := (IpNativeEmptyRoutesRel.egressMtu ipLive).device.trans cfgMtu
        rw [linkDevice, linkNd, same]
        exact ⟨ifaceMtu, ifaceMtu⟩)
      (fun ethernet related => (media related).2 ethernet) seed prefixSeq returned
  have hHist := hist
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hIpEmptyRel, _⟩ := hist
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, _, udpCount, udpPack,
    linkMtu, linkForm, linkRel, udpForm, udpRel, bundle, controlOut, final, devEq,
    ⟨obs, obs.toGrantPollStepTrace⟩, hEmptyCtx, hIpEmptyRel.empty, rows, reach, live, hHist⟩

/-- IPv6-capable Ethernet (`LinkConfigRel`) multi-poll sequence headline with ZERO
`emptyRoutesOfStart` premise and ZERO `ExactTxGrant` premise. -/
theorem inductive_empty_routes_eth_v6_sequence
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
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (hEth : s.stack.link.medium = .Ethernet) (h1280 : 1280 ≤ s.cx.device_ip_mtu.val)
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeArriveClause R MB cfg [] [] [] initialSix ctor)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel Udp c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) tcp udp c facts n)
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    AdmittedNativeEmptyRoutesOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      LinkConfigRel
      (PublicGrantPollSequenceObservations driver tcp udp ⟨s, dev', ss⟩ calls out ∧
        GrantPollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out) :=
  (inductive_empty_routes_public_poll_sequence tcpLaws udpLaws entries udpAddresses
    ifaceNew startTcp installed onDevice startUdp sockNew
    (fun cfg ctor start => IpNativeArriveClause.toEmptyRoutes (arriveOfStart cfg ctor start.toEvolved))
    retainedExclusion seq).of_eth_v6 hEth h1280

/-- IPv6-disabled Ethernet (`DisabledV6EthConfigRel`) multi-poll sequence headline
with ZERO `emptyRoutesOfStart` premise and ZERO `ExactTxGrant` premise. -/
theorem inductive_empty_routes_eth_disabled_v6_sequence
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
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (hEth : s.stack.link.medium = .Ethernet) (hLt : s.cx.device_ip_mtu.val < 1280)
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeArriveClause R MB cfg [] [] [] initialSix ctor)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel Udp c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) tcp udp c facts n)
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    AdmittedNativeEmptyRoutesOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      DisabledV6EthConfigRel
      (PublicGrantPollSequenceObservations driver tcp udp ⟨s, dev', ss⟩ calls out ∧
        GrantPollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out) :=
  (inductive_empty_routes_public_poll_sequence tcpLaws udpLaws entries udpAddresses
    ifaceNew startTcp installed onDevice startUdp sockNew
    (fun cfg ctor start => IpNativeArriveClause.toEmptyRoutes (arriveOfStart cfg ctor start.toEvolved))
    retainedExclusion seq).of_eth_disabled_v6 hEth hLt

/-- Bare IP (`BareIpConfigRel`) multi-poll sequence headline across `68..65535` with
ZERO `emptyRoutesOfStart` premise and ZERO `ExactTxGrant` premise. -/
theorem inductive_empty_routes_bare_ip_sequence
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
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (hIp : s.stack.link.medium = .Ip)
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeArriveClause R MB cfg [] [] [] initialSix ctor)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel Udp c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) tcp udp c facts n)
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    AdmittedNativeEmptyRoutesOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      BareIpConfigRel
      (PublicGrantPollSequenceObservations driver tcp udp ⟨s, dev', ss⟩ calls out ∧
        GrantPollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out) :=
  (inductive_empty_routes_public_poll_sequence tcpLaws udpLaws entries udpAddresses
    ifaceNew startTcp installed onDevice startUdp sockNew
    (fun cfg ctor start => IpNativeArriveClause.toEmptyRoutes (arriveOfStart cfg ctor start.toEvolved))
    retainedExclusion seq).of_bare_ip hIp

end InductiveEmptyRoutesHeadlines

section StandardStorageInductiveApplications

variable {R MB : Usize} {D : Type} {driver : device.Device D}

local notation "initialSix" => publicInitialSix

/-- Borrowed `&mut [T]` standard-storage multi-poll headline across all three media
with ZERO storage-law premises, ZERO `emptyRoutesOfStart`, and ZERO `ExactTxGrant`. -/
theorem inductive_empty_routes_borrow_sequence (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {out : AppBorrowState R MB D}
    {calls : List (time.Instant × iface.PollResult)}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeArriveClause R MB cfg [] [] [] initialSix ctor)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel (borrowUdpMemory boot) c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) borrowTcpSocketsMemory
        (borrowUdpSocketsMemory boot) c facts n)
    (seq : PollSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ calls out) :
    AdmittedNativeEmptyRoutesOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
        GrantPollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ calls out) :=
  inductive_empty_routes_public_poll_sequence borrowTcpStorageLaws (borrowUdpStorageLaws boot)
    (borrowUdpEntriesLawful boot) (borrowUdpSocketsMemory_addressesLawful boot)
    ifaceNew startTcp installed onDevice startUdp sockNew
    (fun cfg ctor start => IpNativeArriveClause.toEmptyRoutes (arriveOfStart cfg ctor start.toEvolved))
    retainedExclusion seq

/-- Owned `Vec<T>` standard-storage multi-poll headline across all three media
with ZERO storage-law premises, ZERO `emptyRoutesOfStart`, and ZERO `ExactTxGrant`. -/
theorem inductive_empty_routes_vec_sequence (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {out : AppVecState R MB D}
    {calls : List (time.Instant × iface.PollResult)}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeArriveClause R MB cfg [] [] [] initialSix ctor)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel (vecUdpMemory boot) c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) vecTcpSocketsMemory
        (vecUdpSocketsMemory boot) c facts n)
    (seq : PollSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ calls out) :
    AdmittedNativeEmptyRoutesOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
        GrantPollSequenceTraces driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ calls out) :=
  inductive_empty_routes_public_poll_sequence vecTcpStorageLaws (vecUdpStorageLaws boot)
    (vecUdpEntriesLawful boot) (vecUdpSocketsMemory_addressesLawful boot)
    ifaceNew startTcp installed onDevice startUdp sockNew
    (fun cfg ctor start => IpNativeArriveClause.toEmptyRoutes (arriveOfStart cfg ctor start.toEvolved))
    retainedExclusion seq

end StandardStorageInductiveApplications

#print axioms AdmittedNativeEmptyRoutesOutcome.map_linkRel
#print axioms AdmittedNativeEmptyRoutesOutcome.of_eth_v6
#print axioms AdmittedNativeEmptyRoutesOutcome.of_eth_disabled_v6
#print axioms AdmittedNativeEmptyRoutesOutcome.of_bare_ip
#print axioms inductive_empty_routes_public_poll_sequence
#print axioms inductive_empty_routes_public_poll_first
#print axioms inductive_empty_routes_interleaved_then_poll
#print axioms inductive_empty_routes_eth_v6_sequence
#print axioms inductive_empty_routes_eth_disabled_v6_sequence
#print axioms inductive_empty_routes_bare_ip_sequence
#print axioms inductive_empty_routes_borrow_sequence
#print axioms inductive_empty_routes_vec_sequence

end StackGlue.Poll
