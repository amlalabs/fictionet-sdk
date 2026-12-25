import StackProofs.Top.Glue.PollEntryIpNativeCapPublicCore

/-!
Full-range (`68..65535`) capacity-aware empty-route public headlines over the
original `EmptyRoutePublicSequence` and `PollSequence`, carrying link arrival
evidence `some (linkSixNoticeMtuOk s.cx.device_ip_mtu)` derived from each
reached medium relation, recovering `IpNativeEmptyRoutesRel` on fitting states,
and contrasting reached medium execution against standalone capacity witnesses.
-/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerSix IpLayerSend IpLayerHost IpLayerQueue IpLayerWire
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpLayerTopJoin (tcpHostApiWithSettleOn TcpSettleCall TcpSettleAnswer)
open IpLayerTop
open LinkLayerForm

open LinkReceiveLimit (Unlimited)

set_option autoImplicit false

namespace StackGlue.Poll

section CapPublicHeadlines

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "initialSix" => publicInitialSix

/-- Shared four-layer configured RFC outcome produced by the capacity-aware
empty-route headlines, carrying link arrival evidence
`some (linkSixNoticeMtuOk s.cx.device_ip_mtu)` with exact effective device MTU
alignment `linkCfg.deviceMtu = s.cx.device_ip_mtu.val = ipCfg.mtu.val`,
`IpNativeEmptyRoutesCapRel` over unchanged `ipNativeEvolvedRfc`,
`EmptyContextRoutes` (no IPv6 count bound on `configure`), and
`out.sockets.udp.count = 0#usize`. -/
def AdmittedEmptyRoutesCapOutcome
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
    ipCfg.mtu.val = s.cx.device_ip_mtu.val ∧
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
      TcpProtoSpec.HostCalls.tcpBack (IpNativeEmptyRoutesCapRel ipCfg [] [] [] initialSix ctor)
      (fun rq n => n = rq.payload.val) true (some (linkSixNoticeMtuOk s.cx.device_ip_mtu))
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
      out.sockets.udp.count = 0#usize ∧
      IpNativeEmptyRoutes final.lower.upper ∧
      RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        linkPack.Rel₁ final.lower.lower g₁ h₁ ∧
        IpNativeEmptyRoutesCapRel ipCfg [] [] [] initialSix ctor final.lower.upper g₂ h₂ ∧
        ((assignedFrom final.lower.upper.host.six 0).length ≤ stackV6Cap final.lower.upper →
          IpNativeEmptyRoutesRel ipCfg [] [] [] initialSix ctor final.lower.upper g₂ h₂) ∧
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

theorem AdmittedEmptyRoutesCapOutcome.map_linkRel
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State}
    {linkRel₁ linkRel₂ : _root_.Link.Calls.Config → StackDriven.LinkState → List LinkConfigEv →
      List PollLinkEv → Prop}
    {obs : Prop}
    (hEq : ∀ cfg, linkRel₁ cfg = linkRel₂ cfg)
    (h : AdmittedEmptyRoutesCapOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      linkRel₁ obs) :
    AdmittedEmptyRoutesCapOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      linkRel₂ obs := by
  obtain ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    hMtu, hIpMtu, hForm, hRel, hUdpForm, hUdpRel, rest⟩ := h
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    hMtu, hIpMtu, hForm, hRel.trans (hEq linkCfg), hUdpForm, hUdpRel, rest⟩

theorem AdmittedEmptyRoutesCapOutcome.of_eth_v6
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State} {obs : Prop}
    (hEth : s.stack.link.medium = .Ethernet) (h1280 : 1280 ≤ s.cx.device_ip_mtu.val)
    (h : AdmittedEmptyRoutesCapOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium) obs) :
    AdmittedEmptyRoutesCapOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => Unlimited (LinkConfigRel cfg)) obs :=
  h.map_linkRel fun _ => configuredLinkRelForMedium_eth_v6 hEth h1280

theorem AdmittedEmptyRoutesCapOutcome.of_eth_disabled_v6
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State} {obs : Prop}
    (hEth : s.stack.link.medium = .Ethernet) (hLt : s.cx.device_ip_mtu.val < 1280)
    (h : AdmittedEmptyRoutesCapOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium) obs) :
    AdmittedEmptyRoutesCapOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => Unlimited (DisabledV6EthConfigRel cfg)) obs :=
  h.map_linkRel fun _ => configuredLinkRelForMedium_eth_disabled_v6 hEth hLt

theorem AdmittedEmptyRoutesCapOutcome.of_bare_ip
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State} {obs : Prop}
    (hIp : s.stack.link.medium = .Ip)
    (h : AdmittedEmptyRoutesCapOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium) obs) :
    AdmittedEmptyRoutesCapOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => Unlimited (BareIpConfigRel cfg)) obs :=
  h.map_linkRel fun _ => configuredLinkRelForMedium_bare_ip hIp

private theorem cap_seed_setup
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss)) :
    ∃ (linkCfg : _root_.Link.Calls.Config) (freshLink : StackDriven.LinkState)
      (linkPack : LinkBundlePack freshLink s.cx.device_ip_mtu LinkConfigEv)
      (ipCfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop)
      (udpCfgLive : UdpLayerSim.Cfg) (udpFacts : Udp.Host.Facts) (udpCount : Usize)
      (udpPack : UdpBundlePack Udp ss.udp.udp UdpConfiguredEvent),
      linkCfg.deviceMtu = s.cx.device_ip_mtu.val ∧
      ipCfg.mtu.val = s.cx.device_ip_mtu.val ∧
      linkPack.r₁ = linkConfigRfc linkCfg ∧
      linkPack.Rel₁ = configuredLinkRelForMedium linkCfg s.cx.device_ip_mtu s.stack.link.medium ∧
      udpPack.r₄ = udpConfiguredForm udpFacts udpCfgLive ∧
      udpPack.Rel₄ = UdpConfiguredStableRel Udp udpCfgLive udpFacts udpCount ∧
      ∃ (bundle : AdmittedClockJoinedBundle R MB tcp udp
          (tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
          (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
          linkPack.r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor s.cx.device_ip_mtu)
          RfcFormIpReading.ipBack linkPack.Rel₁ _root_.Link.Calls.linkSized
          (_root_.Link.Calls.linkSizedDownFor s.cx.device_ip_mtu)
          (ipNativeEvolvedRfc ipCfg [] [] [] initialSix) RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
          TcpProtoSpec.HostCalls.tcpBack (IpNativeEmptyRoutesCapRel ipCfg [] [] [] initialSix ctor)
          (fun rq n => n = rq.payload.val) true (some (linkSixNoticeMtuOk s.cx.device_ip_mtu))
          (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
          TcpLayerTopJoin.tcpReadingWithSettle TcpProtoSpec.maxIpPayload
          (TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
          false (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence s.cx.device_ip_mtu))
          udpPack.r₄ UdpLayerTop.udpPullReading Udp.maxLength
          udpPack.Rel₄ false (some Udp.Host.udpArrivalEvidence)
          (preAdvanceView s ss freshLink))
        (batch : EmptySixFitBatchLaws R MB tcp udp s.cx.device_ip_mtu false linkPack.Rel₁
          (IpNativeEmptyRoutesCapRel ipCfg [] [] [] initialSix ctor)
          (TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
          udpPack.Rel₄ (fun sk => sk.udp.count = 0#usize)),
        AdmittedLayerStatesLive bundle (joinedView s ss initControl) ∧
        (∀ {before after l₁ h₁ l₂ h₂}, linkPack.Rel₁ before l₁ h₁ → linkPack.Rel₁ after l₂ h₂ →
          after.medium = before.medium) ∧
        (∀ {link : StackDriven.LinkState} {ip : StackDriven.IpState R MB} {l₁ h₁ l₂ h₂},
          link.medium = .Ip →
          linkPack.Rel₁ link l₁ h₁ → IpNativeEmptyRoutesCapRel ipCfg [] [] [] initialSix ctor ip l₂ h₂ →
          link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val) ∧
        (∀ {link l₁ h₁}, link.medium = .Ethernet →
          linkPack.Rel₁ link l₁ h₁ → LinkLayerArp.LinkCoherent link) := by
  obtain ⟨linkCfg, freshLink, linkPack, linkMtu, linkEq, _, linkForm, linkRel, linkAdvance⟩ :=
    configuredLinkBundlePack_of_iface_new ifaceNew
  have hSockFields := socket_set_new_fields sockNew
  have udpEq := hSockFields.udpLayerEq
  subst udpState
  obtain ⟨udpCfgLive, udpCount, udpPack, udpFacts, udpForm, udpRel⟩ :=
    udpConfiguredBundlePack_of_new udpLaws startUdp
  obtain ⟨mtu, loopback, ifaceMtu, _, _, _, _, initMtu, ipStart, _⟩ :=
    ipNativeEmptyRoutesCapRel_start_of_iface_new driver address linkSources ports ipv4Ids dev dev' now s ifaceNew
  let ipCfg := initStackIpConfig mtu loopback ipv4Ids.seed
  let ipCtor : Whole.State → Prop := fun q =>
    q = { IpLayerBuild.initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
      s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
      (some s.stack.ip.reasm.data_max.val) publicInitialSix.table with
      loopback := ipCfg.loopback, timeout4 := ipCfg.reassembly_timeout_ms.val }
  have hCfgMtuVal : s.cx.device_ip_mtu.val = ipCfg.mtu.val := by
    change s.cx.device_ip_mtu.val = mtu.val; exact ifaceMtu
  have ipSpec := ipNativeEmptyRoutesCapRel_admittedClockSpec_full_range (R := R) (MB := MB)
    ipCfg [] [] [] initialSix ipCtor s.cx.device_ip_mtu hCfgMtuVal
  rw [StackHeadlineJoin.ipBackUp_eq_pairBack] at ipSpec
  have hand₁ : HandsOff (fun u h => ∃ l, linkPack.Rel₁ u l h)
      (evidenceOk (some (linkSixNoticeMtuOk s.cx.device_ip_mtu))) := by
    rw [linkRel]
    exact configuredLinkRelForMedium_hands_six_notice_mtu s.stack.link.medium linkMtu
  obtain ⟨bundle, _, _, _, seed⟩ :=
    admitted_joined_seed_of_new_with_ip_evidence tcpLaws ifaceNew startTcp installed onDevice sockNew
      linkPack linkEq linkAdvance hand₁ ipSpec ipStart ipNativeEmptyRoutesCapBoundaryWitness
      (fun _ _ _ _ _ _ _ _ rel handed ep => rel.v6_transport_from_below handed ep) udpPack
  let batch : EmptySixFitBatchLaws R MB tcp udp s.cx.device_ip_mtu false linkPack.Rel₁
      (IpNativeEmptyRoutesCapRel ipCfg [] [] [] initialSix ipCtor)
      (TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      udpPack.Rel₄ (fun sk => sk.udp.count = 0#usize) :=
    { event := fun active => IpEvolvedEv.normal (.setAcquiring4 active)
      ipAcquire := ipNativeEmptyRoutesCapRel_acquireStep ipCfg [] [] [] initialSix ipCtor
      ipConfigureEmptySixFit := fun rel hEmpty _ _ hCfg =>
        ipNativeEmptyRoutesCapRel_configure_empty rel hEmpty hCfg
      linkLaws := by rw [linkRel]; exact configuredLinkStagedClockLaws R MB linkCfg _ _
      udpSyncBatch := by rw [udpRel]; exact stagedUdpSyncBatchStep_of_zero_named udpLaws udpAddresses
      fixedTcp := by
        intro _ _ _ _ related; obtain ⟨_, _, top, _, _, _, _⟩ := related
        exact top.clock_inv.device_mtu_eq
      tcpSync := by simp }
  have media {link log history} (related : linkPack.Rel₁ link log history) :=
    configuredLinkRelForMedium_media (linkRel ▸ related)
  refine ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, _, udpCount, udpPack,
    linkMtu, hCfgMtuVal.symm, linkForm, linkRel, udpForm, udpRel, bundle, batch, seed,
    (fun before after => (media after).1.trans (media before).1.symm), ?_,
    (fun ethernet related => (media related).2 ethernet)⟩
  intro link ip l₁ h₁ l₂ h₂ bare linkLive ipLive
  have nativeBare : s.stack.link.medium = .Ip := (media linkLive).1.symm.trans bare
  have related : configuredLinkRelForMedium linkCfg s.cx.device_ip_mtu s.stack.link.medium link l₁ h₁ :=
    linkRel ▸ linkLive
  rw [nativeBare] at related
  obtain ⟨_, linkDevice, linkNd⟩ := BareIpConfigRel.configured_link_mtus linkMtu related.1
  have cfgMtu := (IpNativeEmptyRoutesCapRel.egressMtu ipStart).device.symm.trans initMtu.device
  have same := (IpNativeEmptyRoutesCapRel.egressMtu ipLive).device.trans cfgMtu
  rw [linkDevice, linkNd, same]; exact ⟨ifaceMtu, ifaceMtu⟩

private theorem cap_empty_routes_run_seq
    {driver' : device.Device D} {deviceMtu : U32} {bundleInitial initial : Layers}
    {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
    {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
    {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
    {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop} {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
    {bk₂ : fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
    {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
    {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
    {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
    {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
    {al₃ : Bool} {ev₃ : Option (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8)) (fictionet_interface_datagrams.Errored (Slice U8)) → Prop)}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer} {b₄ : Nat}
    {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
    {al₄ : Bool} {ev₄ : Option (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8)) (fictionet_interface_datagrams.Errored (Slice U8)) → Prop)}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {socketPred : Socks → Prop}
    (laws : EmptySixFitBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃ Rel₄ socketPred)
    (ipConfigureEmpty : IpConfigureEmptyCommitStep (R := R) (MB := MB) Rel₂)
    (tcpRows : RowsLawful TcpRows)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (receipts : AdmittedPollStepReceipts driver' tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false) initial bundle
      (fun s' ss' c' j' => AdmittedNativeEmptyRoutesStagedLive bundle laws.linkLaws s' ss' c' j' ∧ socketPred ss'))
    (pollLift : ∀ {s₁ s₂ : State} {ts ans},
      iface.InterfaceOf.poll driver tcp udp s₁.ifaceState ts s₁.dev s₁.sockets = ok (ans, s₂.toTuple) →
      iface.InterfaceOf.poll driver' tcp udp s₁.ifaceState ts s₁.dev s₁.sockets = ok (ans, s₂.toTuple))
    {a b : State} {ctrl : Control} {j : Layers}
    (hSeq : EmptyRoutePublicSequence driver tcp udp a b)
    (hInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (fun s' ss' c' j' => AdmittedNativeEmptyRoutesStagedLive bundle laws.linkLaws s' ss' c' j' ∧ socketPred ss')
      initial a.ifaceState a.sockets ctrl j) :
    ∃ ctrlOut fin,
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (fun s' ss' c' j' => AdmittedNativeEmptyRoutesStagedLive bundle laws.linkLaws s' ss' c' j' ∧ socketPred ss')
        initial b.ifaceState b.sockets ctrlOut fin := by
  induction hSeq generalizing ctrl j with
  | nil _ => exact ⟨ctrl, j, hInv⟩
  | @cons s₁ s₂ s₃ step _ ih =>
    cases step with
    | configure addressing applied empty ran devEq sockEq =>
      obtain ⟨jMid, hMid, _⟩ := emptyRoutesCap_iface_configure_step laws ipConfigureEmpty hInv copyValid empty ran
      exact ih (sockEq ▸ hMid)
    | poll timestamp answer ran =>
      obtain ⟨ctrlMid, jMid, _, _, hMid, _, _, _⟩ :=
        admitted_public_poll_step_of_receipts (deviceMtu := deviceMtu) tcpRows
          (fun r => with_addressed_config_api r false) receipts hInv (pollLift ran)
      exact ih hMid

/-- **Stage-preservation headline over the original `EmptyRoutePublicSequence`**
across the full `68..65535` MTU range: arbitrary interleaved empty-route
`InterfaceOf.configure` (with NO IPv6 address-count bound) and public
`InterfaceOf.poll` calls preserve `AdmittedNativeEmptyRoutesStagedLive`,
`EmptyContextRoutes`, `out.sockets.udp.count = 0#usize`, `RelatedByRows`,
`PollReach`, live `IpNativeEmptyRoutesCapRel`, and fitting-state recovery to
`IpNativeEmptyRoutesRel`. -/
theorem public_full_range_empty_routes_cap_sequence
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (seq : EmptyRoutePublicSequence driver tcp udp ⟨s, dev', ss⟩ out) :
    ∃ (linkCfg : _root_.Link.Calls.Config) (freshLink : StackDriven.LinkState)
      (linkPack : LinkBundlePack freshLink s.cx.device_ip_mtu LinkConfigEv)
      (ipCfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop)
      (udpPack : UdpBundlePack Udp ss.udp.udp UdpConfiguredEvent),
      linkCfg.deviceMtu = s.cx.device_ip_mtu.val ∧
      ipCfg.mtu.val = s.cx.device_ip_mtu.val ∧
      linkPack.r₁ = linkConfigRfc linkCfg ∧
      linkPack.Rel₁ = configuredLinkRelForMedium linkCfg s.cx.device_ip_mtu s.stack.link.medium ∧
      ∃ (bundle : AdmittedClockJoinedBundle R MB tcp udp
          (tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
          (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
          linkPack.r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor s.cx.device_ip_mtu)
          RfcFormIpReading.ipBack linkPack.Rel₁ _root_.Link.Calls.linkSized
          (_root_.Link.Calls.linkSizedDownFor s.cx.device_ip_mtu)
          (ipNativeEvolvedRfc ipCfg [] [] [] initialSix) RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
          TcpProtoSpec.HostCalls.tcpBack (IpNativeEmptyRoutesCapRel ipCfg [] [] [] initialSix ctor)
          (fun rq n => n = rq.payload.val) true (some (linkSixNoticeMtuOk s.cx.device_ip_mtu))
          (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
          TcpLayerTopJoin.tcpReadingWithSettle TcpProtoSpec.maxIpPayload
          (TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
          false (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence s.cx.device_ip_mtu))
          udpPack.r₄ UdpLayerTop.udpPullReading Udp.maxLength
          udpPack.Rel₄ false (some Udp.Host.udpArrivalEvidence)
          (preAdvanceView s ss freshLink))
        (linkLaws : LinkStagedClockLaws R MB linkPack.Rel₁),
      ∃ controlOut final,
        dev' = dev ∧
        EmptyContextRoutes out.ifaceState.cx ∧
        out.sockets.udp.count = 0#usize ∧
        PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
          (fun s' ss' c' j' => AdmittedNativeEmptyRoutesStagedLive bundle linkLaws s' ss' c' j' ∧
            ss'.udp.count = 0#usize)
          (joinedView s ss initControl) out.ifaceState out.sockets controlOut final ∧
        RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
        PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
          (joinedView s ss initControl) final ∧
        ∃ g₂ h₂,
          IpNativeEmptyRoutesCapRel ipCfg [] [] [] initialSix ctor final.lower.upper g₂ h₂ ∧
          ((assignedFrom final.lower.upper.host.six 0).length ≤ stackV6Cap final.lower.upper →
            IpNativeEmptyRoutesRel ipCfg [] [] [] initialSix ctor final.lower.upper g₂ h₂) := by
  obtain ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, _, _, _, udpPack,
    linkMtu, hCfgMtuVal, linkForm, linkRel, _, _, bundle, batch, seed,
    hMedStable, hBareMtus, hEthCoh⟩ :=
    cap_seed_setup tcpLaws udpLaws udpAddresses ifaceNew startTcp installed onDevice startUdp sockNew
  have hSock := initial_sockets_of_new tcpLaws.rows udpLaws.rows startTcp installed onDevice startUdp sockNew
  have hReady : PrefixUdp.socketReady udp ss := ⟨hSock.udpCount, hSock.udpNoNamed⟩
  obtain ⟨hDevEq, _, hInitLive, _, _, _⟩ := pollLiveState_of_new
    (api := openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
    (live := fun s' ss' c' j' =>
      AdmittedNativeEmptyRoutesStagedLive bundle batch.linkLaws s' ss' c' j' ∧ ss'.udp.count = 0#usize)
    tcpLaws.rows udpLaws.rows ifaceNew startTcp installed onDevice startUdp sockNew
    ⟨⟨admittedNativePollReady_of_new ifaceNew hReady, rfl,
      emptyContextRoutes_of_iface_new ifaceNew, Or.inl seed.outerInv⟩, (socket_set_new_fields sockNew).udpCount⟩
  let receipts := AdmittedPollStepReceipts.of_empty_routes_cap_staged
    (driver := trimmedDriver driver) (bundle := bundle) (initial := joinedView s ss initControl)
    batch ipNativeEmptyRoutesCapRel_configure_empty udpCountInvariant_zero_named
    tcpLaws.rows udpLaws.rows entries
    IpNativeEmptyRoutesCapRel.stack_copied_udpSourcesValid
    header_plus_ip_max_le_usize_max configured_ipHeaderBound
    (fun t => trimmedDriver_exactTxGrant driver t)
    hMedStable (fun live => (IpNativeEmptyRoutesCapRel.egressMtu live).payload) hBareMtus hEthCoh
  obtain ⟨controlOut, final, hFinal⟩ := cap_empty_routes_run_seq batch
    ipNativeEmptyRoutesCapRel_configure_empty tcpLaws.rows
    IpNativeEmptyRoutesCapRel.stack_copied_udpSourcesValid receipts
    (fun ran => poll_trimmed_of_native ran) seq hInitLive
  have hIpEq : final.lower.upper = out.ifaceState.stack.ip := by rw [hFinal.related.2]; rfl
  obtain ⟨g₂, h₂, hIpLive⟩ := emptyRoutes_staged_outer_ip_live hFinal.startLive.1.2.2.2 hIpEq
  have hIpFinal : IpNativeEmptyRoutesCapRel ipCfg [] [] [] initialSix ipCtor final.lower.upper g₂ h₂ :=
    hIpEq.symm ▸ hIpLive
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpPack,
    linkMtu, hCfgMtuVal, linkForm, linkRel, bundle, batch.linkLaws, controlOut, final,
    hDevEq, hFinal.startLive.1.2.2.1, hFinal.startLive.2, hFinal, hFinal.related, hFinal.prior,
    g₂, h₂, hIpFinal, fun _ => hIpFinal.toEmptyRoutesRel⟩

/-- **Full-range (`68..65535`) public poll after an original
`EmptyRoutePublicSequence` (native TX)** with zero IPv6 address-count bound,
zero `SixFitBounds`, zero UDP premise, zero IP arrival premise, and zero
low-MTU premise. -/
theorem public_full_range_empty_routes_cap_interleaved_then_poll_native_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now timestamp : time.Instant}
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
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (prefixSeq : EmptyRoutePublicSequence driver tcp udp ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedEmptyRoutesCapOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver tcp udp mid out timestamp answer ∧
        GrantPollStepTrace driver tcp udp mid out timestamp) := by
  obtain ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, udpFacts, udpCount, udpPack,
    linkMtu, hCfgMtuVal, linkForm, linkRel, udpForm, udpRel, bundle, batch, seed,
    hMedStable, hBareMtus, hEthCoh⟩ :=
    cap_seed_setup tcpLaws udpLaws udpAddresses ifaceNew startTcp installed onDevice startUdp sockNew
  have hSock := initial_sockets_of_new tcpLaws.rows udpLaws.rows startTcp installed onDevice startUdp sockNew
  have hReady : PrefixUdp.socketReady udp ss := ⟨hSock.udpCount, hSock.udpNoNamed⟩
  obtain ⟨hDevEq, _, hInitLive, _, _, _⟩ := pollLiveState_of_new
    (api := openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
    (live := fun s' ss' c' j' =>
      AdmittedNativeEmptyRoutesStagedLive bundle batch.linkLaws s' ss' c' j' ∧ ss'.udp.count = 0#usize)
    tcpLaws.rows udpLaws.rows ifaceNew startTcp installed onDevice startUdp sockNew
    ⟨⟨admittedNativePollReady_of_new ifaceNew hReady, rfl,
      emptyContextRoutes_of_iface_new ifaceNew, Or.inl seed.outerInv⟩, (socket_set_new_fields sockNew).udpCount⟩
  let receipts := AdmittedPollStepReceipts.of_empty_routes_cap_staged
    (driver := trimmedDriver driver) (bundle := bundle) (initial := joinedView s ss initControl)
    batch ipNativeEmptyRoutesCapRel_configure_empty udpCountInvariant_zero_named
    tcpLaws.rows udpLaws.rows entries
    IpNativeEmptyRoutesCapRel.stack_copied_udpSourcesValid
    header_plus_ip_max_le_usize_max configured_ipHeaderBound
    (fun t => trimmedDriver_exactTxGrant driver t)
    hMedStable (fun live => (IpNativeEmptyRoutesCapRel.egressMtu live).payload) hBareMtus hEthCoh
  obtain ⟨_, _, hMidInv⟩ := cap_empty_routes_run_seq batch
    ipNativeEmptyRoutesCapRel_configure_empty tcpLaws.rows
    IpNativeEmptyRoutesCapRel.stack_copied_udpSourcesValid receipts
    (fun ran => poll_trimmed_of_native ran) prefixSeq hInitLive
  have hTrim := poll_trimmed_of_native (start := mid) (out := out) returned
  obtain ⟨controlOut, final, _, _, hOutInv, _, _, hFinalLayers⟩ :=
    admitted_public_poll_step_of_receipts (deviceMtu := s.cx.device_ip_mtu) tcpLaws.rows
      (fun r => with_addressed_config_api r false) receipts hMidInv hTrim
  have hObs := public_grant_poll_step_observation_iff.1 returned
  obtain ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, hL, hI, hT, hU, hJ, hPair⟩ := hFinalLayers.unpacked
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, udpFacts, udpCount, udpPack,
    linkMtu, hCfgMtuVal, linkForm, linkRel, udpForm, udpRel, bundle, controlOut, final, hDevEq,
    ⟨hObs, hObs.toGrantPollStepTrace⟩, hOutInv.startLive.1.2.2.1, hOutInv.startLive.2, hI.2.1,
    hOutInv.related, hOutInv.prior, hFinalLayers,
    g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, hL, hI, fun _ => hI.toEmptyRoutesRel, hT, hU, hJ, hPair⟩

/-- **Full-range (`68..65535`) public poll after an original
`EmptyRoutePublicSequence` (exact TX)** with zero IPv6 address-count bound,
zero `SixFitBounds`, zero UDP premise, zero IP arrival premise, and zero
low-MTU premise. -/
theorem public_full_range_empty_routes_cap_interleaved_then_poll_exact_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now timestamp : time.Instant}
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
    (exactTx : ∀ t, ExactTxGrant driver t)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (prefixSeq : EmptyRoutePublicSequence driver tcp udp ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedEmptyRoutesCapOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollStepObservation driver tcp udp mid out timestamp answer ∧
        PollStepTrace driver tcp udp mid out timestamp) := by
  obtain ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, udpFacts, udpCount, udpPack,
    linkMtu, hCfgMtuVal, linkForm, linkRel, udpForm, udpRel, bundle, batch, seed,
    hMedStable, hBareMtus, hEthCoh⟩ :=
    cap_seed_setup tcpLaws udpLaws udpAddresses ifaceNew startTcp installed onDevice startUdp sockNew
  have hSock := initial_sockets_of_new tcpLaws.rows udpLaws.rows startTcp installed onDevice startUdp sockNew
  have hReady : PrefixUdp.socketReady udp ss := ⟨hSock.udpCount, hSock.udpNoNamed⟩
  obtain ⟨hDevEq, _, hInitLive, _, _, _⟩ := pollLiveState_of_new
    (api := openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
    (live := fun s' ss' c' j' =>
      AdmittedNativeEmptyRoutesStagedLive bundle batch.linkLaws s' ss' c' j' ∧ ss'.udp.count = 0#usize)
    tcpLaws.rows udpLaws.rows ifaceNew startTcp installed onDevice startUdp sockNew
    ⟨⟨admittedNativePollReady_of_new ifaceNew hReady, rfl,
      emptyContextRoutes_of_iface_new ifaceNew, Or.inl seed.outerInv⟩, (socket_set_new_fields sockNew).udpCount⟩
  let receipts := AdmittedPollStepReceipts.of_empty_routes_cap_staged
    (driver := driver) (bundle := bundle) (initial := joinedView s ss initControl)
    batch ipNativeEmptyRoutesCapRel_configure_empty udpCountInvariant_zero_named
    tcpLaws.rows udpLaws.rows entries
    IpNativeEmptyRoutesCapRel.stack_copied_udpSourcesValid
    header_plus_ip_max_le_usize_max configured_ipHeaderBound exactTx
    hMedStable (fun live => (IpNativeEmptyRoutesCapRel.egressMtu live).payload) hBareMtus hEthCoh
  obtain ⟨_, _, hMidInv⟩ := cap_empty_routes_run_seq batch
    ipNativeEmptyRoutesCapRel_configure_empty tcpLaws.rows
    IpNativeEmptyRoutesCapRel.stack_copied_udpSourcesValid receipts (fun ran => ran) prefixSeq hInitLive
  obtain ⟨controlOut, final, hObs, hTr, hOutInv, _, _, hFinalLayers⟩ :=
    admitted_public_poll_step_of_receipts (deviceMtu := s.cx.device_ip_mtu) tcpLaws.rows
      (fun r => with_addressed_config_api r false) receipts hMidInv returned
  obtain ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, hL, hI, hT, hU, hJ, hPair⟩ := hFinalLayers.unpacked
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, udpFacts, udpCount, udpPack,
    linkMtu, hCfgMtuVal, linkForm, linkRel, udpForm, udpRel, bundle, controlOut, final, hDevEq,
    ⟨hObs, hTr⟩, hOutInv.startLive.1.2.2.1, hOutInv.startLive.2, hI.2.1,
    hOutInv.related, hOutInv.prior, hFinalLayers,
    g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, hL, hI, fun _ => hI.toEmptyRoutesRel, hT, hU, hJ, hPair⟩

/-- First public poll after construction (native TX) across `68..65535`. -/
theorem public_full_range_empty_routes_cap_poll_first_native_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now timestamp : time.Instant}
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
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (returned : iface.InterfaceOf.poll driver tcp udp s timestamp dev' ss = ok (answer, out.toTuple)) :
    AdmittedEmptyRoutesCapOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver tcp udp ⟨s, dev', ss⟩ out timestamp answer ∧
        GrantPollStepTrace driver tcp udp ⟨s, dev', ss⟩ out timestamp) :=
  public_full_range_empty_routes_cap_interleaved_then_poll_native_tx tcpLaws udpLaws entries
    udpAddresses ifaceNew startTcp installed onDevice startUdp sockNew (.nil _) returned

/-- First public poll after construction (exact TX) across `68..65535`. -/
theorem public_full_range_empty_routes_cap_poll_first_exact_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now timestamp : time.Instant}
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
    (exactTx : ∀ t, ExactTxGrant driver t)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (returned : iface.InterfaceOf.poll driver tcp udp s timestamp dev' ss = ok (answer, out.toTuple)) :
    AdmittedEmptyRoutesCapOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollStepObservation driver tcp udp ⟨s, dev', ss⟩ out timestamp answer ∧
        PollStepTrace driver tcp udp ⟨s, dev', ss⟩ out timestamp) :=
  public_full_range_empty_routes_cap_interleaved_then_poll_exact_tx tcpLaws udpLaws entries
    udpAddresses exactTx ifaceNew startTcp installed onDevice startUdp sockNew (.nil _) returned

/-- Contrast between execution reached through a medium's link tables (which
never hands IPv6 link notices below `1280` for the exact device MTU) and
standalone native `apply6` capacity witnesses (five-address truncation refuting
`SixRel`, and synthetic low-MTU assigned addresses refuting `RoutedConfigOk`). -/
theorem reached_medium_vs_standalone_apply6_contrast
    {c₀ : _root_.Link.Calls.Config} {deviceMtu : U32}
    (medium : fictionet_layer_link.Medium)
    (hMtu : c₀.deviceMtu = deviceMtu.val) :
    HandsOff (fun s h => ∃ l, configuredLinkRelForMedium c₀ deviceMtu medium s l h)
      (evidenceOk (some (linkSixNoticeMtuOk deviceMtu))) ∧
    (∀ (s : StackDriven.IpState R MB) (now : U64) (r6 : List routes.Route6) (fs : List StackBoundary.Frame),
      MemLaws (StackEffect.Tx.ipMem R MB) →
      s.host.six.len.val ≤ 8 → 4 ≤ s.host.address_limits.2.val →
      5 ≤ (assignedFrom s.host.six 0).length →
      (∀ e ∈ s.host.six.addresses.val.take s.host.six.len.val,
        e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1) →
      liveRoutes6 s = r6 → Owes (StackEffect.Tx.ipMem R MB) s.host.icmp fs →
      s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max →
      ∃ s', Apply6StaticTruncPost s now r6 fs s' ∧
        s'.host.v6_len.val = 4 ∧
        s'.host.v6.val.take 4 = (assignedFrom s.host.six 0).take 4 ∧
        s'.host.v6.val.take 4 ≠ assignedFrom s.host.six 0 ∧
        ¬ ∃ (v : Whole.Six), SixRel s'.host.six (s'.host.v6.val.take 4) s'.host.config.gateway6 v) ∧
    (∀ (s : StackDriven.IpState R MB) (now : U64) (r6 : List routes.Route6) (fs : List StackBoundary.Frame),
      MemLaws (StackEffect.Tx.ipMem R MB) →
      s.host.six.len.val ≤ 8 → 1 ≤ s.host.address_limits.2.val →
      s.host.config.mtu.val < 1280 → assignedFrom s.host.six 0 ≠ [] →
      (∀ e ∈ s.host.six.addresses.val.take s.host.six.len.val,
        e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1) →
      liveRoutes6 s = r6 → Owes (StackEffect.Tx.ipMem R MB) s.host.icmp fs →
      s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max →
      ∃ s', Apply6StaticTruncPost s now r6 fs s' ∧
        1 ≤ s'.host.v6_len.val ∧
        ∀ e4 g4 g6, ¬ RoutedConfigOk s'.host.config e4 (installedAssigned6 s s.host.six) g4 g6) :=
  ⟨configuredLinkRelForMedium_hands_six_notice_mtu medium hMtu,
   fun s now r6 fs hl hs hl4 hf hv hr6 ho hc =>
     standalone_apply6_five_assigned_truncates_and_refutes_sixRel s now r6 hl hs hl4 hf hv hr6 fs ho hc,
   fun s now r6 fs hl hs hlp hlo hne hv hr6 ho hc =>
     standalone_apply6_low_mtu_synthetic_assigned_refutes_nativeConfigOk s now r6 hl hs hlp hlo hne hv hr6 fs ho hc⟩

end CapPublicHeadlines

end StackGlue.Poll
