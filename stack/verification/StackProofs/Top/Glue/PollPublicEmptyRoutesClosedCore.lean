import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedSequence
import StackProofs.Top.Glue.PollAdmittedClockConstructor
import StackProofs.Top.Glue.PollConfiguredBareIpHooks
import StackProofs.Top.Glue.PollUdpRetainedBundlePack
import StackProofs.Top.Glue.PollUdpRetainedBundleSync

/-! # Closed `576..65535` and `68..65535` snap-in public poll headlines

Wires `ipNativeEmptyRoutesSixFitRel_admittedClockSpec_of_ge_576`,
`ipNativeEmptyRoutesSixFitRel_admittedClockSpec_full_range`, and
`stagedUdpSyncBatchStepWhenSocket_of_retained_pred` into the unified public poll headlines:
1. **`576..65535` zero-protocol-premise headlines**: ZERO IP arrival premise,
   ZERO `SixFitBounds` premise, ZERO UDP source premise, ZERO empty-route premise, and
   ZERO clock premise — across single-call `InterfaceOf.poll`, multi-poll
   `PollSequence`, and interleaved `EmptySixFitPublicSequence`, for both
   native-TX and exact-TX drivers.
2. **Full `68..65535` snap-in headlines**: separates low-MTU (`68..575`) into
   the single `IpNativeLowMtuPacketObligation` seam across single-call `poll`,
   `PollSequence`, and interleaved `EmptySixFitPublicSequence`, for both
   native-TX and exact-TX drivers. -/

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

open LinkReceiveLimit (Unlimited)

set_option autoImplicit false

namespace StackGlue.Poll

section ClosedEmptySixFitOutcomes

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "initialSix" => publicInitialSix

/-- Shared four-layer configured RFC outcome produced by the closed empty-route
six-fit headlines, carrying `IpNativeEmptyRoutesSixFitRel`,
`IpNativeEmptyRoutes`, `SixFitBounds`, `EmptySixFitContext`, and
`out.sockets.udp.count = 0#usize`. -/
def AdmittedClosedEmptySixFitOutcome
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
    (udpPack : UdpBundlePack udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp RetainedUdpEvent),
    linkCfg.deviceMtu = s.cx.device_ip_mtu.val ∧
    linkPack.r₁ = linkConfigRfc linkCfg ∧
    linkPack.Rel₁ = linkRelOf linkCfg ∧
    udpPack.r₄ = retainedUdpForm udpFacts udpCfgLive ∧
    udpPack.Rel₄ = RetainedUdpBundleRel udp.fictionet_layer_udpmemoryMemoryInst
      udpCfgLive udpFacts udpCount ∧
    ∃ bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      linkPack.r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor s.cx.device_ip_mtu)
      RfcFormIpReading.ipBack linkPack.Rel₁ _root_.Link.Calls.linkSized
      (_root_.Link.Calls.linkSizedDownFor s.cx.device_ip_mtu)
      (ipNativeEvolvedRfc ipCfg [] [] [] initialSix) RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
      TcpProtoSpec.HostCalls.tcpBack (IpNativeEmptyRoutesSixFitRel ipCfg [] [] [] initialSix ctor)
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
      EmptySixFitContext out.ifaceState.cx ∧
      out.sockets.udp.count = 0#usize ∧
      IpNativeEmptyRoutes final.lower.upper ∧
      SixFitBounds final.lower.upper ∧
      RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        linkPack.Rel₁ final.lower.lower g₁ h₁ ∧
        IpNativeEmptyRoutesSixFitRel ipCfg [] [] [] initialSix ctor final.lower.upper g₂ h₂ ∧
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

theorem AdmittedClosedEmptySixFitOutcome.map_linkRel
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State}
    {linkRel₁ linkRel₂ : _root_.Link.Calls.Config → StackDriven.LinkState → List LinkConfigEv →
      List PollLinkEv → Prop}
    {obs : Prop}
    (hEq : ∀ cfg, linkRel₁ cfg = linkRel₂ cfg)
    (h : AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      linkRel₁ obs) :
    AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      linkRel₂ obs := by
  obtain ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    hMtu, hForm, hRel, hUdpForm, hUdpRel, rest⟩ := h
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    hMtu, hForm, hRel.trans (hEq linkCfg), hUdpForm, hUdpRel, rest⟩

theorem AdmittedClosedEmptySixFitOutcome.of_eth_v6
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State} {obs : Prop}
    (hEth : s.stack.link.medium = .Ethernet) (h1280 : 1280 ≤ s.cx.device_ip_mtu.val)
    (h : AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium) obs) :
    AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => Unlimited (LinkConfigRel cfg)) obs :=
  h.map_linkRel fun _ => configuredLinkRelForMedium_eth_v6 hEth h1280

theorem AdmittedClosedEmptySixFitOutcome.of_eth_disabled_v6
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State} {obs : Prop}
    (hEth : s.stack.link.medium = .Ethernet) (hLt : s.cx.device_ip_mtu.val < 1280)
    (h : AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium) obs) :
    AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => Unlimited (DisabledV6EthConfigRel cfg)) obs :=
  h.map_linkRel fun _ => configuredLinkRelForMedium_eth_disabled_v6 hEth hLt

theorem AdmittedClosedEmptySixFitOutcome.of_bare_ip
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State} {obs : Prop}
    (hIp : s.stack.link.medium = .Ip)
    (h : AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium) obs) :
    AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => Unlimited (BareIpConfigRel cfg)) obs :=
  h.map_linkRel fun _ => configuredLinkRelForMedium_bare_ip hIp

theorem closed_core_poll_sequence_native_tx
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
    {calls : List (time.Instant × iface.PollResult)}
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
    (lowOb : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEmptyRoutesSixFitRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      cfg.mtu.val < 576 → IpNativeLowMtuPacketObligation R MB cfg [] [] [] initialSix ctor)
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollSequenceObservations driver tcp udp ⟨s, dev', ss⟩ calls out ∧
        GrantPollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out) := by
  obtain ⟨linkCfg, freshLink, linkPack, linkMtu, linkEq, _, linkForm, linkRel, linkAdvance⟩ :=
    configuredLinkBundlePack_of_iface_new ifaceNew
  have hSockFields := socket_set_new_fields sockNew
  have udpEq := hSockFields.udpLayerEq
  subst udpState
  obtain ⟨udpCfgLive, udpCount, udpFacts, udpPack, _, _, _, _, udpForm, udpRel⟩ :=
    retainedUdpBundlePack_of_new _ udpLaws _ _ _ _ startUdp
  obtain ⟨mtu, loopback, ifaceMtu, _, _, _, _, initMtu, ipStart, _⟩ :=
    ipNativeEmptyRoutesSixFitRel_start_of_iface_new driver address linkSources ports ipv4Ids dev dev' now s ifaceNew
  let ipCfg := initStackIpConfig mtu loopback ipv4Ids.seed
  let ipCtor : Whole.State → Prop := fun q =>
    q = { IpLayerBuild.initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
      s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
      (some s.stack.ip.reasm.data_max.val) publicInitialSix.table with
      loopback := ipCfg.loopback, timeout4 := ipCfg.reassembly_timeout_ms.val }
  have ipSpec := ipNativeEmptyRoutesSixFitRel_admittedClockSpec_full_range ipCfg [] [] [] initialSix ipCtor
    (lowOb ipCfg ipCtor ipStart)
  rw [StackHeadlineJoin.ipBackUp_eq_pairBack] at ipSpec
  obtain ⟨bundle, _, _, _, seed⟩ :=
    admitted_joined_seed_of_new tcpLaws ifaceNew startTcp installed onDevice sockNew
      linkPack linkEq linkAdvance ipSpec ipStart ipNativeEmptyRoutesSixFitBoundaryWitness
      (by
        intro _ _ _ _ _ _ _ _ rel handed endpoint
        exact IpNativeEmptyRoutesSixFitRel.v6_transport_from_below rel handed endpoint)
      udpPack
  have batch : EmptySixFitBatchLaws R MB tcp udp s.cx.device_ip_mtu false linkPack.Rel₁
      (IpNativeEmptyRoutesSixFitRel ipCfg [] [] [] initialSix ipCtor)
      (TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      udpPack.Rel₄ (fun sk => sk.udp.count = 0#usize) :=
    { event := fun active => IpEvolvedEv.normal (.setAcquiring4 active)
      ipAcquire := ipNativeEmptyRoutesSixFitRel_acquireStep ipCfg [] [] [] initialSix ipCtor
      ipConfigureEmptySixFit := ipNativeEmptyRoutesSixFitRel_configure_empty_six_fit
      linkLaws := by rw [linkRel]; exact configuredLinkStagedClockLaws R MB linkCfg _ _
      udpSyncBatch := by
        rw [udpRel]
        exact stagedUdpSyncBatchStepWhenSocket_of_retained_pred udpLaws udpAddresses
          (fun sk => sk.udp.count = 0#usize)
      fixedTcp := by
        intro _ _ _ _ related; obtain ⟨_, _, top, _, _, _, _⟩ := related
        exact top.clock_inv.device_mtu_eq
      tcpSync := by simp }
  have media {link log history} (related : linkPack.Rel₁ link log history) :=
    configuredLinkRelForMedium_media (linkRel ▸ related)
  have hCfgMtu : ipCfg.mtu = mtu := rfl
  obtain ⟨controlOut, final, devEq, obs, hCtx, hZero, rows, reach, live, hist⟩ :=
    admitted_empty_six_fit_poll_sequence_native_tx (bundle := bundle)
      tcpLaws.rows udpLaws.rows ifaceNew startTcp installed onDevice startUdp sockNew batch
      udpCountInvariant_zero_named hSockFields.udpCount entries
      IpNativeEmptyRoutesSixFitRel.stack_copied_udpSourcesValid
      (fun rel => by rw [(IpNativeEmptyRoutesSixFitRel.egressMtu rel).device, hCfgMtu, ifaceMtu])
      header_plus_ip_max_le_usize_max configured_ipHeaderBound
      (fun before after => (media after).1.trans (media before).1.symm)
      (fun live => (IpNativeEmptyRoutesSixFitRel.egressMtu live).payload)
      (by
        intro link ip l₁ h₁ l₂ h₂ bare linkLive ipLive
        have nativeBare : s.stack.link.medium = .Ip := (media linkLive).1.symm.trans bare
        have related : configuredLinkRelForMedium linkCfg s.cx.device_ip_mtu s.stack.link.medium link l₁ h₁ :=
          linkRel ▸ linkLive
        rw [nativeBare] at related
        obtain ⟨_, linkDevice, linkNd⟩ := BareIpConfigRel.configured_link_mtus linkMtu related.1
        have cfgMtu := (IpNativeEmptyRoutesSixFitRel.egressMtu ipStart).device.symm.trans initMtu.device
        have same := (IpNativeEmptyRoutesSixFitRel.egressMtu ipLive).device.trans cfgMtu
        rw [linkDevice, linkNd, same]; exact ⟨ifaceMtu, ifaceMtu⟩)
      (fun ethernet related => (media related).2 ethernet) seed seq
  have hHist := hist
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hIpRel, _⟩ := hist
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, udpFacts, udpCount, udpPack,
    linkMtu, linkForm, linkRel, udpForm, udpRel, bundle, controlOut, final, devEq,
    ⟨obs, obs.toGrantPollSequenceTraces⟩, hCtx, hZero, hIpRel.empty, hIpRel.sixFit,
    rows, reach, live, hHist⟩

theorem closed_core_poll_sequence_exact_tx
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
    {calls : List (time.Instant × iface.PollResult)}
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
    (lowOb : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEmptyRoutesSixFitRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      cfg.mtu.val < 576 → IpNativeLowMtuPacketObligation R MB cfg [] [] [] initialSix ctor)
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollSequenceObservations driver tcp udp ⟨s, dev', ss⟩ calls out ∧
        PollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out) := by
  obtain ⟨linkCfg, freshLink, linkPack, linkMtu, linkEq, _, linkForm, linkRel, linkAdvance⟩ :=
    configuredLinkBundlePack_of_iface_new ifaceNew
  have hSockFields := socket_set_new_fields sockNew
  have udpEq := hSockFields.udpLayerEq
  subst udpState
  obtain ⟨udpCfgLive, udpCount, udpFacts, udpPack, _, _, _, _, udpForm, udpRel⟩ :=
    retainedUdpBundlePack_of_new _ udpLaws _ _ _ _ startUdp
  obtain ⟨mtu, loopback, ifaceMtu, _, _, _, _, initMtu, ipStart, _⟩ :=
    ipNativeEmptyRoutesSixFitRel_start_of_iface_new driver address linkSources ports ipv4Ids dev dev' now s ifaceNew
  let ipCfg := initStackIpConfig mtu loopback ipv4Ids.seed
  let ipCtor : Whole.State → Prop := fun q =>
    q = { IpLayerBuild.initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
      s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
      (some s.stack.ip.reasm.data_max.val) publicInitialSix.table with
      loopback := ipCfg.loopback, timeout4 := ipCfg.reassembly_timeout_ms.val }
  have ipSpec := ipNativeEmptyRoutesSixFitRel_admittedClockSpec_full_range ipCfg [] [] [] initialSix ipCtor
    (lowOb ipCfg ipCtor ipStart)
  rw [StackHeadlineJoin.ipBackUp_eq_pairBack] at ipSpec
  obtain ⟨bundle, _, _, _, seed⟩ :=
    admitted_joined_seed_of_new tcpLaws ifaceNew startTcp installed onDevice sockNew
      linkPack linkEq linkAdvance ipSpec ipStart ipNativeEmptyRoutesSixFitBoundaryWitness
      (by
        intro _ _ _ _ _ _ _ _ rel handed endpoint
        exact IpNativeEmptyRoutesSixFitRel.v6_transport_from_below rel handed endpoint)
      udpPack
  have batch : EmptySixFitBatchLaws R MB tcp udp s.cx.device_ip_mtu false linkPack.Rel₁
      (IpNativeEmptyRoutesSixFitRel ipCfg [] [] [] initialSix ipCtor)
      (TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      udpPack.Rel₄ (fun sk => sk.udp.count = 0#usize) :=
    { event := fun active => IpEvolvedEv.normal (.setAcquiring4 active)
      ipAcquire := ipNativeEmptyRoutesSixFitRel_acquireStep ipCfg [] [] [] initialSix ipCtor
      ipConfigureEmptySixFit := ipNativeEmptyRoutesSixFitRel_configure_empty_six_fit
      linkLaws := by rw [linkRel]; exact configuredLinkStagedClockLaws R MB linkCfg _ _
      udpSyncBatch := by
        rw [udpRel]
        exact stagedUdpSyncBatchStepWhenSocket_of_retained_pred udpLaws udpAddresses
          (fun sk => sk.udp.count = 0#usize)
      fixedTcp := by
        intro _ _ _ _ related; obtain ⟨_, _, top, _, _, _, _⟩ := related
        exact top.clock_inv.device_mtu_eq
      tcpSync := by simp }
  have media {link log history} (related : linkPack.Rel₁ link log history) :=
    configuredLinkRelForMedium_media (linkRel ▸ related)
  have hCfgMtu : ipCfg.mtu = mtu := rfl
  obtain ⟨controlOut, final, devEq, obs, tr, hCtx, hZero, rows, reach, live, hist⟩ :=
    admitted_empty_six_fit_poll_sequence_exact_tx (bundle := bundle)
      tcpLaws.rows udpLaws.rows exactTx ifaceNew startTcp installed onDevice startUdp sockNew batch
      udpCountInvariant_zero_named hSockFields.udpCount entries
      IpNativeEmptyRoutesSixFitRel.stack_copied_udpSourcesValid
      (fun rel => by rw [(IpNativeEmptyRoutesSixFitRel.egressMtu rel).device, hCfgMtu, ifaceMtu])
      header_plus_ip_max_le_usize_max configured_ipHeaderBound
      (fun before after => (media after).1.trans (media before).1.symm)
      (fun live => (IpNativeEmptyRoutesSixFitRel.egressMtu live).payload)
      (by
        intro link ip l₁ h₁ l₂ h₂ bare linkLive ipLive
        have nativeBare : s.stack.link.medium = .Ip := (media linkLive).1.symm.trans bare
        have related : configuredLinkRelForMedium linkCfg s.cx.device_ip_mtu s.stack.link.medium link l₁ h₁ :=
          linkRel ▸ linkLive
        rw [nativeBare] at related
        obtain ⟨_, linkDevice, linkNd⟩ := BareIpConfigRel.configured_link_mtus linkMtu related.1
        have cfgMtu := (IpNativeEmptyRoutesSixFitRel.egressMtu ipStart).device.symm.trans initMtu.device
        have same := (IpNativeEmptyRoutesSixFitRel.egressMtu ipLive).device.trans cfgMtu
        rw [linkDevice, linkNd, same]; exact ⟨ifaceMtu, ifaceMtu⟩)
      (fun ethernet related => (media related).2 ethernet) seed seq
  have hHist := hist
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hIpRel, _⟩ := hist
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, udpFacts, udpCount, udpPack,
    linkMtu, linkForm, linkRel, udpForm, udpRel, bundle, controlOut, final, devEq,
    ⟨obs, tr⟩, hCtx, hZero, hIpRel.empty, hIpRel.sixFit, rows, reach, live, hHist⟩

theorem closed_core_interleaved_then_poll_native_tx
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
    (lowOb : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEmptyRoutesSixFitRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      cfg.mtu.val < 576 → IpNativeLowMtuPacketObligation R MB cfg [] [] [] initialSix ctor)
    (prefixSeq : EmptySixFitPublicSequence driver tcp udp ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver tcp udp mid out timestamp answer ∧
        GrantPollStepTrace driver tcp udp mid out timestamp) := by
  obtain ⟨linkCfg, freshLink, linkPack, linkMtu, linkEq, _, linkForm, linkRel, linkAdvance⟩ :=
    configuredLinkBundlePack_of_iface_new ifaceNew
  have hSockFields := socket_set_new_fields sockNew
  have udpEq := hSockFields.udpLayerEq
  subst udpState
  obtain ⟨udpCfgLive, udpCount, udpFacts, udpPack, _, _, _, _, udpForm, udpRel⟩ :=
    retainedUdpBundlePack_of_new _ udpLaws _ _ _ _ startUdp
  obtain ⟨mtu, loopback, ifaceMtu, _, _, _, _, initMtu, ipStart, _⟩ :=
    ipNativeEmptyRoutesSixFitRel_start_of_iface_new driver address linkSources ports ipv4Ids dev dev' now s ifaceNew
  let ipCfg := initStackIpConfig mtu loopback ipv4Ids.seed
  let ipCtor : Whole.State → Prop := fun q =>
    q = { IpLayerBuild.initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
      s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
      (some s.stack.ip.reasm.data_max.val) publicInitialSix.table with
      loopback := ipCfg.loopback, timeout4 := ipCfg.reassembly_timeout_ms.val }
  have ipSpec := ipNativeEmptyRoutesSixFitRel_admittedClockSpec_full_range ipCfg [] [] [] initialSix ipCtor
    (lowOb ipCfg ipCtor ipStart)
  rw [StackHeadlineJoin.ipBackUp_eq_pairBack] at ipSpec
  obtain ⟨bundle, _, _, _, seed⟩ :=
    admitted_joined_seed_of_new tcpLaws ifaceNew startTcp installed onDevice sockNew
      linkPack linkEq linkAdvance ipSpec ipStart ipNativeEmptyRoutesSixFitBoundaryWitness
      (by
        intro _ _ _ _ _ _ _ _ rel handed endpoint
        exact IpNativeEmptyRoutesSixFitRel.v6_transport_from_below rel handed endpoint)
      udpPack
  have batch : EmptySixFitBatchLaws R MB tcp udp s.cx.device_ip_mtu false linkPack.Rel₁
      (IpNativeEmptyRoutesSixFitRel ipCfg [] [] [] initialSix ipCtor)
      (TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      udpPack.Rel₄ (fun sk => sk.udp.count = 0#usize) :=
    { event := fun active => IpEvolvedEv.normal (.setAcquiring4 active)
      ipAcquire := ipNativeEmptyRoutesSixFitRel_acquireStep ipCfg [] [] [] initialSix ipCtor
      ipConfigureEmptySixFit := ipNativeEmptyRoutesSixFitRel_configure_empty_six_fit
      linkLaws := by rw [linkRel]; exact configuredLinkStagedClockLaws R MB linkCfg _ _
      udpSyncBatch := by
        rw [udpRel]
        exact stagedUdpSyncBatchStepWhenSocket_of_retained_pred udpLaws udpAddresses
          (fun sk => sk.udp.count = 0#usize)
      fixedTcp := by
        intro _ _ _ _ related; obtain ⟨_, _, top, _, _, _, _⟩ := related
        exact top.clock_inv.device_mtu_eq
      tcpSync := by simp }
  have media {link log history} (related : linkPack.Rel₁ link log history) :=
    configuredLinkRelForMedium_media (linkRel ▸ related)
  have hCfgMtu : ipCfg.mtu = mtu := rfl
  obtain ⟨controlOut, final, devEq, obs, hCtx, hZero, rows, reach, live, hist⟩ :=
    admitted_empty_six_fit_interleaved_then_poll_native_tx (bundle := bundle)
      tcpLaws.rows udpLaws.rows ifaceNew startTcp installed onDevice startUdp sockNew batch
      udpCountInvariant_zero_named hSockFields.udpCount entries
      IpNativeEmptyRoutesSixFitRel.stack_copied_udpSourcesValid
      (fun rel => by rw [(IpNativeEmptyRoutesSixFitRel.egressMtu rel).device, hCfgMtu, ifaceMtu])
      header_plus_ip_max_le_usize_max configured_ipHeaderBound
      (fun before after => (media after).1.trans (media before).1.symm)
      (fun live => (IpNativeEmptyRoutesSixFitRel.egressMtu live).payload)
      (by
        intro link ip l₁ h₁ l₂ h₂ bare linkLive ipLive
        have nativeBare : s.stack.link.medium = .Ip := (media linkLive).1.symm.trans bare
        have related : configuredLinkRelForMedium linkCfg s.cx.device_ip_mtu s.stack.link.medium link l₁ h₁ :=
          linkRel ▸ linkLive
        rw [nativeBare] at related
        obtain ⟨_, linkDevice, linkNd⟩ := BareIpConfigRel.configured_link_mtus linkMtu related.1
        have cfgMtu := (IpNativeEmptyRoutesSixFitRel.egressMtu ipStart).device.symm.trans initMtu.device
        have same := (IpNativeEmptyRoutesSixFitRel.egressMtu ipLive).device.trans cfgMtu
        rw [linkDevice, linkNd, same]; exact ⟨ifaceMtu, ifaceMtu⟩)
      (fun ethernet related => (media related).2 ethernet) seed prefixSeq returned
  have hHist := hist
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hIpRel, _⟩ := hist
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, udpFacts, udpCount, udpPack,
    linkMtu, linkForm, linkRel, udpForm, udpRel, bundle, controlOut, final, devEq,
    ⟨obs, obs.toGrantPollStepTrace⟩, hCtx, hZero, hIpRel.empty, hIpRel.sixFit,
    rows, reach, live, hHist⟩

theorem closed_core_interleaved_then_poll_exact_tx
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
    (lowOb : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEmptyRoutesSixFitRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      cfg.mtu.val < 576 → IpNativeLowMtuPacketObligation R MB cfg [] [] [] initialSix ctor)
    (prefixSeq : EmptySixFitPublicSequence driver tcp udp ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollStepObservation driver tcp udp mid out timestamp answer ∧
        PollStepTrace driver tcp udp mid out timestamp) := by
  obtain ⟨linkCfg, freshLink, linkPack, linkMtu, linkEq, _, linkForm, linkRel, linkAdvance⟩ :=
    configuredLinkBundlePack_of_iface_new ifaceNew
  have hSockFields := socket_set_new_fields sockNew
  have udpEq := hSockFields.udpLayerEq
  subst udpState
  obtain ⟨udpCfgLive, udpCount, udpFacts, udpPack, _, _, _, _, udpForm, udpRel⟩ :=
    retainedUdpBundlePack_of_new _ udpLaws _ _ _ _ startUdp
  obtain ⟨mtu, loopback, ifaceMtu, _, _, _, _, initMtu, ipStart, _⟩ :=
    ipNativeEmptyRoutesSixFitRel_start_of_iface_new driver address linkSources ports ipv4Ids dev dev' now s ifaceNew
  let ipCfg := initStackIpConfig mtu loopback ipv4Ids.seed
  let ipCtor : Whole.State → Prop := fun q =>
    q = { IpLayerBuild.initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
      s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
      (some s.stack.ip.reasm.data_max.val) publicInitialSix.table with
      loopback := ipCfg.loopback, timeout4 := ipCfg.reassembly_timeout_ms.val }
  have ipSpec := ipNativeEmptyRoutesSixFitRel_admittedClockSpec_full_range ipCfg [] [] [] initialSix ipCtor
    (lowOb ipCfg ipCtor ipStart)
  rw [StackHeadlineJoin.ipBackUp_eq_pairBack] at ipSpec
  obtain ⟨bundle, _, _, _, seed⟩ :=
    admitted_joined_seed_of_new tcpLaws ifaceNew startTcp installed onDevice sockNew
      linkPack linkEq linkAdvance ipSpec ipStart ipNativeEmptyRoutesSixFitBoundaryWitness
      (by
        intro _ _ _ _ _ _ _ _ rel handed endpoint
        exact IpNativeEmptyRoutesSixFitRel.v6_transport_from_below rel handed endpoint)
      udpPack
  have batch : EmptySixFitBatchLaws R MB tcp udp s.cx.device_ip_mtu false linkPack.Rel₁
      (IpNativeEmptyRoutesSixFitRel ipCfg [] [] [] initialSix ipCtor)
      (TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      udpPack.Rel₄ (fun sk => sk.udp.count = 0#usize) :=
    { event := fun active => IpEvolvedEv.normal (.setAcquiring4 active)
      ipAcquire := ipNativeEmptyRoutesSixFitRel_acquireStep ipCfg [] [] [] initialSix ipCtor
      ipConfigureEmptySixFit := ipNativeEmptyRoutesSixFitRel_configure_empty_six_fit
      linkLaws := by rw [linkRel]; exact configuredLinkStagedClockLaws R MB linkCfg _ _
      udpSyncBatch := by
        rw [udpRel]
        exact stagedUdpSyncBatchStepWhenSocket_of_retained_pred udpLaws udpAddresses
          (fun sk => sk.udp.count = 0#usize)
      fixedTcp := by
        intro _ _ _ _ related; obtain ⟨_, _, top, _, _, _, _⟩ := related
        exact top.clock_inv.device_mtu_eq
      tcpSync := by simp }
  have media {link log history} (related : linkPack.Rel₁ link log history) :=
    configuredLinkRelForMedium_media (linkRel ▸ related)
  have hCfgMtu : ipCfg.mtu = mtu := rfl
  obtain ⟨controlOut, final, devEq, obs, tr, hCtx, hZero, rows, reach, live, hist⟩ :=
    admitted_empty_six_fit_interleaved_then_poll_exact_tx (bundle := bundle)
      tcpLaws.rows udpLaws.rows exactTx ifaceNew startTcp installed onDevice startUdp sockNew batch
      udpCountInvariant_zero_named hSockFields.udpCount entries
      IpNativeEmptyRoutesSixFitRel.stack_copied_udpSourcesValid
      (fun rel => by rw [(IpNativeEmptyRoutesSixFitRel.egressMtu rel).device, hCfgMtu, ifaceMtu])
      header_plus_ip_max_le_usize_max configured_ipHeaderBound
      (fun before after => (media after).1.trans (media before).1.symm)
      (fun live => (IpNativeEmptyRoutesSixFitRel.egressMtu live).payload)
      (by
        intro link ip l₁ h₁ l₂ h₂ bare linkLive ipLive
        have nativeBare : s.stack.link.medium = .Ip := (media linkLive).1.symm.trans bare
        have related : configuredLinkRelForMedium linkCfg s.cx.device_ip_mtu s.stack.link.medium link l₁ h₁ :=
          linkRel ▸ linkLive
        rw [nativeBare] at related
        obtain ⟨_, linkDevice, linkNd⟩ := BareIpConfigRel.configured_link_mtus linkMtu related.1
        have cfgMtu := (IpNativeEmptyRoutesSixFitRel.egressMtu ipStart).device.symm.trans initMtu.device
        have same := (IpNativeEmptyRoutesSixFitRel.egressMtu ipLive).device.trans cfgMtu
        rw [linkDevice, linkNd, same]; exact ⟨ifaceMtu, ifaceMtu⟩)
      (fun ethernet related => (media related).2 ethernet) seed prefixSeq returned
  have hHist := hist
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hIpRel, _⟩ := hist
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, udpFacts, udpCount, udpPack,
    linkMtu, linkForm, linkRel, udpForm, udpRel, bundle, controlOut, final, devEq,
    ⟨obs, tr⟩, hCtx, hZero, hIpRel.empty, hIpRel.sixFit, rows, reach, live, hHist⟩

theorem no_low_mtu_of_ge_576
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (h576 : 576 ≤ s.cx.device_ip_mtu.val)
    {cfg : fictionet_layer_ip.Config} {ctor : Whole.State → Prop}
    (hStart : IpNativeEmptyRoutesSixFitRel cfg [] [] [] initialSix ctor s.stack.ip [] []) :
    cfg.mtu.val < 576 → IpNativeLowMtuPacketObligation R MB cfg [] [] [] initialSix ctor := by
  intro hLt
  obtain ⟨mtu, _, ifaceMtu, _, _, _, _, initMtu, _, _⟩ :=
    ipNativeEmptyRoutesSixFitRel_start_of_iface_new driver address linkSources ports ipv4Ids dev dev' now s ifaceNew
  have hCfgEq : cfg.mtu.val = s.cx.device_ip_mtu.val := by
    have h1 := (IpNativeEmptyRoutesSixFitRel.egressMtu hStart).device
    have h2 := initMtu.device
    have h3 : cfg.mtu = mtu := h1.symm.trans h2
    rw [h3, ifaceMtu]
  omega

end ClosedEmptySixFitOutcomes

end StackGlue.Poll
