import StackProofs.Top.Glue.PollDeferredRouteSequence
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuPackets
import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedCore

/-! # Full-range (`68..65535`) deferred-route public headlines across all three link media

Wires `ipNativeEvolvedRel_admittedClockSpec_full_range`,
`ipConfigureCommitStep_native`, `configuredLinkBundlePack_of_iface_new`,
`OpenResolutionRelWithSettle`, and `UdpConfiguredStableRel` into public
deferred-route headlines starting from `InterfaceOf.new` (interleaved
`configure`/`set_addressing`/`poll` sequences, sequences followed by a real
`poll`, and consecutive `set_addressing` calls followed by a real `poll`),
keeping `IpNativeHighMtuLiveRouteObligations` explicitly visible. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerQueue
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

section DeferredRouteOutcomeDefs

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "initialSix" => publicInitialSix

/-- Four-layer staged outcome for an arbitrary interleaved sequence of
`configure`, `set_addressing`, and `poll` calls starting from `InterfaceOf.new`. -/
def AdmittedDeferredRouteSequenceOutcome
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (tcpCfg : fictionet_layer_tcp.memory.Config) (tcpKey : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey)
    (dev dev' : D) (s : iface.InterfaceOf R MB) (ss : Socks) (out : State)
    (socketPred : Socks → Prop)
    (linkRelOf : _root_.Link.Calls.Config → StackDriven.LinkState → List LinkConfigEv →
      List PollLinkEv → Prop)
    (obs : Prop) : Prop :=
  ∃ (linkCfg : _root_.Link.Calls.Config) (freshLink : StackDriven.LinkState)
    (linkPack : LinkBundlePack freshLink s.cx.device_ip_mtu LinkConfigEv)
    (ipCfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop)
    (udpCfgLive : UdpLayerSim.Cfg) (udpFacts : Udp.Host.Facts) (udpCount : Usize)
    (udpPack : UdpBundlePack Udp ss.udp.udp UdpConfiguredEvent),
    linkCfg.deviceMtu = s.cx.device_ip_mtu.val ∧
    linkPack.r₁ = linkConfigRfc linkCfg ∧
    linkPack.Rel₁ = linkRelOf linkCfg ∧
    udpPack.r₄ = udpConfiguredForm udpFacts udpCfgLive ∧
    udpPack.Rel₄ = UdpConfiguredStableRel Udp udpCfgLive udpFacts udpCount ∧
    ∃ _ : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      linkPack.r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor s.cx.device_ip_mtu)
      RfcFormIpReading.ipBack linkPack.Rel₁ _root_.Link.Calls.linkSized
      (_root_.Link.Calls.linkSizedDownFor s.cx.device_ip_mtu)
      (ipNativeEvolvedRfc ipCfg [] [] [] initialSix) RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
      TcpProtoSpec.HostCalls.tcpBack (IpNativeEvolvedRel ipCfg [] [] [] initialSix ctor)
      (fun rq n => n = rq.payload.val) true none
      (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
      TcpLayerTopJoin.tcpReadingWithSettle TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      false (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence s.cx.device_ip_mtu))
      udpPack.r₄ UdpLayerTop.udpPullReading Udp.maxLength
      udpPack.Rel₄ false (some Udp.Host.udpArrivalEvidence)
      (preAdvanceView s ss freshLink),
    ∃ controlOut final,
      dev' = dev ∧
      obs ∧
      socketPred out.sockets ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      ∃ g₂ h₂, IpNativeEvolvedRel ipCfg [] [] [] initialSix ctor final.lower.upper g₂ h₂

/-- Full unpacked four-layer RFC outcome after any deferred-route sequence
followed by a real `InterfaceOf.poll`, carrying `AdmittedLayerStatesLive`,
`Machines.Calls.Joined`, and `JoinedPairRecorded`. -/
def AdmittedDeferredRoutePollOutcome
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (tcpCfg : fictionet_layer_tcp.memory.Config) (tcpKey : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey)
    (dev dev' : D) (s : iface.InterfaceOf R MB) (ss : Socks) (out : State)
    (socketPred : Socks → Prop)
    (linkRelOf : _root_.Link.Calls.Config → StackDriven.LinkState → List LinkConfigEv →
      List PollLinkEv → Prop)
    (obs : Prop) : Prop :=
  ∃ (linkCfg : _root_.Link.Calls.Config) (freshLink : StackDriven.LinkState)
    (linkPack : LinkBundlePack freshLink s.cx.device_ip_mtu LinkConfigEv)
    (ipCfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop)
    (udpCfgLive : UdpLayerSim.Cfg) (udpFacts : Udp.Host.Facts) (udpCount : Usize)
    (udpPack : UdpBundlePack Udp ss.udp.udp UdpConfiguredEvent),
    linkCfg.deviceMtu = s.cx.device_ip_mtu.val ∧
    linkPack.r₁ = linkConfigRfc linkCfg ∧
    linkPack.Rel₁ = linkRelOf linkCfg ∧
    udpPack.r₄ = udpConfiguredForm udpFacts udpCfgLive ∧
    udpPack.Rel₄ = UdpConfiguredStableRel Udp udpCfgLive udpFacts udpCount ∧
    ∃ bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      linkPack.r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor s.cx.device_ip_mtu)
      RfcFormIpReading.ipBack linkPack.Rel₁ _root_.Link.Calls.linkSized
      (_root_.Link.Calls.linkSizedDownFor s.cx.device_ip_mtu)
      (ipNativeEvolvedRfc ipCfg [] [] [] initialSix) RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
      TcpProtoSpec.HostCalls.tcpBack (IpNativeEvolvedRel ipCfg [] [] [] initialSix ctor)
      (fun rq n => n = rq.payload.val) true none
      (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
      TcpLayerTopJoin.tcpReadingWithSettle TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      false (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence s.cx.device_ip_mtu))
      udpPack.r₄ UdpLayerTop.udpPullReading Udp.maxLength
      udpPack.Rel₄ false (some Udp.Host.udpArrivalEvidence)
      (preAdvanceView s ss freshLink),
    ∃ controlOut final,
      dev' = dev ∧
      obs ∧
      socketPred out.sockets ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        linkPack.Rel₁ final.lower.lower g₁ h₁ ∧
        IpNativeEvolvedRel ipCfg [] [] [] initialSix ctor final.lower.upper g₂ h₂ ∧
        TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey
          s.cx.device_ip_mtu final.upper.first g₃ h₃ ∧
        udpPack.Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined linkPack.r₁ _root_.Link.Calls.linkReading
          (ipNativeEvolvedRfc ipCfg [] [] [] initialSix) RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer
          (ipNativeEvolvedRfc ipCfg [] [] [] initialSix) RfcFormIpReading.ipReading
          (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
          TcpLayerTopJoin.tcpReadingWithSettle udpPack.r₄ UdpLayerTop.udpPullReading ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H

end DeferredRouteOutcomeDefs

section DeferredRouteFullRangeOutcomes

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "initialSix" => publicInitialSix

private theorem ipNativeEvolvedRel_readback
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List PollIpEv}
    (rel : IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor ip l h) :
    IpNativeLiveBounds ip ∧ ∃ frames, Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp frames := by
  obtain ⟨_, _, _, _, _, _, atIp⟩ := rel
  exact ⟨atIp.inv.nativeBounds, _, atIp.inv.owed⟩

private theorem stagedUdpSyncBatchStepWhenSocket_of_when
    {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List UdpConfiguredEvent →
      List UdpLayerTop.UdpPullHistoryItem → Prop}
    (step : StagedUdpSyncBatchStepWhen (R := R) (MB := MB) tcp udp
      (StackUdpSourcesValid (R := R) (MB := MB)) Rel₄) :
    StagedUdpSyncBatchStepWhenSocket (R := R) (MB := MB) tcp udp
      (fun st (_ : Socks) => StackUdpSourcesValid st ∧ True) Rel₄ :=
  fun hLow hSock hPred hRel hSync => step hLow hSock hPred.1 hRel hSync

/-- Core parametric full-range (`68..65535`) deferred-route sequence headline
starting from `InterfaceOf.new` across all three link media. Keeps
`IpNativeHighMtuLiveRouteObligations` explicitly visible. -/
theorem public_full_range_deferred_route_sequence_core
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
    {acts : List PublicDeferredRouteAction} {socketPred : Socks → Prop}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (hInvPred : UdpCountInvariant socketPred)
    (hInitPred : socketPred ss)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (routeObligations : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeHighMtuLiveRouteObligations R MB cfg [] [] [] initialSix ctor)
    (udpSyncStep : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel Udp c facts n ss.udp.udp [] [] →
      StagedUdpSyncBatchStepWhenSocket (R := R) (MB := MB) tcp udp
        (fun st sk => StackUdpSourcesValid st ∧ socketPred sk)
        (UdpConfiguredStableRel Udp c facts n))
    (seq : PublicDeferredRouteSequence driver tcp udp ⟨s, dev', ss⟩ acts out) :
    AdmittedDeferredRouteSequenceOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      socketPred (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicDeferredRouteSequenceObservations driver tcp udp ⟨s, dev', ss⟩ acts out) := by
  obtain ⟨linkCfg, freshLink, linkPack, linkMtu, linkEq, _, linkForm, linkRel, linkAdvance⟩ :=
    configuredLinkBundlePack_of_iface_new ifaceNew
  have udpEq := (socket_set_new_fields sockNew).udpLayerEq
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
    (routeObligations ipCfg ipCtor ipStart)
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
      udpPack.Rel₄ socketPred :=
    { event := fun active => IpEvolvedEv.normal (.setAcquiring4 active)
      ipAcquire := ipNativeEvolvedRel_acquireStep ipCfg [] [] [] initialSix ipCtor
      ipConfigure := ipConfigureCommitStep_native
      ipCommitReadback := ipNativeEvolvedRel_readback
      linkLaws := by rw [linkRel]; exact configuredLinkStagedClockLaws R MB linkCfg _ _
      udpSyncBatch := by rw [udpRel]; exact udpSyncStep _ _ _ udpFacts (udpRel ▸ udpPack.start₄)
      fixedTcp := by
        intro _ _ _ _ related; obtain ⟨_, _, top, _, _, _, _⟩ := related
        exact top.clock_inv.device_mtu_eq
      tcpSync := by simp }
  have media {link log history} (related : linkPack.Rel₁ link log history) :=
    configuredLinkRelForMedium_media (linkRel ▸ related)
  have hSock := initial_sockets_of_new tcpLaws.rows udpLaws.rows startTcp installed onDevice startUdp sockNew
  have hReady : PrefixUdp.socketReady udp ss := ⟨hSock.udpCount, hSock.udpNoNamed⟩
  obtain ⟨hDevEq, _, hInitLive, _, _, _⟩ := pollLiveState_of_new
    (api := openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
    (live := AdmittedRouteLifecycleStagedLive bundle batch.linkLaws socketPred)
    tcpLaws.rows udpLaws.rows ifaceNew startTcp installed onDevice startUdp sockNew
    ⟨admittedNativePollReady_of_new ifaceNew hReady, rfl, hInitPred, Or.inl seed.outerInv⟩
  obtain ⟨controlOut, final, obs, _, rows, reach, pred, ipLive⟩ :=
    admitted_deferred_route_sequence_replay (bundle := bundle) batch hInvPred
      tcpLaws.rows udpLaws.rows entries IpNativeEvolvedRel.stack_copied_udpSourcesValid
      ipNativeEvolvedRel_readback header_plus_ip_max_le_usize_max configured_ipHeaderBound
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
      (fun ethernet related => (media related).2 ethernet)
      hInitLive seq
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, _, udpCount, udpPack,
    linkMtu, linkForm, linkRel, udpForm, udpRel, bundle, controlOut, final, hDevEq,
    obs, pred, rows, reach, ipLive⟩

/-- Core parametric full-range (`68..65535`) deferred-route sequence followed by
a real `InterfaceOf.poll`, producing full unpacked `AdmittedLayerStatesLive`,
`Machines.Calls.Joined`, and `JoinedPairRecorded`. -/
theorem public_full_range_deferred_route_then_poll_core
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {mid out : State}
    {acts : List PublicDeferredRouteAction} {timestamp : time.Instant} {answer : iface.PollResult}
    {socketPred : Socks → Prop}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (hInvPred : UdpCountInvariant socketPred)
    (hInitPred : socketPred ss)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (routeObligations : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeHighMtuLiveRouteObligations R MB cfg [] [] [] initialSix ctor)
    (udpSyncStep : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel Udp c facts n ss.udp.udp [] [] →
      StagedUdpSyncBatchStepWhenSocket (R := R) (MB := MB) tcp udp
        (fun st sk => StackUdpSourcesValid st ∧ socketPred sk)
        (UdpConfiguredStableRel Udp c facts n))
    (seq : PublicDeferredRouteSequence driver tcp udp ⟨s, dev', ss⟩ acts mid)
    (polled : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedDeferredRoutePollOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      socketPred (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicDeferredRouteSequenceObservations driver tcp udp ⟨s, dev', ss⟩ acts mid ∧
        PublicDeferredRouteStepObservation driver tcp udp mid (.poll timestamp answer) out ∧
        PublicDeferredRouteSequenceObservations driver tcp udp ⟨s, dev', ss⟩
          (acts ++ [.poll timestamp answer]) out) := by
  obtain ⟨linkCfg, freshLink, linkPack, linkMtu, linkEq, _, linkForm, linkRel, linkAdvance⟩ :=
    configuredLinkBundlePack_of_iface_new ifaceNew
  have udpEq := (socket_set_new_fields sockNew).udpLayerEq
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
    (routeObligations ipCfg ipCtor ipStart)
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
      udpPack.Rel₄ socketPred :=
    { event := fun active => IpEvolvedEv.normal (.setAcquiring4 active)
      ipAcquire := ipNativeEvolvedRel_acquireStep ipCfg [] [] [] initialSix ipCtor
      ipConfigure := ipConfigureCommitStep_native
      ipCommitReadback := ipNativeEvolvedRel_readback
      linkLaws := by rw [linkRel]; exact configuredLinkStagedClockLaws R MB linkCfg _ _
      udpSyncBatch := by rw [udpRel]; exact udpSyncStep _ _ _ udpFacts (udpRel ▸ udpPack.start₄)
      fixedTcp := by
        intro _ _ _ _ related; obtain ⟨_, _, top, _, _, _, _⟩ := related
        exact top.clock_inv.device_mtu_eq
      tcpSync := by simp }
  have media {link log history} (related : linkPack.Rel₁ link log history) :=
    configuredLinkRelForMedium_media (linkRel ▸ related)
  have hSock := initial_sockets_of_new tcpLaws.rows udpLaws.rows startTcp installed onDevice startUdp sockNew
  have hReady : PrefixUdp.socketReady udp ss := ⟨hSock.udpCount, hSock.udpNoNamed⟩
  obtain ⟨hDevEq, _, hInitLive, _, _, _⟩ := pollLiveState_of_new
    (api := openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
    (live := AdmittedRouteLifecycleStagedLive bundle batch.linkLaws socketPred)
    tcpLaws.rows udpLaws.rows ifaceNew startTcp installed onDevice startUdp sockNew
    ⟨admittedNativePollReady_of_new ifaceNew hReady, rfl, hInitPred, Or.inl seed.outerInv⟩
  obtain ⟨controlOut, final, preObs, pollObs, allObs, _, rows, reach, pred, live, hist⟩ :=
    admitted_deferred_route_sequence_then_poll_replay (bundle := bundle) batch hInvPred
      tcpLaws.rows udpLaws.rows entries IpNativeEvolvedRel.stack_copied_udpSourcesValid
      ipNativeEvolvedRel_readback header_plus_ip_max_le_usize_max configured_ipHeaderBound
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
      (fun ethernet related => (media related).2 ethernet)
      hInitLive seq polled
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, _, udpCount, udpPack,
    linkMtu, linkForm, linkRel, udpForm, udpRel, bundle, controlOut, final, hDevEq,
    ⟨preObs, pollObs, allObs⟩, pred, rows, reach, live, hist⟩

/-- Full-range (`68..65535`) deferred-route sequence headline (native-TX, zero
named UDP sockets, zero UDP survivor premise, all three link media). -/
theorem public_full_range_deferred_route_sequence_zero_udp_native_tx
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
    {acts : List PublicDeferredRouteAction}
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
    (routeObligations : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeHighMtuLiveRouteObligations R MB cfg [] [] [] initialSix ctor)
    (seq : PublicDeferredRouteSequence driver tcp udp ⟨s, dev', ss⟩ acts out) :
    AdmittedDeferredRouteSequenceOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun sk => sk.udp.count = 0#usize)
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicDeferredRouteSequenceObservations driver tcp udp ⟨s, dev', ss⟩ acts out) :=
  public_full_range_deferred_route_sequence_core tcpLaws udpLaws entries
    udpCountInvariant_zero_named (socket_set_new_fields sockNew).udpCount
    ifaceNew startTcp installed onDevice startUdp sockNew routeObligations
    (fun _ _ _ facts _ => stagedUdpSyncBatchStep_of_zero_named udpLaws udpAddresses facts) seq

/-- Full-range (`68..65535`) deferred-route sequence headline (exact-TX, zero
named UDP sockets, zero UDP survivor premise, all three link media). -/
theorem public_full_range_deferred_route_sequence_zero_udp_exact_tx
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
    {acts : List PublicDeferredRouteAction}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (exactTx : ∀ ts, ExactTxGrant driver ts)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (routeObligations : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeHighMtuLiveRouteObligations R MB cfg [] [] [] initialSix ctor)
    (seq : PublicDeferredRouteSequence driver tcp udp ⟨s, dev', ss⟩ acts out) :
    AdmittedDeferredRouteSequenceOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun sk => sk.udp.count = 0#usize)
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicDeferredRouteSequenceObservationsExactTx driver tcp udp ⟨s, dev', ss⟩ acts out) := by
  obtain ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    h1, h2, h3, h4, h5, bundle, cOut, fin, hDev, obs, hPred, hRows, hReach, hIp⟩ :=
    public_full_range_deferred_route_sequence_zero_udp_native_tx tcpLaws udpLaws entries
      udpAddresses ifaceNew startTcp installed onDevice startUdp sockNew routeObligations seq
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    h1, h2, h3, h4, h5, bundle, cOut, fin, hDev, obs.toExactTx exactTx, hPred, hRows, hReach, hIp⟩

/-- Full-range (`68..65535`) deferred-route sequence headline (native-TX,
general configured UDP sockets with explicit `NativeUdpSyncSurvivorsCompatible`). -/
theorem public_full_range_deferred_route_sequence_native_tx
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
    {acts : List PublicDeferredRouteAction}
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
    (routeObligations : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeHighMtuLiveRouteObligations R MB cfg [] [] [] initialSix ctor)
    (queuedSources : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel Udp c facts n ss.udp.udp [] [] →
      NativeUdpSyncSurvivorsCompatible (R := R) (MB := MB) tcp udp c facts n)
    (seq : PublicDeferredRouteSequence driver tcp udp ⟨s, dev', ss⟩ acts out) :
    AdmittedDeferredRouteSequenceOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun _ => True)
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicDeferredRouteSequenceObservations driver tcp udp ⟨s, dev', ss⟩ acts out) :=
  public_full_range_deferred_route_sequence_core tcpLaws udpLaws entries
    udpCountInvariant_true trivial ifaceNew startTcp installed onDevice startUdp sockNew
    routeObligations
    (fun c facts n hF hStart => stagedUdpSyncBatchStepWhenSocket_of_when
      (stagedUdpSyncBatchStep_of_evolvedUdp_survivors udpLaws udpAddresses hF
        (queuedSources c facts n hF hStart)))
    seq

/-- Full-range (`68..65535`) deferred-route sequence headline (exact-TX,
general configured UDP sockets with explicit `NativeUdpSyncSurvivorsCompatible`). -/
theorem public_full_range_deferred_route_sequence_exact_tx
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
    {acts : List PublicDeferredRouteAction}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (exactTx : ∀ ts, ExactTxGrant driver ts)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (routeObligations : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeHighMtuLiveRouteObligations R MB cfg [] [] [] initialSix ctor)
    (queuedSources : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel Udp c facts n ss.udp.udp [] [] →
      NativeUdpSyncSurvivorsCompatible (R := R) (MB := MB) tcp udp c facts n)
    (seq : PublicDeferredRouteSequence driver tcp udp ⟨s, dev', ss⟩ acts out) :
    AdmittedDeferredRouteSequenceOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun _ => True)
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicDeferredRouteSequenceObservationsExactTx driver tcp udp ⟨s, dev', ss⟩ acts out) := by
  obtain ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    h1, h2, h3, h4, h5, bundle, cOut, fin, hDev, obs, hPred, hRows, hReach, hIp⟩ :=
    public_full_range_deferred_route_sequence_native_tx tcpLaws udpLaws entries
      udpAddresses ifaceNew startTcp installed onDevice startUdp sockNew routeObligations
      queuedSources seq
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    h1, h2, h3, h4, h5, bundle, cOut, fin, hDev, obs.toExactTx exactTx, hPred, hRows, hReach, hIp⟩

/-- Full-range (`68..65535`) headline for several consecutive
`InterfaceOf.set_addressing` calls followed by a real `InterfaceOf.poll`
(native-TX, zero named UDP sockets): observes the last staged `Addressing` at
the real poll (commit-point `cfg` with full `IpNativePostCommit` or refusal with
unchanged installed routes and retained requested context) together with full
four-layer `AdmittedLayerStatesLive`, `Machines.Calls.Joined`, and
`JoinedPairRecorded`. -/
theorem public_full_range_consecutive_set_addressing_then_poll_zero_udp_native_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {staged out : State}
    {requests : List iface.Addressing} {timestamp : time.Instant} {answer : iface.PollResult}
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
    (routeObligations : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeHighMtuLiveRouteObligations R MB cfg [] [] [] initialSix ctor)
    (staging : ConsecutiveSetAddressing ⟨s, dev', ss⟩ requests staged)
    (polled : iface.InterfaceOf.poll driver tcp udp staged.ifaceState timestamp staged.dev staged.sockets =
      ok (answer, out.toTuple)) :
    AdmittedDeferredRoutePollOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun sk => sk.udp.count = 0#usize)
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (∃ (lastReq : iface.Addressing) (effective : time.Instant) (timed cfg : iface.InterfaceOf R MB),
        requests.getLast? = some lastReq ∧
        staged.ifaceState.cx.addressing = lastReq ∧
        staged.ifaceState.changed = true ∧
        iface.InterfaceOf.advance_time staged.ifaceState timestamp = ok (effective, timed) ∧
        PublicDeferredRouteStepObservation driver tcp udp staged (.poll timestamp answer) out ∧
        (DeferredPollCommitAccepted staged.ifaceState timed cfg out.ifaceState ∨
         DeferredPollCommitRefused staged.ifaceState timed cfg out.ifaceState)) := by
  have hStart := ipNativeEvolvedRel_start_of_iface_new driver address linkSources ports dev dev' now s ifaceNew
  obtain ⟨_, _, _, _, _, _, _, _, ipStart, _⟩ := hStart
  obtain ⟨hBounds, _, hOwed⟩ := ipNativeEvolvedRel_readback ipStart
  have hLastObs := consecutive_set_addressing_then_poll_observes_last hBounds hOwed staging polled
  obtain ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    h1, h2, h3, h4, h5, bundle, cOut, fin, hDev, _, hPred, hRows, hReach, hLive, hHist⟩ :=
    public_full_range_deferred_route_then_poll_core tcpLaws udpLaws entries
      udpCountInvariant_zero_named (socket_set_new_fields sockNew).udpCount
      ifaceNew startTcp installed onDevice startUdp sockNew routeObligations
      (fun _ _ _ facts _ => stagedUdpSyncBatchStep_of_zero_named udpLaws udpAddresses facts)
      (PublicDeferredRouteSequence.of_consecutive_set_addressing staging) polled
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    h1, h2, h3, h4, h5, bundle, cOut, fin, hDev, hLastObs, hPred, hRows, hReach, hLive, hHist⟩

/-- Full-range (`68..65535`) headline for an arbitrary deferred-route sequence
followed by a real `InterfaceOf.poll` (exact-TX, zero named UDP sockets). -/
theorem public_full_range_deferred_route_then_poll_zero_udp_exact_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {mid out : State}
    {acts : List PublicDeferredRouteAction} {timestamp : time.Instant} {answer : iface.PollResult}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (exactTx : ∀ ts, ExactTxGrant driver ts)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (routeObligations : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeHighMtuLiveRouteObligations R MB cfg [] [] [] initialSix ctor)
    (seq : PublicDeferredRouteSequence driver tcp udp ⟨s, dev', ss⟩ acts mid)
    (polled : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedDeferredRoutePollOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun sk => sk.udp.count = 0#usize)
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicDeferredRouteSequenceObservationsExactTx driver tcp udp ⟨s, dev', ss⟩ acts mid ∧
        PublicDeferredRouteStepObservationExactTx driver tcp udp mid (.poll timestamp answer) out ∧
        PublicDeferredRouteSequenceObservationsExactTx driver tcp udp ⟨s, dev', ss⟩
          (acts ++ [.poll timestamp answer]) out) := by
  obtain ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    h1, h2, h3, h4, h5, bundle, cOut, fin, hDev, ⟨preObs, pollObs, allObs⟩, hPred, hRows, hReach, hLive, hHist⟩ :=
    public_full_range_deferred_route_then_poll_core tcpLaws udpLaws entries
      udpCountInvariant_zero_named (socket_set_new_fields sockNew).udpCount
      ifaceNew startTcp installed onDevice startUdp sockNew routeObligations
      (fun _ _ _ facts _ => stagedUdpSyncBatchStep_of_zero_named udpLaws udpAddresses facts)
      seq polled
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    h1, h2, h3, h4, h5, bundle, cOut, fin, hDev,
    ⟨preObs.toExactTx exactTx, pollObs.toExactTx exactTx, allObs.toExactTx exactTx⟩,
    hPred, hRows, hReach, hLive, hHist⟩

end DeferredRouteFullRangeOutcomes

#print axioms public_full_range_deferred_route_sequence_core
#print axioms public_full_range_deferred_route_then_poll_core
#print axioms public_full_range_deferred_route_sequence_zero_udp_native_tx
#print axioms public_full_range_deferred_route_sequence_zero_udp_exact_tx
#print axioms public_full_range_deferred_route_sequence_native_tx
#print axioms public_full_range_deferred_route_sequence_exact_tx
#print axioms public_full_range_consecutive_set_addressing_then_poll_zero_udp_native_tx
#print axioms public_full_range_deferred_route_then_poll_zero_udp_exact_tx

end StackGlue.Poll
