import StackProofs.Top.Glue.PollAdmittedClockNativePrefix
import StackProofs.Top.Glue.PollAdmittedClockConstructor
import StackProofs.Top.Glue.PollConfiguredEvolvingBatchLaws
import StackProofs.Top.Glue.PollConfiguredUdpBundle
import StackProofs.Top.Glue.PollConfiguredBareIpHooks
import StackProofs.Top.Glue.PollEntryIpNativeCommitReplay

/-! Constructor-selected Link, IP and UDP relations for the admitted poll sequence. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "initialSix" => RfcFormIpReading.ipSixOf 0#u128 []

/-- The constructor-selected relation fixes Link's medium and supplies Ethernet coherence. -/
theorem configuredLinkRelForMedium_media
    {cfg : _root_.Link.Calls.Config} {deviceMtu : U32} {medium : fictionet_layer_link.Medium}
    {link : StackDriven.LinkState} {log : List LinkConfigEv} {history : List PollLinkEv}
    (related : configuredLinkRelForMedium cfg deviceMtu medium link log history) :
    link.medium = medium ∧ (link.medium = .Ethernet → LinkLayerArp.LinkCoherent link) := by
  cases medium with
  | Ip =>
    have bare : BareIpConfigRel cfg link log history := related
    exact ⟨bare.medium_eq, fun ethernet => by rw [bare.medium_eq] at ethernet; cases ethernet⟩
  | Ethernet =>
    by_cases ipv6 : 1280 ≤ deviceMtu.val
    · rw [configuredLinkRelForMedium, ite_eq_left ipv6] at related
      obtain ⟨mediumEq, coherent⟩ := linkConfigRel_linkCoherent related
      exact ⟨mediumEq, fun _ => coherent⟩
    · rw [configuredLinkRelForMedium, ite_eq_right ipv6] at related
      obtain ⟨_, body⟩ := related
      exact ⟨body.inv.shadow.medium, fun _ =>
        LinkLayerArp.LinkCoherent.of_unchanged
          (LinkLayerArp.LinkCoherent.of_stateInv body.inv.shadow) ⟨rfl, rfl, rfl⟩⟩

/-- Instantiate public poll from the native constructors across both media and the
full native MTU range. The remaining IP and UDP leaf laws are explicit. -/
theorem admitted_native_configured_public_poll_sequence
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
    (exactGrants : ∀ now, ExactTxGrant driver now)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (ipSpecOfStart : ∀ (cfg : fictionet_layer_ip.Config)
        (ctor : FictionetSpec.Ip.Host.Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpAdmittedClockSpec R MB (ipNativeEvolvedRfc cfg [] [] [] initialSix)
        RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
        RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp
        (IpNativeEvolvedRel cfg [] [] [] initialSix ctor)
        (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized true none)
    (ipConfigureReadback : NativeIpConfigureReadbackBelow576 R MB)
    (queuedSources : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel Udp c facts n ss.udp.udp [] [] →
      ∀ {state : iface.InterfaceOf R MB} {before after : Socks} {log history q tagged},
        LowerStackReady state.stack → PrefixUdp.socketReady udp before →
        StackUdpSourcesValid state.stack →
        UdpConfiguredStable Udp c facts n before.udp.udp log history q tagged →
        iface.InterfaceOf.sync_sockets_slow tcp udp state before = ok after →
        QueueSourcesCompatible (nativeUdpSourceTarget state.stack (cfgWithLive c q.live)) q.res.udp)
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    ∃ (linkCfg : _root_.Link.Calls.Config) (freshLink : StackDriven.LinkState)
      (linkPack : LinkBundlePack freshLink s.cx.device_ip_mtu LinkConfigEv)
      (ipCfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop)
      (udpCfgLive : UdpLayerSim.Cfg) (udpFacts : Udp.Host.Facts) (udpCount : Usize)
      (udpPack : UdpBundlePack Udp ss.udp.udp UdpConfiguredEvent),
      linkCfg.deviceMtu = s.cx.device_ip_mtu.val ∧
      linkPack.r₁ = linkConfigRfc linkCfg ∧
      linkPack.Rel₁ = configuredLinkRelForMedium linkCfg s.cx.device_ip_mtu s.stack.link.medium ∧
      udpPack.r₄ = udpConfiguredForm udpFacts udpCfgLive ∧
      udpPack.Rel₄ = UdpConfiguredStableRel Udp udpCfgLive udpFacts udpCount ∧
      ∃ bundle : AdmittedClockJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      linkPack.r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor s.cx.device_ip_mtu)
      RfcFormIpReading.ipBack linkPack.Rel₁ _root_.Link.Calls.linkSized
      (_root_.Link.Calls.linkSizedDownFor s.cx.device_ip_mtu)
      (ipNativeEvolvedRfc ipCfg [] [] [] initialSix) RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
      TcpProtoSpec.HostCalls.tcpBack (IpNativeEvolvedRel ipCfg [] [] [] initialSix ctor) (fun rq n => n = rq.payload.val) true none
      (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
      TcpLayerTopJoin.tcpReadingWithSettle TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      false (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence s.cx.device_ip_mtu))
      udpPack.r₄ UdpLayerTop.udpPullReading Udp.maxLength
      udpPack.Rel₄ false (some Udp.Host.udpArrivalEvidence)
      (preAdvanceView s ss freshLink),
      ∃ controlOut final,
      dev' = dev ∧
      PublicPollSequenceObservations driver tcp udp ⟨s, dev', ss⟩ calls out ∧
      PollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedNativePollLive bundle s.cx.device_ip_mtu)
        (joinedView s ss initControl) out.ifaceState out.sockets controlOut final ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        linkPack.Rel₁ final.lower.lower g₁ h₁ ∧ IpNativeEvolvedRel ipCfg [] [] [] initialSix ctor final.lower.upper g₂ h₂ ∧
        TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey
          s.cx.device_ip_mtu final.upper.first g₃ h₃ ∧ udpPack.Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined linkPack.r₁ _root_.Link.Calls.linkReading
          (ipNativeEvolvedRfc ipCfg [] [] [] initialSix) RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer
          (ipNativeEvolvedRfc ipCfg [] [] [] initialSix) RfcFormIpReading.ipReading
          (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
          TcpLayerTopJoin.tcpReadingWithSettle udpPack.r₄ UdpLayerTop.udpPullReading ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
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
    q = IpLayerBuild.initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
      s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
      (some s.stack.ip.reasm.data_max.val) initialSix
  have ipSpec := ipSpecOfStart ipCfg ipCtor ipStart
  rw [StackHeadlineJoin.ipBackUp_eq_pairBack] at ipSpec
  obtain ⟨bundle, _, _, _, seed⟩ :=
    admitted_joined_seed_of_new tcpLaws ifaceNew startTcp installed onDevice sockNew
      linkPack linkEq linkAdvance ipSpec ipStart ipNativeEvolvedBoundaryWitness
      (by
        intro _ _ _ _ _ _ _ _ rel handed endpoint
        exact IpNativeEvolvedRel.v6_transport_from_below rel handed endpoint) udpPack
  have batch :=
    { event := fun active => IpEvolvedEv.normal (.setAcquiring4 active)
      ipAcquire := ipNativeEvolvedRel_acquireStep ipCfg [] [] [] initialSix ipCtor
      ipConfigure := ipConfigureCommitStep_of_native_readback ipConfigureReadback
      linkLaws := by rw [linkRel]; exact configuredLinkStagedClockLaws R MB linkCfg _ _
      udpSyncBatch := by
        rw [udpRel]
        exact stagedUdpSyncBatchStep_of_evolvedUdp_sources udpLaws udpAddresses udpFacts
          (queuedSources _ _ _ udpFacts (udpRel ▸ udpPack.start₄))
      fixedTcp := by
        intro _ _ _ _ related
        obtain ⟨_, _, top, _, _, _, _⟩ := related
        exact top.clock_inv.device_mtu_eq
      tcpSync := by simp :
      NativeConfigBatchLaws R MB tcp udp s.cx.device_ip_mtu false linkPack.Rel₁
        (IpNativeEvolvedRel ipCfg [] [] [] initialSix ipCtor)
        (TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
        udpPack.Rel₄ StackUdpSourcesValid }
  have media {link log history} (related : linkPack.Rel₁ link log history) :=
    configuredLinkRelForMedium_media (linkRel ▸ related)
  refine ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, _, udpCount, udpPack,
    linkMtu, linkForm, linkRel, udpForm, udpRel, bundle, ?_⟩
  exact admitted_native_public_poll_sequence (bundle := bundle)
    tcpLaws.rows udpLaws.rows ifaceNew startTcp installed onDevice startUdp sockNew batch entries
    IpNativeEvolvedRel.stack_copied_udpSourcesValid header_plus_ip_max_le_usize_max
    configured_ipHeaderBound exactGrants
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
      rw [linkDevice, linkNd, same]
      exact ⟨ifaceMtu, ifaceMtu⟩)
    (fun ethernet related => (media related).2 ethernet) seed seq

#print axioms admitted_native_configured_public_poll_sequence

end StackGlue.Poll
