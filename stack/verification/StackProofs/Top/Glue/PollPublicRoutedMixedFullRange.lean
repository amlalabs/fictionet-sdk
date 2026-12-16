import StackProofs.Top.Glue.PollPublicRoutedMixedSequence
import StackProofs.Top.Glue.PollPublicRouteLifecycleV4Wrap
import StackProofs.Top.Glue.PollPublicMixedLifecycleCore

/-! # Full `68..65535` routed mixed TCP + UDP lifecycle headlines

Wires `ipNativeEvolvedRel_admittedClockSpec_full_range`,
`ipNativeHighMtuLiveRouteObligations_of_v4_operative_wrap`
(`IpNativeV4WrapRouteResidue`), `ipConfigureCommitStep_native`,
`configuredLinkBundlePack_of_iface_new`, `OpenResolutionRelWithSettle`, and
`UdpConfiguredStableRel` into full-range (`68..65535`) routed mixed TCP + UDP
headlines supporting arbitrary interleaved accepted/refused routed `configure`,
`poll`, all 12 TCP socket operations, and all UDP socket operations (including
live UDP rows `count > 0`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpLayerTopJoin (tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedMixedFullRange

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "initialSix" => RfcFormIpReading.ipSixOf 0#u128 []

private theorem open_resolution_rows_ringWf_routed
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws TcpMem}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {t : fictionet_layer_tcp.Tcp TM B G C O} {g₃ h₃}
    (rel : TcpLayerTopJoin.OpenResolutionRelWithSettle TcpMem tcpLaws tcpCfg tcpKey cookieKey deviceMtu t g₃ h₃)
    {at_ : Usize} {row : fictionet_layer_tcp.conn.Conn B G}
    (hRow : layer.Rows.row TcpRows t.rows at_ = ok (some row)) :
    TcpLayerTopInv.RingWf (TcpLayerTopInv.bufLaw tcpLaws) row.send_buffer ∧
      TcpLayerTopInv.RingWf (TcpLayerTopInv.bufLaw tcpLaws) row.recv_buffer := by
  obtain ⟨_, _, top, _, _, _, _⟩ := rel
  obtain ⟨_, _, hRowsPlus, _, _⟩ := top.witness
  obtain ⟨n, hCnt, _⟩ := hRowsPlus.1.count_ok
  have hLt : at_.val < n.val := by
    by_contra hGe
    have hNone := tcpLaws.rows.2.2.1 t.rows n at_ hCnt (by omega)
    rw [hRow] at hNone
    cases Library.ok_inj hNone
  have hSlot : TcpLayerTopInv.SlotSome TcpMem t at_ row := ⟨n, hCnt, hLt, hRow⟩
  have hWf := hRowsPlus.1.slot_wf at_ row hSlot
  exact ⟨hWf.send_ring, hWf.recv_ring⟩

private theorem ipNativeEvolvedRel_at_live_routes_rm
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {ip₁ ip₂ : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpLayerTop.IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor ip₁ l h) (hEq : ip₁ = ip₂) :
    ∃ c e4 e6 st,
      IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 (liveRoutes4 ip₂) (liveRoutes6 ip₂) ip₁ l h st := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  have hr4 : liveRoutes4 ip₂ = r4 := by rw [← hEq]; exact atSt.inv.routes4Take
  have hr6 : liveRoutes6 ip₂ = r6 := by rw [← hEq]; exact atSt.inv.routes6Take
  exact ⟨c, e4, e6, st, hr4.symm ▸ hr6.symm ▸ atSt⟩

private theorem ipNativeEvolvedRel_commitReadback_rm
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpLayerTop.IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor ip l h) :
    IpNativeLiveBounds ip ∧ ∃ frames, IpLayerQueue.Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp frames := by
  obtain ⟨_, _, _, _, _, st, atSt⟩ := rel
  exact ⟨atSt.inv.nativeBounds, st.q.owed, atSt.inv.owed⟩

/-! ### Full `68..65535` general routed mixed TCP + UDP lifecycle headlines -/

/-- Full `68..65535` routed mixed `PublicRoutedMixedSequence` headline (staged
outcome, arbitrary native-TX driver) parameterized by
`IpNativeHighMtuLiveRouteObligations` and step-local `MixedPollSyncAdmission`. -/
theorem public_full_range_routed_mixed_sequence_native_tx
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
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws TcpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (udpLaws : UdpStorageLaws UdpMem)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new TcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey TcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (routeObs : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeHighMtuLiveRouteObligations R MB cfg [] [] [] initialSix ctor)
    (seq : PublicRoutedMixedSequence driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ out) :
    AdmittedRouteLifecycleStagedOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun sk => UdpSocketTableInv udp sk.udp)
      (PublicRoutedMixedSequenceObservations driver tcp udp ⟨s, dev', ss⟩ out) := by
  obtain ⟨linkCfg, freshLink, linkPack, linkMtu, linkEq, _, linkForm, linkRel, linkAdvance⟩ :=
    configuredLinkBundlePack_of_iface_new ifaceNew
  have hSockFields := socket_set_new_fields sockNew
  have udpEq := hSockFields.udpLayerEq
  subst udpState
  obtain ⟨udpCfgLive, udpCount, udpPack, udpFacts, udpForm, udpRel⟩ :=
    udpConfiguredBundlePack_of_new udpLaws startUdp
  rcases udpPack with ⟨r4, Rel4, start4, m4, keepsTooBig, failedV6, waitingV6⟩
  dsimp only at udpForm udpRel
  subst r4; subst Rel4
  let udpPack' : UdpBundlePack UdpMem ss.udp.udp UdpConfiguredEvent :=
    { r₄ := udpConfiguredForm _ udpCfgLive
      Rel₄ := UdpConfiguredStableRel UdpMem udpCfgLive _ udpCount
      start₄ := start4
      m₄ := m4
      keepsTooBig := keepsTooBig
      failedV6 := failedV6
      waitingV6 := waitingV6 }
  obtain ⟨mtu, loopback, ifaceMtu, _, _, _, _, initMtu, ipStart, _⟩ :=
    ipNativeEvolvedRel_start_of_iface_new driver address linkSources ports dev dev' now s ifaceNew
  let ipCfg := initStackIpConfig mtu loopback
  let ipCtor : Whole.State → Prop := fun q =>
    q = IpLayerBuild.initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
      s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
      (some s.stack.ip.reasm.data_max.val) initialSix
  have ipSpec := ipNativeEvolvedRel_admittedClockSpec_full_range ipCfg [] [] [] initialSix ipCtor
    (routeObs ipCfg ipCtor ipStart)
  rw [StackHeadlineJoin.ipBackUp_eq_pairBack] at ipSpec
  obtain ⟨bundle, _, _, _, seed⟩ :=
    admitted_joined_seed_of_new tcpLaws ifaceNew startTcp installed onDevice sockNew
      linkPack linkEq linkAdvance ipSpec ipStart ipNativeEvolvedBoundaryWitness
      (by
        intro _ _ _ _ _ _ _ _ rel handed endpoint
        exact IpNativeEvolvedRel.v6_transport_from_below rel handed endpoint)
      udpPack'
  have lawsNoSync : RouteLifecycleBatchLaws R MB tcp udp s.cx.device_ip_mtu false linkPack.Rel₁
      (IpNativeEvolvedRel ipCfg [] [] [] initialSix ipCtor)
      (TcpLayerTopJoin.OpenResolutionRelWithSettle TcpMem tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      udpPack'.Rel₄ (fun _ => False) :=
    { event := fun active => IpEvolvedEv.normal (.setAcquiring4 active)
      ipAcquire := ipNativeEvolvedRel_acquireStep ipCfg [] [] [] initialSix ipCtor
      ipConfigure := ipConfigureCommitStep_native
      ipCommitReadback := ipNativeEvolvedRel_commitReadback_rm
      linkLaws := by rw [linkRel]; exact configuredLinkStagedClockLaws R MB linkCfg _ _
      udpSyncBatch := fun _ _ ⟨_, hFalse⟩ _ _ => False.elim hFalse
      fixedTcp := by
        intro _ _ _ _ related; obtain ⟨_, _, top, _, _, _, _⟩ := related
        exact top.clock_inv.device_mtu_eq
      tcpSync := by simp }
  have media {link log history} (related : linkPack.Rel₁ link log history) :=
    configuredLinkRelForMedium_media (linkRel ▸ related)
  obtain ⟨controlOut, final, devEq, obs, hInst, hChg, hTbl, hLive, rows, reach⟩ :=
    admitted_routed_mixed_sequence (bundle := bundle) tcpLaws.rows udpLaws tcpEntriesLaw
      (TcpLayerTopInv.bufLaw tcpLaws) tcpBufInj
      (fun rel hRow => open_resolution_rows_ringWf_routed rel hRow)
      ifaceNew startTcp installed onDevice startUdp sockNew lawsNoSync entries udpAddresses
      udpFacts IpNativeEvolvedRel.stack_copied_udpSourcesValid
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
  obtain ⟨g₂, h₂, hIpRelOut⟩ := emptyRoutes_staged_outer_ip_live hLive.startLive.2.2.2 hIpEq
  have hIpRel : IpNativeEvolvedRel ipCfg [] [] [] initialSix ipCtor final.lower.upper g₂ h₂ :=
    hIpEq.symm ▸ hIpRelOut
  obtain ⟨c, e4, e6, st, atSt⟩ := ipNativeEvolvedRel_at_live_routes_rm hIpRel hIpEq
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, _, udpCount, udpPack',
    linkMtu, linkForm, linkRel, rfl, rfl, bundle, controlOut, final, devEq, obs,
    hInst, hChg, hTbl, rows, reach, g₂, h₂, c, e4, e6, st, atSt⟩

/-- Full `68..65535` routed mixed `PublicRoutedMixedSequence` + closing `poll`
headline (arbitrary native-TX driver). -/
theorem public_full_range_routed_mixed_then_poll_native_tx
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
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws TcpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (udpLaws : UdpStorageLaws UdpMem)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new TcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey TcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (routeObs : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeHighMtuLiveRouteObligations R MB cfg [] [] [] initialSix ctor)
    (prefixSeq : PublicRoutedMixedSequence driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (finalSyncAdm : MixedPollSyncAdmission driver tcp udp mid timestamp)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedRouteLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun sk => UdpSocketTableInv udp sk.udp)
      (PublicRoutedMixedSequenceObservations driver tcp udp ⟨s, dev', ss⟩ out ∧
        PublicRouteStepObservation driver tcp udp mid (.poll timestamp answer) out) := by
  obtain ⟨linkCfg, freshLink, linkPack, linkMtu, linkEq, _, linkForm, linkRel, linkAdvance⟩ :=
    configuredLinkBundlePack_of_iface_new ifaceNew
  have hSockFields := socket_set_new_fields sockNew
  have udpEq := hSockFields.udpLayerEq
  subst udpState
  obtain ⟨udpCfgLive, udpCount, udpPack, udpFacts, udpForm, udpRel⟩ :=
    udpConfiguredBundlePack_of_new udpLaws startUdp
  rcases udpPack with ⟨r4, Rel4, start4, m4, keepsTooBig, failedV6, waitingV6⟩
  dsimp only at udpForm udpRel
  subst r4; subst Rel4
  let udpPack' : UdpBundlePack UdpMem ss.udp.udp UdpConfiguredEvent :=
    { r₄ := udpConfiguredForm _ udpCfgLive
      Rel₄ := UdpConfiguredStableRel UdpMem udpCfgLive _ udpCount
      start₄ := start4
      m₄ := m4
      keepsTooBig := keepsTooBig
      failedV6 := failedV6
      waitingV6 := waitingV6 }
  obtain ⟨mtu, loopback, ifaceMtu, _, _, _, _, initMtu, ipStart, _⟩ :=
    ipNativeEvolvedRel_start_of_iface_new driver address linkSources ports dev dev' now s ifaceNew
  let ipCfg := initStackIpConfig mtu loopback
  let ipCtor : Whole.State → Prop := fun q =>
    q = IpLayerBuild.initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
      s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
      (some s.stack.ip.reasm.data_max.val) initialSix
  have ipSpec := ipNativeEvolvedRel_admittedClockSpec_full_range ipCfg [] [] [] initialSix ipCtor
    (routeObs ipCfg ipCtor ipStart)
  rw [StackHeadlineJoin.ipBackUp_eq_pairBack] at ipSpec
  obtain ⟨bundle, _, _, _, seed⟩ :=
    admitted_joined_seed_of_new tcpLaws ifaceNew startTcp installed onDevice sockNew
      linkPack linkEq linkAdvance ipSpec ipStart ipNativeEvolvedBoundaryWitness
      (by
        intro _ _ _ _ _ _ _ _ rel handed endpoint
        exact IpNativeEvolvedRel.v6_transport_from_below rel handed endpoint)
      udpPack'
  have lawsNoSync : RouteLifecycleBatchLaws R MB tcp udp s.cx.device_ip_mtu false linkPack.Rel₁
      (IpNativeEvolvedRel ipCfg [] [] [] initialSix ipCtor)
      (TcpLayerTopJoin.OpenResolutionRelWithSettle TcpMem tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      udpPack'.Rel₄ (fun _ => False) :=
    { event := fun active => IpEvolvedEv.normal (.setAcquiring4 active)
      ipAcquire := ipNativeEvolvedRel_acquireStep ipCfg [] [] [] initialSix ipCtor
      ipConfigure := ipConfigureCommitStep_native
      ipCommitReadback := ipNativeEvolvedRel_commitReadback_rm
      linkLaws := by rw [linkRel]; exact configuredLinkStagedClockLaws R MB linkCfg _ _
      udpSyncBatch := fun _ _ ⟨_, hFalse⟩ _ _ => False.elim hFalse
      fixedTcp := by
        intro _ _ _ _ related; obtain ⟨_, _, top, _, _, _, _⟩ := related
        exact top.clock_inv.device_mtu_eq
      tcpSync := by simp }
  have media {link log history} (related : linkPack.Rel₁ link log history) :=
    configuredLinkRelForMedium_media (linkRel ▸ related)
  obtain ⟨controlOut, final, devEq, obs, lastObs, hInst, hChg, hTbl, rows, reach, live,
      g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, rL, rI, rT, rU, j12, jPair⟩ :=
    admitted_routed_mixed_then_poll_native_tx (bundle := bundle) tcpLaws.rows udpLaws tcpEntriesLaw
      (TcpLayerTopInv.bufLaw tcpLaws) tcpBufInj
      (fun rel hRow => open_resolution_rows_ringWf_routed rel hRow)
      ifaceNew startTcp installed onDevice startUdp sockNew lawsNoSync entries udpAddresses
      udpFacts IpNativeEvolvedRel.stack_copied_udpSourcesValid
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
      (fun ethernet related => (media related).2 ethernet) seed prefixSeq finalSyncAdm returned
  have hIpEq : final.lower.upper = out.ifaceState.stack.ip := by rw [rows.2]; rfl
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, _, udpCount, udpPack',
    linkMtu, linkForm, linkRel, rfl, rfl, bundle, controlOut, final, devEq,
    ⟨obs, lastObs⟩, hInst, hChg, hTbl, rows, reach, live,
    g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, rL, ipNativeEvolvedRel_at_live_routes_rm rI hIpEq,
    rT, rU, j12, jPair⟩

/-- Exact-TX specialization of `public_full_range_routed_mixed_sequence_native_tx`. -/
theorem public_full_range_routed_mixed_sequence_exact_tx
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
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws TcpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (udpLaws : UdpStorageLaws UdpMem)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (exactTx : ∀ t, ExactTxGrant driver t)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new TcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey TcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (routeObs : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeHighMtuLiveRouteObligations R MB cfg [] [] [] initialSix ctor)
    (seq : PublicRoutedMixedSequence driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ out) :
    AdmittedRouteLifecycleStagedOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun sk => UdpSocketTableInv udp sk.udp)
      (PublicRoutedMixedSequenceObservationsExactTx driver tcp udp ⟨s, dev', ss⟩ out) := by
  obtain ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, f, udpCount, udpPack,
    linkMtu, linkForm, linkRel, udpForm, udpRel, bundle, ctrl, fin, devEq, obs,
    hInst, hChg, hTbl, rows, reach, g₂, h₂, c, e4, e6, st, atSt⟩ :=
    public_full_range_routed_mixed_sequence_native_tx tcpLaws tcpEntriesLaw tcpBufInj udpLaws entries
      udpAddresses ifaceNew startTcp installed onDevice startUdp sockNew routeObs seq
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, f, udpCount, udpPack,
    linkMtu, linkForm, linkRel, udpForm, udpRel, bundle, ctrl, fin, devEq, obs.toExactTx exactTx,
    hInst, hChg, hTbl, rows, reach, g₂, h₂, c, e4, e6, st, atSt⟩

/-- Exact-TX specialization of `public_full_range_routed_mixed_then_poll_native_tx`. -/
theorem public_full_range_routed_mixed_then_poll_exact_tx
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
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws TcpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (udpLaws : UdpStorageLaws UdpMem)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (exactTx : ∀ t, ExactTxGrant driver t)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new TcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey TcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (routeObs : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeHighMtuLiveRouteObligations R MB cfg [] [] [] initialSix ctor)
    (prefixSeq : PublicRoutedMixedSequence driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (finalSyncAdm : MixedPollSyncAdmission driver tcp udp mid timestamp)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedRouteLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun sk => UdpSocketTableInv udp sk.udp)
      (PublicRoutedMixedSequenceObservationsExactTx driver tcp udp ⟨s, dev', ss⟩ out ∧
        PublicRouteStepObservationExactTx driver tcp udp mid (.poll timestamp answer) out) := by
  obtain ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, f, udpCount, udpPack,
    linkMtu, linkForm, linkRel, udpForm, udpRel, bundle, ctrl, fin, devEq, ⟨obs, lastObs⟩,
    hInst, hChg, hTbl, rows, reach, live, g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H,
    rL, rI, rT, rU, j12, jPair⟩ :=
    public_full_range_routed_mixed_then_poll_native_tx tcpLaws tcpEntriesLaw tcpBufInj udpLaws entries
      udpAddresses ifaceNew startTcp installed onDevice startUdp sockNew routeObs prefixSeq finalSyncAdm returned
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, f, udpCount, udpPack,
    linkMtu, linkForm, linkRel, udpForm, udpRel, bundle, ctrl, fin, devEq,
    ⟨obs.toExactTx exactTx, lastObs.toExactTx exactTx⟩,
    hInst, hChg, hTbl, rows, reach, live, g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H,
    rL, rI, rT, rU, j12, jPair⟩

/-! ### Operative routed IPv4 wrap specialization (`IpNativeV4WrapRouteResidue`) -/

/-- Full `68..65535` routed mixed TCP + UDP headline consuming
`ipNativeHighMtuLiveRouteObligations_of_v4_operative_wrap` (`IpNativeV4WrapRouteResidue`)
for any native-TX driver. -/
theorem public_full_range_routed_mixed_v4_wrap_then_poll_native_tx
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
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws TcpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (udpLaws : UdpStorageLaws UdpMem)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new TcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey TcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (residue : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeV4WrapRouteResidue R MB cfg [] [] [] initialSix ctor)
    (prefixSeq : PublicRoutedMixedSequence driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (finalSyncAdm : MixedPollSyncAdmission driver tcp udp mid timestamp)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedRouteLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun sk => UdpSocketTableInv udp sk.udp)
      (PublicRoutedMixedSequenceObservations driver tcp udp ⟨s, dev', ss⟩ out ∧
        PublicRouteStepObservation driver tcp udp mid (.poll timestamp answer) out) :=
  public_full_range_routed_mixed_then_poll_native_tx tcpLaws tcpEntriesLaw tcpBufInj udpLaws
    entries udpAddresses ifaceNew startTcp installed onDevice startUdp sockNew
    (fun cfg ctor startRel => (residue cfg ctor startRel).toHighMtuObligations)
    prefixSeq finalSyncAdm returned

/-- Exact-TX specialization of `public_full_range_routed_mixed_v4_wrap_then_poll_native_tx`. -/
theorem public_full_range_routed_mixed_v4_wrap_then_poll_exact_tx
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
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws TcpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (udpLaws : UdpStorageLaws UdpMem)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (exactTx : ∀ t, ExactTxGrant driver t)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new TcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey TcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (residue : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeV4WrapRouteResidue R MB cfg [] [] [] initialSix ctor)
    (prefixSeq : PublicRoutedMixedSequence driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (finalSyncAdm : MixedPollSyncAdmission driver tcp udp mid timestamp)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedRouteLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun sk => UdpSocketTableInv udp sk.udp)
      (PublicRoutedMixedSequenceObservationsExactTx driver tcp udp ⟨s, dev', ss⟩ out ∧
        PublicRouteStepObservationExactTx driver tcp udp mid (.poll timestamp answer) out) :=
  public_full_range_routed_mixed_then_poll_exact_tx tcpLaws tcpEntriesLaw tcpBufInj udpLaws
    entries udpAddresses exactTx ifaceNew startTcp installed onDevice startUdp sockNew
    (fun cfg ctor startRel => (residue cfg ctor startRel).toHighMtuObligations)
    prefixSeq finalSyncAdm returned

end RoutedMixedFullRange

#print axioms public_full_range_routed_mixed_sequence_native_tx
#print axioms public_full_range_routed_mixed_then_poll_native_tx
#print axioms public_full_range_routed_mixed_sequence_exact_tx
#print axioms public_full_range_routed_mixed_then_poll_exact_tx
#print axioms public_full_range_routed_mixed_v4_wrap_then_poll_native_tx
#print axioms public_full_range_routed_mixed_v4_wrap_then_poll_exact_tx

end StackGlue.Poll
