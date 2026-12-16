import StackProofs.Top.Glue.PollPublicMixedLifecycleSequence
import StackProofs.Top.Glue.PollPublicFullRangeApplicationsStorage

/-! # Full `68..65535` closed mixed TCP + UDP lifecycle headlines across media, storage, and drivers

Closes every upstream protocol premise on interleaved public mixed TCP + UDP +
`configure` + `poll` lifecycle sequences (`PublicMixedLifecycleSequence`)
followed by a final `InterfaceOf.poll` carrying the same step-local
`MixedPollSyncAdmission` witness across the full `68..65535` native device MTU
range:
- IP arrival (including low-MTU `68..575` via `ipNativeLowMtuPacketObligation`
  and `576..65535` via `ipNativeEmptyRoutesSixFitRel_admittedClockSpec_full_range`),
- `SixFitBounds` and `EmptySixFitContext` (tracked inductively through every
  interleaved `configure`, `poll`, TCP, and UDP operation),
- `UdpSocketTableInv` (tracking live UDP handles, tags, generations, and
  `PrefixUdp.socketReady` across live UDP rows `count > 0` as well as
  `count = 0`), and
- TCP ring well-formedness and fixed device MTU (from `OpenResolutionRelWithSettle`).

Provides the full `68..65535` headlines for:
1. all three media (`LinkConfigRel` `1280..65535`, `DisabledV6EthConfigRel`
   `68..1279`, `BareIpConfigRel` `68..65535`),
2. exact zero-UDP-count recovery (`AdmittedClosedEmptySixFitOutcome`),
3. both standard storage backends (`&mut [T]` borrowed slices and owned `Vec<T>`
   buffers), and
4. all three driver contracts (arbitrary native-TX drivers, `LoopbackStorageSpec`,
   and `FixedLoopbackStorageSpec`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpLayerTopJoin (tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

section ClosedMixedLifecycleCore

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

private theorem open_resolution_rows_ringWf_mixed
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

/-! ### Full `68..65535` generic closed mixed TCP + UDP lifecycle headlines -/

/-- Full-range (`68..65535`) closed mixed TCP + UDP lifecycle headline for any
native-TX driver: zero IP arrival, `SixFitBounds`, empty-route, clock, global
retained-source exclusion, or exact-TX premises. Both intermediate polls and
the final poll take step-local `MixedPollSyncAdmission`. -/
theorem closed_full_range_mixed_lifecycle_then_poll_native_tx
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
    (prefixSeq : PublicMixedLifecycleSequence driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (finalSyncAdm : MixedPollSyncAdmission driver tcp udp mid timestamp)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedClosedMixedOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun sk => UdpSocketTableInv udp sk.udp)
      (PublicGrantPollStepObservation driver tcp udp mid out timestamp answer ∧
        GrantPollStepTrace driver tcp udp mid out timestamp) := by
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
    ipNativeEmptyRoutesSixFitRel_start_of_iface_new driver address linkSources ports dev dev' now s ifaceNew
  let ipCfg := initStackIpConfig mtu loopback
  let ipCtor : Whole.State → Prop := fun q =>
    q = IpLayerBuild.initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
      s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
      (some s.stack.ip.reasm.data_max.val) initialSix
  have ipSpec := ipNativeEmptyRoutesSixFitRel_admittedClockSpec_full_range (R := R) (MB := MB)
    ipCfg [] [] [] initialSix ipCtor (fun _ => ipNativeLowMtuPacketObligation)
  rw [StackHeadlineJoin.ipBackUp_eq_pairBack] at ipSpec
  obtain ⟨bundle, _, _, _, seed⟩ :=
    admitted_joined_seed_of_new tcpLaws ifaceNew startTcp installed onDevice sockNew
      linkPack linkEq linkAdvance ipSpec ipStart ipNativeEmptyRoutesSixFitBoundaryWitness
      (by
        intro _ _ _ _ _ _ _ _ rel handed endpoint
        exact IpNativeEmptyRoutesSixFitRel.v6_transport_from_below rel handed endpoint)
      udpPack'
  have lawsNoSync : EmptySixFitBatchLaws R MB tcp udp s.cx.device_ip_mtu false linkPack.Rel₁
      (IpNativeEmptyRoutesSixFitRel ipCfg [] [] [] initialSix ipCtor)
      (TcpLayerTopJoin.OpenResolutionRelWithSettle TcpMem tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      udpPack'.Rel₄ (fun _ => False) :=
    { event := fun active => IpEvolvedEv.normal (.setAcquiring4 active)
      ipAcquire := ipNativeEmptyRoutesSixFitRel_acquireStep ipCfg [] [] [] initialSix ipCtor
      ipConfigureEmptySixFit := ipNativeEmptyRoutesSixFitRel_configure_empty_six_fit
      linkLaws := by rw [linkRel]; exact configuredLinkStagedClockLaws R MB linkCfg _ _
      udpSyncBatch := fun _ _ ⟨_, hFalse⟩ _ _ => False.elim hFalse
      fixedTcp := by
        intro _ _ _ _ related; obtain ⟨_, _, top, _, _, _, _⟩ := related
        exact top.clock_inv.device_mtu_eq
      tcpSync := by simp }
  have media {link log history} (related : linkPack.Rel₁ link log history) :=
    configuredLinkRelForMedium_media (linkRel ▸ related)
  have hCfgMtu : ipCfg.mtu = mtu := rfl
  obtain ⟨controlOut, final, devEq, obs, hCtx, hTable, rows, reach, live, hist⟩ :=
    admitted_mixed_lifecycle_then_poll_native_tx (bundle := bundle)
      tcpLaws.rows udpLaws tcpEntriesLaw (TcpLayerTopInv.bufLaw tcpLaws) tcpBufInj
      (fun rel hRow => open_resolution_rows_ringWf_mixed rel hRow)
      ifaceNew startTcp installed onDevice startUdp sockNew lawsNoSync
      entries udpAddresses udpFacts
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
        obtain ⟨_, linkDevice, linkNd⟩ := BareIpConfigRel.configured_link_mtus linkMtu related
        have cfgMtu := (IpNativeEmptyRoutesSixFitRel.egressMtu ipStart).device.symm.trans initMtu.device
        have same := (IpNativeEmptyRoutesSixFitRel.egressMtu ipLive).device.trans cfgMtu
        rw [linkDevice, linkNd, same]; exact ⟨ifaceMtu, ifaceMtu⟩)
      (fun ethernet related => (media related).2 ethernet) seed prefixSeq finalSyncAdm returned
  have hHist := hist
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hIpRel, _⟩ := hist
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, _, udpCount, udpPack',
    linkMtu, linkForm, linkRel, rfl, rfl, bundle, controlOut, final, devEq,
    ⟨obs, obs.toGrantPollStepTrace⟩, hCtx, hTable, hIpRel.empty, hIpRel.sixFit,
    rows, reach, live, hHist⟩

/-- Full-range (`68..65535`) closed mixed TCP + UDP lifecycle headline for any
exact-TX driver (`LoopbackStorageSpec` / `FixedLoopbackStorageSpec`): zero IP
arrival, `SixFitBounds`, empty-route, clock, or global retained-source
exclusion premises. -/
theorem closed_full_range_mixed_lifecycle_then_poll_exact_tx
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
    (prefixSeq : PublicMixedLifecycleSequence driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (finalSyncAdm : MixedPollSyncAdmission driver tcp udp mid timestamp)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedClosedMixedOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun sk => UdpSocketTableInv udp sk.udp)
      (PublicPollStepObservation driver tcp udp mid out timestamp answer ∧
        PollStepTrace driver tcp udp mid out timestamp) := by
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
    ipNativeEmptyRoutesSixFitRel_start_of_iface_new driver address linkSources ports dev dev' now s ifaceNew
  let ipCfg := initStackIpConfig mtu loopback
  let ipCtor : Whole.State → Prop := fun q =>
    q = IpLayerBuild.initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
      s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
      (some s.stack.ip.reasm.data_max.val) initialSix
  have ipSpec := ipNativeEmptyRoutesSixFitRel_admittedClockSpec_full_range (R := R) (MB := MB)
    ipCfg [] [] [] initialSix ipCtor (fun _ => ipNativeLowMtuPacketObligation)
  rw [StackHeadlineJoin.ipBackUp_eq_pairBack] at ipSpec
  obtain ⟨bundle, _, _, _, seed⟩ :=
    admitted_joined_seed_of_new tcpLaws ifaceNew startTcp installed onDevice sockNew
      linkPack linkEq linkAdvance ipSpec ipStart ipNativeEmptyRoutesSixFitBoundaryWitness
      (by
        intro _ _ _ _ _ _ _ _ rel handed endpoint
        exact IpNativeEmptyRoutesSixFitRel.v6_transport_from_below rel handed endpoint)
      udpPack'
  have lawsNoSync : EmptySixFitBatchLaws R MB tcp udp s.cx.device_ip_mtu false linkPack.Rel₁
      (IpNativeEmptyRoutesSixFitRel ipCfg [] [] [] initialSix ipCtor)
      (TcpLayerTopJoin.OpenResolutionRelWithSettle TcpMem tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      udpPack'.Rel₄ (fun _ => False) :=
    { event := fun active => IpEvolvedEv.normal (.setAcquiring4 active)
      ipAcquire := ipNativeEmptyRoutesSixFitRel_acquireStep ipCfg [] [] [] initialSix ipCtor
      ipConfigureEmptySixFit := ipNativeEmptyRoutesSixFitRel_configure_empty_six_fit
      linkLaws := by rw [linkRel]; exact configuredLinkStagedClockLaws R MB linkCfg _ _
      udpSyncBatch := fun _ _ ⟨_, hFalse⟩ _ _ => False.elim hFalse
      fixedTcp := by
        intro _ _ _ _ related; obtain ⟨_, _, top, _, _, _, _⟩ := related
        exact top.clock_inv.device_mtu_eq
      tcpSync := by simp }
  have media {link log history} (related : linkPack.Rel₁ link log history) :=
    configuredLinkRelForMedium_media (linkRel ▸ related)
  have hCfgMtu : ipCfg.mtu = mtu := rfl
  obtain ⟨controlOut, final, devEq, obs, tr, hCtx, hTable, rows, reach, live, hist⟩ :=
    admitted_mixed_lifecycle_then_poll_exact_tx (bundle := bundle)
      tcpLaws.rows udpLaws tcpEntriesLaw (TcpLayerTopInv.bufLaw tcpLaws) tcpBufInj
      (fun rel hRow => open_resolution_rows_ringWf_mixed rel hRow) exactTx
      ifaceNew startTcp installed onDevice startUdp sockNew lawsNoSync
      entries udpAddresses udpFacts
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
        obtain ⟨_, linkDevice, linkNd⟩ := BareIpConfigRel.configured_link_mtus linkMtu related
        have cfgMtu := (IpNativeEmptyRoutesSixFitRel.egressMtu ipStart).device.symm.trans initMtu.device
        have same := (IpNativeEmptyRoutesSixFitRel.egressMtu ipLive).device.trans cfgMtu
        rw [linkDevice, linkNd, same]; exact ⟨ifaceMtu, ifaceMtu⟩)
      (fun ethernet related => (media related).2 ethernet) seed prefixSeq finalSyncAdm returned
  have hHist := hist
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hIpRel, _⟩ := hist
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, _, udpCount, udpPack',
    linkMtu, linkForm, linkRel, rfl, rfl, bundle, controlOut, final, devEq,
    ⟨obs, tr⟩, hCtx, hTable, hIpRel.empty, hIpRel.sixFit,
    rows, reach, live, hHist⟩

/-! ### Exact zero-UDP-count recovery (`AdmittedClosedEmptySixFitOutcome`) -/

/-- Any mixed lifecycle run ending with `out.sockets.udp.count = 0#usize`
recovers `AdmittedClosedEmptySixFitOutcome` verbatim (native-TX driver). -/
theorem closed_full_range_mixed_zero_udp_recovers_empty_six_fit_native_tx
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
    (prefixSeq : PublicMixedLifecycleSequence driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (finalSyncAdm : MixedPollSyncAdmission driver tcp udp mid timestamp)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple))
    (hZero : out.sockets.udp.count = 0#usize) :
    AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver tcp udp mid out timestamp answer ∧
        GrantPollStepTrace driver tcp udp mid out timestamp) :=
  (closed_full_range_mixed_lifecycle_then_poll_native_tx tcpLaws tcpEntriesLaw tcpBufInj
    udpLaws entries udpAddresses ifaceNew startTcp installed onDevice startUdp sockNew
    prefixSeq finalSyncAdm returned).toEmptySixFitOutcome (fun _ => hZero)

/-- Any mixed lifecycle run ending with `out.sockets.udp.count = 0#usize`
recovers `AdmittedClosedEmptySixFitOutcome` verbatim (exact-TX driver). -/
theorem closed_full_range_mixed_zero_udp_recovers_empty_six_fit_exact_tx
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
    (prefixSeq : PublicMixedLifecycleSequence driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (finalSyncAdm : MixedPollSyncAdmission driver tcp udp mid timestamp)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple))
    (hZero : out.sockets.udp.count = 0#usize) :
    AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollStepObservation driver tcp udp mid out timestamp answer ∧
        PollStepTrace driver tcp udp mid out timestamp) :=
  (closed_full_range_mixed_lifecycle_then_poll_exact_tx tcpLaws tcpEntriesLaw tcpBufInj
    udpLaws entries udpAddresses exactTx ifaceNew startTcp installed onDevice startUdp sockNew
    prefixSeq finalSyncAdm returned).toEmptySixFitOutcome (fun _ => hZero)

end ClosedMixedLifecycleCore

/-! ### Standard storage specializations (`&mut [T]` and `Vec<T>` × 3 driver contracts) -/

section ClosedMixedLifecycleStandardStorage

variable {R MB : Usize} {D : Type} {driver : device.Device D}

/-- Borrowed `&mut [T]` full-range (`68..65535`) closed mixed TCP + UDP
lifecycle headline for any native-TX driver, with zero storage-law or protocol
premises. -/
theorem closed_full_range_mixed_lifecycle_borrowed_native_tx
    (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {mid out : AppBorrowState R MB D}
    {answer : iface.PollResult}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (prefixSeq : PublicMixedLifecycleSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (finalSyncAdm : MixedPollSyncAdmission driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      mid timestamp)
    (returned : iface.InterfaceOf.poll driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      mid.ifaceState timestamp mid.dev mid.sockets = ok (answer, out.toTuple)) :
    AdmittedClosedMixedOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun sk => UdpSocketTableInv (borrowUdpSocketsMemory boot) sk.udp)
      (PublicGrantPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        mid out timestamp answer ∧
        GrantPollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          mid out timestamp) :=
  closed_full_range_mixed_lifecycle_then_poll_native_tx borrowTcpStorageLaws
    borrowTcpEntriesLawful borrowBufferAsRefInjective (borrowUdpStorageLaws boot)
    (borrowUdpEntriesLawful boot) (borrowUdpSocketsMemory_addressesLawful boot)
    ifaceNew startTcp installed onDevice startUdp sockNew prefixSeq finalSyncAdm returned

/-- Borrowed `&mut [T]` full-range (`68..65535`) closed mixed TCP + UDP
lifecycle headline for `LoopbackStorageSpec`. -/
theorem closed_full_range_mixed_lifecycle_borrowed_loopback
    (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {mid out : AppBorrowState R MB D}
    {answer : iface.PollResult}
    (loopback : LoopbackStorageSpec driver)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (prefixSeq : PublicMixedLifecycleSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (finalSyncAdm : MixedPollSyncAdmission driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      mid timestamp)
    (returned : iface.InterfaceOf.poll driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      mid.ifaceState timestamp mid.dev mid.sockets = ok (answer, out.toTuple)) :
    AdmittedClosedMixedOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun sk => UdpSocketTableInv (borrowUdpSocketsMemory boot) sk.udp)
      (PublicPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        mid out timestamp answer ∧
        PollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          mid out timestamp) :=
  closed_full_range_mixed_lifecycle_then_poll_exact_tx borrowTcpStorageLaws
    borrowTcpEntriesLawful borrowBufferAsRefInjective (borrowUdpStorageLaws boot)
    (borrowUdpEntriesLawful boot) (borrowUdpSocketsMemory_addressesLawful boot)
    (exactTxGrant_of_loopback loopback)
    ifaceNew startTcp installed onDevice startUdp sockNew prefixSeq finalSyncAdm returned

/-- Borrowed `&mut [T]` full-range (`68..65535`) closed mixed TCP + UDP
lifecycle headline for `FixedLoopbackStorageSpec`. -/
theorem closed_full_range_mixed_lifecycle_borrowed_fixed_loopback
    (boot : fictionet_layer_udp.Bootstrap) {slotMtu : Usize}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {mid out : AppBorrowState R MB D}
    {answer : iface.PollResult}
    (fixedLoopback : FixedLoopbackStorageSpec driver slotMtu)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (prefixSeq : PublicMixedLifecycleSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (finalSyncAdm : MixedPollSyncAdmission driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      mid timestamp)
    (returned : iface.InterfaceOf.poll driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      mid.ifaceState timestamp mid.dev mid.sockets = ok (answer, out.toTuple)) :
    AdmittedClosedMixedOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun sk => UdpSocketTableInv (borrowUdpSocketsMemory boot) sk.udp)
      (PublicPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        mid out timestamp answer ∧
        PollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          mid out timestamp) :=
  closed_full_range_mixed_lifecycle_then_poll_exact_tx borrowTcpStorageLaws
    borrowTcpEntriesLawful borrowBufferAsRefInjective (borrowUdpStorageLaws boot)
    (borrowUdpEntriesLawful boot) (borrowUdpSocketsMemory_addressesLawful boot)
    (exactTxGrant_of_fixedLoopback fixedLoopback)
    ifaceNew startTcp installed onDevice startUdp sockNew prefixSeq finalSyncAdm returned

/-- Owned `Vec<T>` full-range (`68..65535`) closed mixed TCP + UDP lifecycle
headline for any native-TX driver, with zero storage-law or protocol premises. -/
theorem closed_full_range_mixed_lifecycle_vec_native_tx
    (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {mid out : AppVecState R MB D}
    {answer : iface.PollResult}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (prefixSeq : PublicMixedLifecycleSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (finalSyncAdm : MixedPollSyncAdmission driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      mid timestamp)
    (returned : iface.InterfaceOf.poll driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      mid.ifaceState timestamp mid.dev mid.sockets = ok (answer, out.toTuple)) :
    AdmittedClosedMixedOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun sk => UdpSocketTableInv (vecUdpSocketsMemory boot) sk.udp)
      (PublicGrantPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        mid out timestamp answer ∧
        GrantPollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          mid out timestamp) :=
  closed_full_range_mixed_lifecycle_then_poll_native_tx vecTcpStorageLaws
    vecTcpEntriesLawful vecBufferAsRefInjective (vecUdpStorageLaws boot)
    (vecUdpEntriesLawful boot) (vecUdpSocketsMemory_addressesLawful boot)
    ifaceNew startTcp installed onDevice startUdp sockNew prefixSeq finalSyncAdm returned

/-- Owned `Vec<T>` full-range (`68..65535`) closed mixed TCP + UDP lifecycle
headline for `LoopbackStorageSpec`. -/
theorem closed_full_range_mixed_lifecycle_vec_loopback
    (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {mid out : AppVecState R MB D}
    {answer : iface.PollResult}
    (loopback : LoopbackStorageSpec driver)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (prefixSeq : PublicMixedLifecycleSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (finalSyncAdm : MixedPollSyncAdmission driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      mid timestamp)
    (returned : iface.InterfaceOf.poll driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      mid.ifaceState timestamp mid.dev mid.sockets = ok (answer, out.toTuple)) :
    AdmittedClosedMixedOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun sk => UdpSocketTableInv (vecUdpSocketsMemory boot) sk.udp)
      (PublicPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        mid out timestamp answer ∧
        PollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          mid out timestamp) :=
  closed_full_range_mixed_lifecycle_then_poll_exact_tx vecTcpStorageLaws
    vecTcpEntriesLawful vecBufferAsRefInjective (vecUdpStorageLaws boot)
    (vecUdpEntriesLawful boot) (vecUdpSocketsMemory_addressesLawful boot)
    (exactTxGrant_of_loopback loopback)
    ifaceNew startTcp installed onDevice startUdp sockNew prefixSeq finalSyncAdm returned

/-- Owned `Vec<T>` full-range (`68..65535`) closed mixed TCP + UDP lifecycle
headline for `FixedLoopbackStorageSpec`. -/
theorem closed_full_range_mixed_lifecycle_vec_fixed_loopback
    (boot : fictionet_layer_udp.Bootstrap) {slotMtu : Usize}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {mid out : AppVecState R MB D}
    {answer : iface.PollResult}
    (fixedLoopback : FixedLoopbackStorageSpec driver slotMtu)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (prefixSeq : PublicMixedLifecycleSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (finalSyncAdm : MixedPollSyncAdmission driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      mid timestamp)
    (returned : iface.InterfaceOf.poll driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      mid.ifaceState timestamp mid.dev mid.sockets = ok (answer, out.toTuple)) :
    AdmittedClosedMixedOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun sk => UdpSocketTableInv (vecUdpSocketsMemory boot) sk.udp)
      (PublicPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        mid out timestamp answer ∧
        PollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          mid out timestamp) :=
  closed_full_range_mixed_lifecycle_then_poll_exact_tx vecTcpStorageLaws
    vecTcpEntriesLawful vecBufferAsRefInjective (vecUdpStorageLaws boot)
    (vecUdpEntriesLawful boot) (vecUdpSocketsMemory_addressesLawful boot)
    (exactTxGrant_of_fixedLoopback fixedLoopback)
    ifaceNew startTcp installed onDevice startUdp sockNew prefixSeq finalSyncAdm returned

end ClosedMixedLifecycleStandardStorage

#print axioms closed_full_range_mixed_lifecycle_then_poll_native_tx
#print axioms closed_full_range_mixed_lifecycle_then_poll_exact_tx
#print axioms closed_full_range_mixed_zero_udp_recovers_empty_six_fit_native_tx
#print axioms closed_full_range_mixed_zero_udp_recovers_empty_six_fit_exact_tx
#print axioms closed_full_range_mixed_lifecycle_borrowed_native_tx
#print axioms closed_full_range_mixed_lifecycle_borrowed_loopback
#print axioms closed_full_range_mixed_lifecycle_borrowed_fixed_loopback
#print axioms closed_full_range_mixed_lifecycle_vec_native_tx
#print axioms closed_full_range_mixed_lifecycle_vec_loopback
#print axioms closed_full_range_mixed_lifecycle_vec_fixed_loopback

end StackGlue.Poll
