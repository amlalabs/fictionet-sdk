import StackProofs.Top.Glue.PollConfiguredNativeHooks

/-! Scheduled transport hooks on the evolving IPv6-capable Ethernet link. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines Machines.Calls Machines.Storage
open LinkLayerForm

open LinkReceiveLimit (Unlimited)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {B₂ U₂ W₂ D₂ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ Q₄ A₄ : Type}
variable {deviceMtu : U32}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {rd₂ : PollIpReading B₂ U₂ W₂ D₂}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {a₃ : Api (fictionet_layer_tcp.Tcp TM B G C O) TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer}
variable {r₃ : Rfc TcpLayerTopJoin.TcpSettleEv B₃ U₃ W₃ D₃}
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer}
variable {tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
variable {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
variable {cookieKey : Option TcpCookieKey}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {a₄ : Api (fictionet_layer_udp.Udp UM U P Rows Addr) Q₄ A₄}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
variable {initial : Joined R MB TM UM B G C O U P Rows Addr}

/-- Both Ethernet modes can build the scheduled transport hooks from the
reached outer chain and the Link medium and coherence facts. -/
theorem configured_ethernet_active_network_hooks_of_outerChainInv
    {E₁ B₁ U₁ W₁ D₁ E₂ : Type}
    {linkRfc : Rfc E₁ B₁ U₁ W₁ D₁} {linkReading : PollLinkReading B₁ U₁ W₁ D₁}
    {linkRel : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
    {ipRfc : Rfc E₂ B₂ U₂ W₂ D₂}
    {ipRel : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
    {bundleInitial : Joined R MB TM UM B G C O U P Rows Addr}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      linkRfc linkReading (_root_.Link.Calls.linkMaxFrameFor deviceMtu) bk₁ linkRel sz₁ sz₁d
      ipRfc rd₂ RfcFormIpReading.ipMaxPacketLen bk₂ ipRel
      (fun request n => n = request.payload.val) al₂ ev₂
      r₃ rd₃ TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
        tcpLaws tcpCfg tcpKey cookieKey deviceMtu)
      al₃ ev₃ r₄ rd₄ Udp.maxLength Rel₄ al₄ ev₄ bundleInitial}
    {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {control : Control} {joined : Joined R MB TM UM B G C O U P Rows Addr}
    {timestamp : time.Instant} {input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr}
    (ethernet : ∀ {link log history}, linkRel link log history →
      link.medium = .Ethernet ∧ LinkLayerArp.LinkCoherent link)
    (tcpRows : RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (exactTx : ExactTxGrant driver input.now)
    (related : RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      start.ifaceState start.sockets control joined)
    (outer : OuterChainInv bundle joined)
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    TcpActiveNetworkHooks driver input.now tcp udp input.isIp bundle
      (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS) ∧
    UdpActiveNetworkHooks driver input.now bundle input.isIp
      (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, linkLive, _⟩ := (layerStatesLive_of_outerChainInv outer).unpacked
  have startMedium : start.ifaceState.stack.link.medium = .Ethernet := by
    rw [← show joined.lower.lower.medium = start.ifaceState.stack.link.medium
      from congrArg (fun layers : Joined R MB TM UM B G C O U P Rows Addr =>
        layers.lower.lower.medium) related.2]
    exact (ethernet linkLive).1
  have inputEthernet : input.isIp = false := by
    rw [(pollBeforeEgress_medium_and_isIp run).2.1, startMedium]
    rfl
  have noBare : input.isIp = true → False := fun bare => Bool.false_ne_true (inputEthernet.symm.trans bare)
  have medium : ∀ {link log history}, linkRel link log history →
      link.medium = if input.isIp then .Ip else .Ethernet := by
    intro link log history related
    rw [inputEthernet]
    exact (ethernet related).1
  exact
    ⟨{ rowsLaw := tcpRows, exactTx
       tcpRowsRel := fun rows related => openResolutionRelWithSettle_of_rowsAgree rows related
       linkMedium := medium
       ipPayloadFits := fun bare => (noBare bare).elim
       coherent := fun _ relation => (ethernet relation).2
       bareIpFits := fun bare => (noBare bare).elim
       bareLinkClock := fun bare => (noBare bare).elim
       toLowerReady := fun ready => ready.1
       linkBound := configured_linkBound deviceMtu
       tcpMaxPayload := configured_tcpMaxPayload
       ipHeaderBound := configured_ipHeaderBound },
     { tcpRows, udpRows, exactTx
       linkMedium := medium
       ipPayloadFits := fun bare => (noBare bare).elim
       coherent := fun _ relation => (ethernet relation).2
       bareIpFits := fun bare => (noBare bare).elim
       bareLinkClock := fun bare => (noBare bare).elim
       toLowerReady := fun ready => ready.1
       frameBound := configured_udp_frameBound
       ipHeaderBound := configured_ipHeaderBound }⟩

/-- Use the local Ethernet hooks for the IPv6-capable reach-based receipt builder. -/
theorem configured_ethernet_active_network_hooks_of_live_prefix
    {Q A E₂ : Type} {api : Api (Joined R MB TM UM B G C O U P Rows Addr) Q A}
    {live : iface.InterfaceOf R MB → sockets.SocketSet TM UM TE B G C O UE U P Rows Addr →
      Control → Joined R MB TM UM B G C O U P Rows Addr → Prop}
    {linkCfg : _root_.Link.Calls.Config}
    {ipRfc : Rfc E₂ B₂ U₂ W₂ D₂}
    {ipRel : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
    {bundleInitial : Joined R MB TM UM B G C O U P Rows Addr}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      (linkConfigRfc linkCfg) _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
      bk₁ (Unlimited (LinkConfigRel linkCfg)) sz₁ sz₁d
      ipRfc rd₂ RfcFormIpReading.ipMaxPacketLen bk₂ ipRel
      (fun request n => n = request.payload.val) al₂ ev₂
      r₃ rd₃ TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
        tcpLaws tcpCfg tcpKey cookieKey deviceMtu)
      al₃ ev₃ r₄ rd₄ Udp.maxLength Rel₄ al₄ ev₄ bundleInitial}
    {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {control : Control} {joined : Joined R MB TM UM B G C O U P Rows Addr}
    {timestamp : time.Instant} {input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr}
    (extract : ∀ {final}, PollReach tcp udp api initial final → LayerStatesLive bundle final)
    (tcpRows : RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (exactTx : ExactTxGrant driver input.now)
    (state : PollLiveStateByRows tcp udp api live initial start.ifaceState start.sockets control joined)
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    TcpActiveNetworkHooks driver input.now tcp udp input.isIp bundle
      (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS) ∧
    UdpActiveNetworkHooks driver input.now bundle input.isIp
      (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS) := by
  refine configured_ethernet_active_network_hooks_of_outerChainInv
    ?_ tcpRows udpRows exactTx state.related (extract state.prior).outerInv run
  intro link log history relation
  obtain ⟨⟨_, body⟩, -⟩ := relation
  exact ⟨body.inv.medium, linkCoherent_of_linkConfigRel ⟨_, body⟩⟩

/-- Assemble the native IPv6-capable Ethernet receipts from the component
history extractor, store laws, device grant and socket sync admission. -/
def configured_ethernet_poll_step_receipts
    {E₂ : Type} {allowTcp : Bool}
    {linkCfg : _root_.Link.Calls.Config}
    {ipRfc : Rfc E₂ B₂ U₂ W₂ D₂}
    {ipRel : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
    {rd₄' : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
    {Rel₄' : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
      List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
    {bundleInitial : Joined R MB TM UM B G C O U P Rows Addr}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      (linkConfigRfc linkCfg) _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
      bk₁ (Unlimited (LinkConfigRel linkCfg)) sz₁ sz₁d
      ipRfc rd₂ RfcFormIpReading.ipMaxPacketLen bk₂ ipRel
      (fun request n => n = request.payload.val) al₂ ev₂
      r₃ rd₃ TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
        tcpLaws tcpCfg tcpKey cookieKey deviceMtu)
      al₃ ev₃ r₄ rd₄' Udp.maxLength Rel₄' al₄ ev₄ bundleInitial}
    (extract : ∀ {final}, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final →
      LayerStatesLive bundle final)
    (tcpRows : RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (exactTx : ∀ now, ExactTxGrant driver now)
    (admitSync : ConfiguredSyncAdmission tcp udp deviceMtu allowTcp initial) :
    PollStepReceiptsOf driver tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial
      (ConfiguredPollLive udp deviceMtu allowTcp
        (NetworkReadyHistory (Unlimited (LinkConfigRel linkCfg)) ipRel
          (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS))) :=
  PollStepReceiptsOf.of_bounded_configured_scheduled_network tcpRows udpRows entries extract
    (fun state run => configured_ethernet_active_network_hooks_of_live_prefix
      extract tcpRows udpRows (exactTx _) state run) admitSync

#print axioms configured_ethernet_active_network_hooks_of_outerChainInv
#print axioms configured_ethernet_active_network_hooks_of_live_prefix
#print axioms configured_ethernet_poll_step_receipts

end StackGlue.Poll
