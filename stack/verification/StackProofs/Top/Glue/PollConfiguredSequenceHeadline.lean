import StackProofs.Top.Glue.PollConfiguredNetworkHistory

/-! Configured multi-poll sequence headlines from `InterfaceOf::new` and
`SocketSet::new`, specializing `poll_sequence_addressed_config_of_new_with_live`
at the concrete configured network liveness supplied by
`configured_bounded_network_live_of_iface_new` and
`configured_network_live_of_iface_new` on `joinedView s ss initControl`.

Each headline derives both `LayerStatesLive` and the four-layer composed RFC
conclusion (`Machines.Calls.Joined` and `JoinedPairRecorded`) directly from
`layerStatesLive_of_reach_configured_transport` and the exact configured-API
step laws, with no caller-supplied quiet-lower property and no arbitrary
headline hypothesis. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open Machines Machines.Calls Machines.Storage
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackHeadlineJoin (ipUpRouted)

set_option autoImplicit false

namespace StackGlue.Poll

section ConfiguredSequenceHeadline

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer}
variable {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
variable {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
  List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

/-- Extract `LayerStatesLive` and the full four-layer composed RFC conclusion
(`Joined` for Link/IP and `JoinedPairRecorded` for IP with the TCP/UDP pair)
from any `openPollAddressedConfigApi` reach using `layerStatesLive_of_reach_configured_transport`
and the exact five configured-API step laws. -/
theorem configured_composed_rfc_of_reach
    {deviceMtu : U32} {initial final : Joined R MB TM UM B G C O U P Rows Addr}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {event : Bool → E₂}
    (acquire : IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        fictionet_layer_ip.Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip
          (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      event RfcFormIpReading.IpCall.acquiring Rel₂)
    (tcpSync : TcpSyncStep tcp.fictionet_layer_tcpmemoryMemoryInst
      (fun state history => ∃ log, Rel₃ state log history))
    (udpSync : UdpSyncStep udp.fictionet_layer_udpmemoryMemoryInst
      (fun state history => ∃ log, Rel₄ state log history))
    {callOf : IpRoutesCall → Option RfcFormIpReading.IpCall}
    (linkStep : LinkRoutesStep applyLinkRoutesCall Rel₁)
    (ipStep : IpRoutesStep applyIpRoutesCall callOf Rel₂)
    (internalCall : ∀ ic q, callOf ic = some q → ipLessonCall q = true)
    (run : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial final) :
    LayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧
        Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧
        Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  have live := layerStatesLive_of_reach_configured_transport
    (bundle := bundle) acquire tcpSync udpSync linkStep ipStep internalCall run
  exact ⟨live, live.unpacked⟩

/-- The reached TCP MTU, together with the interface context, justifies the
native sync transition through the restricted configured API. -/
theorem configured_sync_admission_of_reached_tcp_mtu
    {deviceMtu : U32} {initial : Joined R MB TM UM B G C O U P Rows Addr}
    (tcpMtu : ∀ {joined},
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false) initial joined →
      joined.upper.first.device_mtu = deviceMtu) :
    ConfiguredSyncAdmission tcp udp deviceMtu false initial := by
  intro s ss control joined context reached related
  have joinedMtu : joined.upper.first.device_mtu = ss.tcp.host.device_mtu :=
    congrArg (fun layers : Joined R MB TM UM B G C O U P Rows Addr =>
      layers.upper.first.device_mtu) related.2
  exact .inr ((context rfl).trans ((tcpMtu reached).symm.trans joinedMtu))

/-- A reached fixed-MTU TCP relation supplies the native socket sync match.
The row projection permits different TCP tables and keeps their host MTU equal. -/
theorem configured_sync_admission_of_tcp_live
    {deviceMtu : U32} {initial : Joined R MB TM UM B G C O U P Rows Addr}
    {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
    {config : fictionet_layer_tcp.memory.Config}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    (tcpLive : ∀ {joined},
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false) initial joined →
      ∃ log history, TcpLayerTopJoin.OpenResolutionRelWithSettle
        tcp.fictionet_layer_tcpmemoryMemoryInst laws config key cookieKey deviceMtu
        joined.upper.first log history) :
    ConfiguredSyncAdmission tcp udp deviceMtu false initial := by
  refine configured_sync_admission_of_reached_tcp_mtu fun reached => ?_
  obtain ⟨_, _, _, _, topInv, _, _, _, _⟩ := tcpLive reached
  exact topInv.clock_inv.device_mtu_eq

/-- Replay every native poll from the constructor's joined history, including
an initial silent advance recorded in the seed. For fixed MTU, agreement
with the constructor's context supplies each native prefix sync. -/
theorem poll_sequence_bounded_configured_network_with_sync_admission_of_new
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {allowTcp : Bool}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {calls : List (time.Instant × iface.PollResult)}
    {bundleInitial : Joined R MB TM UM B G C O U P Rows Addr}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun req n => n = req.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {event : Bool → E₂}
    (tcpRows : RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (udpRows : RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new tcp.fictionet_layer_tcpmemoryMemoryInst
      tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₁ deviceMtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new udp.fictionet_layer_udpmemoryMemoryInst
      udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (acquire : IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        fictionet_layer_ip.Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip
          (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      event RfcFormIpReading.IpCall.acquiring Rel₂)
    (startMtu : allowTcp = false → s.cx.device_ip_mtu = deviceMtu)
    (fixedTcp : allowTcp = false → ∀ {state log history}, Rel₃ state log history → state.device_mtu = deviceMtu)
    (udpSync : UdpSyncStep udp.fictionet_layer_udpmemoryMemoryInst
      (fun state history => ∃ log, Rel₄ state log history))
    {callOf : IpRoutesCall → Option RfcFormIpReading.IpCall}
    (linkStep : LinkRoutesStep applyLinkRoutesCall Rel₁)
    (ipStep : IpRoutesStep applyIpRoutesCall callOf Rel₂)
    (internalCall : ∀ ic q, callOf ic = some q → ipLessonCall q = true)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (hooks : ∀ {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {timestamp : time.Instant}
      {input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr}
      {control : Control} {joined : Joined R MB TM UM B G C O U P Rows Addr},
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
        (ConfiguredPollLive udp deviceMtu allowTcp
          (NetworkReadyHistory Rel₁ Rel₂ (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS)))
        (joinedView s ss initControl) start.ifaceState start.sockets control joined →
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      TcpActiveNetworkHooks driver input.now tcp udp input.isIp bundle
        (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS) ∧
      UdpActiveNetworkHooks driver input.now bundle input.isIp
        (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS))
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out)
    (tcpSync : allowTcp = true → TcpSyncStep tcp.fictionet_layer_tcpmemoryMemoryInst
      (fun state history => ∃ log, Rel₃ state log history) := by simp)
    (seed : OuterChainInv bundle (joinedView s ss initControl) := by exact (layerStatesLive_start (bundle := bundle)).outerInv) :
    ∃ control final,
      dev' = dev ∧
      PollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
        (ConfiguredPollLive udp deviceMtu allowTcp
          (NetworkReadyHistory Rel₁ Rel₂ (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS)))
        (joinedView s ss initControl) out.ifaceState out.sockets control final ∧
      LayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧
        Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧
        Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  have extract : ∀ {joined : Joined R MB TM UM B G C O U P Rows Addr},
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) (joinedView s ss initControl) joined →
      LayerStatesLive bundle joined :=
    fun run => layerStatesLive_of_reach_configured_transport_with_sync_admission
      acquire tcpSync udpSync linkStep ipStep internalCall run seed
  have admitSync : ConfiguredSyncAdmission tcp udp deviceMtu allowTcp (joinedView s ss initControl) := by
    cases allowTcp
    · refine configured_sync_admission_of_reached_tcp_mtu fun reached => ?_
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rel, _⟩ := (extract reached).unpacked
      exact fixedTcp rfl rel
    · exact fun {_ _ _ _} _ _ _ => .inl rfl
  have receipts :=
    PollStepReceiptsOf.of_bounded_configured_scheduled_network tcpRows udpRows entries extract hooks admitSync
  obtain ⟨control, final, devEq, traces, state, live⟩ :=
    poll_sequence_addressed_config_of_new_with_live tcpRows udpRows ifaceNew startTcp installed
      onDevice startUdp sockNew
      (fun ready => WithPollContext.intro_parts
        ⟨ready, configured_bounded_network_live_of_iface_new (bundle := bundle) ifaceNew
          (layerStatesLive_of_outerChainInv seed)⟩ startMtu)
      receipts (fun _ run => extract run) seq
  exact ⟨control, final, devEq, traces, state, live, live.unpacked⟩

/-- Replay the native poll sequence from the successful constructors using
the configured scheduler and the same layer laws for every prefix and the
final composed RFC result. -/
theorem poll_sequence_bounded_configured_network_headline_of_new
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {calls : List (time.Instant × iface.PollResult)}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun req n => n = req.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ (joinedView s ss initControl)}
    {event : Bool → E₂}
    (tcpRows : RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (udpRows : RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new tcp.fictionet_layer_tcpmemoryMemoryInst
      tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₁ deviceMtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new udp.fictionet_layer_udpmemoryMemoryInst
      udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (acquire : IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        fictionet_layer_ip.Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip
          (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      event RfcFormIpReading.IpCall.acquiring Rel₂)
    (tcpSync : TcpSyncStep tcp.fictionet_layer_tcpmemoryMemoryInst
      (fun state history => ∃ log, Rel₃ state log history))
    (udpSync : UdpSyncStep udp.fictionet_layer_udpmemoryMemoryInst
      (fun state history => ∃ log, Rel₄ state log history))
    {callOf : IpRoutesCall → Option RfcFormIpReading.IpCall}
    (linkStep : LinkRoutesStep applyLinkRoutesCall Rel₁)
    (ipStep : IpRoutesStep applyIpRoutesCall callOf Rel₂)
    (internalCall : ∀ ic q, callOf ic = some q → ipLessonCall q = true)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (hooks : ∀ {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {timestamp : time.Instant}
      {input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr}
      {control : Control} {joined : Joined R MB TM UM B G C O U P Rows Addr},
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu)
        (fun s sockets _ joined => PrefixUdp.socketReady udp sockets ∧
          NetworkReadyHistory Rel₁ Rel₂ (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS)
            s.stack joined.lower) (joinedView s ss initControl) start.ifaceState start.sockets control joined →
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      TcpActiveNetworkHooks driver input.now tcp udp input.isIp bundle
        (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS) ∧
      UdpActiveNetworkHooks driver input.now bundle input.isIp
        (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS))
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    ∃ control final,
      dev' = dev ∧
      PollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu)
        (fun s sockets _ joined => PrefixUdp.socketReady udp sockets ∧
          NetworkReadyHistory Rel₁ Rel₂
            (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS)
            s.stack joined.lower)
        (joinedView s ss initControl) out.ifaceState out.sockets control final ∧
      LayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧
        Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧
        Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H :=
  poll_sequence_bounded_configured_network_with_sync_admission_of_new
    tcpRows udpRows ifaceNew startTcp installed onDevice startUdp sockNew acquire
    (by simp) (by simp) udpSync linkStep ipStep internalCall entries hooks seq (fun _ => tcpSync)

/-- Specialize `poll_sequence_addressed_config_of_new_with_live` at the
configured network invariant `PrefixUdp.socketReady ∧ ConfiguredNetworkLive`
(matching `PollStepReceiptsOf.of_configured_prefix_with_network`), initialized
by `configured_network_live_of_iface_new` on `joinedView s ss initControl`. -/
theorem poll_sequence_configured_network_headline_of_new
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {calls : List (time.Instant × iface.PollResult)}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ (joinedView s ss initControl)}
    {event : Bool → E₂}
    (tcpRows : RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (udpRows : RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new tcp.fictionet_layer_tcpmemoryMemoryInst
      tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₁ deviceMtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new udp.fictionet_layer_udpmemoryMemoryInst
      udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (acquire : IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        fictionet_layer_ip.Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip
          (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      event RfcFormIpReading.IpCall.acquiring Rel₂)
    (tcpSync : TcpSyncStep tcp.fictionet_layer_tcpmemoryMemoryInst
      (fun state history => ∃ log, Rel₃ state log history))
    (udpSync : UdpSyncStep udp.fictionet_layer_udpmemoryMemoryInst
      (fun state history => ∃ log, Rel₄ state log history))
    {callOf : IpRoutesCall → Option RfcFormIpReading.IpCall}
    (linkStep : LinkRoutesStep applyLinkRoutesCall Rel₁)
    (ipStep : IpRoutesStep applyIpRoutesCall callOf Rel₂)
    (internalCall : ∀ ic q, callOf ic = some q → ipLessonCall q = true)
    (receipts : PollStepReceiptsOf driver tcp udp (openPollAddressedConfigApi tcp udp deviceMtu)
      (joinedView s ss initControl)
      (fun s sockets _ joined => PrefixUdp.socketReady udp sockets ∧
        ConfiguredNetworkLive Rel₁ Rel₂ s.stack joined.lower))
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    ∃ control final,
      dev' = dev ∧
      PollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu)
        (fun s sockets _ joined => PrefixUdp.socketReady udp sockets ∧
          ConfiguredNetworkLive Rel₁ Rel₂ s.stack joined.lower)
        (joinedView s ss initControl) out.ifaceState out.sockets control final ∧
      LayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧
        Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧
        Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  obtain ⟨control, final, devEq, traces, state, live, rfc⟩ :=
    poll_sequence_addressed_config_of_new_with_live tcpRows udpRows ifaceNew startTcp installed
      onDevice startUdp sockNew
      (fun ready => ⟨ready, configured_network_live_of_iface_new (bundle := bundle) ifaceNew⟩)
      receipts
      (fun _ run => configured_composed_rfc_of_reach (bundle := bundle)
        acquire tcpSync udpSync linkStep ipStep internalCall run)
      seq
  exact ⟨control, final, devEq, traces, state, live, rfc⟩

/-- Specialize `poll_sequence_addressed_config_of_new_with_live` directly at
`ConfiguredNetworkLive` (without the `PrefixUdp.socketReady` conjunct),
initialized by `configured_network_live_of_iface_new` on
`joinedView s ss initControl`. -/
theorem poll_sequence_configured_network_only_headline_of_new
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {calls : List (time.Instant × iface.PollResult)}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ (joinedView s ss initControl)}
    {event : Bool → E₂}
    (tcpRows : RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (udpRows : RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new tcp.fictionet_layer_tcpmemoryMemoryInst
      tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₁ deviceMtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new udp.fictionet_layer_udpmemoryMemoryInst
      udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (acquire : IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        fictionet_layer_ip.Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip
          (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      event RfcFormIpReading.IpCall.acquiring Rel₂)
    (tcpSync : TcpSyncStep tcp.fictionet_layer_tcpmemoryMemoryInst
      (fun state history => ∃ log, Rel₃ state log history))
    (udpSync : UdpSyncStep udp.fictionet_layer_udpmemoryMemoryInst
      (fun state history => ∃ log, Rel₄ state log history))
    {callOf : IpRoutesCall → Option RfcFormIpReading.IpCall}
    (linkStep : LinkRoutesStep applyLinkRoutesCall Rel₁)
    (ipStep : IpRoutesStep applyIpRoutesCall callOf Rel₂)
    (internalCall : ∀ ic q, callOf ic = some q → ipLessonCall q = true)
    (receipts : PollStepReceiptsOf driver tcp udp (openPollAddressedConfigApi tcp udp deviceMtu)
      (joinedView s ss initControl)
      (fun s _ _ joined => ConfiguredNetworkLive Rel₁ Rel₂ s.stack joined.lower))
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    ∃ control final,
      dev' = dev ∧
      PollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu)
        (fun s _ _ joined => ConfiguredNetworkLive Rel₁ Rel₂ s.stack joined.lower)
        (joinedView s ss initControl) out.ifaceState out.sockets control final ∧
      LayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧
        Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧
        Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  obtain ⟨control, final, devEq, traces, state, live, rfc⟩ :=
    poll_sequence_addressed_config_of_new_with_live tcpRows udpRows ifaceNew startTcp installed
      onDevice startUdp sockNew
      (fun _ => configured_network_live_of_iface_new (bundle := bundle) ifaceNew)
      receipts
      (fun _ run => configured_composed_rfc_of_reach (bundle := bundle)
        acquire tcpSync udpSync linkStep ipStep internalCall run)
      seq
  exact ⟨control, final, devEq, traces, state, live, rfc⟩

end ConfiguredSequenceHeadline

#print axioms configured_composed_rfc_of_reach
#print axioms configured_sync_admission_of_tcp_live
#print axioms poll_sequence_bounded_configured_network_with_sync_admission_of_new
#print axioms poll_sequence_bounded_configured_network_headline_of_new
#print axioms poll_sequence_configured_network_headline_of_new
#print axioms poll_sequence_configured_network_only_headline_of_new

end StackGlue.Poll
