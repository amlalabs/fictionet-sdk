import StackProofs.Top.Glue.PollConfiguredPublicHeadlineCore
import StackProofs.Lemmas.StackStorageSliceVec

/-! # Public configured poll headline assembly (single-call, sequence, and standard storage)

Specializes `PollConfiguredPublicHeadlineCore` to:
1. Single-call configured public poll headline from any reachable live state
   (`configured_public_poll_step_headline`, succeeding
   `public_poll_history_joined_open_api`),
2. Fixed-MTU multi-poll sequence headline from actual constructors
   (`configured_public_poll_sequence_headline`),
3. Direct single-call headline from actual constructors
   (`configured_public_poll_first_headline`), and
4. Borrowed (`&mut [T]`) and owned (`Vec<T>`) standard storage specializations
   eliminating all TCP and UDP row-store law premises.

Both single-call and sequence headlines preserve the actual returned
`iface.PollResult`, projected `RelatedByRows`, chronological RX-before-TX
traces, `PollReach`, `LayerStatesLive`, and the four-layer `Joined` +
`JoinedPairRecorded` histories. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open Machines Machines.Calls Machines.Storage
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackHeadlineJoin (ipUpRouted)
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ConfiguredPublicHeadlines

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

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "udpRowOps" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Single-call configured public poll headline from any reachable live state
(`PollLiveStateByRows`), succeeding `public_poll_history_joined_open_api`:
preserves the actual returned `iface.PollResult`, projected `RelatedByRows`,
chronological RX-before-TX trace, `PollReach`, `LayerStatesLive`, and the
four-layer `Joined` + `JoinedPairRecorded` histories. -/
theorem configured_public_poll_step_headline
    {s : iface.InterfaceOf R MB} {ss : Sockets} {bundleInitial joined : Layers}
    {start out : State} {control : Control}
    {timestamp : time.Instant} {answer : iface.PollResult}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful rowOps)
    (assembly : ConfiguredPublicPollAssembly driver tcp udp s ss bundleInitial bundle)
    (stateInv : PollLiveStateByRows tcp udp
      (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
      assembly.live (joinedView s ss initControl)
      start.ifaceState start.sockets control joined)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    ∃ controlOut final,
      PublicPollStepObservation driver tcp udp start out timestamp answer ∧
      PollStepTrace driver tcp udp start out timestamp ∧
      PollLiveStateByRows tcp udp
        (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        assembly.live (joinedView s ss initControl)
        out.ifaceState out.sockets controlOut final ∧
      RelatedByRows rowOps out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      LayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧
        Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧
        Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  obtain ⟨controlOut, final, hObs, hTrace, hStateOut, hLive⟩ :=
    public_poll_step_of_staged_receipts
      (udpApi := UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      (deviceMtu := s.cx.device_ip_mtu)
      tcpRows (fun ran => with_addressed_config_api ran false)
      assembly.receipts (fun st => assembly.liveToLayers st.startLive) stateInv returned
  exact ⟨controlOut, final, hObs, hTrace, hStateOut, hStateOut.related, hStateOut.prior, hLive,
    hLive.unpacked⟩

/-- Fixed-MTU configured multi-poll sequence public headline from actual
constructors (`InterfaceOf::new`, `Tcp::new` + `InstallsCookieKey` +
`Tcp::set_device_mtu`, `Udp::new`, `SocketSet::new`): preserves every actual
returned `iface.PollResult`, chronological RX/TX traces, projected
`RelatedByRows`, `PollReach`, `LayerStatesLive`, and the four-layer `Joined` +
`JoinedPairRecorded` histories. -/
theorem configured_public_poll_sequence_headline
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Sockets}
    {out : State} {calls : List (time.Instant × iface.PollResult)}
    {bundleInitial : Layers}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful rowOps) (udpRows : RowsLawful udpRowOps)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (assembly : ConfiguredPublicPollAssembly driver tcp udp s ss bundleInitial bundle)
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    ∃ controlOut final,
      dev' = dev ∧
      PublicPollSequenceObservations driver tcp udp ⟨s, dev', ss⟩ calls out ∧
      PollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out ∧
      PollLiveStateByRows tcp udp
        (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        assembly.live (joinedView s ss initControl)
        out.ifaceState out.sockets controlOut final ∧
      RelatedByRows rowOps out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      LayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧
        Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧
        Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  have hSock := initial_sockets_of_new tcpRows udpRows startTcp installed onDevice startUdp sockNew
  have hReady : PrefixUdp.socketReady udp ss := ⟨hSock.udpCount, hSock.udpNoNamed⟩
  obtain ⟨hDev, _, hInitState, _, _, _⟩ := pollLiveState_of_new
    (api := openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
    (live := assembly.live)
    tcpRows udpRows ifaceNew startTcp installed onDevice startUdp sockNew (assembly.initLive hReady)
  obtain ⟨controlOut, final, hObs, hTraces, hStateOut, hLive⟩ :=
    public_poll_sequence_of_staged_receipts
      (udpApi := UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      (deviceMtu := s.cx.device_ip_mtu)
      tcpRows (fun ran => with_addressed_config_api ran false)
      assembly.receipts (fun st => assembly.liveToLayers st.startLive) seq hInitState
  exact ⟨controlOut, final, hDev, hObs, hTraces, hStateOut, hStateOut.related, hStateOut.prior,
    hLive, hLive.unpacked⟩

/-- Direct single-call configured public poll headline from actual constructors
and a single returned `InterfaceOf::poll` call, preserving the actual returned
`answer : iface.PollResult`, chronological RX-before-TX trace, projected
`RelatedByRows`, `PollReach`, `LayerStatesLive`, and the four-layer `Joined` +
`JoinedPairRecorded` histories. -/
theorem configured_public_poll_first_headline
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now timestamp : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Sockets}
    {out : State} {answer : iface.PollResult}
    {bundleInitial : Layers}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful rowOps) (udpRows : RowsLawful udpRowOps)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (assembly : ConfiguredPublicPollAssembly driver tcp udp s ss bundleInitial bundle)
    (returned : iface.InterfaceOf.poll driver tcp udp s timestamp dev' ss = ok (answer, out.toTuple)) :
    ∃ controlOut final,
      dev' = dev ∧
      PublicPollStepObservation driver tcp udp ⟨s, dev', ss⟩ out timestamp answer ∧
      PollStepTrace driver tcp udp ⟨s, dev', ss⟩ out timestamp ∧
      PollLiveStateByRows tcp udp
        (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        assembly.live (joinedView s ss initControl)
        out.ifaceState out.sockets controlOut final ∧
      RelatedByRows rowOps out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      LayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧
        Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧
        Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  have hSock := initial_sockets_of_new tcpRows udpRows startTcp installed onDevice startUdp sockNew
  have hReady : PrefixUdp.socketReady udp ss := ⟨hSock.udpCount, hSock.udpNoNamed⟩
  obtain ⟨hDev, _, hInitState, _, _, _⟩ := pollLiveState_of_new
    (api := openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
    (live := assembly.live)
    tcpRows udpRows ifaceNew startTcp installed onDevice startUdp sockNew (assembly.initLive hReady)
  obtain ⟨controlOut, final, hObs, hTrace, hStateOut, hRel, hReach, hLive, hRfc⟩ :=
    configured_public_poll_step_headline (start := ⟨s, dev', ss⟩) tcpRows assembly hInitState returned
  exact ⟨controlOut, final, hDev, hObs, hTrace, hStateOut, hRel, hReach, hLive, hRfc⟩

end ConfiguredPublicHeadlines

/-! ## Standard borrowed (`&mut [T]`) and owned (`Vec<T>`) public storage adapters -/

section StandardStoragePublicHeadlines

variable {R MB : Usize} {D : Type} {driver : device.Device D}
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
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
variable {b₄ : Nat}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

private abbrev BorrowTcpArenas :=
  fictionet_layer_tcp.memory.Arenas Unit (Slice U8)
    (Slice fictionet_layer_tcp.assemble.Run)
    (Slice (fictionet_layer_tcp.conn.Conn (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)))
    (Slice fictionet_layer_tcp.Owed)

private abbrev BorrowTcpHost :=
  fictionet_layer_tcp.Tcp Unit (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)
    (Slice (fictionet_layer_tcp.conn.Conn (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)))
    (Slice fictionet_layer_tcp.Owed)

private abbrev BorrowUdpArenas :=
  fictionet_layer_udp.memory.Arenas Unit (Slice fictionet_layer_udp.Meta) (Slice U8)
    (Slice (fictionet_layer_udp.Socket (Slice fictionet_layer_udp.Meta) (Slice U8))) UdpAddresses

private abbrev BorrowUdpState :=
  fictionet_layer_udp.Udp Unit (Slice fictionet_layer_udp.Meta) (Slice U8)
    (Slice (fictionet_layer_udp.Socket (Slice fictionet_layer_udp.Meta) (Slice U8))) UdpAddresses

private abbrev BorrowSockets :=
  sockets.SocketSet Unit Unit (Slice sockets.TcpEntry) (Slice U8)
    (Slice fictionet_layer_tcp.assemble.Run)
    (Slice (fictionet_layer_tcp.conn.Conn (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)))
    (Slice fictionet_layer_tcp.Owed) (Slice sockets.UdpEntry)
    (Slice fictionet_layer_udp.Meta) (Slice U8)
    (Slice (fictionet_layer_udp.Socket (Slice fictionet_layer_udp.Meta) (Slice U8))) UdpAddresses

private abbrev BorrowLayers (R MB : Usize) :=
  Joined R MB Unit Unit (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)
    (Slice (fictionet_layer_tcp.conn.Conn (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)))
    (Slice fictionet_layer_tcp.Owed) (Slice fictionet_layer_udp.Meta) (Slice U8)
    (Slice (fictionet_layer_udp.Socket (Slice fictionet_layer_udp.Meta) (Slice U8))) UdpAddresses

private abbrev BorrowState (R MB : Usize) (D : Type) :=
  EgressState R MB D Unit Unit (Slice sockets.TcpEntry) (Slice sockets.UdpEntry) (Slice U8)
    (Slice fictionet_layer_tcp.assemble.Run)
    (Slice (fictionet_layer_tcp.conn.Conn (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)))
    (Slice fictionet_layer_tcp.Owed)
    (Slice fictionet_layer_udp.Meta) (Slice U8)
    (Slice (fictionet_layer_udp.Socket (Slice fictionet_layer_udp.Meta) (Slice U8))) UdpAddresses

private abbrev VecTcpArenas :=
  fictionet_layer_tcp.memory.Arenas Unit (alloc.vec.Vec U8)
    (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
    (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)))
    (alloc.vec.Vec fictionet_layer_tcp.Owed)

private abbrev VecTcpHost :=
  fictionet_layer_tcp.Tcp Unit (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
    (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)))
    (alloc.vec.Vec fictionet_layer_tcp.Owed)

private abbrev VecUdpArenas :=
  fictionet_layer_udp.memory.Arenas Unit (alloc.vec.Vec fictionet_layer_udp.Meta)
    (alloc.vec.Vec U8)
    (alloc.vec.Vec (fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta)
      (alloc.vec.Vec U8))) UdpAddresses

private abbrev VecUdpState :=
  fictionet_layer_udp.Udp Unit (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)
    (alloc.vec.Vec (fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta)
      (alloc.vec.Vec U8))) UdpAddresses

private abbrev VecSockets :=
  sockets.SocketSet Unit Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
    (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
    (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)))
    (alloc.vec.Vec fictionet_layer_tcp.Owed) (alloc.vec.Vec sockets.UdpEntry)
    (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)
    (alloc.vec.Vec (fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta)
      (alloc.vec.Vec U8))) UdpAddresses

private abbrev VecLayers (R MB : Usize) :=
  Joined R MB Unit Unit (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
    (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)))
    (alloc.vec.Vec fictionet_layer_tcp.Owed) (alloc.vec.Vec fictionet_layer_udp.Meta)
    (alloc.vec.Vec U8)
    (alloc.vec.Vec (fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta)
      (alloc.vec.Vec U8))) UdpAddresses

private abbrev VecState (R MB : Usize) (D : Type) :=
  EgressState R MB D Unit Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec sockets.UdpEntry)
    (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
    (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)))
    (alloc.vec.Vec fictionet_layer_tcp.Owed)
    (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)
    (alloc.vec.Vec (fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta)
      (alloc.vec.Vec U8))) UdpAddresses

/-- Borrowed `&mut [T]` multi-poll fixed-MTU public sequence headline (zero
storage-law premises). -/
theorem configured_public_poll_sequence_headline_borrowed (boot : fictionet_layer_udp.Bootstrap)
    {Rel₃ : BorrowTcpHost → List E₃ →
      List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) → Prop}
    {Rel₄ : BorrowUdpState → List E₄ →
      List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : BorrowTcpArenas} {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ tcpHost : BorrowTcpHost} {tcpEntries : Slice sockets.TcpEntry}
    {udpCfg : fictionet_layer_udp.memory.Config} {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : BorrowUdpArenas} {udpState : BorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : BorrowSockets}
    {out : BorrowState R MB D} {calls : List (time.Instant × iface.PollResult)}
    {bundleInitial : BorrowLayers R MB}
    {bundle : ParametricJoinedBundle R MB borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      (TcpLayerTopJoin.tcpHostApiWithSettleOn borrowTcpMemory s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull (borrowUdpMemory boot) (StackDriven.udpApi (borrowUdpMemory boot)))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (assembly : ConfiguredPublicPollAssembly driver borrowTcpSocketsMemory
      (borrowUdpSocketsMemory boot) s ss bundleInitial bundle)
    (seq : PollSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ calls out) :
    ∃ controlOut final,
      dev' = dev ∧
      PublicPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
      PollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
      PollLiveStateByRows borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        (openPollAddressedConfigApi borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          s.cx.device_ip_mtu false)
        assembly.live (joinedView s ss initControl)
        out.ifaceState out.sockets controlOut final ∧
      RelatedByRows borrowTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        out.ifaceState out.sockets controlOut final ∧
      PollReach borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        (openPollAddressedConfigApi borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      LayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧
        Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧
        Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H :=
  configured_public_poll_sequence_headline borrowTcpStorageLaws.rows (borrowUdpStorageLaws boot).rows
    ifaceNew startTcp installed onDevice startUdp sockNew assembly seq

/-- Owned `Vec<T>` multi-poll fixed-MTU public sequence headline (zero
storage-law premises). -/
theorem configured_public_poll_sequence_headline_vec (boot : fictionet_layer_udp.Bootstrap)
    {Rel₃ : VecTcpHost → List E₃ →
      List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) → Prop}
    {Rel₄ : VecUdpState → List E₄ →
      List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : VecTcpArenas} {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ tcpHost : VecTcpHost} {tcpEntries : alloc.vec.Vec sockets.TcpEntry}
    {udpCfg : fictionet_layer_udp.memory.Config} {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : VecUdpArenas} {udpState : VecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : VecSockets}
    {out : VecState R MB D} {calls : List (time.Instant × iface.PollResult)}
    {bundleInitial : VecLayers R MB}
    {bundle : ParametricJoinedBundle R MB vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      (TcpLayerTopJoin.tcpHostApiWithSettleOn vecTcpMemory s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull (vecUdpMemory boot) (StackDriven.udpApi (vecUdpMemory boot)))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (assembly : ConfiguredPublicPollAssembly driver vecTcpSocketsMemory
      (vecUdpSocketsMemory boot) s ss bundleInitial bundle)
    (seq : PollSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ calls out) :
    ∃ controlOut final,
      dev' = dev ∧
      PublicPollSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
      PollSequenceTraces driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
      PollLiveStateByRows vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        (openPollAddressedConfigApi vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          s.cx.device_ip_mtu false)
        assembly.live (joinedView s ss initControl)
        out.ifaceState out.sockets controlOut final ∧
      RelatedByRows vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        out.ifaceState out.sockets controlOut final ∧
      PollReach vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        (openPollAddressedConfigApi vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      LayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧
        Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧
        Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H :=
  configured_public_poll_sequence_headline vecTcpStorageLaws.rows (vecUdpStorageLaws boot).rows
    ifaceNew startTcp installed onDevice startUdp sockNew assembly seq

/-- Borrowed `&mut [T]` direct single-call configured public poll headline (zero
storage-law premises). -/
theorem configured_public_poll_first_headline_borrowed (boot : fictionet_layer_udp.Bootstrap)
    {Rel₃ : BorrowTcpHost → List E₃ →
      List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) → Prop}
    {Rel₄ : BorrowUdpState → List E₄ →
      List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now timestamp : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : BorrowTcpArenas} {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ tcpHost : BorrowTcpHost} {tcpEntries : Slice sockets.TcpEntry}
    {udpCfg : fictionet_layer_udp.memory.Config} {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : BorrowUdpArenas} {udpState : BorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : BorrowSockets}
    {out : BorrowState R MB D} {answer : iface.PollResult}
    {bundleInitial : BorrowLayers R MB}
    {bundle : ParametricJoinedBundle R MB borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      (TcpLayerTopJoin.tcpHostApiWithSettleOn borrowTcpMemory s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull (borrowUdpMemory boot) (StackDriven.udpApi (borrowUdpMemory boot)))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (assembly : ConfiguredPublicPollAssembly driver borrowTcpSocketsMemory
      (borrowUdpSocketsMemory boot) s ss bundleInitial bundle)
    (returned : iface.InterfaceOf.poll driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      s timestamp dev' ss = ok (answer, out.toTuple)) :
    ∃ controlOut final,
      dev' = dev ∧
      PublicPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ out timestamp answer ∧
      PollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ out timestamp ∧
      PollLiveStateByRows borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        (openPollAddressedConfigApi borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          s.cx.device_ip_mtu false)
        assembly.live (joinedView s ss initControl)
        out.ifaceState out.sockets controlOut final ∧
      RelatedByRows borrowTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        out.ifaceState out.sockets controlOut final ∧
      PollReach borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        (openPollAddressedConfigApi borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      LayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧
        Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧
        Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H :=
  configured_public_poll_first_headline borrowTcpStorageLaws.rows (borrowUdpStorageLaws boot).rows
    ifaceNew startTcp installed onDevice startUdp sockNew assembly returned

/-- Owned `Vec<T>` direct single-call configured public poll headline (zero
storage-law premises). -/
theorem configured_public_poll_first_headline_vec (boot : fictionet_layer_udp.Bootstrap)
    {Rel₃ : VecTcpHost → List E₃ →
      List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) → Prop}
    {Rel₄ : VecUdpState → List E₄ →
      List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now timestamp : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : VecTcpArenas} {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ tcpHost : VecTcpHost} {tcpEntries : alloc.vec.Vec sockets.TcpEntry}
    {udpCfg : fictionet_layer_udp.memory.Config} {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : VecUdpArenas} {udpState : VecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : VecSockets}
    {out : VecState R MB D} {answer : iface.PollResult}
    {bundleInitial : VecLayers R MB}
    {bundle : ParametricJoinedBundle R MB vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      (TcpLayerTopJoin.tcpHostApiWithSettleOn vecTcpMemory s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull (vecUdpMemory boot) (StackDriven.udpApi (vecUdpMemory boot)))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (assembly : ConfiguredPublicPollAssembly driver vecTcpSocketsMemory
      (vecUdpSocketsMemory boot) s ss bundleInitial bundle)
    (returned : iface.InterfaceOf.poll driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      s timestamp dev' ss = ok (answer, out.toTuple)) :
    ∃ controlOut final,
      dev' = dev ∧
      PublicPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ out timestamp answer ∧
      PollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ out timestamp ∧
      PollLiveStateByRows vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        (openPollAddressedConfigApi vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          s.cx.device_ip_mtu false)
        assembly.live (joinedView s ss initControl)
        out.ifaceState out.sockets controlOut final ∧
      RelatedByRows vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        out.ifaceState out.sockets controlOut final ∧
      PollReach vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        (openPollAddressedConfigApi vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      LayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧
        Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧
        Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H :=
  configured_public_poll_first_headline vecTcpStorageLaws.rows (vecUdpStorageLaws boot).rows
    ifaceNew startTcp installed onDevice startUdp sockNew assembly returned

end StandardStoragePublicHeadlines

#print axioms configured_public_poll_step_headline
#print axioms configured_public_poll_sequence_headline
#print axioms configured_public_poll_first_headline
#print axioms configured_public_poll_sequence_headline_borrowed
#print axioms configured_public_poll_sequence_headline_vec
#print axioms configured_public_poll_first_headline_borrowed
#print axioms configured_public_poll_first_headline_vec

end StackGlue.Poll
