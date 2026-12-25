import StackProofs.Top.Glue.PollStateInvariant
import StackProofs.Top.Glue.PollEntryAddressedConfig
import StackProofs.Top.Glue.PollClosingRelated
import StackProofs.Top.Glue.PollInitialIface
import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollEgressPathNoticeReplay
import StackProofs.Top.Glue.PollFixedDeviceContext

/-! Base assembly (`InterfaceOf::new` + `SocketSet::new`), single-poll
preservation of all 7 poll-entry premises (using strictly `RowsLawful`, zero
`closingRelated` and zero storage extensionality), and multi-poll induction
over arbitrary finite sequences of `InterfaceOf::poll` calls. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls Machines.Storage StackHeadlineJoin StackIpTold StackIpLessons

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "udpRowOps" => udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst
local notation "ipMem" => StackEffect.Tx.ipMem R MB

/-! ## Section 1: Base assembly from `InterfaceOf::new` and `SocketSet::new` -/

/-- Construct `PollLiveState`, `PollLiveStateByRows`, and all concrete
interface/socket entry invariants directly from `InterfaceOf::new` and
`SocketSet::new` (covering both Ethernet and bare-IP media, using only
`RowsLawful`). -/
theorem pollLiveState_of_new
    {Q A : Type} {api : Api Layers Q A}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Sockets}
    (hTRows : RowsLawful rowOps) (hURows : RowsLawful udpRowOps)
    (hIfaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ deviceMtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpLayer))
    (hSockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpLayer, udpEntries) caps =
      ok (.Ok ss))
    (hLive : live s ss initControl (joinedView s ss initControl)) :
    let initial := joinedView s ss initControl
    dev' = dev ∧
    PollLiveState tcp udp api live initial s ss initControl initial ∧
    PollLiveStateByRows tcp udp api live initial s ss initControl initial ∧
    PollSocketEntryInvariants tcp udp ss ∧
    InitialIfaceFacts driver address linkSources ipv4Ids dev now s dev' ∧
    InitialSocketsFacts tcp udp tcpHost udpLayer ss := by
  intro initial
  have hI := iface_new_initial_facts driver address linkSources ports ipv4Ids dev dev' now s hIfaceNew
  have hS := initial_sockets_of_new hTRows hURows startTcp installed onDevice startUdp hSockNew
  have hEntry := hS.toPollSocketEntryInvariants
  have hRelReach := initial_related_and_reach (tcp := tcp) (udp := udp) api s ss initControl
  have hState : PollLiveState tcp udp api live initial s ss initControl initial :=
    PollLiveState.of_initial hRelReach.1 hI.ifaceInvariants hS.quiet hLive
  exact ⟨hI.devEq, hState, hState.toByRows, hEntry, hI, hS⟩

/-- Specialization of `pollLiveState_of_new` directly to `PrefixLive`
(`PollEntryLive.lean`), discharging all 5 concrete/scheduler fields of
`PrefixLive` automatically from `InterfaceOf::new` and `SocketSet::new`. -/
theorem pollLiveState_prefixLive_of_new
    {Q A : Type} {api : Api Layers Q A} {layers : Layers → Prop}
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Sockets}
    (hTRows : RowsLawful rowOps) (hURows : RowsLawful udpRowOps)
    (hIfaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ deviceMtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpLayer))
    (hSockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpLayer, udpEntries) caps =
      ok (.Ok ss))
    (hLayers : layers (joinedView s ss initControl)) :
    let initial := joinedView s ss initControl
    dev' = dev ∧
    PollLiveState tcp udp api (PrefixLive tcp udp layers) initial s ss initControl initial ∧
    PollLiveStateByRows tcp udp api (PollPrefixLiveByRows tcp udp layers) initial s ss initControl initial := by
  intro initial
  have hSock := pollSocketEntryInvariants_of_new hTRows hURows startTcp installed onDevice startUdp hSockNew
  have hPref : PrefixLive tcp udp layers s ss initControl initial :=
    PollPrefixLive.of_socketEntry rfl hLayers hSock
  obtain ⟨hDev, hState, hByRows, _, _, _⟩ :=
    pollLiveState_of_new (api := api) (live := PrefixLive tcp udp layers)
      hTRows hURows hIfaceNew startTcp installed onDevice startUdp hSockNew hPref
  exact ⟨hDev, hState, hByRows.map_live PollPrefixLive.toByRows⟩

/-! ## Section 2: Single-poll step preservation -/

/-- The exact ordered RX and TX device observations of one completed
`InterfaceOf::poll` call. -/
def PollStepTrace
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (start out : State) (timestamp : time.Instant) : Prop :=
  ∃ (input : Input) (rx : List (Slice U8)) (tx : List (FrameOp D)),
    pollBeforeEgress driver tcp udp start timestamp = ok input ∧
    RxDeviceTrace driver input.now start.dev rx input.state.dev ∧
    input.received = !rx.isEmpty ∧
    TxDeviceTrace driver input.now input.state.dev tx out.dev

/-- Poll-1 preservation directly from `PollLiveState` (exact `Related`,
matching `public_poll_history_joined_open_api` verbatim):
discharges `closingRelated` unconditionally via `PollClosingRelated`,
preserves `PollIfaceInvariants` unconditionally via
`egress_loop_keeps_iface_invariants`, preserves `quiet` across the closing
sweep via `finish_egress_poll_keeps_too_big`, upgrades cleanly to
`PollLiveStateByRows` (strictly `RowsLawful` only), and yields the composed
RFC theorem. -/
theorem pollLiveState_first_step
    {initial joined : Layers} {start out : State} {control : Control}
    {timestamp : time.Instant} {answer : iface.PollResult}
    (linkCfg : fictionet_layer_link.memory.Config) (linkArenas : ArrayLinkArenas)
    (medium : fictionet_layer_link.Medium) (linkAddr : Std.Array U8 6#usize)
    (linkSources : fictionet_layer_link.Sources) (deviceMtu : Std.U32)
    (hA4 : SliceLawful (ipMem).coreconvertAsRefSelf_Addresses4SliceCidr4Inst (ipMem).coreconvertAsMutSelf_Addresses4SliceCidr4Inst)
    (hA6 : SliceLawful (ipMem).coreconvertAsRefSelf_Addresses6SliceCidr6Inst (ipMem).coreconvertAsMutSelf_Addresses6SliceCidr6Inst)
    (hR4 : SliceLawful (ipMem).coreconvertAsRefSelf_Routes4SliceRoute4Inst (ipMem).coreconvertAsMutSelf_Routes4SliceRoute4Inst)
    (hR6 : SliceLawful (ipMem).coreconvertAsRefSelf_Routes6SliceRoute6Inst (ipMem).coreconvertAsMutSelf_Routes6SliceRoute6Inst)
    (hSl : SliceLawful (ipMem).coreconvertAsRefSelf_SlotsSliceSlotInst (ipMem).coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : SliceLawful (ipMem).coreconvertAsRefSelf_ReassemblySliceU8Inst (ipMem).coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hMs : SliceLawful (ipMem).coreconvertAsRefSelf_MessagesSliceMessageInst (ipMem).coreconvertAsMutSelf_MessagesSliceMessageInst)
    (hMb : SliceLawful (ipMem).coreconvertAsRefSelf_MessageBytesSliceU8Inst (ipMem).coreconvertAsMutSelf_MessageBytesSliceU8Inst)
    (hP4 : SliceLawful (ipMem).coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst (ipMem).coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst)
    (hP6 : SliceLawful (ipMem).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst (ipMem).coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst)
    (ipCfg : fictionet_layer_ip.Config) (ipLimits : fictionet_layer_ip.memory.Limits)
    (ipArenas : StackEffect.StackIpArenas R MB)
    (addrs4 : Slice fictionet_layer_ip.Cidr4) (addrs6 : Slice fictionet_layer_ip.Cidr6)
    (groups4 : Slice U32) (groups6 : Slice U128)
    (hTBuf : SliceLawful (Tcp).coreconvertAsRefSelf_BufferSliceU8Inst (Tcp).coreconvertAsMutSelf_BufferSliceU8Inst)
    (hTRuns : SliceLawful (Tcp).coreconvertAsRefSelf_RunsSliceRunInst (Tcp).coreconvertAsMutSelf_RunsSliceRunInst)
    (hTRows : RowsLawful rowOps)
    (hTOwed : SliceLawful (Tcp).coreconvertAsRefSelf_OwedSliceOwedInst (Tcp).coreconvertAsMutSelf_OwedSliceOwedInst)
    (tcpCfg : fictionet_layer_tcp.memory.Config) (tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O)
    (tcpKey : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (hUM : SliceLawful (Udp).coreconvertAsRefSelf_MetaSliceMetaInst (Udp).coreconvertAsMutSelf_MetaSliceMetaInst)
    (hUP : SliceLawful (Udp).coreconvertAsRefSelf_PayloadSliceU8Inst (Udp).coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hURows : RowsLawful udpRowOps)
    (udpCfg : fictionet_layer_udp.memory.Config) (udpHost : fictionet_layer_udp.memory.HostConfig)
    (udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr)
    (startLink : fictionet_layer_link.Link.new arrayLinkMem linkCfg linkArenas medium linkAddr
      linkSources deviceMtu = ok (some initial.lower.lower))
    (startIp : fictionet_layer_ip.Ip.build ipMem ipCfg ipLimits ipArenas addrs4 addrs6
      groups4 groups6 = ok (some initial.lower.upper))
    {tcp₀ tcp₁ : fictionet_layer_tcp.Tcp TM B G C O}
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ deviceMtu = ok initial.upper.first)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some initial.upper.second))
    (live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop)
    (liveOut : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop)
    (entry : PrefixConfigBridge tcp udp (openPollTransportIdleApi tcp udp deviceMtu) initial live)
    (egressLive : Input → State → Prop)
    (enteredLive : ∀ {input : Input} {control' : Control} {joined' : Layers},
      EgressEntryInv tcp udp live control input control' joined' →
      egressLive input input.state)
    (egress : ∀ input udpEmpty tcpIdle, pollBeforeEgress driver tcp udp start timestamp = ok input →
      EgressHistorySpec driver input.now tcp udp input.isIp udpEmpty tcpIdle
        (openPollTransportIdleApi tcp udp deviceMtu) initial (LiveEgressPoint tcp (egressLive input)))
    (pull : ∀ input, pollBeforeEgress driver tcp udp start timestamp = ok input →
      PullEnters tcp udp (openPollTransportIdleApi tcp udp deviceMtu) initial input.state.ifaceState.cx
        (LiveEgressPoint tcp (egressLive input)) (LiveEgressPoint tcp (egressLive input)))
    (egressQuiet : ∀ input mid, egressLive input mid →
      mid.sockets.tcp.host.too_big = none ∧ mid.sockets.udp.udp.too_big = none)
    (liveAfterClosing : ∀ input mid swept controlOut final,
      egressLive input mid →
      PollReach tcp udp (openPollTransportIdleApi tcp udp deviceMtu) initial final →
      RelatedByRows rowOps out.ifaceState out.sockets controlOut final →
      ClosingSweepBookkeeping tcp mid.sockets swept out.sockets →
      mid.ifaceState = out.ifaceState → mid.dev = out.dev →
      liveOut out.ifaceState out.sockets controlOut final)
    (stateInv : PollLiveState tcp udp (openPollTransportIdleApi tcp udp deviceMtu) live initial
      start.ifaceState start.sockets control joined)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    let r₁ := _root_.Link.Calls.rfc
      (_root_.Link.Calls.linkLayerConfig linkAddr linkSources.nd
        (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
        fictionet_layer_link.nd.sample_from fictionet_layer_link.KEEP_MS
        linkCfg.unreachable_ms linkCfg.upward_notices fictionet_layer_link.nd.REACHABLE_TIME_MS
        (_root_.Link.Calls.linkRouterPlaces
          arrayLinkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst linkArenas.routers6)
        deviceMtu)
    let r₂ := IpLayerTop.ipRfcIds4 ipCfg
      (RfcFormIpReading.ipHostsOf ipCfg.gateway4 ipCfg.gateway6 ipCfg.hop_limit ipCfg.mtu
        ipCfg.reassembly_timeout_ms ipCfg.loopback
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val)
    let r₃ := TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg deviceMtu tcpKey cookieKey
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> (Udp).AddressListInst.ipv4 udpArenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> (Udp).AddressListInst.ipv6 udpArenas.addresses) []
    let s4 := Udp.Host.readOr
      (fictionet_layer_udp.source4_of (Udp).AddressListInst udpHost.source4 udpArenas.addresses) udpHost.source4
    let r₄ := UdpLayerTop.udpPullForm
      (Udp.Host.udpLayerFacts s4 udpHost.source6 v4 v6 udpHost.size4_max udpHost.size6_max
        udpCfg.payload_bytes udpHost.ephemeral_key
        (Udp.Host.udpSlotCount (Udp).fictionet_corelayerRowsSelf_RowsSocketInst udpArenas.rows)
        fictionet_layer_udp.ephemeral_draw)
    ∃ controlOut final,
      PollStepTrace driver tcp udp start out timestamp ∧
      PollLiveStateByRows tcp udp (openPollTransportIdleApi tcp udp deviceMtu) liveOut initial
        out.ifaceState out.sockets controlOut final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Machines.Calls.Joined r₁ _root_.Link.Calls.linkReading r₂ RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ RfcFormIpReading.ipReading r₃ TcpLayerTopJoin.tcpReadingWithSettle
          r₄ UdpLayerTop.udpPullReading ipUpRouted final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  obtain ⟨input, mid, changed, swept, prepared, egressRun, sweep, _, ifaceEq, devEq⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 returned
  obtain ⟨rx, controlEntry, joinedEntry, hRx, hFlag, hEntryReach, hEntryInv⟩ :=
    poll_before_egress_prefix driver tcp udp live entry stateInv.prior stateInv.related
      stateInv.lastNowLeMax stateInv.clockMicros stateInv.linkDue stateInv.quiet stateInv.startLive prepared
  have hEntryIface : PollIfaceInvariants input.state.ifaceState :=
    ⟨hEntryInv.lastNowLeMax, by rw [hEntryInv.nowEq]; exact hEntryInv.clockMicros, hEntryInv.linkDueSynced⟩
  obtain ⟨hMidIface, _, _⟩ := egress_loop_keeps_iface_invariants egressRun hEntryIface
  have hOutIface : PollIfaceInvariants out.ifaceState := by rw [← ifaceEq]; exact hMidIface
  obtain ⟨tx, controlOut, final, hTxMid, hFinalReach, hFinalRel, hBook, hMidLive⟩ :=
    egress_loop_closing_related_and_sweep (deviceMtu := deviceMtu)
      (udpApi := UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp)) hTRows
      (fun closing => closing.withTransportIdleCalls) hEntryInv hEntryReach (enteredLive hEntryInv)
      (fun _ _ => egress input _ _ prepared) (pull input prepared)
      egressRun sweep ifaceEq
  have hTx : TxDeviceTrace driver input.now input.state.dev tx out.dev := by rw [← devEq]; exact hTxMid
  obtain ⟨hTooBigTcp, hUdpEq⟩ := finish_egress_poll_keeps_too_big hTRows sweep
  obtain ⟨hMidQuietTcp, hMidQuietUdp⟩ := egressQuiet input mid hMidLive
  have hOutQuiet : out.sockets.tcp.host.too_big = none ∧ out.sockets.udp.udp.too_big = none :=
    ⟨hTooBigTcp.trans hMidQuietTcp, by rw [hUdpEq]; exact hMidQuietUdp⟩
  have hOutLive : liveOut out.ifaceState out.sockets controlOut final :=
    liveAfterClosing input mid swept controlOut final hMidLive hFinalReach hFinalRel hBook ifaceEq devEq
  refine ⟨controlOut, final, ⟨input, rx, tx, prepared, hRx, hFlag, hTx⟩,
    PollLiveStateByRows.of_parts hFinalRel hFinalReach hOutIface hOutQuiet hOutLive, ?_⟩
  exact open_poll_reach_joined linkCfg linkArenas medium linkAddr linkSources deviceMtu
      hA4 hA6 hR4 hR6 hSl hRe hMs hMb hP4 hP6 ipCfg ipLimits ipArenas addrs4 addrs6 groups4 groups6
      hTBuf hTRuns hTRows hTOwed tcpCfg tcpArenas tcpKey cookieKey hUM hUP hURows udpCfg udpHost udpArenas
      startLink startIp startTcp installed onDevice startUdp
      hFinalReach

/-- Receipts for the native prefix and the complete egress loop. -/
structure PollEgressReceiptsOf
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A) (initial : Layers)
    (live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop) where
  egressLive : State → time.Instant → Input → Point → Prop
  egressPrefixLive : State → time.Instant → Input → Point → Prop := egressLive
  prefixByRows : ∀ {start : State} {timestamp : time.Instant} {control : Control} {joined : Layers} {input : Input},
    PollLiveStateByRows tcp udp api live initial
      start.ifaceState start.sockets control joined →
    pollBeforeEgress driver tcp udp start timestamp = ok input →
    ∃ controlEntry joinedEntry,
      PollReach tcp udp api initial joinedEntry ∧
      RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        input.state.ifaceState input.state.sockets controlEntry joinedEntry ∧
      PollIfaceInvariants input.state.ifaceState ∧
      egressPrefixLive start timestamp input ⟨input.state, controlEntry, joinedEntry⟩ ∧
      input.state.sockets.tcp.host.too_big = none ∧ input.state.sockets.udp.udp.too_big = none
  egressHistory : ∀ {start out : State} {timestamp : time.Instant} {input : Input}
    {control controlEntry : Control} {joined joinedEntry : Layers} {changed : Bool},
    PollLiveStateByRows tcp udp api live initial start.ifaceState start.sockets control joined →
    pollBeforeEgress driver tcp udp start timestamp = ok input →
    PollReach tcp udp api initial joinedEntry →
    RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      input.state.ifaceState input.state.sockets controlEntry joinedEntry →
    egressPrefixLive start timestamp input ⟨input.state, controlEntry, joinedEntry⟩ →
    EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty input.state out input.received changed →
    ∃ final ops, final.concrete = out ∧ PollReach tcp udp api initial final.joined ∧
      TxDeviceTrace driver input.now input.state.dev ops out.dev ∧
      (RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        final.concrete.ifaceState final.concrete.sockets final.control final.joined ∧
        egressLive start timestamp input final)
  egressTooBigQuiet : ∀ {start : State} {timestamp : time.Instant} {input : Input}
    {mid : Point} {changed : Bool},
    EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty input.state mid.concrete input.received changed →
    input.state.sockets.tcp.host.too_big = none ∧ input.state.sockets.udp.udp.too_big = none →
    egressLive start timestamp input mid →
    mid.concrete.sockets.tcp.host.too_big = none ∧ mid.concrete.sockets.udp.udp.too_big = none
/-- Egress receipts with a closure law for the replayed closing bookkeeping. -/
structure PollStepReceiptsOf
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A) (initial : Layers)
    (live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop)
    extends PollEgressReceiptsOf driver tcp udp api initial live where
  liveAfterClosing : ∀ {start out : State} {timestamp : time.Instant} {input : Input}
    {mid : Point} {swept : Bool} {control : Control} {joined final : Layers},
    live start.ifaceState start.sockets control joined →
    out.ifaceState.cx = start.ifaceState.cx →
    egressLive start timestamp input mid →
    RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      mid.concrete.ifaceState mid.concrete.sockets mid.control mid.joined →
    PollReach tcp udp api initial final →
    RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      out.ifaceState out.sockets mid.control final →
    ClosingSweepBookkeeping tcp mid.concrete.sockets swept out.sockets →
    mid.concrete.ifaceState = out.ifaceState → mid.concrete.dev = out.dev →
    live out.ifaceState out.sockets mid.control final

/-- Assemble the per-poll receipts from the configured prefix, the egress
history, and native preservation of path notices through egress and closing. -/
def PollStepReceiptsOf.of_configured_prefix
    {deviceMtu : U32} {initial : Layers}
    (tcpRows : RowsLawful rowOps)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (egress : ∀ {start : State} {timestamp : time.Instant} {input : Input} {udpEmpty tcpIdle : Bool},
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      EgressHistorySpec driver input.now tcp udp input.isIp udpEmpty tcpIdle
        (openPollAddressedConfigApi tcp udp deviceMtu) initial (UdpLiveEgressPoint tcp udp)) :
    PollStepReceiptsOf driver tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial
      (fun _ ss _ _ => PrefixUdp.socketReady udp ss) where
  egressLive := fun _ _ _ point => PrefixUdp.socketReady udp point.concrete.sockets
  prefixByRows state run := by
    obtain ⟨_, control, joined, _, _, reached, entry⟩ :=
      poll_prefix_of_addressed_config tcpRows udpRows entries state.prior state.related state.startLive
        ⟨state.lastNowLeMax, state.clockMicros, state.linkDue⟩ state.quiet run
    exact ⟨control, joined, reached, entry.live.1, entry.ifaceInv, entry.live.2, entry.pathNoticesEmpty⟩
  egressHistory := by
    intro _ _ _ input _ controlEntry _ joinedEntry _ state prepared reached related ready run
    obtain ⟨_, _, _, _, _, _, entry⟩ :=
      poll_prefix_of_addressed_config tcpRows udpRows entries state.prior state.related state.startLive
        ⟨state.lastNowLeMax, state.clockMicros, state.linkDue⟩ state.quiet prepared
    let inv : Point → Prop := fun point =>
      UdpLiveEgressPoint tcp udp point ∧ PollIfaceInvariants point.concrete.ifaceState
    obtain ⟨final, ops, same, reached, sent, live, _⟩ :=
      egress_loop_history_of_phases (start := ⟨input.state, controlEntry, joinedEntry⟩) (inv := inv) (entry := inv)
        (fun ⟨⟨rows, ready⟩, face⟩ _ reached pulled => by
          obtain ⟨joined, reached, rows, ready, now, -, -, clock, -, -, due, -⟩ :=
            pull_phase_reaches_in_addressed_config_by_rows tcpRows udpRows reached rows ready face.linkDue pulled
          exact ⟨⟨_, _, joined⟩, rfl, reached, ⟨rows, ready⟩,
            by dsimp only; rw [clock]; exact face.lastNowLeMax, by dsimp only; rw [now, clock]; exact face.clockMicros,
            due⟩)
        (fun ⟨live, face⟩ reached ran => by
          obtain ⟨final, ops, same, reached, sent, live⟩ :=
            until_blocked_history (egress prepared) reached (.nil _) live ran
          exact ⟨final, ops, same, reached, sent, live, same ▸ (until_blocked_keeps_iface_invariants ran face).1⟩)
        reached ⟨⟨related, ready⟩, entry.ifaceInv⟩ run
    exact ⟨final, ops, same, reached, sent, live⟩
  egressTooBigQuiet run quiet _ := egress_loop_keeps_empty_notices run quiet
  liveAfterClosing _ _ ready _ _ _ sweep _ _ := by
    unfold PrefixUdp.socketReady at ready ⊢
    rw [sweep.udpKept]
    exact ready

def WithPollContext (allowTcp : Bool) (context live : Prop) : Prop :=
  if allowTcp then live else live ∧ context

namespace WithPollContext

theorem ready {allowTcp : Bool} {context live : Prop} : WithPollContext allowTcp context live → live := by
  cases allowTcp
  · exact And.left
  · exact id

theorem context {allowTcp : Bool} {context live : Prop} :
    WithPollContext allowTcp context live → (allowTcp = false → context) := by
  rintro kept rfl
  exact kept.2

theorem intro_parts {allowTcp : Bool} {context live : Prop} :
    live → (allowTcp = false → context) → WithPollContext allowTcp context live := by
  cases allowTcp
  · exact fun kept fromContext => ⟨kept, fromContext rfl⟩
  · exact fun kept _ => kept

end WithPollContext

/-- The restricted configured history carries the constructor MTU across poll rounds. -/
abbrev ConfiguredPollLive
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (deviceMtu : U32) (allowTcp : Bool)
    (networkLive : Stack R MB → Network R MB → Prop)
    (s : iface.InterfaceOf R MB) (ss : Sockets) (_ : Control) (joined : Layers) : Prop :=
  WithPollContext allowTcp (s.cx.device_ip_mtu = deviceMtu)
    (PrefixUdp.socketReady udp ss ∧ networkLive s.stack joined.lower)

/-- Carry the configured network history from the native prefix through the
egress loop and the closing sweep. Closing changes the socket table while
retaining the native stack and the joined Link/IP chain. -/
def PollStepReceiptsOf.of_configured_prefix_with_network
    {deviceMtu : U32} {allowTcp : Bool} {initial : Layers} {networkLive : Stack R MB → Network R MB → Prop}
    (tcpRows : RowsLawful rowOps)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (entryNetwork : ∀ {start : State} {timestamp : time.Instant} {input : Input}
      {control : Control} {joined : Layers} {controlEntry : Control} {joinedEntry : Layers},
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
        (ConfiguredPollLive udp deviceMtu allowTcp networkLive) initial
        start.ifaceState start.sockets control joined →
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joinedEntry →
      EgressEntryByRows tcp udp input control controlEntry joinedEntry →
      networkLive input.state.ifaceState.stack joinedEntry.lower)
    (egress : ∀ {start : State} {timestamp : time.Instant} {input : Input} {udpEmpty tcpIdle : Bool}
      {control : Control} {joined : Layers},
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
        (ConfiguredPollLive udp deviceMtu allowTcp networkLive) initial
        start.ifaceState start.sockets control joined →
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      EgressHistorySpec driver input.now tcp udp input.isIp udpEmpty tcpIdle
        (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial
        (UdpNetworkLiveEgressPoint tcp udp networkLive))
    (pull : ∀ {start : State} {timestamp : time.Instant} {input : Input} {control : Control} {joined : Layers},
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
        (ConfiguredPollLive udp deviceMtu allowTcp networkLive) initial
        start.ifaceState start.sockets control joined →
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      PullEnters (D := D) tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial
        input.state.ifaceState.cx (UdpNetworkLiveEgressPoint tcp udp networkLive)
        (UdpNetworkLiveEgressPoint tcp udp networkLive))
    (admitSync : ConfiguredSyncAdmission tcp udp deviceMtu allowTcp initial := by
      exact fun {_ _ _ _} _ _ _ => .inl rfl) :
    PollStepReceiptsOf driver tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial
      (ConfiguredPollLive udp deviceMtu allowTcp networkLive) where
  egressLive := fun _ _ _ point =>
    PrefixUdp.socketReady udp point.concrete.sockets ∧ networkLive point.concrete.ifaceState.stack point.joined.lower
  prefixByRows state run := by
    obtain ⟨_, control, joined, _, _, reached, entry⟩ :=
      poll_prefix_of_addressed_config tcpRows udpRows entries state.prior state.related (WithPollContext.ready state.startLive).1
        ⟨state.lastNowLeMax, state.clockMicros, state.linkDue⟩ state.quiet run
        (WithPollContext.context state.startLive) admitSync
    exact ⟨control, joined, reached, entry.live.1, entry.ifaceInv,
      ⟨entry.live.2, entryNetwork state run reached entry⟩, entry.pathNoticesEmpty⟩
  egressHistory := by
    intro _ _ _ input _ controlEntry _ joinedEntry _ state prepared reached related ready run
    have sameInv : UdpNetworkLiveEgressPoint tcp udp networkLive = (fun point : Point =>
        RelatedByRows rowOps point.concrete.ifaceState point.concrete.sockets point.control point.joined ∧
        PrefixUdp.socketReady udp point.concrete.sockets ∧
        networkLive point.concrete.ifaceState.stack point.joined.lower) := by
      funext point
      exact propext and_assoc
    have history := egress_loop_history (startPt := ⟨input.state, controlEntry, joinedEntry⟩)
      (fun _ _ => egress state prepared) (pull state prepared) reached ⟨⟨related, ready.1⟩, ready.2⟩ run
    rwa [sameInv] at history
  egressTooBigQuiet run quiet _ := egress_loop_keeps_empty_notices run quiet
  liveAfterClosing := by
    intro _ out _ _ mid _ _ _ final startLive context ready midRelated _ finalRelated sweep ifaceEq _
    have lowerEq : final.lower = mid.joined.lower := by
      have before := congrArg (fun layers : Layers => layers.lower) midRelated.2
      have after := congrArg (fun layers : Layers => layers.lower) finalRelated.2
      rw [before, after, ifaceEq]
      rfl
    refine WithPollContext.intro_parts ⟨?_, ?_⟩ ?_
    · have udpReady := ready.1
      unfold PrefixUdp.socketReady at udpReady ⊢
      rw [sweep.udpKept]
      exact udpReady
    · rw [lowerEq, ← ifaceEq]
      exact ready.2
    · intro disabled
      rw [context]
      exact (WithPollContext.context startLive) disabled

/-- Receipts for TCP settlement, UDP reports and the calls to one transport alone. -/
abbrev PollStepReceipts
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {QU AU : Type} (udpApi : Api (fictionet_layer_udp.Udp UM U P Rows Addr) QU AU)
    (deviceMtu : U32) (initial : Layers)
    (live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop) :=
  PollStepReceiptsOf driver tcp udp (chainTransportIdleApi tcp udp (pollTcpCallsWithIdle tcp udp deviceMtu udpApi)) initial live

/-- Preserve the live poll state with the actual egress and closing receipts.
The final live state supplies the headline for this returned poll. -/
theorem pollLiveStateByRows_step_of_native_closing
    {Q A : Type} {api : Api Layers Q A}
    {initial joined : Layers} {start out : State} {control : Control}
    {timestamp : time.Instant} {answer : iface.PollResult}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {rfc : Layers → Prop}
    (hTRows : RowsLawful rowOps)
    (receipts : PollEgressReceiptsOf driver tcp udp api initial live)
    (close : ∀ {start out : State} {timestamp : time.Instant} {input : Input}
      {mid : Point} {swept : Bool} {control : Control} {joined : Layers},
      live start.ifaceState start.sockets control joined →
      out.ifaceState.cx = start.ifaceState.cx →
      receipts.egressLive start timestamp input mid →
      RelatedByRows rowOps mid.concrete.ifaceState mid.concrete.sockets mid.control mid.joined →
      PollReach tcp udp api initial mid.joined →
      sockets.upper.SocketSet.finish_egress_poll tcp udp mid.concrete.sockets = ok (swept, out.sockets) →
      mid.concrete.ifaceState = out.ifaceState →
      mid.concrete.dev = out.dev →
      ∃ final, PollReach tcp udp api initial final ∧
        RelatedByRows rowOps out.ifaceState out.sockets mid.control final ∧
        live out.ifaceState out.sockets mid.control final)
    (headline : ∀ {controlOut final},
      PollLiveStateByRows tcp udp api live initial out.ifaceState out.sockets controlOut final → rfc final)
    (stateInv : PollLiveStateByRows tcp udp api live initial
      start.ifaceState start.sockets control joined)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    ∃ controlOut final,
      PollStepTrace driver tcp udp start out timestamp ∧
      PollLiveStateByRows tcp udp api live initial
        out.ifaceState out.sockets controlOut final ∧
      rfc final := by
  obtain ⟨input, mid, changed, swept, prepared, egressRun, sweep, _, ifaceEq, devEq⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 returned
  obtain ⟨rx, hRx, hFlag⟩ := poll_before_egress_observes_rx driver tcp udp prepared
  obtain ⟨controlEntry, joinedEntry, hEntryReach, hEntryRel, hEntryIface, hEntryLive, hEntryQuiet⟩ :=
    receipts.prefixByRows stateInv prepared
  obtain ⟨hMidIface, _, _⟩ := egress_loop_keeps_iface_invariants egressRun hEntryIface
  have hOutIface : PollIfaceInvariants out.ifaceState := by rw [← ifaceEq]; exact hMidIface
  obtain ⟨midPt, tx, hMidConc, hMidReach, hTxMid, hMidLive⟩ :=
    receipts.egressHistory stateInv prepared hEntryReach hEntryRel hEntryLive egressRun
  have hSweep' : sockets.upper.SocketSet.finish_egress_poll tcp udp midPt.concrete.sockets =
      ok (swept, out.sockets) := by
    simpa only [hMidConc] using sweep
  have hIface' : midPt.concrete.ifaceState = out.ifaceState := by rw [hMidConc, ifaceEq]
  have hDev' : midPt.concrete.dev = out.dev := by rw [hMidConc, devEq]
  obtain ⟨final, hFinalReach, hFinalRel, hOutLive⟩ :=
    close stateInv.startLive (public_poll_keeps_context returned) hMidLive.2 hMidLive.1
      hMidReach hSweep' hIface' hDev'
  have hEgressRun' : EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty
      input.state midPt.concrete input.received changed := by
    simpa only [hMidConc] using egressRun
  have hTx : TxDeviceTrace driver input.now input.state.dev tx out.dev := by
    rw [← devEq]; exact hTxMid
  obtain ⟨hTooBigTcp, hUdpEq⟩ := finish_egress_poll_keeps_too_big hTRows sweep
  obtain ⟨hMidQuietTcp, hMidQuietUdp⟩ :=
    receipts.egressTooBigQuiet hEgressRun' hEntryQuiet hMidLive.2
  have hOutQuiet : out.sockets.tcp.host.too_big = none ∧ out.sockets.udp.udp.too_big = none :=
    ⟨hTooBigTcp.trans (by simpa only [hMidConc] using hMidQuietTcp),
      by rw [hUdpEq]; simpa only [hMidConc] using hMidQuietUdp⟩
  have hOut : PollLiveStateByRows tcp udp api live initial
      out.ifaceState out.sockets midPt.control final :=
    PollLiveStateByRows.of_parts hFinalRel hFinalReach hOutIface hOutQuiet hOutLive
  exact ⟨midPt.control, final, ⟨input, rx, tx, prepared, hRx, hFlag, hTx⟩, hOut, headline hOut⟩

/-- Preserve callers that extract the final invariant from the closing bookkeeping. -/
theorem pollLiveStateByRows_step_of
    {QU AU : Type} {udpApi : Api (fictionet_layer_udp.Udp UM U P Rows Addr) QU AU}
    {Q A : Type} {api : Api Layers Q A}
    {deviceMtu : U32} {initial joined : Layers} {start out : State} {control : Control}
    {timestamp : time.Instant} {answer : iface.PollResult}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {rfc : Layers → Prop}
    (hTRows : RowsLawful rowOps)
    (embedClosing : ∀ {before after},
      PollReach tcp udp (pollTcpCallsWithIdle tcp udp deviceMtu udpApi) before after →
      PollReach tcp udp api before after)
    (receipts : PollStepReceiptsOf driver tcp udp api initial live)
    (headline : ∀ final, PollReach tcp udp api initial final → rfc final)
    (stateInv : PollLiveStateByRows tcp udp api live initial
      start.ifaceState start.sockets control joined)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    ∃ controlOut final,
      PollStepTrace driver tcp udp start out timestamp ∧
      PollLiveStateByRows tcp udp api live initial
        out.ifaceState out.sockets controlOut final ∧
      rfc final := by
  apply pollLiveStateByRows_step_of_native_closing hTRows receipts.toPollEgressReceiptsOf
    ?_ (fun settled => headline _ settled.prior) stateInv returned
  intro _ _ _ _ _ _ _ _ startLive sameContext egressLive related prior sweep sameIface sameDevice
  obtain ⟨final, finalReach, _, finalRows, book⟩ :=
    finish_egress_poll_reaches_with_lifted_calls hTRows embedClosing prior related sweep sameIface
  exact ⟨final, finalReach, finalRows, receipts.liveAfterClosing startLive sameContext
    egressLive related finalReach finalRows book sameIface sameDevice⟩

/-- Preserve the poll state under the calls of `PollStepReceipts`. -/
theorem pollLiveStateByRows_step
    {QU AU : Type} {udpApi : Api (fictionet_layer_udp.Udp UM U P Rows Addr) QU AU}
    {deviceMtu : U32} {initial joined : Layers} {start out : State} {control : Control}
    {timestamp : time.Instant} {answer : iface.PollResult}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {rfc : Layers → Prop}
    (hTRows : RowsLawful rowOps)
    (receipts : PollStepReceipts driver tcp udp udpApi deviceMtu initial live)
    (headline : ∀ final, PollReach tcp udp (chainTransportIdleApi tcp udp (pollTcpCallsWithIdle tcp udp deviceMtu udpApi)) initial final → rfc final)
    (stateInv : PollLiveStateByRows tcp udp (chainTransportIdleApi tcp udp (pollTcpCallsWithIdle tcp udp deviceMtu udpApi)) live initial
      start.ifaceState start.sockets control joined)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    ∃ controlOut final,
      PollStepTrace driver tcp udp start out timestamp ∧
      PollLiveStateByRows tcp udp (chainTransportIdleApi tcp udp (pollTcpCallsWithIdle tcp udp deviceMtu udpApi)) live initial
        out.ifaceState out.sockets controlOut final ∧
      rfc final :=
  pollLiveStateByRows_step_of hTRows (fun closing => closing.withTransportIdleCalls) receipts headline stateInv returned

/-! ## Section 3: Multi-poll sequence induction from construction -/

/-- A finite sequence of successful `InterfaceOf::poll` calls threading
`EgressState` (`ifaceState`, `dev`, `sockets`). -/
inductive PollSequence
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → List (time.Instant × iface.PollResult) → State → Prop where
  | nil (s : State) : PollSequence driver tcp udp s [] s
  | cons {s mid out : State} {ts : time.Instant} {ans : iface.PollResult}
      {rest : List (time.Instant × iface.PollResult)}
      (step : iface.InterfaceOf.poll driver tcp udp s.ifaceState ts s.dev s.sockets =
        ok (ans, mid.toTuple))
      (tail : PollSequence driver tcp udp mid rest out) :
      PollSequence driver tcp udp s ((ts, ans) :: rest) out

/-- Thread the constructor's context through every successful native poll. -/
theorem poll_sequence_keeps_context {before after : State} {calls : List (time.Instant × iface.PollResult)}
    (run : PollSequence driver tcp udp before calls after) :
    after.ifaceState.cx = before.ifaceState.cx := by
  induction run with
  | nil => rfl
  | cons step _ ih => exact ih.trans (public_poll_keeps_context step)

#print axioms poll_sequence_keeps_context

/-- Complete per-poll ordered RX/TX device traces paired with a `PollSequence`. -/
inductive PollSequenceTraces
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → List (time.Instant × iface.PollResult) → State → Prop where
  | nil (s : State) : PollSequenceTraces driver tcp udp s [] s
  | cons {s mid out : State} {ts : time.Instant} {ans : iface.PollResult}
      {rest : List (time.Instant × iface.PollResult)}
      (trace : PollStepTrace driver tcp udp s mid ts)
      (tail : PollSequenceTraces driver tcp udp mid rest out) :
      PollSequenceTraces driver tcp udp s ((ts, ans) :: rest) out

/-- Accumulate the actual RX/TX traces from successive native poll steps and
derive the result from the live state at the end of the sequence. -/
theorem poll_sequence_step_induction_of_local
    {Q A : Type} {api : Api Layers Q A}
    {initial joined : Layers} {start out : State} {control : Control}
    {calls : List (time.Instant × iface.PollResult)}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {rfc : Layers → Prop}
    (step : ∀ {s next : State} {control : Control} {joined : Layers}
      {timestamp : time.Instant} {answer : iface.PollResult},
      PollLiveStateByRows tcp udp api live initial s.ifaceState s.sockets control joined →
      iface.InterfaceOf.poll driver tcp udp s.ifaceState timestamp s.dev s.sockets = ok (answer, next.toTuple) →
      ∃ control' joined',
        PollStepTrace driver tcp udp s next timestamp ∧
        PollLiveStateByRows tcp udp api live initial next.ifaceState next.sockets control' joined')
    (headline : ∀ {s : State} {control final},
      PollLiveStateByRows tcp udp api live initial s.ifaceState s.sockets control final → rfc final)
    (seq : PollSequence driver tcp udp start calls out)
    (stateInv : PollLiveStateByRows tcp udp api live initial
      start.ifaceState start.sockets control joined) :
    ∃ controlOut final,
      PollSequenceTraces driver tcp udp start calls out ∧
      PollLiveStateByRows tcp udp api live initial
        out.ifaceState out.sockets controlOut final ∧
      rfc final := by
  induction seq generalizing control joined with
  | nil s =>
    exact ⟨control, joined, .nil s, stateInv, headline (s := s) stateInv⟩
  | cons returned _ ih =>
    obtain ⟨controlMid, joinedMid, trace, midLive⟩ := step stateInv returned
    obtain ⟨controlOut, final, tail, outLive, result⟩ := ih midLive
    exact ⟨controlOut, final, .cons trace tail, outLive, result⟩

/-- Multi-poll induction from any `PollLiveStateByRows`: every poll in the
sequence preserves all 7 fields of `PollLiveStateByRows`, accumulates ordered
RX/TX device traces, extends `PollReach`, and satisfies `rfc final`. -/
theorem poll_sequence_step_induction_of
    {QU AU : Type} {udpApi : Api (fictionet_layer_udp.Udp UM U P Rows Addr) QU AU}
    {Q A : Type} {api : Api Layers Q A}
    {deviceMtu : U32} {initial joined : Layers} {start out : State} {control : Control}
    {calls : List (time.Instant × iface.PollResult)}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {rfc : Layers → Prop}
    (hTRows : RowsLawful rowOps)
    (embedClosing : ∀ {before after},
      PollReach tcp udp (pollTcpCallsWithIdle tcp udp deviceMtu udpApi) before after →
      PollReach tcp udp api before after)
    (receipts : PollStepReceiptsOf driver tcp udp api initial live)
    (headline : ∀ final, PollReach tcp udp api initial final → rfc final)
    (seq : PollSequence driver tcp udp start calls out)
    (stateInv : PollLiveStateByRows tcp udp api live initial
      start.ifaceState start.sockets control joined) :
    ∃ controlOut final,
      PollSequenceTraces driver tcp udp start calls out ∧
      PollLiveStateByRows tcp udp api live initial
        out.ifaceState out.sockets controlOut final ∧
      rfc final := by
  apply poll_sequence_step_induction_of_local ?_ (fun settled => headline _ settled.prior) seq stateInv
  intro _ _ _ _ _ _ state returned
  obtain ⟨controlOut, final, trace, settled, _⟩ :=
    pollLiveStateByRows_step_of hTRows embedClosing receipts headline state returned
  exact ⟨controlOut, final, trace, settled⟩

/-- Fold subsequent polls in the calls of `PollStepReceipts`. -/
theorem poll_sequence_step_induction
    {QU AU : Type} {udpApi : Api (fictionet_layer_udp.Udp UM U P Rows Addr) QU AU}
    {deviceMtu : U32} {initial joined : Layers} {start out : State} {control : Control}
    {calls : List (time.Instant × iface.PollResult)}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {rfc : Layers → Prop}
    (hTRows : RowsLawful rowOps)
    (receipts : PollStepReceipts driver tcp udp udpApi deviceMtu initial live)
    (headline : ∀ final, PollReach tcp udp (chainTransportIdleApi tcp udp (pollTcpCallsWithIdle tcp udp deviceMtu udpApi)) initial final → rfc final)
    (seq : PollSequence driver tcp udp start calls out)
    (stateInv : PollLiveStateByRows tcp udp (chainTransportIdleApi tcp udp (pollTcpCallsWithIdle tcp udp deviceMtu udpApi)) live initial
      start.ifaceState start.sockets control joined) :
    ∃ controlOut final,
      PollSequenceTraces driver tcp udp start calls out ∧
      PollLiveStateByRows tcp udp (chainTransportIdleApi tcp udp (pollTcpCallsWithIdle tcp udp deviceMtu udpApi)) live initial
        out.ifaceState out.sockets controlOut final ∧
      rfc final :=
  poll_sequence_step_induction_of hTRows (fun closing => closing.withTransportIdleCalls) receipts headline seq stateInv

/-- Fold native poll sequences through configured entry, egress, and closing. -/
theorem poll_sequence_addressed_config
    {deviceMtu : U32} {allowTcp : Bool} {initial joined : Layers} {start out : State} {control : Control}
    {calls : List (time.Instant × iface.PollResult)}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {rfc : Layers → Prop}
    (hTRows : RowsLawful rowOps)
    (receipts : PollStepReceiptsOf driver tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial live)
    (headline : ∀ final, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final → rfc final)
    (seq : PollSequence driver tcp udp start calls out)
    (stateInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) live initial
      start.ifaceState start.sockets control joined) :
    ∃ controlOut final,
      PollSequenceTraces driver tcp udp start calls out ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) live initial
        out.ifaceState out.sockets controlOut final ∧
      rfc final :=
  poll_sequence_step_induction_of hTRows (fun ran => with_addressed_config_api ran allowTcp) receipts headline seq stateInv

/-- Start the configured poll sequence with a live predicate on the actual
constructed native and joined state. UDP readiness follows from construction. -/
theorem poll_sequence_addressed_config_of_new_with_live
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
    {udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Sockets} {out : State}
    {calls : List (time.Instant × iface.PollResult)} {rfc : Layers → Prop}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    (tcpRows : RowsLawful rowOps) (udpRows : RowsLawful udpRowOps)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ deviceMtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpLayer))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpLayer, udpEntries) caps =
      ok (.Ok ss))
    (startedLive : PrefixUdp.socketReady udp ss → live s ss initControl (joinedView s ss initControl))
    (receipts : PollStepReceiptsOf driver tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (joinedView s ss initControl) live)
    (headline : ∀ final, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (joinedView s ss initControl) final → rfc final)
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    ∃ control final,
      dev' = dev ∧ PollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
        live (joinedView s ss initControl)
        out.ifaceState out.sockets control final ∧ rfc final := by
  have sockets := initial_sockets_of_new tcpRows udpRows startTcp installed onDevice startUdp sockNew
  have ready : PrefixUdp.socketReady udp ss := ⟨sockets.udpCount, sockets.udpNoNamed⟩
  obtain ⟨device, _, initial, _, _, _⟩ := pollLiveState_of_new
    (api := openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
    (live := live)
    tcpRows udpRows ifaceNew startTcp installed onDevice startUdp sockNew (startedLive ready)
  obtain ⟨control, final, trace, state, proof⟩ :=
    poll_sequence_addressed_config tcpRows receipts headline seq initial
  exact ⟨control, final, device, trace, state, proof⟩

/-- Start the configured poll sequence from the actual interface and socket
constructors. UDP readiness and empty path notices follow from construction. -/
theorem poll_sequence_addressed_config_of_new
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
    {udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Sockets} {out : State}
    {calls : List (time.Instant × iface.PollResult)} {rfc : Layers → Prop}
    (tcpRows : RowsLawful rowOps) (udpRows : RowsLawful udpRowOps)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ deviceMtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpLayer))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpLayer, udpEntries) caps =
      ok (.Ok ss))
    (receipts : PollStepReceiptsOf driver tcp udp (openPollAddressedConfigApi tcp udp deviceMtu)
      (joinedView s ss initControl) (fun _ sockets _ _ => PrefixUdp.socketReady udp sockets))
    (headline : ∀ final, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu)
      (joinedView s ss initControl) final → rfc final)
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    ∃ control final,
      dev' = dev ∧ PollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu)
        (fun _ sockets _ _ => PrefixUdp.socketReady udp sockets) (joinedView s ss initControl)
        out.ifaceState out.sockets control final ∧ rfc final :=
  poll_sequence_addressed_config_of_new_with_live tcpRows udpRows ifaceNew startTcp installed onDevice
    startUdp sockNew (fun ready => ready) receipts headline seq

/-- End-to-end multi-poll theorem from construction (`InterfaceOf::new` +
`SocketSet::new`): for an arbitrary finite sequence of `InterfaceOf::poll`
calls, discharges all 7 initial premises at construction, preserves all 7
premises of `PollLiveStateByRows` at every step (using only standard storage
and constructor laws, zero `closingRelated` and zero storage extensionality),
accumulates the complete ordered per-poll RX/TX device traces, extends
`PollReach` over `openPollTransportIdleApi`, and yields the full composed whole-stack RFC
theorem (`open_poll_reach_joined`). -/
theorem poll_sequence_reaches_and_rfc
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev0 : D} {initNow : time.Instant} {s0 : iface.InterfaceOf R MB}
    {id : U32} {tcpEntries : TE} {udpEntries : UE} {caps : sockets.Capacities}
    {ss0 : Sockets} {out : State} {calls : List (time.Instant × iface.PollResult)}
    (linkCfg : fictionet_layer_link.memory.Config) (linkArenas : ArrayLinkArenas)
    (medium : fictionet_layer_link.Medium) (linkAddr : Std.Array U8 6#usize)
    (deviceMtu : Std.U32)
    (hA4 : SliceLawful (ipMem).coreconvertAsRefSelf_Addresses4SliceCidr4Inst (ipMem).coreconvertAsMutSelf_Addresses4SliceCidr4Inst)
    (hA6 : SliceLawful (ipMem).coreconvertAsRefSelf_Addresses6SliceCidr6Inst (ipMem).coreconvertAsMutSelf_Addresses6SliceCidr6Inst)
    (hR4 : SliceLawful (ipMem).coreconvertAsRefSelf_Routes4SliceRoute4Inst (ipMem).coreconvertAsMutSelf_Routes4SliceRoute4Inst)
    (hR6 : SliceLawful (ipMem).coreconvertAsRefSelf_Routes6SliceRoute6Inst (ipMem).coreconvertAsMutSelf_Routes6SliceRoute6Inst)
    (hSl : SliceLawful (ipMem).coreconvertAsRefSelf_SlotsSliceSlotInst (ipMem).coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : SliceLawful (ipMem).coreconvertAsRefSelf_ReassemblySliceU8Inst (ipMem).coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hMs : SliceLawful (ipMem).coreconvertAsRefSelf_MessagesSliceMessageInst (ipMem).coreconvertAsMutSelf_MessagesSliceMessageInst)
    (hMb : SliceLawful (ipMem).coreconvertAsRefSelf_MessageBytesSliceU8Inst (ipMem).coreconvertAsMutSelf_MessageBytesSliceU8Inst)
    (hP4 : SliceLawful (ipMem).coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst (ipMem).coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst)
    (hP6 : SliceLawful (ipMem).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst (ipMem).coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst)
    (ipCfg : fictionet_layer_ip.Config) (ipLimits : fictionet_layer_ip.memory.Limits)
    (ipArenas : StackEffect.StackIpArenas R MB)
    (addrs4 : Slice fictionet_layer_ip.Cidr4) (addrs6 : Slice fictionet_layer_ip.Cidr6)
    (groups4 : Slice U32) (groups6 : Slice U128)
    (hTBuf : SliceLawful (Tcp).coreconvertAsRefSelf_BufferSliceU8Inst (Tcp).coreconvertAsMutSelf_BufferSliceU8Inst)
    (hTRuns : SliceLawful (Tcp).coreconvertAsRefSelf_RunsSliceRunInst (Tcp).coreconvertAsMutSelf_RunsSliceRunInst)
    (hTRows : RowsLawful rowOps)
    (hTOwed : SliceLawful (Tcp).coreconvertAsRefSelf_OwedSliceOwedInst (Tcp).coreconvertAsMutSelf_OwedSliceOwedInst)
    (tcpCfg : fictionet_layer_tcp.memory.Config) (tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O)
    (tcpKey : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (hUM : SliceLawful (Udp).coreconvertAsRefSelf_MetaSliceMetaInst (Udp).coreconvertAsMutSelf_MetaSliceMetaInst)
    (hUP : SliceLawful (Udp).coreconvertAsRefSelf_PayloadSliceU8Inst (Udp).coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hURows : RowsLawful udpRowOps)
    (udpCfg : fictionet_layer_udp.memory.Config) (udpHost : fictionet_layer_udp.memory.HostConfig)
    (udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr)
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr}
    (hIfaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev initNow = ok (some s0, dev0))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ deviceMtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpLayer))
    (hSockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpLayer, udpEntries) caps =
      ok (.Ok ss0))
    (startLink : fictionet_layer_link.Link.new arrayLinkMem linkCfg linkArenas medium linkAddr
      linkSources deviceMtu = ok (some (joinedView s0 ss0 initControl).lower.lower))
    (startIp : fictionet_layer_ip.Ip.build ipMem ipCfg ipLimits ipArenas addrs4 addrs6
      groups4 groups6 = ok (some (joinedView s0 ss0 initControl).lower.upper))
    (live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop)
    (hInitLive : live s0 ss0 initControl (joinedView s0 ss0 initControl))
    (receipts : PollStepReceipts driver tcp udp
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp)) deviceMtu
      (joinedView s0 ss0 initControl) live)
    (seq : PollSequence driver tcp udp ⟨s0, dev0, ss0⟩ calls out) :
    let initial := joinedView s0 ss0 initControl
    let r₁ := _root_.Link.Calls.rfc
      (_root_.Link.Calls.linkLayerConfig linkAddr linkSources.nd
        (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
        fictionet_layer_link.nd.sample_from fictionet_layer_link.KEEP_MS
        linkCfg.unreachable_ms linkCfg.upward_notices fictionet_layer_link.nd.REACHABLE_TIME_MS
        (_root_.Link.Calls.linkRouterPlaces
          arrayLinkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst linkArenas.routers6)
        deviceMtu)
    let r₂ := IpLayerTop.ipRfcIds4 ipCfg
      (RfcFormIpReading.ipHostsOf ipCfg.gateway4 ipCfg.gateway6 ipCfg.hop_limit ipCfg.mtu
        ipCfg.reassembly_timeout_ms ipCfg.loopback
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val)
    let r₃ := TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg deviceMtu tcpKey cookieKey
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> (Udp).AddressListInst.ipv4 udpArenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> (Udp).AddressListInst.ipv6 udpArenas.addresses) []
    let s4 := Udp.Host.readOr
      (fictionet_layer_udp.source4_of (Udp).AddressListInst udpHost.source4 udpArenas.addresses) udpHost.source4
    let r₄ := UdpLayerTop.udpPullForm
      (Udp.Host.udpLayerFacts s4 udpHost.source6 v4 v6 udpHost.size4_max udpHost.size6_max
        udpCfg.payload_bytes udpHost.ephemeral_key
        (Udp.Host.udpSlotCount (Udp).fictionet_corelayerRowsSelf_RowsSocketInst udpArenas.rows)
        fictionet_layer_udp.ephemeral_draw)
    ∃ controlOut final,
      dev0 = dev ∧
      PollSequenceTraces driver tcp udp ⟨s0, dev0, ss0⟩ calls out ∧
      PollLiveStateByRows tcp udp (openPollTransportIdleApi tcp udp deviceMtu) live initial
        out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollTransportIdleApi tcp udp deviceMtu) initial final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Machines.Calls.Joined r₁ _root_.Link.Calls.linkReading r₂ RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ RfcFormIpReading.ipReading r₃ TcpLayerTopJoin.tcpReadingWithSettle
          r₄ UdpLayerTop.udpPullReading ipUpRouted final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  obtain ⟨hDev, _, hInitByRows, _, _, hSockFacts⟩ :=
    pollLiveState_of_new (api := openPollTransportIdleApi tcp udp deviceMtu) (live := live)
      hTRows hURows hIfaceNew startTcp installed onDevice startUdp hSockNew hInitLive
  have hOnDev0 : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ deviceMtu =
      ok (joinedView s0 ss0 initControl).upper.first := by
    change fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ deviceMtu = ok ss0.tcp.host
    rw [hSockFacts.tcpHostEq]; exact onDevice
  have hStartUdp0 : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas =
      ok (some (joinedView s0 ss0 initControl).upper.second) := by
    change fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some ss0.udp.udp)
    rw [hSockFacts.udpLayerEq]; exact startUdp
  obtain ⟨controlOut, final, hTraces, hOutInv, hRfc⟩ :=
    poll_sequence_step_induction hTRows receipts
      (fun final run =>
        open_poll_reach_joined linkCfg linkArenas medium linkAddr linkSources deviceMtu
          hA4 hA6 hR4 hR6 hSl hRe hMs hMb hP4 hP6 ipCfg ipLimits ipArenas addrs4 addrs6 groups4 groups6
          hTBuf hTRuns hTRows hTOwed tcpCfg tcpArenas tcpKey cookieKey hUM hUP hURows udpCfg udpHost udpArenas
          startLink startIp startTcp installed hOnDev0 hStartUdp0 run)
      seq hInitByRows
  exact ⟨controlOut, final, hDev, hTraces, hOutInv, hOutInv.prior, hRfc⟩

#print axioms pollLiveState_of_new
#print axioms pollLiveState_prefixLive_of_new
#print axioms pollLiveState_first_step
#print axioms pollLiveStateByRows_step_of
#print axioms pollLiveStateByRows_step_of_native_closing
#print axioms pollLiveStateByRows_step
#print axioms poll_sequence_step_induction_of_local
#print axioms poll_sequence_step_induction_of
#print axioms poll_sequence_step_induction
#print axioms PollStepReceiptsOf.of_configured_prefix
#print axioms PollStepReceiptsOf.of_configured_prefix_with_network
#print axioms poll_sequence_addressed_config
#print axioms poll_sequence_addressed_config_of_new_with_live
#print axioms poll_sequence_addressed_config_of_new
#print axioms poll_sequence_reaches_and_rfc

end StackGlue.Poll
