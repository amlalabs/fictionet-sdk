import StackProofs.Top.HeadlineJoin
import StackProofs.Effect.Stack.New
import StackProofs.Top.Glue.PollHistoryComposition
import StackProofs.Top.Glue.PollStackReach

/-! Apply the whole-stack RFC theorems to the histories of a returned poll. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_core
open Machines.Calls StackHeadlineJoin StackIpTold StackIpLessons
open scoped TcpLayerTop
open StackDriven.Prepare (networkTakes)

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

local notation "ipMem" => StackEffect.Tx.ipMem R MB
local notation "UdpQuery" => fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8
local notation "UdpAnswer" => Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
  fictionet_interface_datagrams.IcmpMessage) × Slice U8

/-- The existing open TCP and UDP calls at the interface boundary. -/
abbrev openPollApi
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) : Api Layers
      (layer.Either (fictionet_interface_streams.tcp.TcpHostCall × Slice U8) UdpQuery)
      (layer.Either (fictionet_interface_streams.tcp.TcpHostAnswer × List U8) UdpAnswer) :=
  chainApi (pairApi (tcpHostApiOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
    (udpApi udp.fictionet_layer_udpmemoryMemoryInst))

/-- Apply the open-API whole-stack proof in the interface's chain shape.
The named receipts cover native entry, scheduling and the closing sweep. -/
theorem public_poll_history_joined_open_api
    {initial joined : Layers} {start out : State} {control : Control}
    {timestamp : time.Instant} {answer : iface.PollResult}
    (linkCfg : fictionet_layer_link.memory.Config)
    (linkArenas : ArrayLinkArenas)
    (medium : fictionet_layer_link.Medium)
    (linkAddr : Std.Array U8 6#usize)
    (linkSources : fictionet_layer_link.Sources)
    (deviceMtu : Std.U32)
    (hA4 : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_Addresses4SliceCidr4Inst
      (ipMem).coreconvertAsMutSelf_Addresses4SliceCidr4Inst)
    (hA6 : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_Addresses6SliceCidr6Inst
      (ipMem).coreconvertAsMutSelf_Addresses6SliceCidr6Inst)
    (hR4 : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_Routes4SliceRoute4Inst
      (ipMem).coreconvertAsMutSelf_Routes4SliceRoute4Inst)
    (hR6 : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_Routes6SliceRoute6Inst
      (ipMem).coreconvertAsMutSelf_Routes6SliceRoute6Inst)
    (hSl : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_SlotsSliceSlotInst
      (ipMem).coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_ReassemblySliceU8Inst
      (ipMem).coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hMs : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_MessagesSliceMessageInst
      (ipMem).coreconvertAsMutSelf_MessagesSliceMessageInst)
    (hMb : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_MessageBytesSliceU8Inst
      (ipMem).coreconvertAsMutSelf_MessageBytesSliceU8Inst)
    (hP4 : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst
      (ipMem).coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst)
    (hP6 : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst
      (ipMem).coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst)
    (ipCfg : fictionet_layer_ip.Config)
    (ipLimits : fictionet_layer_ip.memory.Limits)
    (ipArenas : StackEffect.StackIpArenas R MB)
    (addrs4 : Slice fictionet_layer_ip.Cidr4)
    (addrs6 : Slice fictionet_layer_ip.Cidr6)
    (groups4 : Slice U32)
    (groups6 : Slice U128)
    (hTBuf : Machines.Storage.SliceLawful (Tcp).coreconvertAsRefSelf_BufferSliceU8Inst
      (Tcp).coreconvertAsMutSelf_BufferSliceU8Inst)
    (hTRuns : Machines.Storage.SliceLawful (Tcp).coreconvertAsRefSelf_RunsSliceRunInst
      (Tcp).coreconvertAsMutSelf_RunsSliceRunInst)
    (hTRows : Machines.Storage.RowsLawful (Tcp).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hTOwed : Machines.Storage.SliceLawful (Tcp).coreconvertAsRefSelf_OwedSliceOwedInst
      (Tcp).coreconvertAsMutSelf_OwedSliceOwedInst)
    (tcpCfg : fictionet_layer_tcp.memory.Config)
    (tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O)
    (tcpKey : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey)
    (hUM : Machines.Storage.SliceLawful (Udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (Udp).coreconvertAsMutSelf_MetaSliceMetaInst)
    (hUP : Machines.Storage.SliceLawful (Udp).coreconvertAsRefSelf_PayloadSliceU8Inst
      (Udp).coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hURows : Machines.Storage.RowsLawful (Udp).fictionet_corelayerRowsSelf_RowsSocketInst)
    (udpCfg : fictionet_layer_udp.memory.Config)
    (udpHost : fictionet_layer_udp.memory.HostConfig)
    (udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr)
    (startLink : fictionet_layer_link.Link.new arrayLinkMem linkCfg linkArenas medium linkAddr
      linkSources deviceMtu = ok (some initial.lower.lower))
    (startIp : fictionet_layer_ip.Ip.build ipMem ipCfg ipLimits ipArenas addrs4 addrs6
      groups4 groups6 = ok (some initial.lower.upper))
    {tcp₀ tcp₁ : fictionet_layer_tcp.Tcp TM B G C O}
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ deviceMtu = ok initial.upper.first)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas =
      ok (some initial.upper.second))
    (live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop)
    (entry : PrefixConfigBridge tcp udp (openPollApi tcp udp deviceMtu) initial live)
    (inv : Input → Point → Prop)
    (entered : ∀ {input : Input} {control' : Control} {joined' : Layers},
      EgressEntryInv tcp udp live control input control' joined' →
      inv input ⟨input.state, control', joined'⟩)
    (egress : ∀ input tcpIdle, pollBeforeEgress driver tcp udp start timestamp = ok input →
      EgressQueueChoice tcp input.state input.udpEmpty tcpIdle →
      EgressHistorySpec driver input.now tcp udp input.isIp input.udpEmpty tcpIdle (openPollApi tcp udp deviceMtu) initial (inv input))
    (related : Related start.ifaceState start.sockets control joined)
    (prior : PollReach tcp udp (openPollApi tcp udp deviceMtu) initial joined)
    (lastNowLeMax : start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (clockMicros : facade.micros_to_ms start.ifaceState.now.micros = ok start.ifaceState.stack.last_now)
    (linkDue : start.ifaceState.stack.link_due.val =
      min start.ifaceState.stack.link.due.val start.ifaceState.stack.link.arp_due.val)
    (quiet : start.sockets.tcp.host.too_big = none ∧ start.sockets.udp.udp.too_big = none)
    (startLive : live start.ifaceState start.sockets control joined)
    (closingRelated : ∀ (input : Input) (point : Point), inv input point →
      RelatedByRows rowOps point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (networkIdle : ∀ (input : Input) (point : Point), inv input point →
      point.concrete.sockets.tcp.touched = true → point.concrete.sockets.tcp.pending = true →
      point.concrete.sockets.tcp.host.reports_owed = true →
      (networkTakes R MB).pull point.joined.lower point.concrete.sockets.tcp.now =
        ok (.Nothing, point.joined.lower))
    (udpNoop : ∀ (input : Input) (point : Point), inv input point →
      point.concrete.sockets.tcp.touched = true → point.concrete.sockets.tcp.pending = true →
      point.concrete.sockets.tcp.host.reports_owed = true →
      ∃ report, (StackDriven.udpTakes Udp).pull point.joined.upper.second point.concrete.sockets.tcp.now =
        ok (report, point.joined.upper.second))
    (settleCall : ∀ (j : Layers) (i : Usize) (nextHost : fictionet_layer_tcp.Tcp TM B G C O),
      PollReach tcp udp (openPollApi tcp udp deviceMtu) initial j →
      fictionet_layer_tcp.Tcp.settle Tcp j.upper.first i = ok (true, nextHost) →
      PollReach tcp udp (openPollApi tcp udp deviceMtu) j { j with upper := { j.upper with first := nextHost } })
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    let r₁ := _root_.Link.Calls.rfc
      (_root_.Link.Calls.linkLayerConfig linkAddr linkSources.nd
        (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
        fictionet_layer_link.nd.sample_from
        fictionet_layer_link.KEEP_MS
        linkCfg.unreachable_ms
        linkCfg.upward_notices
        fictionet_layer_link.nd.REACHABLE_TIME_MS
        (_root_.Link.Calls.linkRouterPlaces
          arrayLinkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst linkArenas.routers6)
        deviceMtu)
    let r₂ := FictionetSpec.Ip.Host.Whole.whole
      (RfcFormIpReading.ipHostsOf ipCfg.gateway4 ipCfg.gateway6 ipCfg.hop_limit ipCfg.mtu
        ipCfg.reassembly_timeout_ms ipCfg.loopback
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val)
      RfcFormIpReading.ipHostChoices
    let r₃ := TcpLayerTopJoin.openResolutionForm tcpCfg deviceMtu tcpKey cookieKey
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> (Udp).AddressListInst.ipv4 udpArenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> (Udp).AddressListInst.ipv6 udpArenas.addresses) []
    let s4 := Udp.Host.readOr
      (fictionet_layer_udp.source4_of (Udp).AddressListInst udpHost.source4 udpArenas.addresses) udpHost.source4
    let r₄ := Udp.Host.formWithResolution fictionet_interface_datagrams.IcmpMessage
      (Udp.Host.udpLayerFacts s4 udpHost.source6 v4 v6
        udpHost.size4_max udpHost.size6_max
        udpCfg.payload_bytes udpHost.ephemeral_key
        (Udp.Host.udpSlotCount (Udp).fictionet_corelayerRowsSelf_RowsSocketInst udpArenas.rows)
        fictionet_layer_udp.ephemeral_draw)
    ∃ input rx tx controlOut final,
      pollBeforeEgress driver tcp udp start timestamp = ok input ∧
      RxDeviceTrace driver input.now start.dev rx input.state.dev ∧
      input.received = !rx.isEmpty ∧
      TxDeviceTrace driver input.now input.state.dev tx out.dev ∧
      PollReach tcp udp (openPollApi tcp udp deviceMtu) initial final ∧
      RelatedByRows rowOps out.ifaceState out.sockets controlOut final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Machines.Calls.Joined r₁ _root_.Link.Calls.linkReading r₂ RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ RfcFormIpReading.ipReading r₃ TcpProtoSpec.HostCalls.tcpReading
          r₄ Udp.Host.udpResolutionReading ipUpRouted final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  refine public_poll_history_of_live_receipts live entry inv entered egress related prior lastNowLeMax
    clockMicros linkDue quiet startLive hTRows closingRelated networkIdle udpNoop settleCall ?_ returned
  intro final run
  exact iface_reach_joined_open_api linkCfg linkArenas medium linkAddr linkSources deviceMtu
    ipMem hA4 hA6 hR4 hR6 hSl hRe hMs hMb hP4 hP6 ipCfg ipLimits ipArenas addrs4 addrs6
    groups4 groups6 Tcp hTBuf hTRuns hTRows hTOwed tcpCfg tcpArenas tcpKey cookieKey
    Udp hUM hUP hURows udpCfg udpHost udpArenas startLink startIp startTcp installed onDevice startUdp run

#print axioms public_poll_history_joined_open_api

open fictionet_core fictionet_interface_datagrams fictionet_interface_packets

/-- Read the same four layer states in the stack's own chain shape.
That shape has its own reservations. -/
def pollStackView (joined : Layers) (linkPending : layer.Pending (Frame U32))
    (ipPending : layer.Pending (IpSend U32 Unit)) :
    layer.Chain StackDriven.LinkState
      (layer.Chain (StackDriven.IpState R MB) (TransportPair TM UM B G C O U P Rows Addr)
        (layer.Either layer.NoUnit layer.NoUnit) (IpSend U32 Unit) SendRefusal)
      (layer.Either layer.NoUnit layer.NoUnit) (Frame U32) SendRefusal :=
  ⟨joined.lower.lower, ⟨joined.lower.upper, joined.upper, ipPending⟩, linkPending⟩

/-- UDP's API with no open TCP calls, in the interface chain shape. -/
abbrev closedPollApi
    (_tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    Api Layers (layer.Either Empty UdpQuery) (layer.Either Empty UdpAnswer) :=
  chainApi (pairApi (Api.none (fictionet_layer_tcp.Tcp TM B G C O))
    (udpApi udp.fictionet_layer_udpmemoryMemoryInst))

/-- Apply the shipped stack theorem. The reachability bridge changes the
chain shape after the interface proof has handled TCP upper refusals. -/
theorem public_poll_history_joined_real
    {initial : Layers} {start out : State} {timestamp : time.Instant} {answer : iface.PollResult}
    {Secret : Type}
    (linkCfg : fictionet_layer_link.memory.Config)
    (linkArenas : ArrayLinkArenas)
    (medium : fictionet_layer_link.Medium)
    (linkAddr : Std.Array U8 6#usize)
    (linkSources : fictionet_layer_link.Sources)
    (deviceMtu : Std.U32)
    (hA4 : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_Addresses4SliceCidr4Inst
      (ipMem).coreconvertAsMutSelf_Addresses4SliceCidr4Inst)
    (hA6 : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_Addresses6SliceCidr6Inst
      (ipMem).coreconvertAsMutSelf_Addresses6SliceCidr6Inst)
    (hR4 : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_Routes4SliceRoute4Inst
      (ipMem).coreconvertAsMutSelf_Routes4SliceRoute4Inst)
    (hR6 : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_Routes6SliceRoute6Inst
      (ipMem).coreconvertAsMutSelf_Routes6SliceRoute6Inst)
    (hSl : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_SlotsSliceSlotInst
      (ipMem).coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_ReassemblySliceU8Inst
      (ipMem).coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hMs : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_MessagesSliceMessageInst
      (ipMem).coreconvertAsMutSelf_MessagesSliceMessageInst)
    (hMb : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_MessageBytesSliceU8Inst
      (ipMem).coreconvertAsMutSelf_MessageBytesSliceU8Inst)
    (hP4 : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst
      (ipMem).coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst)
    (hP6 : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst
      (ipMem).coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst)
    (ipCfg : fictionet_layer_ip.Config)
    (ipLimits : fictionet_layer_ip.memory.Limits)
    (ipArenas : StackEffect.StackIpArenas R MB)
    (addrs4 : Slice fictionet_layer_ip.Cidr4)
    (addrs6 : Slice fictionet_layer_ip.Cidr6)
    (groups4 : Slice U32)
    (groups6 : Slice U128)
    (cfgOf : Secret → TcpProtoSpec.LocalConfig) (secret : Secret) (tolPpm : Nat)
    (tcpCfg : TcpProtoSpec.EndpointConfig) (nTcp : Usize)
    (hOwed : lawfulOwedN Tcp)
    (hTcpRows : rowsOkN (Tcp).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hUM : Machines.Storage.SliceLawful (Udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (Udp).coreconvertAsMutSelf_MetaSliceMetaInst)
    (hUP : Machines.Storage.SliceLawful (Udp).coreconvertAsRefSelf_PayloadSliceU8Inst
      (Udp).coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hURows : Machines.Storage.RowsLawful (Udp).fictionet_corelayerRowsSelf_RowsSocketInst)
    (udpCfg : fictionet_layer_udp.memory.Config)
    (udpHost : fictionet_layer_udp.memory.HostConfig)
    (udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr)
    (startLink : fictionet_layer_link.Link.new arrayLinkMem linkCfg linkArenas medium linkAddr
      linkSources deviceMtu = ok (some initial.lower.lower))
    (startIp : fictionet_layer_ip.Ip.build ipMem ipCfg ipLimits ipArenas addrs4 addrs6
      groups4 groups6 = ok (some initial.lower.upper))
    (hTcpLen : initial.upper.first.owed_len = 0#usize)
    (hTcpCap : ∀ places,
      (Tcp).coreconvertAsRefSelf_OwedSliceOwedInst.as_ref initial.upper.first.owed = ok places →
      initial.upper.first.owed_start.val < places.length ∧ places.length + places.length ≤ Usize.max)
    (hTcpRep : initial.upper.first.reports_owed = false)
    (hTcpDef : initial.upper.first.deferred_mask = 0#u8)
    (hTcpClock : initial.upper.first.clock.val < fictionet_layer_tcp.seq.FAR.val - 1)
    (hTcpN : (Tcp).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count initial.upper.first.rows = ok nTcp)
    (hTcpClosed : ∀ i row, i.val < nTcp.val →
      (Tcp).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row initial.upper.first.rows i = ok (some row) →
      row.state = .Closed ∧ row.owes = false ∧ row.timers.wake = fictionet_layer_tcp.seq.FAR)
    (tcpLayout : fictionet_layer_tcp.memory.Config)
    (tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O)
    (tcpKey : Std.Array U8 32#usize)
    (tcpStart : fictionet_layer_tcp.Tcp TM B G C O)
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpLayout tcpArenas tcpKey = ok (some tcpStart))
    (tcpDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcpStart deviceMtu =
      ok initial.upper.first)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas =
      ok (some initial.upper.second))
    {initialLinkPending : layer.Pending (Frame U32)}
    {initialIpPending : layer.Pending (IpSend U32 Unit)}
    (stackReach : ∀ {final : Layers},
      PollReachNoTcpUpperRefusal tcp udp (closedPollApi tcp udp) initial final →
      ∃ linkPending ipPending,
        Reach (stackShapeT ipMem Tcp Udp)
          (chainApi (chainApi (pairApi (Api.none (fictionet_layer_tcp.Tcp TM B G C O)) (udpApi Udp))))
          (pairBackUp (fun _ _ => False) (fun _ _ => True))
          (pollStackView initial initialLinkPending initialIpPending)
          (pairSized (fun _ _ => True) (fun _ _ => True)) (pollStackView final linkPending ipPending))
    (inv : Input → Point → Prop)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple))
    (prefixMatch : ∀ input,
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      ∃ entryPt : Point,
        entryPt.concrete = input.state ∧
        PollReach tcp udp (closedPollApi tcp udp) initial entryPt.joined ∧
        inv input entryPt)
    (egressSpec : ∀ input tcpIdle,
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      EgressQueueChoice tcp input.state input.udpEmpty tcpIdle →
      EgressHistorySpec driver input.now tcp udp input.isIp input.udpEmpty tcpIdle (closedPollApi tcp udp) initial (inv input))
    (closingMatch : ∀ input (midPt : Point) swept,
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      inv input midPt →
      PollReach tcp udp (closedPollApi tcp udp) initial midPt.joined →
      sockets.upper.SocketSet.finish_egress_poll tcp udp midPt.concrete.sockets = ok (swept, out.sockets) →
      midPt.concrete.ifaceState = out.ifaceState →
      midPt.concrete.dev = out.dev →
      ∃ control final,
        PollReach tcp udp (closedPollApi tcp udp) midPt.joined final ∧
        RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
          out.ifaceState out.sockets control final) :
    let r₁ := _root_.Link.Calls.rfc
      (_root_.Link.Calls.linkLayerConfig linkAddr linkSources.nd
        (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
        fictionet_layer_link.nd.sample_from
        fictionet_layer_link.KEEP_MS
        linkCfg.unreachable_ms
        linkCfg.upward_notices
        fictionet_layer_link.nd.REACHABLE_TIME_MS
        (_root_.Link.Calls.linkRouterPlaces
          arrayLinkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst linkArenas.routers6)
        deviceMtu)
    let r₂ := FictionetSpec.Ip.Host.Whole.whole
      (RfcFormIpReading.ipHostsOf ipCfg.gateway4 ipCfg.gateway6 ipCfg.hop_limit ipCfg.mtu
        ipCfg.reassembly_timeout_ms ipCfg.loopback
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val)
      RfcFormIpReading.ipHostChoices
    let r₃ := TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage
      cfgOf secret tolPpm tcpCfg
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> (Udp).AddressListInst.ipv4 udpArenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> (Udp).AddressListInst.ipv6 udpArenas.addresses) []
    let s4 := Udp.Host.readOr
      (fictionet_layer_udp.source4_of (Udp).AddressListInst udpHost.source4 udpArenas.addresses) udpHost.source4
    let r₄ := Udp.Host.formWithResolution fictionet_interface_datagrams.IcmpMessage
      (Udp.Host.udpLayerFacts s4 udpHost.source6 v4 v6
        udpHost.size4_max udpHost.size6_max
        udpCfg.payload_bytes udpHost.ephemeral_key
        (Udp.Host.udpSlotCount (Udp).fictionet_corelayerRowsSelf_RowsSocketInst udpArenas.rows)
        fictionet_layer_udp.ephemeral_draw)
    ∃ input rx tx controlOut final,
      pollBeforeEgress driver tcp udp start timestamp = ok input ∧
      RxDeviceTrace driver input.now start.dev rx input.state.dev ∧
      input.received = !rx.isEmpty ∧
      TxDeviceTrace driver input.now input.state.dev tx out.dev ∧
      PollReach tcp udp (closedPollApi tcp udp) initial final ∧
      RelatedByRows rowOps out.ifaceState out.sockets controlOut final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Machines.Calls.Joined r₁ _root_.Link.Calls.linkReading r₂ RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ RfcFormIpReading.ipReading r₃ tcpReadingN
          r₄ Udp.Host.udpResolutionReading ipUpRouted final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  refine public_poll_history_and_rfc inv ?_ returned prefixMatch egressSpec closingMatch
  intro final run
  obtain ⟨_, _, stackRun⟩ := stackReach run.without_tcp_upper_refusals
  exact stack_reach_joined_real linkCfg linkArenas medium linkAddr linkSources deviceMtu
    ipMem hA4 hA6 hR4 hR6 hSl hRe hMs hMb hP4 hP6 ipCfg ipLimits ipArenas addrs4 addrs6
    groups4 groups6 Tcp cfgOf secret tolPpm tcpCfg nTcp hOwed hTcpRows
    Udp hUM hUP hURows udpCfg udpHost udpArenas startLink startIp hTcpLen hTcpCap hTcpRep
    hTcpDef hTcpClock hTcpN hTcpClosed tcpLayout tcpArenas tcpKey tcpStart startTcp tcpDevice startUdp
    stackRun

#print axioms public_poll_history_joined_real

end StackGlue.Poll
