import StackProofs.Top.Glue.PollOpenReach
import StackProofs.Top.Glue.PollStateInvariant
import StackProofs.Top.Glue.PollHistoryComposition

/-! The public poll refines Link and IP joined below the TCP/UDP pair, the
nesting used by the native receive and egress paths. When Link consumes a
frame, native poll unblocks both IP and the transports. Putting Link below
an IP-and-transports chain forwards that unblock only to the transports,
which can leave IP's deferral in place. The interface theorem uses the
same nesting and writebacks as public poll. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls StackHeadlineJoin StackIpTold StackIpLessons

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
    (entry : PrefixConfigBridge tcp udp (openPollTransportIdleApi tcp udp deviceMtu) initial live)
    (inv : Input → Point → Prop)
    (entered : ∀ {input : Input} {control' : Control} {joined' : Layers},
      EgressEntryInv tcp udp live control input control' joined' →
      inv input ⟨input.state, control', joined'⟩)
    (egress : ∀ input udpEmpty tcpIdle, pollBeforeEgress driver tcp udp start timestamp = ok input →
      EgressHistorySpec driver input.now tcp udp input.isIp udpEmpty tcpIdle
        (openPollTransportIdleApi tcp udp deviceMtu) initial (inv input))
    (pull : ∀ input, pollBeforeEgress driver tcp udp start timestamp = ok input →
      PullEnters tcp udp (openPollTransportIdleApi tcp udp deviceMtu) initial input.state.ifaceState.cx
        (inv input) (inv input))
    (related : Related start.ifaceState start.sockets control joined)
    (prior : PollReach tcp udp (openPollTransportIdleApi tcp udp deviceMtu) initial joined)
    (lastNowLeMax : start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (clockMicros : fictionet_core.clock.micros_to_ms start.ifaceState.now.micros = ok start.ifaceState.stack.last_now)
    (linkDue : start.ifaceState.stack.link_due.val =
      min start.ifaceState.stack.link.due.val start.ifaceState.stack.link.arp_due.val)
    (quiet : start.sockets.tcp.host.too_big = none ∧ start.sockets.udp.udp.too_big = none)
    (startLive : live start.ifaceState start.sockets control joined)
    (closingRelated : ∀ (input : Input) (point : Point), inv input point →
      RelatedByRows rowOps point.concrete.ifaceState point.concrete.sockets point.control point.joined)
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
    let r₂ := FictionetSpec.Ip.Host.Whole.wholeExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
      (FictionetSpec.Ip.Ipv4IdentificationCounted (IpLayerTop.ipIdCounter ipCfg))
      (RfcFormIpReading.ipHostsOf ipCfg.gateway4 ipCfg.gateway6 ipCfg.hop_limit ipCfg.mtu
        ipCfg.reassembly_timeout_ms ipCfg.loopback
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val)
      IpLayerHost.ipChoices
    let r₃ := TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg deviceMtu tcpKey cookieKey
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> (Udp).AddressListInst.ipv4 udpArenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> (Udp).AddressListInst.ipv6 udpArenas.addresses) []
    let s4 := Udp.Host.readOr
      (fictionet_layer_udp.source4_of (Udp).AddressListInst udpHost.source4 udpArenas.addresses) udpHost.source4
    let r₄ := UdpLayerTop.udpPullForm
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
      PollReach tcp udp (openPollTransportIdleApi tcp udp deviceMtu) initial final ∧
      RelatedByRows rowOps out.ifaceState out.sockets controlOut final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Machines.Calls.Joined r₁ _root_.Link.Calls.linkReading r₂ RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ RfcFormIpReading.ipReading r₃ TcpLayerTopJoin.tcpReadingWithSettle
          r₄ UdpLayerTop.udpPullReading ipUpRouted final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  refine public_poll_history_of_live_receipts live entry inv entered egress pull related prior lastNowLeMax
    clockMicros linkDue quiet startLive ?_ ?_ returned
  · intro input point swept invariant reach sweep ifaceEq
    obtain ⟨final, _, reached, kept, _⟩ :=
      finish_egress_poll_reaches_with_lifted_calls (deviceMtu := deviceMtu)
        (udpApi := UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp)) hTRows
        (fun closing => closing.withTransportIdleCalls) reach (closingRelated input point invariant) sweep ifaceEq
    exact ⟨final, reached, kept⟩
  · intro final run
    exact open_poll_reach_joined linkCfg linkArenas medium linkAddr linkSources deviceMtu
      hA4 hA6 hR4 hR6 hSl hRe hMs hMb hP4 hP6 ipCfg ipLimits ipArenas addrs4 addrs6 groups4 groups6
      hTBuf hTRuns hTRows hTOwed tcpCfg tcpArenas tcpKey cookieKey hUM hUP hURows udpCfg udpHost udpArenas
      startLink startIp startTcp installed onDevice startUdp run

/-- Package the 7 initial premises of `public_poll_history_joined_open_api` into a single `PollLiveState` argument. -/
theorem poll_headline_of_live_state
    {initial joined : Layers} {start out : State} {control : Control}
    {timestamp : time.Instant} {answer : iface.PollResult}
    (linkCfg : fictionet_layer_link.memory.Config) (linkArenas : ArrayLinkArenas)
    (medium : fictionet_layer_link.Medium) (linkAddr : Std.Array U8 6#usize)
    (linkSources : fictionet_layer_link.Sources) (deviceMtu : Std.U32)
    (hA4 : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_Addresses4SliceCidr4Inst (ipMem).coreconvertAsMutSelf_Addresses4SliceCidr4Inst)
    (hA6 : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_Addresses6SliceCidr6Inst (ipMem).coreconvertAsMutSelf_Addresses6SliceCidr6Inst)
    (hR4 : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_Routes4SliceRoute4Inst (ipMem).coreconvertAsMutSelf_Routes4SliceRoute4Inst)
    (hR6 : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_Routes6SliceRoute6Inst (ipMem).coreconvertAsMutSelf_Routes6SliceRoute6Inst)
    (hSl : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_SlotsSliceSlotInst (ipMem).coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_ReassemblySliceU8Inst (ipMem).coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hMs : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_MessagesSliceMessageInst (ipMem).coreconvertAsMutSelf_MessagesSliceMessageInst)
    (hMb : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_MessageBytesSliceU8Inst (ipMem).coreconvertAsMutSelf_MessageBytesSliceU8Inst)
    (hP4 : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst (ipMem).coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst)
    (hP6 : Machines.Storage.SliceLawful (ipMem).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst (ipMem).coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst)
    (ipCfg : fictionet_layer_ip.Config) (ipLimits : fictionet_layer_ip.memory.Limits)
    (ipArenas : StackEffect.StackIpArenas R MB)
    (addrs4 : Slice fictionet_layer_ip.Cidr4) (addrs6 : Slice fictionet_layer_ip.Cidr6)
    (groups4 : Slice U32) (groups6 : Slice U128)
    (hTBuf : Machines.Storage.SliceLawful (Tcp).coreconvertAsRefSelf_BufferSliceU8Inst (Tcp).coreconvertAsMutSelf_BufferSliceU8Inst)
    (hTRuns : Machines.Storage.SliceLawful (Tcp).coreconvertAsRefSelf_RunsSliceRunInst (Tcp).coreconvertAsMutSelf_RunsSliceRunInst)
    (hTRows : Machines.Storage.RowsLawful (Tcp).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hTOwed : Machines.Storage.SliceLawful (Tcp).coreconvertAsRefSelf_OwedSliceOwedInst (Tcp).coreconvertAsMutSelf_OwedSliceOwedInst)
    (tcpCfg : fictionet_layer_tcp.memory.Config) (tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O)
    (tcpKey : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (hUM : Machines.Storage.SliceLawful (Udp).coreconvertAsRefSelf_MetaSliceMetaInst (Udp).coreconvertAsMutSelf_MetaSliceMetaInst)
    (hUP : Machines.Storage.SliceLawful (Udp).coreconvertAsRefSelf_PayloadSliceU8Inst (Udp).coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hURows : Machines.Storage.RowsLawful (Udp).fictionet_corelayerRowsSelf_RowsSocketInst)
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
    (entry : PrefixConfigBridge tcp udp (openPollTransportIdleApi tcp udp deviceMtu) initial live)
    (inv : Input → Point → Prop)
    (entered : ∀ {input : Input} {control' : Control} {joined' : Layers},
      EgressEntryInv tcp udp live control input control' joined' →
      inv input ⟨input.state, control', joined'⟩)
    (egress : ∀ input udpEmpty tcpIdle, pollBeforeEgress driver tcp udp start timestamp = ok input →
      EgressHistorySpec driver input.now tcp udp input.isIp udpEmpty tcpIdle
        (openPollTransportIdleApi tcp udp deviceMtu) initial (inv input))
    (pull : ∀ input, pollBeforeEgress driver tcp udp start timestamp = ok input →
      PullEnters tcp udp (openPollTransportIdleApi tcp udp deviceMtu) initial input.state.ifaceState.cx
        (inv input) (inv input))
    (stateInv : PollLiveState tcp udp (openPollTransportIdleApi tcp udp deviceMtu) live initial
      start.ifaceState start.sockets control joined)
    (closingRelated : ∀ (input : Input) (point : Point), inv input point →
      RelatedByRows rowOps point.concrete.ifaceState point.concrete.sockets point.control point.joined)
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
    ∃ input rx tx controlOut final,
      pollBeforeEgress driver tcp udp start timestamp = ok input ∧
      RxDeviceTrace driver input.now start.dev rx input.state.dev ∧
      input.received = !rx.isEmpty ∧
      TxDeviceTrace driver input.now input.state.dev tx out.dev ∧
      PollReach tcp udp (openPollTransportIdleApi tcp udp deviceMtu) initial final ∧
      RelatedByRows rowOps out.ifaceState out.sockets controlOut final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Machines.Calls.Joined r₁ _root_.Link.Calls.linkReading r₂ RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ RfcFormIpReading.ipReading r₃ TcpLayerTopJoin.tcpReadingWithSettle
          r₄ UdpLayerTop.udpPullReading ipUpRouted final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H :=
  public_poll_history_joined_open_api linkCfg linkArenas medium linkAddr linkSources deviceMtu
    hA4 hA6 hR4 hR6 hSl hRe hMs hMb hP4 hP6 ipCfg ipLimits ipArenas addrs4 addrs6 groups4 groups6
    hTBuf hTRuns hTRows hTOwed tcpCfg tcpArenas tcpKey cookieKey hUM hUP hURows udpCfg udpHost udpArenas
    startLink startIp startTcp installed onDevice startUdp live entry inv entered egress pull
    stateInv.related stateInv.prior stateInv.lastNowLeMax stateInv.clockMicros stateInv.linkDue
    stateInv.quiet stateInv.startLive closingRelated returned

#print axioms public_poll_history_joined_open_api
#print axioms poll_headline_of_live_state

end StackGlue.Poll
