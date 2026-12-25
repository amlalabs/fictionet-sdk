import StackProofs.Top.Glue.PollHeadline
import StackProofs.Top.Glue.PollEntryLive
import StackProofs.Top.Glue.PollCachedGuardsCore

/-! Unified 7-premise poll-entry invariant (`PollLiveState` and row-agreement
`PollLiveStateByRows`) matching `StackGlue.Poll.public_poll_history_joined_open_api`
verbatim, together with its interface/socket sub-invariants and Astra's 6-field
`PollPrefixLive` / `PollPrefixLiveByRows` shapes. -/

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

/-- Interface/network concrete invariants required at poll entry
(`PollHeadline.lean:124-127`). -/
structure PollIfaceInvariants (s : iface.InterfaceOf R MB) : Prop where
  lastNowLeMax : s.stack.last_now ≤ facade.MAX_INSTANT_MS
  clockMicros : fictionet_core.clock.micros_to_ms s.now.micros = ok s.stack.last_now
  linkDue : s.stack.link_due.val = min s.stack.link.due.val s.stack.link.arp_due.val

/-- Socket-set concrete invariants required at poll entry (`quiet` plus the
socket fields of Astra's `PrefixLive` predicate). -/
structure PollSocketEntryInvariants
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (ss : Sockets) : Prop where
  quiet : ss.tcp.host.too_big = none ∧ ss.udp.udp.too_big = none
  tcpCache : ∀ tick : U64, tick ≤ facade.MAX_INSTANT_MS → TcpDueCacheOk tcp ss.tcp tick
  udpCount : ∃ count,
    udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
      ss.udp.udp.rows = ok count
  udpNoNamed : UdpNoNamedEmpty udp ss.udp
  udpUnchosen : ss.udp.udp.chosen = core.num.Usize.MAX

/-- Alias for `PrefixLive` (`PollEntryLive.lean`), sharing the exact 6-field
entry predicate across constructor, entry, and induction proofs. -/
abbrev PollPrefixLive := @PrefixLive

/-- An expired `due_at = 0` satisfies `TcpDueCacheOk` at every timestamp. -/
theorem tcpDueCacheOk_of_due_at_zero
    {ts : sockets.tcp.TcpSockets TM TE B G C O}
    (hZero : ts.due_at = 0#u64) (tick : U64) :
    TcpDueCacheOk tcp ts tick := by
  left
  rw [hZero]
  exact Nat.zero_le _

/-- Build `PrefixLive` from `Related`, a layer invariant, and
`PollSocketEntryInvariants`. -/
theorem PollPrefixLive.of_socketEntry
    {layers : Layers → Prop} {s : iface.InterfaceOf R MB} {ss : Sockets}
    {control : Control} {joined : Layers}
    (hRel : Related s ss control joined)
    (hLay : layers joined)
    (hSock : PollSocketEntryInvariants tcp udp ss) :
    PrefixLive tcp udp layers s ss control joined :=
  ⟨hRel, hLay, fun tick _ hMax => hSock.tcpCache tick hMax,
    hSock.udpCount, hSock.udpNoNamed⟩

/-- Unified 7-premise poll-entry state invariant packaging ALL 7 initial
premises of `public_poll_history_joined_open_api` (`PollHeadline.lean:122-129`)
verbatim. -/
structure PollLiveState
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A)
    (live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop)
    (initial : Layers) (ifaceState : iface.InterfaceOf R MB)
    (sockets : Sockets) (control : Control) (joined : Layers) : Prop where
  related : Related ifaceState sockets control joined
  prior : PollReach tcp udp api initial joined
  lastNowLeMax : ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS
  clockMicros : fictionet_core.clock.micros_to_ms ifaceState.now.micros = ok ifaceState.stack.last_now
  linkDue : ifaceState.stack.link_due.val =
    min ifaceState.stack.link.due.val ifaceState.stack.link.arp_due.val
  quiet : sockets.tcp.host.too_big = none ∧ sockets.udp.udp.too_big = none
  startLive : live ifaceState sockets control joined

/-- Row-agreement counterpart of `PrefixLive` (using `RelatedByRows` per
`RULING_TCP_ROW_SEAM`, requiring no storage extensionality). -/
structure PollPrefixLiveByRows
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (layers : Layers → Prop)
    (s : iface.InterfaceOf R MB) (ss : Sockets) (control : Control) (joined : Layers) : Prop where
  related : RelatedByRows
    tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
    s ss control joined
  invariant : layers joined
  cache : ∀ tick : U64, s.stack.last_now.val ≤ tick.val → tick ≤ facade.MAX_INSTANT_MS →
    TcpDueCacheOk tcp ss.tcp tick
  udpCount : ∃ count,
    udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
      ss.udp.udp.rows = ok count
  udpNoNamed : UdpNoNamedEmpty udp ss.udp

/-- Upgrade `PrefixLive` to `PollPrefixLiveByRows` via `Related.byRows`. -/
theorem PollPrefixLive.toByRows
    {layers : Layers → Prop} {s : iface.InterfaceOf R MB} {ss : Sockets}
    {control : Control} {joined : Layers}
    (h : PrefixLive tcp udp layers s ss control joined) :
    PollPrefixLiveByRows tcp udp layers s ss control joined :=
  ⟨h.related.byRows, h.invariant, h.cache, h.udpCount, h.udpNoNamed⟩

/-- Row-agreement counterpart of `PollLiveState`: identical 7 fields with
`RelatedByRows` in place of exact `Related`, so multi-poll preservation relies
strictly on `RowsLawful` (zero extra storage laws). -/
structure PollLiveStateByRows
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A)
    (live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop)
    (initial : Layers) (ifaceState : iface.InterfaceOf R MB)
    (sockets : Sockets) (control : Control) (joined : Layers) : Prop where
  related : RelatedByRows
    tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
    ifaceState sockets control joined
  prior : PollReach tcp udp api initial joined
  lastNowLeMax : ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS
  clockMicros : fictionet_core.clock.micros_to_ms ifaceState.now.micros = ok ifaceState.stack.last_now
  linkDue : ifaceState.stack.link_due.val =
    min ifaceState.stack.link.due.val ifaceState.stack.link.arp_due.val
  quiet : sockets.tcp.host.too_big = none ∧ sockets.udp.udp.too_big = none
  startLive : live ifaceState sockets control joined

/-- Project `PollIfaceInvariants` from `PollLiveState`. -/
theorem PollLiveState.ifaceInvariants
    {Q A : Type} {api : Api Layers Q A}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {initial joined : Layers} {s : iface.InterfaceOf R MB} {ss : Sockets} {control : Control}
    (h : PollLiveState tcp udp api live initial s ss control joined) :
    PollIfaceInvariants s :=
  ⟨h.lastNowLeMax, h.clockMicros, h.linkDue⟩

/-- Project `RelatedByRows` from `PollLiveState`. -/
theorem PollLiveState.relatedByRows
    {Q A : Type} {api : Api Layers Q A}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {initial joined : Layers} {s : iface.InterfaceOf R MB} {ss : Sockets} {control : Control}
    (h : PollLiveState tcp udp api live initial s ss control joined) :
    RelatedByRows rowOps s ss control joined :=
  h.related.byRows

/-- Upgrade `PollLiveState` (exact `Related` at construction) to
`PollLiveStateByRows` via `Related.byRows` with zero extra storage laws. -/
theorem PollLiveState.toByRows
    {Q A : Type} {api : Api Layers Q A}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {initial joined : Layers} {s : iface.InterfaceOf R MB} {ss : Sockets} {control : Control}
    (h : PollLiveState tcp udp api live initial s ss control joined) :
    PollLiveStateByRows tcp udp api live initial s ss control joined :=
  ⟨h.related.byRows, h.prior, h.lastNowLeMax, h.clockMicros, h.linkDue, h.quiet, h.startLive⟩

/-- Construct `PollLiveState` from its modular parts. -/
theorem PollLiveState.of_parts
    {Q A : Type} {api : Api Layers Q A}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {initial joined : Layers} {s : iface.InterfaceOf R MB} {ss : Sockets} {control : Control}
    (hRel : Related s ss control joined)
    (hPrior : PollReach tcp udp api initial joined)
    (hIface : PollIfaceInvariants s)
    (hQuiet : ss.tcp.host.too_big = none ∧ ss.udp.udp.too_big = none)
    (hLive : live s ss control joined) :
    PollLiveState tcp udp api live initial s ss control joined :=
  ⟨hRel, hPrior, hIface.lastNowLeMax, hIface.clockMicros, hIface.linkDue, hQuiet, hLive⟩

/-- Construct `PollLiveState` at construction (`initial = joined`, discharging
`prior` via `Reach.start`). -/
theorem PollLiveState.of_initial
    {Q A : Type} {api : Api Layers Q A}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {initial : Layers} {s : iface.InterfaceOf R MB} {ss : Sockets} {control : Control}
    (hRel : Related s ss control initial)
    (hIface : PollIfaceInvariants s)
    (hQuiet : ss.tcp.host.too_big = none ∧ ss.udp.udp.too_big = none)
    (hLive : live s ss control initial) :
    PollLiveState tcp udp api live initial s ss control initial :=
  PollLiveState.of_parts hRel Reach.start hIface hQuiet hLive

/-- Map/weaken the caller-supplied `live` predicate inside `PollLiveState`. -/
theorem PollLiveState.map_live
    {Q A : Type} {api : Api Layers Q A}
    {live₁ live₂ : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {initial joined : Layers} {s : iface.InterfaceOf R MB} {ss : Sockets} {control : Control}
    (h : PollLiveState tcp udp api live₁ initial s ss control joined)
    (hMap : live₁ s ss control joined → live₂ s ss control joined) :
    PollLiveState tcp udp api live₂ initial s ss control joined :=
  ⟨h.related, h.prior, h.lastNowLeMax, h.clockMicros, h.linkDue, h.quiet, hMap h.startLive⟩

/-- Project `PollIfaceInvariants` from `PollLiveStateByRows`. -/
theorem PollLiveStateByRows.ifaceInvariants
    {Q A : Type} {api : Api Layers Q A}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {initial joined : Layers} {s : iface.InterfaceOf R MB} {ss : Sockets} {control : Control}
    (h : PollLiveStateByRows tcp udp api live initial s ss control joined) :
    PollIfaceInvariants s :=
  ⟨h.lastNowLeMax, h.clockMicros, h.linkDue⟩

/-- Construct `PollLiveStateByRows` from its modular parts. -/
theorem PollLiveStateByRows.of_parts
    {Q A : Type} {api : Api Layers Q A}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {initial joined : Layers} {s : iface.InterfaceOf R MB} {ss : Sockets} {control : Control}
    (hRel : RelatedByRows rowOps s ss control joined)
    (hPrior : PollReach tcp udp api initial joined)
    (hIface : PollIfaceInvariants s)
    (hQuiet : ss.tcp.host.too_big = none ∧ ss.udp.udp.too_big = none)
    (hLive : live s ss control joined) :
    PollLiveStateByRows tcp udp api live initial s ss control joined :=
  ⟨hRel, hPrior, hIface.lastNowLeMax, hIface.clockMicros, hIface.linkDue, hQuiet, hLive⟩

/-- Map/weaken the caller-supplied `live` predicate inside `PollLiveStateByRows`. -/
theorem PollLiveStateByRows.map_live
    {Q A : Type} {api : Api Layers Q A}
    {live₁ live₂ : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {initial joined : Layers} {s : iface.InterfaceOf R MB} {ss : Sockets} {control : Control}
    (h : PollLiveStateByRows tcp udp api live₁ initial s ss control joined)
    (hMap : live₁ s ss control joined → live₂ s ss control joined) :
    PollLiveStateByRows tcp udp api live₂ initial s ss control joined :=
  ⟨h.related, h.prior, h.lastNowLeMax, h.clockMicros, h.linkDue, h.quiet, hMap h.startLive⟩

/-- Package the 7 initial premises of `public_poll_history_joined_open_api`
(`PollHeadline.lean:48`) into a single `PollLiveState` argument. -/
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
    (entry : PrefixConfigBridge tcp udp (openPollApi tcp udp deviceMtu) initial live)
    (inv : Input → Point → Prop)
    (entered : ∀ {input : Input} {control' : Control} {joined' : Layers},
      EgressEntryInv tcp udp live control input control' joined' →
      inv input ⟨input.state, control', joined'⟩)
    (egress : ∀ input udpEmpty tcpIdle, pollBeforeEgress driver tcp udp start timestamp = ok input →
      EgressHistorySpec driver input.now tcp udp input.isIp udpEmpty tcpIdle
        (openPollApi tcp udp deviceMtu) initial (inv input))
    (pull : ∀ input, pollBeforeEgress driver tcp udp start timestamp = ok input →
      PullEnters tcp udp (openPollApi tcp udp deviceMtu) initial input.state.ifaceState.cx
        (inv input) (inv input))
    (stateInv : PollLiveState tcp udp (openPollApi tcp udp deviceMtu) live initial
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
    let r₂ := FictionetSpec.Ip.Host.Whole.whole
      (RfcFormIpReading.ipHostsOf ipCfg.gateway4 ipCfg.gateway6 ipCfg.hop_limit ipCfg.mtu
        ipCfg.reassembly_timeout_ms ipCfg.loopback
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val)
      RfcFormIpReading.ipHostChoices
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
      PollReach tcp udp (openPollApi tcp udp deviceMtu) initial final ∧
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

#print axioms tcpDueCacheOk_of_due_at_zero
#print axioms PollPrefixLive.of_socketEntry
#print axioms PollPrefixLive.toByRows
#print axioms PollLiveState.ifaceInvariants
#print axioms PollLiveState.relatedByRows
#print axioms PollLiveState.toByRows
#print axioms PollLiveState.of_parts
#print axioms PollLiveState.of_initial
#print axioms PollLiveState.map_live
#print axioms PollLiveStateByRows.ifaceInvariants
#print axioms PollLiveStateByRows.of_parts
#print axioms PollLiveStateByRows.map_live
#print axioms poll_headline_of_live_state

end StackGlue.Poll
