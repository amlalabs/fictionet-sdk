import StackProofs.Top.Glue.PollIpStaticExpire
import TcpLayer.Top.Calls.HeldTextWaits
import TcpLayer.Top.Join.TimersRun
import StackProofs.Top.Glue.PollLayerLiveHistoryParametric
import StackProofs.Top.Glue.PollHeadline
import StackProofs.Top.Glue.PollTcpEgressConcreteSteps

/-! Standard constructor instantiation (`openPollApi` and base `pollUdpCallsApi`)
and native concrete-point live invariant extraction (`OpenLayerLive` and
`ConcretePointLive`).

Explicitly separates what comes from:
1. RFC reach (`PollReach` + constructor/`MeetsRfc` witnesses): `OpenLayerLive`
   at `pt.joined`, including `LinkCoherent` on Ethernet, `IpInv`, `ipCalls`,
   `Joined`, and `JoinedPairRecorded`.
2. Row agreement (`RelatedByRows` only, zero row-table extensionality): exact
   field equality on Link/IP/UDP plus `OpenResolutionRelWithSettle` transfer to
   `pt.concrete.sockets.tcp.host` via `openResolutionRelWithSettle_of_relatedByRows`.
3. Scheduler-local ownership (`StackDriven.Own` in `PollLayerLiveHistoryCore`):
   left outside `ConcretePointLive` so callers track `link_due`, `link_clock`,
   and `ip_clock` explicitly. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer networkTakes transportsTakes)

set_option autoImplicit false

open Machines.Storage (RowsAgree)

namespace StackGlue.Poll

/-- Unpacked live invariants at a joined state for the standard constructor
relations (`Rel₁` with `LinkRelShape`, `IpRelHosts`, `OpenResolutionRelWithSettle`,
`UdpReportPullRel`), including `LinkCoherent` on Ethernet, `IpInv`, and `ipCalls`. -/
structure OpenLayerLive
    {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (r₁ : Rfc _root_.Link.Calls.Ev _ _ _ _)
    (Rel₁ : StackDriven.LinkState → List _root_.Link.Calls.Ev →
      List (Ev (fictionet_interface_frames.Wire (Slice U8))
        (fictionet_interface_packets.ToIp (Slice U8))
        (fictionet_interface_packets.Frame U32)
        fictionet_interface_packets.Taken
        fictionet_interface_frames.Device
        fictionet_interface_frames.Device
        fictionet_interface_packets.LinkCall
        fictionet_interface_packets.LinkAnswer
        fictionet_interface_datagrams.SendRefusal) → Prop)
    (ipHosts : FictionetSpec.Ip.Host.Whole.Hosts) (ipCfg : fictionet_layer_ip.Config)
    (e4 : List fictionet_layer_ip.Cidr4) (g4 : List U32) (g6 : List U128)
    (ct : FictionetSpec.Ip.Host.Whole.State → Prop)
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (tcpCfg : fictionet_layer_tcp.memory.Config) (tcpKey : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (deviceMtu : U32)
    (udpCfg : UdpLayerSim.Cfg) (udpFacts : Udp.Host.Facts) (udpSlots : Usize)
    (joined : Joined R MB TM UM B G C O U P Rows Addr) : Prop where
  linkShape : LinkRelShape Rel₁
  linkLive : ∃ g₁ h₁, Rel₁ joined.lower.lower g₁ h₁
  ipLive : ∃ g₂ h₂,
    IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct joined.lower.upper g₂ h₂
  tcpLive : ∃ g₃ h₃,
    TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
      tcpLaws tcpCfg tcpKey cookieKey deviceMtu joined.upper.first g₃ h₃
  udpLive : ∃ g₄ h₄,
    UdpLayerTop.UdpReportPullRel udp.fictionet_layer_udpmemoryMemoryInst
      udpCfg udpFacts udpSlots joined.upper.second g₄ h₄
  ethCoherent : joined.lower.lower.medium = .Ethernet →
    LinkLayerArp.LinkCoherent joined.lower.lower
  ipInv : ∃ c e6 q, IpLayerTop.GatewayOf ipCfg c ∧
    IpLayerSend.IpInv (ipMem R MB) c e4 e6 g4 g6 joined.lower.upper q ∧
    joined.lower.upper.host.config.mtu = ipCfg.mtu
  retryCalls : JoinCalls linkTakes.LayerInst (ipLayer R MB)
    (fun s h => ∃ l, IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct s l h)
  joinedHist : ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
    Machines.Calls.Joined r₁ _root_.Link.Calls.linkReading
      (IpLayerTop.ipRfcIds4 ipCfg ipHosts)
      RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
    JoinedPairRecorded ipLessonCall ipLessonAnswer
      (IpLayerTop.ipRfcIds4 ipCfg ipHosts)
      RfcFormIpReading.ipReading
      (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg deviceMtu tcpKey cookieKey)
      TcpLayerTopJoin.tcpReadingWithSettle
      (UdpLayerTop.udpPullForm udpFacts) UdpLayerTop.udpPullReading
      ipUpRouted joined.upper.first_number joined.upper.second_number
      g₂ h₂ g₃ h₃ g₄ h₄ H

/-- Concrete native-point live invariants needed by `PollLowerLive` and `PollTcpReadyLive`.
Explicitly separates RFC reach + row agreement (`linkLive`, `ipLive`, `tcpLive`
on native `sockets.tcp.host`, `udpLive`, `ethCoherent`, `ipInv`, `retryCalls`)
from scheduler-local `StackDriven.Own` (`link_due`, `link_clock`, `ip_clock`). -/
structure ConcretePointLive
    {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (Rel₁ : StackDriven.LinkState → List _root_.Link.Calls.Ev →
      List (Ev (fictionet_interface_frames.Wire (Slice U8))
        (fictionet_interface_packets.ToIp (Slice U8))
        (fictionet_interface_packets.Frame U32)
        fictionet_interface_packets.Taken
        fictionet_interface_frames.Device
        fictionet_interface_frames.Device
        fictionet_interface_packets.LinkCall
        fictionet_interface_packets.LinkAnswer
        fictionet_interface_datagrams.SendRefusal) → Prop)
    (ipHosts : FictionetSpec.Ip.Host.Whole.Hosts) (ipCfg : fictionet_layer_ip.Config)
    (e4 : List fictionet_layer_ip.Cidr4) (g4 : List U32) (g6 : List U128)
    (ct : FictionetSpec.Ip.Host.Whole.State → Prop)
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (tcpCfg : fictionet_layer_tcp.memory.Config) (tcpKey : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (deviceMtu : U32)
    (udpCfg : UdpLayerSim.Cfg) (udpFacts : Udp.Host.Facts) (udpSlots : Usize)
    (pt : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr) : Prop where
  linkLive : ∃ g₁ h₁, Rel₁ pt.concrete.ifaceState.stack.link g₁ h₁
  ipLive : ∃ g₂ h₂,
    IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct
      pt.concrete.ifaceState.stack.ip g₂ h₂
  tcpLive : ∃ g₃ h₃,
    TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
      tcpLaws tcpCfg tcpKey cookieKey deviceMtu pt.concrete.sockets.tcp.host g₃ h₃
  udpLive : ∃ g₄ h₄,
    UdpLayerTop.UdpReportPullRel udp.fictionet_layer_udpmemoryMemoryInst
      udpCfg udpFacts udpSlots pt.concrete.sockets.udp.udp g₄ h₄
  ethCoherent : pt.concrete.ifaceState.stack.link.medium = .Ethernet →
    LinkLayerArp.LinkCoherent pt.concrete.ifaceState.stack.link
  ipInv : ∃ c e6 q, IpLayerTop.GatewayOf ipCfg c ∧
    IpLayerSend.IpInv (ipMem R MB) c e4 e6 g4 g6 pt.concrete.ifaceState.stack.ip q ∧
    pt.concrete.ifaceState.stack.ip.host.config.mtu = ipCfg.mtu
  retryCalls : JoinCalls linkTakes.LayerInst (ipLayer R MB)
    (fun s h => ∃ l, IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct s l h)

/-- Lift `OpenLayerLive` at `pt.joined` across `RelatedByRows` to
`ConcretePointLive` on the native `InterfaceOf` and `SocketSet` (transferring
`OpenResolutionRelWithSettle` via `RowsAgree` with zero row-table equality). -/
theorem concretePointLive_of_openLayerLive_and_rows
    {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {r₁ Rel₁ ipHosts ipCfg e4 g4 g6 ct tcpLaws tcpCfg tcpKey cookieKey deviceMtu
      udpCfg udpFacts udpSlots}
    {pt : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    (live : OpenLayerLive tcp udp r₁ Rel₁ ipHosts ipCfg e4 g4 g6 ct
      tcpLaws tcpCfg tcpKey cookieKey deviceMtu udpCfg udpFacts udpSlots pt.joined)
    (rel : RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined) :
    ConcretePointLive tcp udp Rel₁ ipHosts ipCfg e4 g4 g6 ct
      tcpLaws tcpCfg tcpKey cookieKey deviceMtu udpCfg udpFacts udpSlots pt := by
  have hLink : pt.joined.lower.lower = pt.concrete.ifaceState.stack.link :=
    congrArg (fun j : Joined R MB TM UM B G C O U P Rows Addr => j.lower.lower) rel.2
  have hIp : pt.joined.lower.upper = pt.concrete.ifaceState.stack.ip :=
    congrArg (fun j : Joined R MB TM UM B G C O U P Rows Addr => j.lower.upper) rel.2
  have hUdp : pt.joined.upper.second = pt.concrete.sockets.udp.udp :=
    congrArg (fun j : Joined R MB TM UM B G C O U P Rows Addr => j.upper.second) rel.2
  obtain ⟨g₃, h₃, hTcp⟩ := live.tcpLive
  exact
    { linkLive := hLink ▸ live.linkLive
      ipLive := hIp ▸ live.ipLive
      tcpLive := ⟨g₃, h₃, openResolutionRelWithSettle_of_relatedByRows rel hTcp⟩
      udpLive := hUdp ▸ live.udpLive
      ethCoherent := hLink ▸ live.ethCoherent
      ipInv := hIp ▸ live.ipInv
      retryCalls := live.retryCalls }

/-- Feed the native component histories and scheduler facts to the active TCP dispatcher. -/
theorem ConcretePointLive.tcpStepLiveAt
    {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
    {driver : device.Device D} {now : time.Instant} {isIp : Bool}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Rel₁ ipHosts ipCfg e4 g4 g6 ct tcpLaws tcpCfg tcpKey cookieKey deviceMtu udpCfg udpFacts udpSlots}
    {pt : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    (live : ConcretePointLive tcp udp Rel₁ ipHosts ipCfg e4 g4 g6 ct
      tcpLaws tcpCfg tcpKey cookieKey deviceMtu udpCfg udpFacts udpSlots pt)
    (medium : pt.concrete.ifaceState.stack.link.medium = if isIp then .Ip else .Ethernet)
    (own : isIp = true → StackDriven.Own
      (⟨pt.concrete.ifaceState.stack, ⟨pt.concrete.sockets.tcp.host, pt.concrete.sockets.udp.udp⟩⟩ :
        StackDriven.State R MB TM B G C O UM U P Rows Addr))
    (deviceSize : ∀ {len : Usize} {buf : Slice U8} {back},
      driver.transmit pt.concrete.dev now len = ok (some buf, back) →
      len ≤ buf.len → buf.len = len) :
    TcpStepLiveAt driver now isIp
      (TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
        tcpLaws tcpCfg tcpKey cookieKey deviceMtu)
      (IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct) Rel₁ pt.concrete where
  medium := medium
  tcpLive := live.tcpLive
  ipLive := live.ipLive
  linkLive := live.linkLive
  bareLive := fun h => by
    obtain ⟨_, _, _, _, ipInv, _⟩ := live.ipInv
    exact ⟨own h, IpPayloadFitsMtu.of_ipInv ipInv⟩
  ethLive := fun h => live.ethCoherent (by simpa only [h, Bool.false_eq_true, ↓reduceIte] using medium)
  deviceSize := deviceSize

/-- From the exact constructor inputs of `HeadlineJoinSettle`, construct the
four-layer `ParametricJoinedBundle` for `openPollApi` / `pollUdpCallsApi` and
provide direct `OpenLayerLive` extraction for any `LayerStatesLive` state
(covering `openPollApi` via `layerStatesLive_of_reach_schedule`, base
`pollUdpCallsApi` via `layerStatesLive_of_reach_base`, and pre-commit idle lower
prepares via `layerStatesLive_of_lower_idle_prepare`). -/
theorem openLayerLive_of_constructors
    {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (linkCfg : fictionet_layer_link.memory.Config) (linkArenas : ArrayLinkArenas)
    (medium : fictionet_layer_link.Medium) (linkAddr : Std.Array U8 6#usize)
    (linkSources : fictionet_layer_link.Sources) (deviceMtu : Std.U32)
    (hA4 : Machines.Storage.SliceLawful (ipMem R MB).coreconvertAsRefSelf_Addresses4SliceCidr4Inst
      (ipMem R MB).coreconvertAsMutSelf_Addresses4SliceCidr4Inst)
    (hA6 : Machines.Storage.SliceLawful (ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst
      (ipMem R MB).coreconvertAsMutSelf_Addresses6SliceCidr6Inst)
    (hR4 : Machines.Storage.SliceLawful (ipMem R MB).coreconvertAsRefSelf_Routes4SliceRoute4Inst
      (ipMem R MB).coreconvertAsMutSelf_Routes4SliceRoute4Inst)
    (hR6 : Machines.Storage.SliceLawful (ipMem R MB).coreconvertAsRefSelf_Routes6SliceRoute6Inst
      (ipMem R MB).coreconvertAsMutSelf_Routes6SliceRoute6Inst)
    (hSl : Machines.Storage.SliceLawful (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst
      (ipMem R MB).coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : Machines.Storage.SliceLawful (ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst
      (ipMem R MB).coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hMs : Machines.Storage.SliceLawful (ipMem R MB).coreconvertAsRefSelf_MessagesSliceMessageInst
      (ipMem R MB).coreconvertAsMutSelf_MessagesSliceMessageInst)
    (hMb : Machines.Storage.SliceLawful (ipMem R MB).coreconvertAsRefSelf_MessageBytesSliceU8Inst
      (ipMem R MB).coreconvertAsMutSelf_MessageBytesSliceU8Inst)
    (hP4 : Machines.Storage.SliceLawful (ipMem R MB).coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst
      (ipMem R MB).coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst)
    (hP6 : Machines.Storage.SliceLawful (ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst
      (ipMem R MB).coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst)
    (ipCfg : fictionet_layer_ip.Config) (ipLimits : fictionet_layer_ip.memory.Limits)
    (ipArenas : StackEffect.StackIpArenas R MB)
    (addrs4 : Slice fictionet_layer_ip.Cidr4) (addrs6 : Slice fictionet_layer_ip.Cidr6)
    (groups4 : Slice U32) (groups6 : Slice U128)
    (hTBuf : Machines.Storage.SliceLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hTRuns : Machines.Storage.SliceLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst)
    (hTRows : Machines.Storage.RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hTOwed : Machines.Storage.SliceLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_OwedSliceOwedInst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_OwedSliceOwedInst)
    (tcpCfg : fictionet_layer_tcp.memory.Config)
    (tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O)
    (tcpKey : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (hUM : Machines.Storage.SliceLawful
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hUP : Machines.Storage.SliceLawful
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hURows : Machines.Storage.RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (udpCfg : fictionet_layer_udp.memory.Config) (udpHost : fictionet_layer_udp.memory.HostConfig)
    (udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr)
    {initial : Joined R MB TM UM B G C O U P Rows Addr}
    (startLink : fictionet_layer_link.Link.new arrayLinkMem linkCfg linkArenas medium linkAddr
      linkSources deviceMtu = ok (some initial.lower.lower))
    (startIp : fictionet_layer_ip.Ip.build (ipMem R MB) ipCfg ipLimits ipArenas addrs4 addrs6
      groups4 groups6 = ok (some initial.lower.upper))
    {tcp₀ tcp₁ : fictionet_layer_tcp.Tcp TM B G C O}
    (startTcp : fictionet_layer_tcp.Tcp.new tcp.fictionet_layer_tcpmemoryMemoryInst
      tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey
      tcp.fictionet_layer_tcpmemoryMemoryInst tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu
      tcp.fictionet_layer_tcpmemoryMemoryInst tcp₁ deviceMtu = ok initial.upper.first)
    (startUdp : fictionet_layer_udp.Udp.new udp.fictionet_layer_udpmemoryMemoryInst
      udpCfg udpHost udpArenas = ok (some initial.upper.second)) :
    let tcpMem := tcp.fictionet_layer_tcpmemoryMemoryInst
    let udpMem := udp.fictionet_layer_udpmemoryMemoryInst
    let tcpLaws : TcpLayerTopInv.TcpStorageLaws tcpMem := ⟨hTBuf, hTRuns, hTRows, hTOwed⟩
    let r₁ := _root_.Link.Calls.rfc
      (_root_.Link.Calls.linkLayerConfig linkAddr linkSources.nd
        (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
        fictionet_layer_link.nd.sample_from fictionet_layer_link.KEEP_MS
        linkCfg.unreachable_ms linkCfg.upward_notices fictionet_layer_link.nd.REACHABLE_TIME_MS
        (_root_.Link.Calls.linkRouterPlaces
          arrayLinkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst linkArenas.routers6)
        deviceMtu)
    let ipHosts := RfcFormIpReading.ipHostsOf ipCfg.gateway4 ipCfg.gateway6 ipCfg.hop_limit ipCfg.mtu
      ipCfg.reassembly_timeout_ms ipCfg.loopback
      (addrs4.val.map fun e => (e.address, e.«prefix»))
      (addrs6.val.map fun e => (e.address, e.«prefix»))
      groups4.val groups6.val
    let r₂ := IpLayerTop.ipRfcIds4 ipCfg ipHosts
    let r₃ := TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg deviceMtu tcpKey cookieKey
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> udpMem.AddressListInst.ipv4 udpArenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> udpMem.AddressListInst.ipv6 udpArenas.addresses) []
    let s4 := Udp.Host.readOr
      (fictionet_layer_udp.source4_of udpMem.AddressListInst udpHost.source4 udpArenas.addresses) udpHost.source4
    let udpFacts := Udp.Host.udpLayerFacts s4 udpHost.source6 v4 v6 udpHost.size4_max udpHost.size6_max
      udpCfg.payload_bytes udpHost.ephemeral_key
      (Udp.Host.udpSlotCount udpMem.fictionet_corelayerRowsSelf_RowsSocketInst udpArenas.rows)
      fictionet_layer_udp.ephemeral_draw
    let r₄ := UdpLayerTop.udpPullForm udpFacts
    ∃ Rel₁ groups4' groups6' udpC udpN,
      ∃ (bundle : ParametricJoinedBundle R MB tcp udp
        (TcpLayerTopJoin.tcpHostApiWithSettleOn tcpMem deviceMtu)
        (UdpLayerTop.udpApiWithPull udpMem (StackDriven.udpApi udpMem))
        r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
        RfcFormIpReading.ipBack
        Rel₁ _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu)
        r₂ RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
        TcpProtoSpec.HostCalls.tcpBack
        (IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg addrs4.val groups4' groups6' (fun _ => True))
        (fun rq n => n = rq.payload.val) true none
        r₃ TcpLayerTopJoin.tcpReadingWithSettle TcpProtoSpec.maxIpPayload
        (TcpLayerTopJoin.OpenResolutionRelWithSettle tcpMem tcpLaws tcpCfg tcpKey cookieKey deviceMtu)
        false (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu))
        r₄ UdpLayerTop.udpPullReading Udp.maxLength
        (UdpLayerTop.UdpReportPullRel udpMem udpC udpFacts udpN)
        false (some Udp.Host.udpArrivalEvidence)
        initial),
      LinkRelShape Rel₁ ∧
      (∀ {s}, LayerStatesLive bundle s →
        OpenLayerLive tcp udp r₁ Rel₁ ipHosts ipCfg addrs4.val groups4' groups6' (fun _ => True)
          tcpLaws tcpCfg tcpKey cookieKey deviceMtu udpC udpFacts udpN s) := by
  intro tcpMem udpMem tcpLaws r₁ ipHosts r₂ r₃ v4 v6 s4 udpFacts r₄
  have hmtu := (LinkEffect.link_new_device_mtu arrayLinkMem linkCfg linkArenas medium linkAddr
    linkSources deviceMtu _ startLink).2
  obtain ⟨Rel₁, start₁, m₁, linkShape⟩ := LinkLayerTop.link_rel_of_deps linkCfg linkArenas medium linkAddr
    linkSources deviceMtu initial.lower.lower startLink LinkLayerNdBridge.topDeps
  have hand₁ := StackTcpHandOff.link_hands_v6_ok (Rel := Rel₁) _ _ _ _ _ _ _ _ _ deviceMtu
    (fun _ _ _ r => m₁.kept r)
  obtain ⟨groups4', groups6', Rel₂, rel₂Eq, start₂, m₂, ipCalls⟩ :=
    IpLayerTop.ip_meets_rfc_join (ipMem R MB) hA4 hA6 hR4 hR6 hSl hRe hMs
      hMb hP4 hP6 ipCfg ipLimits ipArenas addrs4 addrs6 groups4 groups6 initial.lower.upper startIp
  rw [ipBackUp_eq_pairBack] at m₂
  have networkResolution : JoinResolution linkTakes (StackDriven.Prepare.ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h)
      (fun s h => ∃ l, Rel₂ s l h) (fun _ => True) := by
    rw [rel₂Eq]
    exact link_ip_resolution (ipMem R MB) linkShape _ ipCfg addrs4.val groups4' groups6' _ _
  have hmin := LinkEffect.link_new_device_mtu_min arrayLinkMem linkCfg linkArenas medium linkAddr
    linkSources deviceMtu _ startLink
  have start₃ := TcpLayerTopStart.tcp_new_inv_plus_keyed tcpMem hTBuf hTRuns hTRows hTOwed tcpCfg
    tcpArenas tcpKey tcp₀ tcp₁ startTcp cookieKey deviceMtu installed _ onDevice (Or.inr ⟨hmin, hmtu⟩)
  let Rel₃ := TcpLayerTopJoin.OpenResolutionRelWithSettle tcpMem tcpLaws tcpCfg tcpKey cookieKey deviceMtu
  have cleared := ((TcpLayerTopJoin.RowsUntagged.on_cookie_key
    (TcpLayerTop.RowsUntagged.of_new hTRows startTcp) installed).on_device onDevice)
  have openStart := TcpLayerTopJoin.OpenResolutionRelWithSettle.start start₃ cleared
  have m₃ := meetsRfc_strengthen_sizedDown_noUnit
    (TcpLayerTopJoin.tcp_meets_open_resolution_with_settle (laws := tcpLaws) (config := tcpCfg)
      (key := tcpKey) (cookieKey := cookieKey) (deviceMtu := deviceMtu))
    TcpLayerTopJoin.tcpReadingWithSettle_down_len
  have q₃ := StackTcpQuiet.tcp_learns_quiet_of (mem := tcpMem)
    (I := fun state history => ∃ log, Rel₃ state log history) (valid := fun _ => True)
    (fun ⟨log, r⟩ => ⟨log, r.with_too_big none⟩) (fun _ _ _ => trivial)
  have hand₂ := StackTcpHandOff.ip_hands_transport_evidence (Rel := Rel₂)
    (fun _ _ _ r => IpLayerTop.kept_anyIds4 (m₂.kept r)) deviceMtu
  obtain ⟨udpC, udpN, facts, hfacts, -, -, ⟨q₀, tagged₀, start₄⟩, m₄raw⟩ :=
    UdpLayerTop.udp_meets_rfc_with_relation udpMem hUM hUP hURows udpCfg udpHost udpArenas
      initial.upper.second startUdp
  subst hfacts
  have m₄ := UdpLayerTop.udp_meets_rfc_with_report_pull
    (meetsRfc_strengthen_sizedDown_noUnit m₄raw udpReading_down_len)
  have baseUdpStart : ∃ q tagged,
      UdpLayerTop.StableCallRel udpMem udpC udpFacts udpN initial.upper.second [] [] q tagged :=
    ⟨q₀, tagged₀, start₄⟩
  have udpStart := UdpLayerTop.udp_pull_initial
    (Rel := fun s l h => ∃ q tagged, UdpLayerTop.StableCallRel udpMem udpC udpFacts udpN s l h q tagged)
    baseUdpStart (m₄raw.kept baseUdpStart)
  have q₄ := UdpLayerTop.udp_report_pull_learns_quiet (mem := udpMem) (c := udpC) (n := udpN)
    (facts := udpFacts) (valid := fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial)
  have udpRows : UdpLayerSim.RowsOk udpMem.fictionet_corelayerRowsSelf_RowsSocketInst := by
    obtain ⟨agree, write, past, noneBack⟩ := hURows
    exact ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨agree, write⟩, past, noneBack⟩
  have transportResolution : JoinResolution (networkTakes R MB) (transportsTakes tcpMem udpMem)
      (ChainInv linkTakes (StackDriven.Prepare.ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
      (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h)
        (fun s h => ∃ l, UdpLayerTop.UdpReportPullRel udpMem udpC udpFacts udpN s l h))
      (fun _ => True) := by
    apply JoinResolution.pairUpperResolving
    · intro _ _ related
      rw [rel₂Eq] at related ⊢
      exact link_ip_take_failed (ipMem R MB) (fun s h => ∃ l, Rel₁ s l h) _ ipCfg addrs4.val
        groups4' groups6' _ linkTold (ipLearns (ipMem R MB)) related
    · intro _ _ request related
      have ipLaw := m₂.lawful
      rw [rel₂Eq] at related ipLaw networkResolution ⊢
      exact link_ip_outer_resolving (ipMem R MB) (fun s h => ∃ l, Rel₁ s l h) _ ipCfg addrs4.val
        groups4' groups6' _ linkTold (ipLearns (ipMem R MB)) ipLaw networkResolution request related
    · rintro _ _ _ _ _ now token _ took _ related
      have nonzero := (link_ip_failed_token (ipMem R MB) linkTold (ipLearns (ipMem R MB)) took).2
      obtain ⟨_, related⟩ := related
      obtain ⟨next, _, run, after, -⟩ :=
        TcpLayerTopJoin.tcp_resolution_failed_with_settle now token nonzero related
      exact ⟨next, run, _, after⟩
    · intro _ _ _ _ _ now token _ _ _ related
      exact UdpLayerTop.udp_report_pull_failed udpRows now token related
    · intro _ _ _ _ _ _ _ _ _ hd token _ receipt _ before prepare ready _
      have nonzero :=
        (link_ip_resolution_token (ipMem R MB) linkTold (ipLearns (ipMem R MB)) hd.requested receipt).1
      obtain ⟨_, ready⟩ := ready
      obtain ⟨marked, next, _, waited, deferred, after, -⟩ :=
        TcpLayerTopJoin.tcp_resolution_waiting_with_settle TcpLayerTopJoin.tcp_prepare_keeps
          token nonzero before prepare ready
      exact ⟨marked, next, waited, deferred, _, after⟩
    · intro _ _ _ _ _ _ _ _ _ hd token _ receipt _ before prepare ready _
      have ipv6 :=
        link_ip_resolution_is_ipv6 (ipMem R MB) linkTold (ipLearns (ipMem R MB)) hd.requested receipt
      exact UdpLayerTop.udp_report_pull_waiting (UdpLayerRfc.Lawful.of_chain hUM)
        udpRows token before prepare ipv6 ready
  subst rel₂Eq
  let bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull udpMem (StackDriven.udpApi udpMem))
      r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
      RfcFormIpReading.ipBack
      Rel₁ _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu)
      r₂ RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
      TcpProtoSpec.HostCalls.tcpBack
      (IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg addrs4.val groups4' groups6' (fun _ => True))
      (fun rq n => n = rq.payload.val) true none
      r₃ TcpLayerTopJoin.tcpReadingWithSettle TcpProtoSpec.maxIpPayload Rel₃ false
      (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu))
      r₄ UdpLayerTop.udpPullReading Udp.maxLength
      (UdpLayerTop.UdpReportPullRel udpMem udpC udpFacts udpN)
      false (some Udp.Host.udpArrivalEvidence) initial :=
    { m₁ := m₁
      m₂ := m₂
      m₃ := m₃
      m₄ := m₄
      hand₁ := fun _ _ _ _ _ => trivial
      hand := chainInv_handsOff hand₁ hand₂
      p₂ := fun t pr rq hd _ h => IpLayerPads.pads_nothing (ipMem R MB) t pr rq hd trivial h
      p₃ := fun t pr rq hd _ h => TcpLayerTop.pads_nothing tcpMem t pr rq hd trivial h
      p₄ := UdpLayerTop.pads_nothing udpMem _
      textWaits := TcpTop.held_text_waits_keeps_rel
      runTimers := fun ⟨_, rel⟩ run =>
        let ⟨_, _, ran, kept, -⟩ := TcpLayerTopJoin.run_timers_keeps_settle _ rel
        ⟨_, Library.ok_inj (ran.symm.trans run) ▸ kept⟩
      hb := iface_bounds_le_usize_max deviceMtu hmtu
      joini := link_ip_lessons (ipMem R MB)
      join := link_ip_lessons_below (ipMem R MB) (okT := fun _ => True) (valid := fun _ => True)
        (I₁ := fun s h => ∃ l, Rel₁ s l h)
        (I := fun s h => ∃ l, IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg addrs4.val
          groups4' groups6' (fun _ => True) s l h)
        (LearnsQuiet.pair q₃ q₄)
        (ip_told_rec (okT := fun _ => True) (valid := fun _ => True) m₂)
      insideRetry := ipCalls link_want_retry
      retries := linkIp_transports_calls (ipMem R MB) tcpMem udpMem
      resi := networkResolution
      res := transportResolution
      expires₂ := ipRelHosts_expireStep
      start₁ := start₁
      start₂ := start₂
      start₃ := openStart
      start₄ := udpStart }
  refine ⟨Rel₁, groups4', groups6', udpC, udpN, bundle, linkShape, ?_⟩
  intro s live
  obtain ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, rel₁, rel₂, rel₃, rel₄, hj, hjp⟩ := live.unpacked
  obtain ⟨c', e6, q, hGw, hIpInv, hMtu, -⟩ := ipInv_of_ipRelHosts rel₂
  exact
    { linkShape := linkShape
      linkLive := ⟨g₁, h₁, rel₁⟩
      ipLive := ⟨g₂, h₂, rel₂⟩
      tcpLive := ⟨g₃, h₃, rel₃⟩
      udpLive := ⟨g₄, h₄, rel₄⟩
      ethCoherent := fun hEth => linkCoherent_of_linkRelShape linkShape rel₁ hEth
      ipInv := ⟨c', e6, q, hGw, hIpInv, hMtu⟩
      retryCalls := ipCalls link_want_retry
      joinedHist := ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, hj, hjp⟩ }

#print axioms concretePointLive_of_openLayerLive_and_rows
#print axioms ConcretePointLive.tcpStepLiveAt
#print axioms openLayerLive_of_constructors

end StackGlue.Poll
