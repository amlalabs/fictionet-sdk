import StackProofs.Top.Glue.PollPublicTcpLifecycleSequence

/-! # Per-medium and standard-storage TCP lifecycle sequence specializations

Specializes `inductive_empty_routes_tcp_lifecycle_then_poll` across:
1. All three supported link media (`LinkConfigRel`, `DisabledV6EthConfigRel`,
   `BareIpConfigRel`), and
2. Both standard storage backends (borrowed `&mut [T]` slices and owned
   `Vec<T>` buffers), discharging every storage, entry-slice, address, and
   buffer-injectivity law internally while keeping native arrival
   (`arriveOfStart`) and retained UDP compatibility (`retainedExclusion`)
   explicit. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

section PublicTcpLifecycleSpecializations

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "initialSix" => RfcFormIpReading.ipSixOf 0#u128 []

/-- IPv6-capable Ethernet (`LinkConfigRel`) specialization of
`inductive_empty_routes_tcp_lifecycle_then_poll`. -/
theorem inductive_empty_routes_tcp_lifecycle_eth_v6_then_poll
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
    (hEth : s.stack.link.medium = .Ethernet) (h1280 : 1280 ≤ s.cx.device_ip_mtu.val)
    (startTcp : fictionet_layer_tcp.Tcp.new TcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey TcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEmptyRoutesRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeEmptyRoutesArriveClause R MB cfg [] [] [] initialSix ctor)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel UdpMem c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) tcp udp c facts n)
    (prefixSeq : PublicTcpLifecycleSequence driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedNativeEmptyRoutesOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      LinkConfigRel
      (PublicGrantPollStepObservation driver tcp udp mid out timestamp answer ∧
        GrantPollStepTrace driver tcp udp mid out timestamp) :=
  (inductive_empty_routes_tcp_lifecycle_then_poll tcpLaws tcpEntriesLaw tcpBufInj udpLaws entries
    udpAddresses ifaceNew startTcp installed onDevice startUdp sockNew arriveOfStart
    retainedExclusion prefixSeq returned).of_eth_v6 hEth h1280

/-- Disabled-IPv6 Ethernet (`DisabledV6EthConfigRel`) specialization of
`inductive_empty_routes_tcp_lifecycle_then_poll`. -/
theorem inductive_empty_routes_tcp_lifecycle_eth_disabled_v6_then_poll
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
    (hEth : s.stack.link.medium = .Ethernet) (hLt : s.cx.device_ip_mtu.val < 1280)
    (startTcp : fictionet_layer_tcp.Tcp.new TcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey TcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEmptyRoutesRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeEmptyRoutesArriveClause R MB cfg [] [] [] initialSix ctor)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel UdpMem c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) tcp udp c facts n)
    (prefixSeq : PublicTcpLifecycleSequence driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedNativeEmptyRoutesOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      DisabledV6EthConfigRel
      (PublicGrantPollStepObservation driver tcp udp mid out timestamp answer ∧
        GrantPollStepTrace driver tcp udp mid out timestamp) :=
  (inductive_empty_routes_tcp_lifecycle_then_poll tcpLaws tcpEntriesLaw tcpBufInj udpLaws entries
    udpAddresses ifaceNew startTcp installed onDevice startUdp sockNew arriveOfStart
    retainedExclusion prefixSeq returned).of_eth_disabled_v6 hEth hLt

/-- Bare IP (`BareIpConfigRel`) specialization of
`inductive_empty_routes_tcp_lifecycle_then_poll`. -/
theorem inductive_empty_routes_tcp_lifecycle_bare_ip_then_poll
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
    (hIp : s.stack.link.medium = .Ip)
    (startTcp : fictionet_layer_tcp.Tcp.new TcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey TcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEmptyRoutesRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeEmptyRoutesArriveClause R MB cfg [] [] [] initialSix ctor)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel UdpMem c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) tcp udp c facts n)
    (prefixSeq : PublicTcpLifecycleSequence driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedNativeEmptyRoutesOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      BareIpConfigRel
      (PublicGrantPollStepObservation driver tcp udp mid out timestamp answer ∧
        GrantPollStepTrace driver tcp udp mid out timestamp) :=
  (inductive_empty_routes_tcp_lifecycle_then_poll tcpLaws tcpEntriesLaw tcpBufInj udpLaws entries
    udpAddresses ifaceNew startTcp installed onDevice startUdp sockNew arriveOfStart
    retainedExclusion prefixSeq returned).of_bare_ip hIp

/-- Standard borrowed `&mut [T]` storage specialization of
`inductive_empty_routes_tcp_lifecycle_then_poll` with all storage, entry, and
buffer-injectivity laws discharged internally. -/
theorem inductive_empty_routes_tcp_lifecycle_borrowed_then_poll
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
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEmptyRoutesRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeEmptyRoutesArriveClause R MB cfg [] [] [] initialSix ctor)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel (borrowUdpMemory boot) c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) borrowTcpSocketsMemory
        (borrowUdpSocketsMemory boot) c facts n)
    (prefixSeq : PublicTcpLifecycleSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      mid.ifaceState timestamp mid.dev mid.sockets = ok (answer, out.toTuple)) :
    AdmittedNativeEmptyRoutesOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        mid out timestamp answer ∧
        GrantPollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          mid out timestamp) :=
  inductive_empty_routes_tcp_lifecycle_then_poll borrowTcpStorageLaws borrowTcpEntriesLawful
    borrowBufferAsRefInjective (borrowUdpStorageLaws boot) (borrowUdpEntriesLawful boot)
    (borrowUdpSocketsMemory_addressesLawful boot) ifaceNew startTcp installed onDevice startUdp
    sockNew arriveOfStart retainedExclusion prefixSeq returned

/-- Standard owned `Vec<T>` storage specialization of
`inductive_empty_routes_tcp_lifecycle_then_poll` with all storage, entry, and
buffer-injectivity laws discharged internally. -/
theorem inductive_empty_routes_tcp_lifecycle_vec_then_poll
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
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEmptyRoutesRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeEmptyRoutesArriveClause R MB cfg [] [] [] initialSix ctor)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel (vecUdpMemory boot) c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) vecTcpSocketsMemory
        (vecUdpSocketsMemory boot) c facts n)
    (prefixSeq : PublicTcpLifecycleSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      mid.ifaceState timestamp mid.dev mid.sockets = ok (answer, out.toTuple)) :
    AdmittedNativeEmptyRoutesOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        mid out timestamp answer ∧
        GrantPollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          mid out timestamp) :=
  inductive_empty_routes_tcp_lifecycle_then_poll vecTcpStorageLaws vecTcpEntriesLawful
    vecBufferAsRefInjective (vecUdpStorageLaws boot) (vecUdpEntriesLawful boot)
    (vecUdpSocketsMemory_addressesLawful boot) ifaceNew startTcp installed onDevice startUdp
    sockNew arriveOfStart retainedExclusion prefixSeq returned

end PublicTcpLifecycleSpecializations

#print axioms inductive_empty_routes_tcp_lifecycle_eth_v6_then_poll
#print axioms inductive_empty_routes_tcp_lifecycle_eth_disabled_v6_then_poll
#print axioms inductive_empty_routes_tcp_lifecycle_bare_ip_then_poll
#print axioms inductive_empty_routes_tcp_lifecycle_borrowed_then_poll
#print axioms inductive_empty_routes_tcp_lifecycle_vec_then_poll

end StackGlue.Poll
