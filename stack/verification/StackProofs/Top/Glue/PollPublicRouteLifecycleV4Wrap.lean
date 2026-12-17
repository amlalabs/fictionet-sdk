import StackProofs.Top.Glue.PollPublicRouteLifecycleFullRange
import StackProofs.Top.Glue.PollNativeRoute4OperativeHeader

/-! # Route-capable public lifecycle wired to operative routed IPv4 wrap

Specializes the full `68..65535` route-capable `configure`/`poll` headlines
by feeding `ipNativeHighMtuLiveRouteObligations_of_v4_operative_wrap` directly
into `public_full_range_route_lifecycle_*`. This discharges the routed IPv4
wrap, no-route, and `.Later` header clauses while keeping the arrival-readiness,
IPv6-fit, IPv4 static-route cleanliness, residual IPv4 `TooLarge`, and routed
IPv6 header conditions explicit until shown from the trace. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams
open LinkLayerState IpLayerWire IpLayerTop StackEffect.Tx StackEffect.StorageSliceVec
open Machines Machines.Storage FictionetSpec.Ip.Host
open UdpLayerTop UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

section RouteLifecycleV4Wrap

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "initialSix" => RfcFormIpReading.ipSixOf 0#u128 []

/-- Explicit residual obligations left after consuming
`ipNativeHighMtuLiveRouteObligations_of_v4_operative_wrap` on a live native IP
history: arrival readiness (incl. redirect insertion), IPv6 table fit, IPv4
static-route cache cleanliness, residual IPv4 `TooLarge`, and routed IPv6
header/cache obligations. -/
structure IpNativeV4WrapRouteResidue (R MB : Usize)
    (c₀ : fictionet_layer_ip.Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop) : Prop where
  arriveReady : ∀ {c e4 e6 r4 r6 s l h st} (now : U64),
    IpNativeEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
    s.host.now.val ≤ callTime now →
    IpEvolvedArriveReady c e4 r4 r6 s st now
  sixFit : ∀ {s l h},
    IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
    SixFitBounds s
  prepareClean : ∀ {c e4 e6 r4 r6 s l h st},
    IpNativeEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
    IpNativeStaticRoutes4Clean e4 r4 s st.q.paths
  v4TooLargeReady : ∀ {c e4 e6 r4 r6 s l h st}
      (rq : IpSend U32 Unit) (da : Std.Array U8 4#usize) (most4 : U32),
    rq.destination = .V4 da → liveRoutes4 s ≠ [] →
    IpNativeEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
    Host.header_for (ipMem R MB) s.host rq = ok (.Never (.TooLarge most4)) →
    IpNativeV4RefusalOperativeReady c e4 r4 st rq (.TooLarge most4)
  routedV6 : ∀ {s l h} (rq : IpSend U32 Unit),
    IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
    ∀ da, rq.destination = .V6 da → liveRoutes6 s ≠ [] →
      Last6Fresh (liveRoutes6 s) s ∧
      (∀ c e4 e6 r4 r6 st o,
        IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
        IpNativeHeaderPost c e4 e6 r4 r6 st.groups4 st.groups6 s st.q rq o →
        IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq)

theorem IpNativeV4WrapRouteResidue.toHighMtuObligations
    {c₀ : fictionet_layer_ip.Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    (res : IpNativeV4WrapRouteResidue R MB c₀ e4₀ g4 g6 six₀ ctor) :
    IpNativeHighMtuLiveRouteObligations R MB c₀ e4₀ g4 g6 six₀ ctor :=
  ipNativeHighMtuLiveRouteObligations_of_v4_operative_wrap c₀ e4₀ g4 g6 six₀ ctor
    res.arriveReady res.sixFit res.prepareClean res.v4TooLargeReady res.routedV6

/-- Full `68..65535` route-capable `PublicRouteSequence` headline consuming
`ipNativeHighMtuLiveRouteObligations_of_v4_operative_wrap` (native-TX driver,
zero-named UDP variant). -/
theorem public_full_range_route_lifecycle_v4_wrap_sequence_native_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State}
    {acts : List PublicRouteAction}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (residue : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeV4WrapRouteResidue R MB cfg [] [] [] initialSix ctor)
    (seq : PublicRouteSequence driver tcp udp ⟨s, dev', ss⟩ acts out) :
    AdmittedRouteLifecycleStagedOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun sk => sk.udp.count = 0#usize)
      (PublicRouteSequenceObservations driver tcp udp ⟨s, dev', ss⟩ acts out) :=
  public_full_range_route_lifecycle_sequence_native_tx tcpLaws udpLaws entries udpAddresses
    ifaceNew startTcp installed onDevice startUdp sockNew
    (fun cfg ctor startRel => (residue cfg ctor startRel).toHighMtuObligations) seq

/-- Full `68..65535` route-capable `PublicRouteSequence` + closing `poll`
headline consuming `ipNativeHighMtuLiveRouteObligations_of_v4_operative_wrap`
(native-TX driver, zero-named UDP variant). -/
theorem public_full_range_route_lifecycle_v4_wrap_then_poll_native_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {mid out : State}
    {acts : List PublicRouteAction} {answer : iface.PollResult}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (residue : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeV4WrapRouteResidue R MB cfg [] [] [] initialSix ctor)
    (prefixSeq : PublicRouteSequence driver tcp udp ⟨s, dev', ss⟩ acts mid)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedRouteLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun sk => sk.udp.count = 0#usize)
      (PublicRouteSequenceObservations driver tcp udp ⟨s, dev', ss⟩
          (acts ++ [.poll timestamp answer]) out ∧
        PublicRouteStepObservation driver tcp udp mid (.poll timestamp answer) out) :=
  public_full_range_route_lifecycle_then_poll_native_tx tcpLaws udpLaws entries udpAddresses
    ifaceNew startTcp installed onDevice startUdp sockNew
    (fun cfg ctor startRel => (residue cfg ctor startRel).toHighMtuObligations) prefixSeq returned

/-- Exact-TX specialization of `public_full_range_route_lifecycle_v4_wrap_sequence_native_tx`. -/
theorem public_full_range_route_lifecycle_v4_wrap_sequence_exact_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State}
    {acts : List PublicRouteAction}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (exactTx : ∀ t, ExactTxGrant driver t)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (residue : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeV4WrapRouteResidue R MB cfg [] [] [] initialSix ctor)
    (seq : PublicRouteSequence driver tcp udp ⟨s, dev', ss⟩ acts out) :
    AdmittedRouteLifecycleStagedOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun sk => sk.udp.count = 0#usize)
      (PublicRouteSequenceObservationsExactTx driver tcp udp ⟨s, dev', ss⟩ acts out) :=
  public_full_range_route_lifecycle_sequence_exact_tx tcpLaws udpLaws entries udpAddresses exactTx
    ifaceNew startTcp installed onDevice startUdp sockNew
    (fun cfg ctor startRel => (residue cfg ctor startRel).toHighMtuObligations) seq

/-- Exact-TX specialization of `public_full_range_route_lifecycle_v4_wrap_then_poll_native_tx`. -/
theorem public_full_range_route_lifecycle_v4_wrap_then_poll_exact_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {mid out : State}
    {acts : List PublicRouteAction} {answer : iface.PollResult}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (exactTx : ∀ t, ExactTxGrant driver t)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (residue : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeV4WrapRouteResidue R MB cfg [] [] [] initialSix ctor)
    (prefixSeq : PublicRouteSequence driver tcp udp ⟨s, dev', ss⟩ acts mid)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedRouteLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun sk => sk.udp.count = 0#usize)
      (PublicRouteSequenceObservationsExactTx driver tcp udp ⟨s, dev', ss⟩
          (acts ++ [.poll timestamp answer]) out ∧
        PublicRouteStepObservationExactTx driver tcp udp mid (.poll timestamp answer) out) :=
  public_full_range_route_lifecycle_then_poll_exact_tx tcpLaws udpLaws entries udpAddresses exactTx
    ifaceNew startTcp installed onDevice startUdp sockNew
    (fun cfg ctor startRel => (residue cfg ctor startRel).toHighMtuObligations) prefixSeq returned

/-- Configured-UDP full `68..65535` route-capable `PublicRouteSequence` +
closing `poll` headline consuming `ipNativeHighMtuLiveRouteObligations_of_v4_operative_wrap`. -/
theorem public_full_range_route_lifecycle_v4_wrap_configured_udp_then_poll_native_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {mid out : State}
    {acts : List PublicRouteAction} {answer : iface.PollResult}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (residue : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeV4WrapRouteResidue R MB cfg [] [] [] initialSix ctor)
    (retainedExclusion : ∀ (c : UdpLayerSim.Cfg) (facts : Udp.Host.Facts) (n : Usize),
      UdpConfiguredStableRel Udp c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) tcp udp c facts n)
    (prefixSeq : PublicRouteSequence driver tcp udp ⟨s, dev', ss⟩ acts mid)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedRouteLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun _ => True)
      (PublicRouteSequenceObservations driver tcp udp ⟨s, dev', ss⟩
          (acts ++ [.poll timestamp answer]) out ∧
        PublicRouteStepObservation driver tcp udp mid (.poll timestamp answer) out) :=
  public_full_range_route_lifecycle_configured_udp_then_poll_native_tx tcpLaws udpLaws entries
    udpAddresses ifaceNew startTcp installed onDevice startUdp sockNew
    (fun cfg ctor startRel => (residue cfg ctor startRel).toHighMtuObligations)
    retainedExclusion prefixSeq returned

end RouteLifecycleV4Wrap

#print axioms IpNativeV4WrapRouteResidue.toHighMtuObligations
#print axioms public_full_range_route_lifecycle_v4_wrap_sequence_native_tx
#print axioms public_full_range_route_lifecycle_v4_wrap_then_poll_native_tx
#print axioms public_full_range_route_lifecycle_v4_wrap_sequence_exact_tx
#print axioms public_full_range_route_lifecycle_v4_wrap_then_poll_exact_tx
#print axioms public_full_range_route_lifecycle_v4_wrap_configured_udp_then_poll_native_tx

end StackGlue.Poll
