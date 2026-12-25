import StackProofs.Top.Glue.PollUdpPublicEgressSentMedia
import StackProofs.Top.Glue.PollUdpPublicEgressSentSockets
import StackProofs.Top.Glue.PollLinkDeviceFramesEgress
import StackProofs.Top.Glue.PollEgressLowerReadinessLeaves
import StackProofs.Top.Glue.PollUdpSourceCacheTransportEgress

/-! # A public `udp_step` that sent, on both media

One native step: Link's, IP's and the device's histories, the caches, and the UDP
history with its lookups, all at the interface, device and sockets it returned.
The next transport turn starts there. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls
open StackEffect.StorageSliceVec
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

variable {driver : device.Device D} {now : time.Instant} {isIp : Bool}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32} {pack : LinkBundlePack linkBase mtu E}
variable {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- What the step `start → final` that sent left. `unit` is the SEND UDP
prepared, `wire` its datagram and `packet` the IP packet. -/
structure UdpPublicSentReturn (driver : device.Device D) (now : time.Instant) (isIp : Bool)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (pack : LinkBundlePack linkBase mtu E)
    (ipCfg : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4) (g4 : List U32) (g6 : List U128)
    (six : StartSix) (ctor : Whole.State → Prop) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (history : ColdWildcardResolvingHistory) (ll : List E) (lh : List PollLinkEv)
    (il : List IpNativeRoutedEv) (ih : List IpEv) (start final : State)
    (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (ready : fictionet_layer_udp.Udp UM U P Rows Addr) (wire : Slice U8)
    (header : layer.Header (fictionet_interface_packets.Frame U32)) (packet : Slice U8)
    (linkEvents : List E) (linkCrossed : List PollLinkEv) (event age : IpNativeRoutedEv)
    (write : DeviceTransmitFrame D) : Prop where
  media : UdpPublicSentMedia driver udp start.ifaceState final.ifaceState now start.dev final.dev start.sockets
    final.sockets isIp unit ready wire header packet linkCrossed write
  below : UdpPublicSentLower driver now isIp pack ipCfg e4 g4 g6 six ctor start.ifaceState.stack
    final.ifaceState.stack start.dev final.dev ll lh il ih unit wire header packet linkEvents linkCrossed event age
    write
  sources : StackUdpSourcesValid final.ifaceState.stack
  interface : final.ifaceState = { start.ifaceState with stack := final.ifaceState.stack }
  /-- Only UDP's host was written. -/
  sockets : final.sockets = { start.sockets with
    udp := { start.sockets.udp with udp := final.sockets.udp.udp } }
  udpHistory : ColdWildcardResolvingSentFrom udp c₀ facts₀ n start.ifaceState.stack.last_now history
    start.sockets final.sockets ready unit wire

/-- Every native `udp_step` that sent, from a lower state at the poll clock and
any lookups. On Ethernet the interface's own Link must be an Ethernet Link whose
neighbour hint matches its table, as in every reached state. -/
theorem udp_step_sent_public_of_run
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {start : State} {ifaceOut : iface.InterfaceOf R MB} {devOut : D} {setOut : Sockets}
    {history : ColdWildcardResolvingHistory}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (.Sent, ifaceOut, devOut, setOut))
    (lower : ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor start.ifaceState.stack ll lh il ih)
    (lowerReady : LowerStackReady start.ifaceState.stack)
    (cache : IpLast6FreshAtPollClock start.ifaceState.stack)
    (sources : StackUdpSourcesValid start.ifaceState.stack)
    (station : isIp = false → start.ifaceState.stack.link.medium = .Ethernet ∧
      LinkLayerArp.LinkCoherent start.ifaceState.stack.link)
    (initial : history.At udp c₀ facts₀ n start.sockets) :
    ∃ unit ready wire header packet linkEvents linkCrossed event age write,
      UdpPublicSentReturn driver now isIp udp pack ipCfg e4 g4 g6 six ctor c₀ facts₀ n history ll lh il ih
        start ⟨ifaceOut, devOut, setOut⟩ unit ready wire header packet linkEvents linkCrossed event age write := by
  obtain ⟨unit, ready, wire, media, sent⟩ :=
    coldWildcardResolving_sent_from_of_run storage sendFacts step initial
  have final := (udp_step_keeps_ready isIp driver tcp udp step lowerReady).1
  obtain ⟨header, packet, linkEvents, linkCrossed, event, age, write, native, below⟩ :=
    media.public_lower sent.length.1 lower cache lowerReady final station
  obtain ⟨sourceFields, addressFields, _⟩ := udp_step_keeps_cache step
  obtain ⟨interface, sockets⟩ : ifaceOut = { start.ifaceState with stack := ifaceOut.stack } ∧
      setOut = { start.sockets with udp := { start.sockets.udp with udp := setOut.udp.udp } } := by
    cases media with
    | bareIp ran => exact ⟨by rw [ran.interface], ran.sockets⟩
    | ethernet ran => exact ⟨ran.interface, ran.sockets⟩
  exact ⟨unit, ready, wire, header, packet, linkEvents, linkCrossed, event, age, write, {
    media := native, below, sources := sources.of_cache_eq sourceFields addressFields, interface, sockets
    udpHistory := sent }⟩

/-- One native state from which a transport step may send: the lower histories at
the poll clock, the caches, and on Ethernet a Link that can resolve. The incoming
histories stay fixed. -/
structure PublicSendLowerAt (isIp : Bool) (pack : LinkBundlePack linkBase mtu E)
    (ipCfg : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4) (g4 : List U32) (g6 : List U128)
    (six : StartSix) (ctor : Whole.State → Prop) (ll : List E) (il : List IpNativeRoutedEv) (ih : List IpEv)
    (state : State) (linkHistory : List PollLinkEv) : Prop where
  lower : ∃ le ie ihe, ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor state.ifaceState.stack
    (ll ++ le) linkHistory (il ++ ie) (ih ++ ihe)
  ready : LowerStackReady state.ifaceState.stack
  cache : IpLast6FreshAtPollClock state.ifaceState.stack
  sources : StackUdpSourcesValid state.ifaceState.stack
  station : isIp = false → state.ifaceState.stack.link.medium = .Ethernet ∧
    LinkLayerArp.LinkCoherent state.ifaceState.stack.link

/-- The same step as a law of the transport turn. The condition below UDP holds
again at the returned state with the one device write, and the UDP history goes on
at the returned sockets. -/
theorem PublicSendLowerAt.udp_step_sent
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {start : State} {ifaceOut : iface.InterfaceOf R MB} {devOut : D} {setOut : Sockets}
    {history : ColdWildcardResolvingHistory}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (.Sent, ifaceOut, devOut, setOut))
    (live : PublicSendLowerAt isIp pack ipCfg e4 g4 g6 six ctor ll il ih start lh)
    (initial : history.At udp c₀ facts₀ n start.sockets) :
    EgressLinkDeviceReached driver now (PublicSendLowerAt isIp pack ipCfg e4 g4 g6 six ctor ll il ih)
      start ⟨ifaceOut, devOut, setOut⟩ lh ∧
    history.Reaches udp c₀ facts₀ n setOut := by
  obtain ⟨le, ie, ihe, lower⟩ := live.lower
  obtain ⟨unit, _, wire, header, packet, linkEvents, linkCrossed, event, age, write, sent⟩ :=
    udp_step_sent_public_of_run storage sendFacts step lower live.ready live.cache live.sources live.station initial
  exact ⟨⟨linkCrossed, [write], {
    lower := ⟨le ++ linkEvents, ie ++ [event, age],
      ihe ++ [.above (.unit unit.requested wire.val), .down (.unit header.requested packet.val)],
      by simpa only [List.append_assoc] using sent.below.lower.lower⟩
    ready := sent.below.lower.ready
    cache := sent.below.cache
    sources := sent.sources
    station := fun ethernet => ⟨(sent.below.station ethernet).1, (sent.below.station ethernet).2.1⟩ },
    sent.below.device⟩, sent.udpHistory.reaches⟩

/-- The same law with the UDP history inside the condition, as
`EgressTransportLinkDeviceLaws.udpStep` reads it. -/
theorem PublicSendLowerAt.udp_step_sent_indexed
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {start : State} {ifaceOut : iface.InterfaceOf R MB} {devOut : D} {setOut : Sockets}
    {history : ColdWildcardResolvingHistory}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (.Sent, ifaceOut, devOut, setOut))
    (live : PublicSendLowerAt isIp pack ipCfg e4 g4 g6 six ctor ll il ih start lh ∧
      history.Reaches udp c₀ facts₀ n start.sockets) :
    EgressLinkDeviceReached driver now
      (fun (state : State) links => PublicSendLowerAt isIp pack ipCfg e4 g4 g6 six ctor ll il ih state links ∧
        history.Reaches udp c₀ facts₀ n state.sockets)
      start ⟨ifaceOut, devOut, setOut⟩ lh := by
  obtain ⟨current, added, lookupAdded, at_, events, log⟩ := live.2
  obtain ⟨⟨links, frames, below, device⟩, after, added', lookupAdded', next, events', log'⟩ :=
    PublicSendLowerAt.udp_step_sent storage sendFacts step live.1 at_
  exact ⟨links, frames, ⟨below, after, added.append added', lookupAdded ++ lookupAdded', next,
    by rw [events', events, ColdWildcardEgressEvents.append_assoc], by rw [log', log, List.append_assoc]⟩, device⟩

#print axioms udp_step_sent_public_of_run
#print axioms PublicSendLowerAt.udp_step_sent
#print axioms PublicSendLowerAt.udp_step_sent_indexed

end StackGlue.Poll
