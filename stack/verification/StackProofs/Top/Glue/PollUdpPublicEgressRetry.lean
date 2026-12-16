import StackProofs.Top.Glue.PollUdpPublicEgressRetryLower
import StackProofs.Top.Glue.PollUdpPublicEgressRetrySockets
import StackProofs.Top.Glue.PollUdpPublicEgressRetryHeads
import StackProofs.Top.Glue.PollUdpPublicPollDeviceHistory

/-! # A public `udp_step` that answered `.Retry`, on both media

One native step: Link's, IP's and the device's histories, the caches, and the UDP
history with its lookups, all at the interface, device and sockets it returned.
This is the state from which the scheduler runs its next lower step, and then the
pull. -/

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
variable {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- What the step `start → final` that answered `.Retry` left, before any pull.
`unit` is the SEND UDP prepared and `answer` what IP or Link said to it. -/
structure UdpPublicRetryReturn (driver : device.Device D) (now : time.Instant) (isIp : Bool)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (pack : LinkBundlePack linkBase mtu E)
    (ipCfg : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4) (g4 : List U32) (g6 : List U128)
    (six : Whole.Six) (ctor : Whole.State → Prop) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (history : ColdWildcardResolvingHistory) (ll : List E) (lh : List PollLinkEv)
    (il : List IpNativeRoutedEv) (ih : List IpEv) (start final : State)
    (ready : fictionet_layer_udp.Udp UM U P Rows Addr)
    (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) (answer : TransportRetryAnswer)
    (linkEvents : List E) (linkCrossed : List PollLinkEv) (ipEvents : List IpNativeRoutedEv)
    (ipCrossed : List IpEv) : Prop where
  calls : UdpRetryCalls udp.fictionet_layer_udpmemoryMemoryInst start.ifaceState.stack.last_now
    start.sockets.udp.udp ready final.sockets.udp.udp unit answer
  crossed : TransportRetryCrossed isIp start.ifaceState.stack final.ifaceState.stack unit.requested answer
    linkCrossed ipCrossed
  /-- Link's and IP's histories gained exactly what crossed, and the next lower
  step may start here. TCP has the next turn. -/
  lower : ColdWildcardLowerReturn pack ipCfg e4 g4 g6 six ctor
    { start.ifaceState.stack with turn := .First } final.ifaceState.stack ll lh il ih
    linkEvents linkCrossed ipEvents ipCrossed
  cache : IpLast6FreshAtPollClock final.ifaceState.stack
  sources : StackUdpSourcesValid final.ifaceState.stack
  interface : final.ifaceState = { start.ifaceState with stack := final.ifaceState.stack }
  /-- The device was not asked. -/
  device : final.dev = start.dev ∧ LinkDeviceTransmitTrace driver now start.dev final.dev linkCrossed []
  /-- Only UDP's host was written. -/
  sockets : final.sockets = { start.sockets with
    udp := { start.sockets.udp with udp := final.sockets.udp.udp } }
  udpHistory : ColdWildcardResolvingRetried udp c₀ facts₀ n start.ifaceState.stack.last_now history
    start.sockets final.sockets ready unit answer
  /-- The SEND error the next pull finds: the reason of a refusal, or none. -/
  owed : final.sockets.udp.udp.send_error = answer.owes
  /-- With no error owed, the heads that decide whether that pull is quiet. -/
  heads : ∀ token, answer = .later token →
    (UdpHeadsStay udp.fictionet_layer_udpmemoryMemoryInst n final.sockets.udp.udp ↔
      ∀ i m, i.val < n.val → i ≠ ready.chosen →
        fictionet_layer_udp.Udp.first udp.fictionet_layer_udpmemoryMemoryInst start.sockets.udp.udp i =
          ok (some m) →
        UdpHeadStays udp.fictionet_layer_udpmemoryMemoryInst start.sockets.udp.udp m)

/-- Every native `udp_step` that answered `.Retry`, from a lower state at the poll
clock and any lookups. -/
theorem udp_step_retry_public_of_run
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {start : State} {ifaceOut : iface.InterfaceOf R MB} {devOut : D} {setOut : Sockets}
    {history : ColdWildcardResolvingHistory}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (.Retry, ifaceOut, devOut, setOut))
    (lower : ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor start.ifaceState.stack ll lh il ih)
    (lowerReady : LowerStackReady start.ifaceState.stack)
    (cache : IpLast6FreshAtPollClock start.ifaceState.stack)
    (sources : StackUdpSourcesValid start.ifaceState.stack)
    (initial : history.At udp c₀ facts₀ n start.sockets) :
    ∃ ready unit answer linkEvents linkCrossed ipEvents ipCrossed,
      UdpPublicRetryReturn driver now isIp udp pack ipCfg e4 g4 g6 six ctor c₀ facts₀ n history ll lh il ih
        start ⟨ifaceOut, devOut, setOut⟩ ready unit answer linkEvents linkCrossed ipEvents ipCrossed := by
  obtain ⟨unit, ready, answer, linkCrossed, ipCrossed, calls, crossed⟩ := udp_step_retry_crossed_of_run step
  obtain ⟨_, deviceKept, _, interface, _, _, turn, _, sockets, keepsReady, _⟩ :=
    udp_step_retry_frame_and_handoff_state isIp driver tcp udp step
  obtain ⟨linkEvents, ipEvents, reached⟩ := crossed.lower_return lower cache (keepsReady lowerReady)
  rw [turn] at reached
  obtain ⟨_, _, _, _, fresh, _⟩ := crossed.keeps_native_cache
  obtain ⟨sourceFields, addressFields⟩ := udp_step_keeps_cache step
  obtain ⟨retried, owed⟩ := coldWildcardResolving_retried_of_calls storage sendFacts step calls crossed initial
  refine ⟨ready, unit, answer, linkEvents, linkCrossed, ipEvents, ipCrossed, {
    calls, crossed, lower := reached, cache := fresh cache
    sources := sources.of_cache_eq sourceFields addressFields
    interface, device := ⟨deviceKept, ?_, crossed.no_device_frames⟩
    sockets, udpHistory := retried, owed, heads := fun token later => ?_ }⟩
  · rw [deviceKept]; exact .nil _
  · subst later
    obtain ⟨_, _, _, _, st⟩ := initial
    exact (udp_retry_later_headsStay_iff (udpRowsOkOfLawful storage.rows) st.body.count calls).2

/-- One native state at the poll clock with its lower histories and the UDP
history, whose wildcards may wait for lookups. The incoming histories stay fixed. -/
structure IndexedResolvingEgressAt (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (pack : LinkBundlePack linkBase mtu E) (ipCfg : fictionet_layer_ip.Config)
    (e4 : List fictionet_layer_ip.Cidr4) (g4 : List U32) (g6 : List U128) (six : Whole.Six)
    (ctor : Whole.State → Prop) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (history : ColdWildcardResolvingHistory) (ll : List E) (il : List IpNativeRoutedEv) (ih : List IpEv)
    (state : State) (linkHistory : List PollLinkEv) : Prop where
  lower : ∃ le ie ihe, ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor state.ifaceState.stack
    (ll ++ le) linkHistory (il ++ ie) (ih ++ ihe)
  ready : LowerStackReady state.ifaceState.stack
  cache : IpLast6FreshAtPollClock state.ifaceState.stack
  sources : StackUdpSourcesValid state.ifaceState.stack
  udpHistory : history.Reaches udp c₀ facts₀ n state.sockets

/-- The same step in the form the transport turn's fold reads. -/
theorem IndexedResolvingEgressAt.udp_step_retry
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {start : State} {ifaceOut : iface.InterfaceOf R MB} {devOut : D} {setOut : Sockets}
    {history : ColdWildcardResolvingHistory}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (.Retry, ifaceOut, devOut, setOut))
    (live : IndexedResolvingEgressAt udp pack ipCfg e4 g4 g6 six ctor c₀ facts₀ n history ll il ih start lh) :
    EgressLinkDeviceReached driver now
      (IndexedResolvingEgressAt udp pack ipCfg e4 g4 g6 six ctor c₀ facts₀ n history ll il ih)
      start ⟨ifaceOut, devOut, setOut⟩ lh := by
  obtain ⟨⟨le, ie, ihe, lower⟩, ready, cache, sources, current, added, lookupAdded, atStart, events, log⟩ := live
  obtain ⟨_, _, _, linkEvents, linkCrossed, ipEvents, ipCrossed, back⟩ :=
    udp_step_retry_public_of_run storage sendFacts step lower ready cache sources atStart
  obtain ⟨next, added', lookupAdded', atNext, events', log'⟩ := back.udpHistory.reaches
  refine ⟨linkCrossed, [], ⟨⟨le ++ linkEvents, ie ++ ipEvents, ihe ++ ipCrossed, ?_⟩, back.lower.ready,
    back.cache, back.sources, next, added.append added', lookupAdded ++ lookupAdded', atNext, ?_, ?_⟩,
    back.device.2⟩
  · simpa only [List.append_assoc] using back.lower.lower
  · rw [events', events, ColdWildcardEgressEvents.append_assoc]
  · rw [log', log, List.append_assoc]

#print axioms udp_step_retry_public_of_run
#print axioms IndexedResolvingEgressAt.udp_step_retry

end StackGlue.Poll
