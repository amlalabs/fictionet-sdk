import StackProofs.Top.Glue.PollUdpPublicPollTcpTurn
import StackProofs.Top.Glue.PollAdmittedClockNativeConcrete
import StackProofs.Top.Glue.PollUdpPublicEgressRetry
import StackProofs.Top.Glue.PollUdpPublicEgressSent
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedPullAllRun
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingOrdinaryStep
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingNotice

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip.Host IpLayerTop Machines Machines.Calls
open UdpLayerSim UdpLayerTop UdpLayerRfc StackEffect.StorageSliceVec
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {driver : device.Device D} {now : time.Instant} {isIp : Bool}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
variable {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
variable {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}
variable {c₀ : Cfg} {facts : Udp.Host.Facts} {n : Usize} {history : ColdWildcardResolvingHistory}
variable {ll : List E} {il : List IpNativeRoutedEv} {ih : List IpEv}

local notation "Live" =>
  PublicPollEgressAt pack laws ipCfg e4 g4 g6 six ctor (history.Reaches udp c₀ facts n) ll il ih
local notation "Ready" =>
  IndexedPublicTransportReady (ipCfg := ipCfg) (e4 := e4) (g4 := g4) (g6 := g6)
    (six := six) (ctor := ctor) pack ll il ih
local notation "AtTurn" => (fun (s : State) lh => Live s lh ∧ Ready (iface.InterfaceOf.stack (EgressState.ifaceState s)) lh)
local notation "AtUdpTurn" =>
  IndexedResolvingEgressAt udp pack ipCfg e4 g4 g6 six ctor c₀ facts n history ll il ih

theorem ColdWildcardResolvingHistory.reaches_of_udp_eq
    {before after : Sockets} (eq : after.udp = before.udp)
    (live : history.Reaches udp c₀ facts n before) :
    history.Reaches udp c₀ facts n after := by
  obtain ⟨reached, es, lookups, at_, events, log⟩ := live
  refine ⟨reached, es, lookups, ?_, events, log⟩
  unfold ColdWildcardResolvingHistory.At at *
  rw [eq]
  exact at_

private theorem ready_to_udp_turn {state : State} {lh : List PollLinkEv}
    (live : AtTurn state lh) : AtUdpTurn state lh :=
  ⟨live.2.2, live.1.ready, live.2.1, live.1.sources, live.1.udpHistory⟩

private theorem udp_turn_to_ready {state : State} {lh : List PollLinkEv}
    (live : AtUdpTurn state lh) : AtTurn state lh := by
  obtain ⟨le, ie, ihe, lower⟩ := live.lower
  exact ⟨⟨⟨state.ifaceState.stack.last_now, le, ie, ihe, Or.inr lower⟩,
    live.ready, live.sources, live.udpHistory⟩, live.cache, le, ie, ihe, lower⟩

/-- The real UDP retry returns the same native device/lower receipt and the
next resolving socket state at the clock reached by the lower drain. -/
theorem public_resolving_turn_udp_retry
    (storage : UdpStorageLaws (udpMemOf udp)) (factsRead : LayerFactsOf c₀ facts)
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets} {lh : List PollLinkEv}
    (run : iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (.Retry, s', dev', set')) (live : AtTurn start lh) :
    EgressLinkDeviceReached driver now AtTurn start ⟨s', dev', set'⟩ lh := by
  obtain ⟨added, frames, out, device⟩ :=
    IndexedResolvingEgressAt.udp_step_retry storage factsRead.send_facts run (ready_to_udp_turn live)
  exact ⟨added, frames, udp_turn_to_ready out, device⟩

/-- A native idle UDP prepare can update its socket wrapper. Carry the actual
transition through the indexed resolving relation and emit no device frame. -/
theorem public_resolving_turn_udp_nothing
    (storage : UdpStorageLaws (udpMemOf udp)) (factsRead : LayerFactsOf c₀ facts)
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets} {lh : List PollLinkEv}
    (run : iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (.Nothing, s', dev', set')) (live : AtTurn start lh) :
    EgressLinkDeviceReached driver now AtTurn start ⟨s', dev', set'⟩ lh := by
  obtain ⟨_, _, _, initial, events, log⟩ := live.1.udpHistory
  obtain ⟨_, lower⟩ := coldWildcardResolving_udp_step_no_send_of_run storage (by intro impossible; cases impossible) run initial
  obtain ⟨rfl, rfl⟩ := lower
  have extended := coldWildcardResolving_udp_step_reaches storage factsRead.send_facts run initial
  exact EgressLinkDeviceReached.withoutFrames rfl
    ⟨⟨live.1.lower, live.1.ready, live.1.sources, ColdWildcardResolvingHistory.reaches_trans events log extended⟩,
      live.2⟩

/-- A Full result keeps the aligned layer histories and records the device's
actual buffer return, with no sent frame. UDP retains its prepared queue. -/
theorem public_resolving_turn_udp_full
    (storage : UdpStorageLaws (udpMemOf udp)) (factsRead : LayerFactsOf c₀ facts)
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets} {lh : List PollLinkEv}
    (run : iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (.Full, s', dev', set')) (live : AtTurn start lh) :
    EgressLinkDeviceReached driver now AtTurn start ⟨s', dev', set'⟩ lh := by
  obtain ⟨cache, le, ie, ihe, lower⟩ := live.2
  obtain ⟨_, outcome, _, ip, clock, due, _, linkClock, linkDue, arpDue, _, _, _, _⟩ :=
    udp_step_full_frame_and_tx_trace isIp driver tcp udp run
  have device : LinkDeviceTransmitTrace driver now start.dev dev' [] [] := by
    cases outcome with
    | denied transmit unavailable => exact ⟨.denied transmit unavailable (.nil _), rfl⟩
  have stable : pack.Rel₁ s'.stack.link (ll ++ le) lh ∧ StackUdpSourcesValid s'.stack := by
    have ops := udp_step_full_operations isIp driver tcp udp run
    cases ops with
    | bareIp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ state _ =>
      exact ⟨by rw [state]; exact lower.link,
        live.1.sources.of_cache_eq (by rw [state]) (by rw [state])⟩
    | ethernet hIsIp unit header mac linkNext hdrLen total prepared lentBack raw rawBack linkLen linkLeast
        udpOffer unitLeast ipHeader ipLeast sendTo linkPrepHdr linkHeader linkFrame hdrSum totalSum
        nativePrep lent receipt transmit unavailable lentBackEq devWrite txTrace outcome stateWrite socketsWrite =>
      obtain ⟨_, _, ran, reached, _⟩ := pack.m₁.header _ lower.link
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj (linkHeader.symm.trans ran)
      exact ⟨by rw [stateWrite]; exact reached,
        live.1.sources.of_cache_eq (by rw [stateWrite]) (by rw [stateWrite])⟩
  have ready : LowerStackReady s'.stack := by
    refine ⟨?_, ?_, ?_⟩
    · rw [due, linkDue, arpDue]; exact live.1.ready.linkDue
    · rw [linkClock, clock]; exact live.1.ready.linkClock
    · rw [ip, clock]; exact live.1.ready.ipClock
  have fresh : IpLast6FreshAtPollClock s'.stack := by
    unfold IpLast6FreshAtPollClock
    rw [ip, clock]
    exact cache
  have aligned : ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor s'.stack
      (ll ++ le) lh (il ++ ie) (ih ++ ihe) :=
    ⟨stable.1, ip.symm ▸ lower.ip, by rw [ip, clock]; exact lower.clock⟩
  obtain ⟨_, _, _, initial, events, log⟩ := live.1.udpHistory
  have extended := coldWildcardResolving_udp_step_reaches storage factsRead.send_facts run initial
  refine ⟨[], [], ?_, device⟩
  simp only [List.append_nil]
  exact ⟨⟨⟨s'.stack.last_now, le, ie, ihe, Or.inr aligned⟩, ready, stable.2,
    ColdWildcardResolvingHistory.reaches_trans events log extended⟩, fresh, le, ie, ihe, aligned⟩

/-- Every actual TCP branch advances the physical network and keeps the
resolving UDP state at the returned socket set. -/
private theorem resolving_turn_tcp
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets}
    {went : iface.Went} {lh : List PollLinkEv}
    (run : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (went, s', dev', set'))
    (live : AtTurn start lh)
    (station : isIp = false → start.ifaceState.stack.link.medium = .Ethernet ∧
      LinkLayerArp.LinkCoherent start.ifaceState.stack.link) :
    EgressLinkDeviceReached driver now AtTurn start ⟨s', dev', set'⟩ lh := by
  have keeps {before after : Sockets} (eq : after.udp = before.udp) :=
    ColdWildcardResolvingHistory.reaches_of_udp_eq (udp := udp) (c₀ := c₀) (facts := facts)
      (n := n) (history := history) eq
  cases went with
  | Nothing => exact PublicPollEgressAt.tcp_step_nothing_at_turn keeps run live
  | Full => exact PublicPollEgressAt.tcp_step_full_preserves_history keeps run live
  | Retry => exact PublicPollEgressAt.tcp_step_retry_aligned keeps run live
  | Sent =>
    cases isIp with
    | false => exact PublicPollEgressAt.tcp_step_ethernet_sent keeps run live (station rfl).1 (station rfl).2
    | true => exact PublicPollEgressAt.tcp_step_ip_sent keeps run live

theorem public_resolving_turn_tcp
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets}
    {went : iface.Went} {lh : List PollLinkEv}
    (run : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (went, s', dev', set'))
    (live : AtTurn start lh)
    (medium : isIp = false → start.ifaceState.stack.link.medium = .Ethernet)
    (coherent : LinkLayerArp.LinkCoherent start.ifaceState.stack.link) :
    EgressLinkDeviceReached driver now AtTurn start ⟨s', dev', set'⟩ lh :=
  resolving_turn_tcp run live (fun ethernet => ⟨medium ethernet, coherent⟩)

/-- Read the literal reports from the same reached native pull and retain the
interface/device history at the same returned socket set. -/
theorem public_resolving_egress_pull
    (storage : UdpStorageLaws (udpMemOf udp)) (factsRead : LayerFactsOf c₀ facts)
    {start : State} {lh : List PollLinkEv}
    {after : sockets.udp.UdpSockets UM UE U P Rows Addr} {tick : U64}
    {handed : Bool} (run : sockets.udp.UdpSockets.pull_all udp start.sockets.udp tick = ok (handed, after))
    (live : Live start lh) : Live {start with sockets := {start.sockets with udp := after}} lh := by
  obtain ⟨_, _, _, atStart, events, log⟩ := live.udpHistory
  obtain ⟨_, _, _, _, receipt, finalAt⟩ :=
    coldWildcardResolving_egress_pull_all storage factsRead.send_facts run atStart
  exact ⟨live.lower, live.ready, live.sources,
    ColdWildcardResolvingHistory.reaches_trans events log (receipt.reaches finalAt)⟩

theorem public_resolving_egress_sweep
    {start : State} {after : Sockets} {lh : List PollLinkEv} {swept : Bool}
    (run : sockets.upper.SocketSet.finish_egress_poll tcp udp start.sockets = ok (swept, after))
    (live : Live start lh) : Live {start with sockets := after} lh :=
  ⟨live.lower, live.ready, live.sources,
    ColdWildcardResolvingHistory.reaches_of_udp_eq (coldWildcard_finish_egress_poll_udp run) live.udpHistory⟩

/-- Assemble the native scheduler's resolving turn laws from the literal UDP
sent receipt and the Link facts of each reached turn. -/
private theorem resolving_native_link_device_calls_of_sent
    (storage : UdpStorageLaws (udpMemOf udp)) (factsRead : LayerFactsOf c₀ facts)
    (linkFacts : ∀ {state : State} {lh : List PollLinkEv}, AtTurn state lh →
      isIp = false → state.ifaceState.stack.link.medium = .Ethernet ∧
        LinkLayerArp.LinkCoherent state.ifaceState.stack.link)
    (udpSent : ∀ {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets} {lh : List PollLinkEv},
      iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now start.dev
        start.sockets = ok (.Sent, s', dev', set') → AtTurn start lh →
      EgressLinkDeviceReached driver now AtTurn start ⟨s', dev', set'⟩ lh) :
    EgressNativeLinkDeviceTurnLaws driver now tcp udp isIp Live Ready where
  clock _ live := ⟨live.lower, live.ready, live.sources, live.udpHistory⟩
  lower := PublicPollEgressAt.lower_step
  drain := PublicPollEgressAt.lower_drain_aligned
  expire ended live := live.expire ended
  turn {start ifaceOut devOut setOut tcpDue udpMay changed marked went lh} run live := by
    have keeps {before after : Sockets} (eq : after.udp = before.udp) :=
      ColdWildcardResolvingHistory.reaches_of_udp_eq (udp := udp) (c₀ := c₀) (facts := facts)
        (n := n) (history := history) eq
    have tcpStep {s : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets}
        {result : iface.Went} {log : List PollLinkEv}
        (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s.ifaceState now s.dev s.sockets =
          ok (result, s', dev', set')) (_ : result ≠ .Nothing) (reached : AtTurn s log) :
        EgressLinkDeviceReached driver now AtTurn s ⟨s', dev', set'⟩ log :=
      resolving_turn_tcp step reached (linkFacts reached)
    have udpStep {s : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets}
        {result : iface.Went} {log : List PollLinkEv}
        (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s.ifaceState now s.dev s.sockets =
          ok (result, s', dev', set')) (reached : AtTurn s log) :
        EgressLinkDeviceReached driver now AtTurn s ⟨s', dev', set'⟩ log := by
      cases result with
      | Nothing => exact public_resolving_turn_udp_nothing storage factsRead step reached
      | Full => exact public_resolving_turn_udp_full storage factsRead step reached
      | Retry => exact public_resolving_turn_udp_retry storage factsRead step reached
      | Sent => exact udpSent step reached
    obtain ⟨added, ops, reached, device⟩ :=
      PublicPollEgressAt.transport_turn_with_readiness keeps tcpStep udpStep run live
    exact ⟨added, ops, ⟨reached.1, fun _ => reached.2⟩, device⟩
  pull _ run := public_resolving_egress_pull storage factsRead run
  textWaits _ live := ⟨live.lower, live.ready, live.sources, live.udpHistory⟩
  sweep := public_resolving_egress_sweep

theorem public_resolving_native_link_device_calls_of_sent
    (storage : UdpStorageLaws (udpMemOf udp)) (factsRead : LayerFactsOf c₀ facts)
    (linkFacts : ∀ {state : State} {lh : List PollLinkEv}, AtTurn state lh →
      (isIp = false → state.ifaceState.stack.link.medium = .Ethernet) ∧
        LinkLayerArp.LinkCoherent state.ifaceState.stack.link)
    (udpSent : ∀ {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets} {lh : List PollLinkEv},
      iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now start.dev
        start.sockets = ok (.Sent, s', dev', set') → AtTurn start lh →
      EgressLinkDeviceReached driver now AtTurn start ⟨s', dev', set'⟩ lh) :
    EgressNativeLinkDeviceTurnLaws driver now tcp udp isIp Live Ready :=
  resolving_native_link_device_calls_of_sent storage factsRead
    (fun reached ethernet => ⟨(linkFacts reached).1 ethernet, (linkFacts reached).2⟩) udpSent

/-- Use the actual sent step, its physical frame and its indexed UDP return
in the native scheduler law. The Link reader applies at each reached turn. -/
private theorem resolving_native_link_device_calls
    (storage : UdpStorageLaws (udpMemOf udp)) (factsRead : LayerFactsOf c₀ facts)
    (linkFacts : ∀ {state : State} {lh : List PollLinkEv}, AtTurn state lh →
      isIp = false → state.ifaceState.stack.link.medium = .Ethernet ∧
        LinkLayerArp.LinkCoherent state.ifaceState.stack.link) :
    EgressNativeLinkDeviceTurnLaws driver now tcp udp isIp Live Ready := by
  apply resolving_native_link_device_calls_of_sent storage factsRead linkFacts
  intro start s' dev' set' lh run reached
  have lower : PublicSendLowerAt isIp pack ipCfg e4 g4 g6 six ctor ll il ih start lh :=
    ⟨reached.2.2, reached.1.ready, reached.2.1, reached.1.sources, linkFacts reached⟩
  obtain ⟨added, ops, final, device⟩ :=
    PublicSendLowerAt.udp_step_sent_indexed storage factsRead.send_facts run ⟨lower, reached.1.udpHistory⟩
  exact ⟨added, ops, udp_turn_to_ready ⟨final.1.lower, final.1.ready, final.1.cache,
    final.1.sources, final.2⟩, device⟩

theorem public_resolving_native_link_device_calls
    (storage : UdpStorageLaws (udpMemOf udp)) (factsRead : LayerFactsOf c₀ facts)
    (linkFacts : ∀ {state : State} {lh : List PollLinkEv}, AtTurn state lh →
      (isIp = false → state.ifaceState.stack.link.medium = .Ethernet) ∧
        LinkLayerArp.LinkCoherent state.ifaceState.stack.link) :
    EgressNativeLinkDeviceTurnLaws driver now tcp udp isIp Live Ready :=
  resolving_native_link_device_calls storage factsRead
    (fun reached ethernet => ⟨(linkFacts reached).1 ethernet, (linkFacts reached).2⟩)

/-- The constructor-selected Link relation supplies its station facts at each
reached Ethernet turn. The bare-IP turn follows its native device path. -/
theorem public_resolving_native_link_device_calls_of_configured_link
    {cfg : _root_.Link.Calls.Config} {medium : fictionet_layer_link.Medium}
    (pack : LinkBundlePack linkBase mtu LinkConfigEv) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    {linkLog : List LinkConfigEv}
    (rel : pack.Rel₁ = configuredLinkRelForMedium cfg mtu medium)
    (selectedMedium : isIp = isIpMediumBool medium)
    (storage : UdpStorageLaws (udpMemOf udp)) (factsRead : LayerFactsOf c₀ facts) :
    EgressNativeLinkDeviceTurnLaws driver now tcp udp isIp
      (PublicPollEgressAt pack laws ipCfg e4 g4 g6 six ctor (history.Reaches udp c₀ facts n) linkLog il ih)
      (IndexedPublicTransportReady (ipCfg := ipCfg) (e4 := e4) (g4 := g4) (g6 := g6)
        (six := six) (ctor := ctor) pack linkLog il ih) := by
  apply resolving_native_link_device_calls storage factsRead
  intro state lh reached ethernet
  obtain ⟨_, le, _, _, lower⟩ := reached.2
  have link := lower.link
  rw [rel] at link
  obtain ⟨fixed, coherent⟩ := configuredLinkRelForMedium_media link
  have actual := fixed.trans ((medium_of_isIpMediumBool selectedMedium).2.1 ethernet)
  exact ⟨actual, coherent actual⟩

#print axioms public_resolving_native_link_device_calls_of_configured_link
#print axioms public_resolving_native_link_device_calls
#print axioms public_resolving_native_link_device_calls_of_sent
#print axioms public_resolving_turn_udp_retry
#print axioms public_resolving_turn_udp_nothing
#print axioms public_resolving_turn_udp_full
#print axioms public_resolving_turn_tcp
#print axioms public_resolving_egress_pull
#print axioms public_resolving_egress_sweep

end StackGlue.Poll
