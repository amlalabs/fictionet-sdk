import StackProofs.Top.Glue.PollUdpPublicPollDeviceHistory
import StackProofs.Top.Glue.PollLinkDeviceFramesEgressTurns
import StackProofs.Top.Glue.PollTcpEgressSpecCore
import StackProofs.Top.Glue.PollEgressLinkClockLeaves
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressTcpLower
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressTcpLowerUnsent

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip.Host IpLayerTop Machines Machines.Calls
open UdpLayerSim UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {driver : device.Device D} {now : time.Instant} {isIp : Bool}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
variable {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}
variable {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}
variable {c₀ : Cfg} {facts : Udp.Host.Facts} {n : Usize} {history : ColdWildcardEgressHistory}
variable {ll : List E} {il : List IpNativeRoutedEv} {ih : List IpEv}

local notation "Live" =>
  IndexedPublicPollEgressAt udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts n history ll il ih
local notation "Fresh" => (fun (s : State) lh => Live s lh ∧
  IpLast6FreshAtPollClock (iface.InterfaceOf.stack (EgressState.ifaceState s)))

local notation "Aligned" => (fun (s : State) lh => Live s lh ∧
  IndexedPublicTransportReady (ipCfg := ipCfg) (e4 := e4) (g4 := g4) (g6 := g6)
    (six := six) (ctor := ctor) pack ll il ih (iface.InterfaceOf.stack (EgressState.ifaceState s)) lh)

private theorem reached_of_udp_eq {before after : Sockets}
    (reached : history.Reaches udp c₀ facts n before) (udpEq : after.udp = before.udp) :
    history.Reaches udp c₀ facts n after := by
  obtain ⟨current, added, atStart, exactHistory⟩ := reached
  refine ⟨current, added, ?_, exactHistory⟩
  unfold ColdWildcardEgressHistory.At at *
  rw [udpEq]
  exact atStart

/-- An exact stack and UDP return carries the indexed histories through a TCP writeback. -/
theorem IndexedPublicPollEgressAt.of_stack_udp_eq
    {before after : State} {lh : List PollLinkEv}
    (live : Live before lh)
    (stack : after.ifaceState.stack = before.ifaceState.stack)
    (udpState : after.sockets.udp = before.sockets.udp) : Live after lh := by
  exact ⟨by simpa only [stack] using live.lower, stack.symm ▸ live.ready,
    stack.symm ▸ live.sources, reached_of_udp_eq live.udpHistory udpState⟩

local notation "AtTurn[" ready "]" => (fun (s : State) lh =>
  Live s lh ∧ ready (iface.InterfaceOf.stack (EgressState.ifaceState s)) lh)

theorem IndexedPublicPollEgressAt.tcp_step_nothing_at_turn
    {ready : Stack R MB → List PollLinkEv → Prop}
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets}
    {lh : List PollLinkEv}
    (run : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (.Nothing, s', dev', set')) (atStart : AtTurn[ready] start lh) :
    EgressLinkDeviceReached driver now (AtTurn[ready]) start ⟨s', dev', set'⟩ lh := by
  obtain ⟨rfl, rfl, _, _, rfl⟩ := tcp_step_nothing_inv run
  exact EgressLinkDeviceReached.withoutFrames rfl ⟨atStart.1.of_stack_udp_eq rfl rfl, atStart.2⟩

/-- Native idle TCP prepare updates the literal TCP host with no writes to the
driver. The same reached stack, route clock, and indexed UDP history remain. -/
theorem IndexedPublicPollEgressAt.tcp_step_nothing
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets}
    {lh : List PollLinkEv}
    (run : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (.Nothing, s', dev', set')) (atStart : Fresh start lh) :
    EgressLinkDeviceReached driver now Fresh start ⟨s', dev', set'⟩ lh :=
  IndexedPublicPollEgressAt.tcp_step_nothing_at_turn
    (ready := fun stack _ => IpLast6FreshAtPollClock stack) run atStart

/-- Native TCP wake and completion preserve any turn readiness that reads
only the actual stack and Link history. Fold the native step receipts. -/
theorem IndexedPublicPollEgressAt.transport_turn_with_readiness
    {ready : Stack R MB → List PollLinkEv → Prop}
    (tcpStep : ∀ {start : State} {s' : iface.InterfaceOf R MB} {dev' : D}
      {set' : Sockets} {went : iface.Went} {lh : List PollLinkEv},
      iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now start.dev start.sockets =
        ok (went, s', dev', set') → went ≠ .Nothing → AtTurn[ready] start lh →
      EgressLinkDeviceReached driver now (AtTurn[ready]) start ⟨s', dev', set'⟩ lh)
    (udpStep : ∀ {start : State} {s' : iface.InterfaceOf R MB} {dev' : D}
      {set' : Sockets} {went : iface.Went} {lh : List PollLinkEv},
      iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now start.dev start.sockets =
        ok (went, s', dev', set') → AtTurn[ready] start lh →
      EgressLinkDeviceReached driver now (AtTurn[ready]) start ⟨s', dev', set'⟩ lh)
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets}
    {tcpDue udpMay changed marked : Bool} {went : iface.Went} {lh : List PollLinkEv}
    (run : iface.egress.InterfaceOf.turn isIp driver tcp udp start.ifaceState now start.dev
      start.sockets (tcpDue, udpMay) changed = ok (went, s', dev', set', marked))
    (atStart : AtTurn[ready] start lh) :
    EgressLinkDeviceReached driver now (AtTurn[ready]) start ⟨s', dev', set'⟩ lh := by
  have turns : EgressTransportLinkDeviceLaws driver now tcp udp isIp (AtTurn[ready]) :=
    { tcpStep := fun {start s' dev' set' went lh} step live => by
        by_cases idle : went = .Nothing
        · subst went
          exact IndexedPublicPollEgressAt.tcp_step_nothing_at_turn step live
        · exact tcpStep step idle live
      udpStep := udpStep
      tcpWake := fun _ _ live => ⟨live.1.of_stack_udp_eq rfl rfl, live.2⟩
      tcpDone := fun _ live => ⟨live.1.of_stack_udp_eq rfl rfl, live.2⟩ }
  exact turns.turn run atStart

theorem IndexedPublicPollEgressAt.transport_turn_of_steps
    (tcpStep : ∀ {start : State} {s' : iface.InterfaceOf R MB} {dev' : D}
      {set' : Sockets} {went : iface.Went} {lh : List PollLinkEv},
      iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now start.dev start.sockets =
        ok (went, s', dev', set') → went ≠ .Nothing → Fresh start lh →
      EgressLinkDeviceReached driver now Fresh start ⟨s', dev', set'⟩ lh)
    (udpStep : ∀ {start : State} {s' : iface.InterfaceOf R MB} {dev' : D}
      {set' : Sockets} {went : iface.Went} {lh : List PollLinkEv},
      iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now start.dev start.sockets =
        ok (went, s', dev', set') → Fresh start lh →
      EgressLinkDeviceReached driver now Fresh start ⟨s', dev', set'⟩ lh)
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets}
    {tcpDue udpMay changed marked : Bool} {went : iface.Went} {lh : List PollLinkEv}
    (run : iface.egress.InterfaceOf.turn isIp driver tcp udp start.ifaceState now start.dev
      start.sockets (tcpDue, udpMay) changed = ok (went, s', dev', set', marked))
    (atStart : Fresh start lh) :
    EgressLinkDeviceReached driver now Fresh start ⟨s', dev', set'⟩ lh :=
  IndexedPublicPollEgressAt.transport_turn_with_readiness
    (ready := fun stack _ => IpLast6FreshAtPollClock stack) tcpStep udpStep run atStart

/-- The first continued lower drain gives an aligned Link history. On device
denial the actual TCP offer leaves that history and IP intact, with the
driver's literal return and the new neighbour hint. -/
theorem IndexedPublicPollEgressAt.tcp_step_full
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets}
    {lh : List PollLinkEv}
    (run : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (.Full, s', dev', set')) (atStart : Aligned start lh)
    (coherent : LinkLayerArp.LinkCoherent start.ifaceState.stack.link) :
    EgressLinkDeviceReached driver now Aligned start ⟨s', dev', set'⟩ lh := by
  obtain ⟨cacheFresh, le, ie, ihe, lower⟩ := atStart.2
  have full := tcp_step_full_lower_of_run isIp driver tcp udp pack run lower.link coherent
  have aligned : ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor s'.stack
      (ll ++ le) lh (il ++ ie) (ih ++ ihe) :=
    ⟨full.link, by rw [full.interface]; exact lower.ip,
      by rw [full.interface]; exact lower.clock⟩
  have fresh : IpLast6FreshAtPollClock s'.stack := by
    have ipEq : s'.stack.ip = start.ifaceState.stack.ip := by rw [full.interface]
    have timeEq : s'.stack.last_now = start.ifaceState.stack.last_now := by rw [full.interface]
    unfold IpLast6FreshAtPollClock
    rw [ipEq, timeEq]
    exact cacheFresh
  have ready : LowerStackReady s'.stack := by
    have ready := atStart.1.ready
    rw [full.interface]
    exact ⟨ready.linkDue, ready.linkClock, ready.ipClock⟩
  refine ⟨[], [], ?_, full.device⟩
  simp only [List.append_nil]
  exact ⟨⟨⟨start.ifaceState.stack.last_now, le, ie, ihe, Or.inr aligned⟩, ready,
    atStart.1.sources.of_cache_eq (by rw [full.interface]) (by rw [full.interface]),
    reached_of_udp_eq atStart.1.udpHistory (by rw [full.sockets])⟩,
    fresh, le, ie, ihe, aligned⟩

/-- Extend the same device and routed IP histories with the native bare-IP TCP
send. The appended event is the one proved for this requested segment. -/
theorem IndexedPublicPollEgressAt.tcp_step_ip_sent
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets}
    {lh : List PollLinkEv}
    (run : iface.egress.InterfaceOf.tcp_step true driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (.Sent, s', dev', set')) (atStart : Aligned start lh) :
    EgressLinkDeviceReached driver now Aligned start ⟨s', dev', set'⟩ lh := by
  obtain ⟨cacheFresh, le, ie, ihe, lower⟩ := atStart.2
  obtain ⟨v, event, age, sent, link, due, clock, network, fresh, device⟩ :=
    tcp_step_ip_sent_lower_of_run driver tcp udp run lower.ip lower.clock cacheFresh
  have ready : LowerStackReady s'.stack := by
    refine ⟨by rw [due, link]; exact atStart.1.ready.linkDue,
      by rw [link, clock]; exact atStart.1.ready.linkClock, ?_⟩
    rw [network.clock, clock]
    exact Nat.min_le_left _ _
  let ipEvents : List IpEv := [.above (.unit v.unit.requested v.wire.val), .down (.unit v.header.requested v.ipWire.val)]
  have aligned : ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor s'.stack
      (ll ++ le) lh (il ++ (ie ++ [event, age])) (ih ++ (ihe ++ ipEvents)) := by
    refine ⟨link.symm ▸ lower.link, ?_, by rw [network.clock, clock]⟩
    simpa only [ipEvents, List.append_assoc] using network.ip
  refine ⟨[], [.fromIp ⟨start.dev, v.total, v.buf, v.ipWire, v.frame, dev'⟩], ?_, device⟩
  simp only [List.append_nil]
  exact ⟨⟨⟨s'.stack.last_now, le, ie ++ [event, age], ihe ++ ipEvents, Or.inr aligned⟩, ready,
    atStart.1.sources.of_cache_eq (by rw [sent.interface]) (by rw [sent.interface]),
    reached_of_udp_eq atStart.1.udpHistory (by rw [sent.sockets])⟩,
    fresh, le, ie ++ [event, age], ihe ++ ipEvents, aligned⟩

/-- The native Ethernet send appends this segment's IP event and age,
Link packet/frame events, and the matching device write. -/
theorem IndexedPublicPollEgressAt.tcp_step_ethernet_sent
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets}
    {lh : List PollLinkEv}
    (run : iface.egress.InterfaceOf.tcp_step false driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (.Sent, s', dev', set')) (atStart : Aligned start lh)
    (medium : start.ifaceState.stack.link.medium = .Ethernet)
    (coherent : LinkLayerArp.LinkCoherent start.ifaceState.stack.link) :
    EgressLinkDeviceReached driver now Aligned start ⟨s', dev', set'⟩ lh := by
  obtain ⟨cacheFresh, le, ie, ihe, lower⟩ := atStart.2
  obtain ⟨v, le', event, age, op, sent, crossed, network, fresh, _, _, device⟩ :=
    tcp_step_ethernet_sent_lower_of_run driver tcp udp pack run lower.link medium coherent
      atStart.1.ready.linkDue lower.ip lower.clock cacheFresh
  have clockIp : s'.stack.ip.host.now.val = callTime s'.stack.last_now := by
    rw [network.clock, crossed.lastNow]
  have clockLink : s'.stack.link.now.val ≤ s'.stack.last_now.val := by
    rw [crossed.lastNow]
    refine link_wrap_resolved_clock_le sent.written.link ?_ (le_refl _)
    change v.link.now.val ≤ start.ifaceState.stack.last_now.val
    rw [link_send_to_keeps_now sent.sendTo]
    exact atStart.1.ready.linkClock
  have ready : LowerStackReady s'.stack :=
    ⟨crossed.linkDue, clockLink, clockIp ▸ Nat.min_le_left _ _⟩
  let ipEvents : List IpEv := [.above (.unit v.unit.requested v.slices.wire.val),
    .down (.unit v.header.requested v.slices.ipWire.val)]
  have aligned : ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor s'.stack
      (ll ++ (le ++ le')) (lh ++ v.linkHistory) (il ++ (ie ++ [event, age])) (ih ++ (ihe ++ ipEvents)) := by
    refine ⟨by simpa only [List.append_assoc] using crossed.link, ?_, clockIp.le⟩
    simpa only [ipEvents, List.append_assoc] using network.ip
  exact ⟨v.linkHistory, [.throughLink op], ⟨⟨⟨s'.stack.last_now, le ++ le', ie ++ [event, age],
    ihe ++ ipEvents, Or.inr aligned⟩, ready,
    atStart.1.sources.of_cache_eq (by rw [sent.written.stack]) (by rw [sent.written.stack]),
    reached_of_udp_eq atStart.1.udpHistory (by rw [sent.sockets])⟩,
    fresh, le ++ le', ie ++ [event, age], ihe ++ ipEvents, aligned⟩, device⟩

#print axioms IndexedPublicPollEgressAt.of_stack_udp_eq
#print axioms IndexedPublicPollEgressAt.tcp_step_nothing
#print axioms IndexedPublicPollEgressAt.transport_turn_of_steps
#print axioms IndexedPublicPollEgressAt.transport_turn_with_readiness
#print axioms IndexedPublicPollEgressAt.tcp_step_full
#print axioms IndexedPublicPollEgressAt.tcp_step_ip_sent
#print axioms IndexedPublicPollEgressAt.tcp_step_ethernet_sent

end StackGlue.Poll
