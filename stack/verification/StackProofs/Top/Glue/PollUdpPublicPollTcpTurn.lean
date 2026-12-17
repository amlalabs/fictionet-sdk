import StackProofs.Top.Glue.PollUdpPublicPollDeviceHistory
import StackProofs.Top.Glue.PollLinkDeviceFramesEgressTurns
import StackProofs.Top.Glue.PollTcpEgressSpecCore
import StackProofs.Top.Glue.PollTcpPublicEgressRetry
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

local notation "LiveWith[" socketHistory "]" =>
  PublicPollEgressAt pack laws ipCfg e4 g4 g6 six ctor socketHistory ll il ih
local notation "ReadyWith[" socketHistory ", " ready "]" => (fun (s : State) lh =>
  LiveWith[socketHistory] s lh ∧ ready (iface.InterfaceOf.stack (EgressState.ifaceState s)) lh)
local notation "AlignedWith[" socketHistory "]" =>
  ReadyWith[socketHistory, IndexedPublicTransportReady (ipCfg := ipCfg) (e4 := e4) (g4 := g4) (g6 := g6)
    (six := six) (ctor := ctor) pack ll il ih]

variable {socketHistory : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr → Prop}

private theorem PublicPollEgressAt.of_stack_udp_eq
    (keeps : ∀ {before after : Sockets}, after.udp = before.udp → socketHistory before → socketHistory after)
    {before after : State} {lh : List PollLinkEv}
    (live : LiveWith[socketHistory] before lh)
    (stack : after.ifaceState.stack = before.ifaceState.stack)
    (udpEq : after.sockets.udp = before.sockets.udp) : LiveWith[socketHistory] after lh :=
  ⟨by simpa only [stack] using live.lower, stack.symm ▸ live.ready,
    stack.symm ▸ live.sources, keeps udpEq live.udpHistory⟩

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

theorem PublicPollEgressAt.tcp_step_nothing_at_turn
    {ready : Stack R MB → List PollLinkEv → Prop}
    (keeps : ∀ {before after : Sockets}, after.udp = before.udp →
      socketHistory before → socketHistory after)
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets}
    {lh : List PollLinkEv}
    (run : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (.Nothing, s', dev', set')) (atStart : ReadyWith[socketHistory, ready] start lh) :
    EgressLinkDeviceReached driver now (ReadyWith[socketHistory, ready]) start ⟨s', dev', set'⟩ lh := by
  obtain ⟨rfl, rfl, _, _, rfl⟩ := tcp_step_nothing_inv run
  exact EgressLinkDeviceReached.withoutFrames rfl ⟨PublicPollEgressAt.of_stack_udp_eq keeps atStart.1 rfl rfl, atStart.2⟩

theorem IndexedPublicPollEgressAt.tcp_step_nothing_at_turn
    {ready : Stack R MB → List PollLinkEv → Prop}
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets}
    {lh : List PollLinkEv}
    (run : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (.Nothing, s', dev', set')) (atStart : AtTurn[ready] start lh) :
    EgressLinkDeviceReached driver now (AtTurn[ready]) start ⟨s', dev', set'⟩ lh :=
  PublicPollEgressAt.tcp_step_nothing_at_turn (fun eq h => reached_of_udp_eq h eq) run atStart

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
theorem PublicPollEgressAt.transport_turn_with_readiness
    {ready : Stack R MB → List PollLinkEv → Prop}
    (keeps : ∀ {before after : Sockets}, after.udp = before.udp →
      socketHistory before → socketHistory after)
    (tcpStep : ∀ {start : State} {s' : iface.InterfaceOf R MB} {dev' : D}
      {set' : Sockets} {went : iface.Went} {lh : List PollLinkEv},
      iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now start.dev start.sockets =
        ok (went, s', dev', set') → went ≠ .Nothing → ReadyWith[socketHistory, ready] start lh →
      EgressLinkDeviceReached driver now (ReadyWith[socketHistory, ready]) start ⟨s', dev', set'⟩ lh)
    (udpStep : ∀ {start : State} {s' : iface.InterfaceOf R MB} {dev' : D}
      {set' : Sockets} {went : iface.Went} {lh : List PollLinkEv},
      iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now start.dev start.sockets =
        ok (went, s', dev', set') → ReadyWith[socketHistory, ready] start lh →
      EgressLinkDeviceReached driver now (ReadyWith[socketHistory, ready]) start ⟨s', dev', set'⟩ lh)
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets}
    {tcpDue udpMay changed marked : Bool} {went : iface.Went} {lh : List PollLinkEv}
    (run : iface.egress.InterfaceOf.turn isIp driver tcp udp start.ifaceState now start.dev
      start.sockets (tcpDue, udpMay) changed = ok (went, s', dev', set', marked))
    (atStart : ReadyWith[socketHistory, ready] start lh) :
    EgressLinkDeviceReached driver now (ReadyWith[socketHistory, ready]) start ⟨s', dev', set'⟩ lh := by
  have turns : EgressTransportLinkDeviceLaws driver now tcp udp isIp (ReadyWith[socketHistory, ready]) :=
    { tcpStep := fun {start s' dev' set' went lh} step live => by
        by_cases idle : went = .Nothing
        · subst went
          exact PublicPollEgressAt.tcp_step_nothing_at_turn keeps step live
        · exact tcpStep step idle live
      udpStep := udpStep
      tcpWake := fun _ _ live => ⟨PublicPollEgressAt.of_stack_udp_eq keeps live.1 rfl rfl, live.2⟩
      tcpDone := fun _ live => ⟨PublicPollEgressAt.of_stack_udp_eq keeps live.1 rfl rfl, live.2⟩ }
  exact turns.turn run atStart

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
    EgressLinkDeviceReached driver now (AtTurn[ready]) start ⟨s', dev', set'⟩ lh :=
  PublicPollEgressAt.transport_turn_with_readiness (fun eq h => reached_of_udp_eq h eq) tcpStep udpStep run atStart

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
theorem PublicPollEgressAt.tcp_step_full_preserves_history
    (keeps : ∀ {before after : Sockets}, after.udp = before.udp →
      socketHistory before → socketHistory after)
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets}
    {lh : List PollLinkEv}
    (run : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (.Full, s', dev', set')) (atStart : AlignedWith[socketHistory] start lh) :
    EgressLinkDeviceReached driver now (AlignedWith[socketHistory]) start ⟨s', dev', set'⟩ lh := by
  obtain ⟨cacheFresh, le, ie, ihe, lower⟩ := atStart.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, outcome, _, _, _, _, clock, ip, due, _, hint, _, sockets⟩ :=
    tcp_step_full_frame_and_tx_trace isIp driver tcp udp run
  have reached : pack.Rel₁ s'.stack.link (ll ++ le) lh ∧ StackUdpSourcesValid s'.stack := by
    cases tcp_step_full_operations isIp driver tcp udp run with
    | bareIp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ stateWrite _ =>
      exact ⟨by rw [stateWrite]; exact lower.link,
        atStart.1.sources.of_cache_eq (by rw [stateWrite]) (by rw [stateWrite])⟩
    | ethernet _ _ _ _ linkNext _ _ _ _ _ _ _ _ _ _ _ _ _ _
        sendTo _ header _ hintWrite _ _ _ _ _ _ _ _ _ _ _ stateWrite _ =>
      obtain ⟨_, _, ran, reached, _⟩ := pack.m₁.header _ lower.link
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj (header.symm.trans ran)
      exact ⟨by rw [stateWrite]; exact reached,
        atStart.1.sources.of_cache_eq (by rw [stateWrite]) (by rw [stateWrite])⟩
  have device : LinkDeviceTransmitTrace driver now start.dev dev' [] [] := by
    cases outcome with
    | denied transmit unavailable => exact ⟨.denied transmit unavailable (.nil _), rfl⟩
  have aligned : ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor s'.stack
      (ll ++ le) lh (il ++ ie) (ih ++ ihe) :=
    ⟨reached.1, ip.symm ▸ lower.ip, by rw [ip, clock]; exact lower.clock⟩
  have fresh : IpLast6FreshAtPollClock s'.stack := by
    unfold IpLast6FreshAtPollClock
    rw [ip, clock]
    exact cacheFresh
  have ready : LowerStackReady s'.stack := by
    refine ⟨?_, ?_, ?_⟩
    · rw [due, hint]; exact atStart.1.ready.linkDue
    · rw [hint, clock]; exact atStart.1.ready.linkClock
    · rw [ip, clock]; exact atStart.1.ready.ipClock
  refine ⟨[], [], ?_, device⟩
  simp only [List.append_nil]
  exact ⟨⟨⟨start.ifaceState.stack.last_now, le, ie, ihe, Or.inr aligned⟩, ready,
    reached.2,
    keeps (by rw [sockets]) atStart.1.udpHistory⟩,
    fresh, le, ie, ihe, aligned⟩

theorem PublicPollEgressAt.tcp_step_full
    (keeps : ∀ {before after : Sockets}, after.udp = before.udp →
      socketHistory before → socketHistory after)
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets}
    {lh : List PollLinkEv}
    (run : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (.Full, s', dev', set')) (atStart : AlignedWith[socketHistory] start lh)
    (coherent : LinkLayerArp.LinkCoherent start.ifaceState.stack.link) :
    EgressLinkDeviceReached driver now (AlignedWith[socketHistory]) start ⟨s', dev', set'⟩ lh := by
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
    keeps (by rw [full.sockets]) atStart.1.udpHistory⟩,
    fresh, le, ie, ihe, aligned⟩

theorem IndexedPublicPollEgressAt.tcp_step_full
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets}
    {lh : List PollLinkEv}
    (run : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (.Full, s', dev', set')) (atStart : Aligned start lh)
    (coherent : LinkLayerArp.LinkCoherent start.ifaceState.stack.link) :
    EgressLinkDeviceReached driver now Aligned start ⟨s', dev', set'⟩ lh :=
  PublicPollEgressAt.tcp_step_full (fun eq h => reached_of_udp_eq h eq) run atStart coherent

/-- Extend the same device and routed IP histories with the native bare-IP TCP
send. The appended event is the one proved for this requested segment. -/
theorem PublicPollEgressAt.tcp_step_ip_sent
    (keeps : ∀ {before after : Sockets}, after.udp = before.udp →
      socketHistory before → socketHistory after)
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets}
    {lh : List PollLinkEv}
    (run : iface.egress.InterfaceOf.tcp_step true driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (.Sent, s', dev', set')) (atStart : AlignedWith[socketHistory] start lh) :
    EgressLinkDeviceReached driver now (AlignedWith[socketHistory]) start ⟨s', dev', set'⟩ lh := by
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
    keeps (by rw [sent.sockets]) atStart.1.udpHistory⟩,
    fresh, le, ie ++ [event, age], ihe ++ ipEvents, aligned⟩

theorem IndexedPublicPollEgressAt.tcp_step_ip_sent
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets}
    {lh : List PollLinkEv}
    (run : iface.egress.InterfaceOf.tcp_step true driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (.Sent, s', dev', set')) (atStart : Aligned start lh) :
    EgressLinkDeviceReached driver now Aligned start ⟨s', dev', set'⟩ lh :=
  PublicPollEgressAt.tcp_step_ip_sent (fun eq h => reached_of_udp_eq h eq) run atStart

/-- The native Ethernet send appends this segment's IP event and age,
Link packet/frame events, and the matching device write. -/
theorem PublicPollEgressAt.tcp_step_ethernet_sent
    (keeps : ∀ {before after : Sockets}, after.udp = before.udp →
      socketHistory before → socketHistory after)
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets}
    {lh : List PollLinkEv}
    (run : iface.egress.InterfaceOf.tcp_step false driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (.Sent, s', dev', set')) (atStart : AlignedWith[socketHistory] start lh)
    (medium : start.ifaceState.stack.link.medium = .Ethernet)
    (coherent : LinkLayerArp.LinkCoherent start.ifaceState.stack.link) :
    EgressLinkDeviceReached driver now (AlignedWith[socketHistory]) start ⟨s', dev', set'⟩ lh := by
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
    keeps (by rw [sent.sockets]) atStart.1.udpHistory⟩,
    fresh, le ++ le', ie ++ [event, age], ihe ++ ipEvents, aligned⟩, device⟩

theorem IndexedPublicPollEgressAt.tcp_step_ethernet_sent
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets}
    {lh : List PollLinkEv}
    (run : iface.egress.InterfaceOf.tcp_step false driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (.Sent, s', dev', set')) (atStart : Aligned start lh)
    (medium : start.ifaceState.stack.link.medium = .Ethernet)
    (coherent : LinkLayerArp.LinkCoherent start.ifaceState.stack.link) :
    EgressLinkDeviceReached driver now Aligned start ⟨s', dev', set'⟩ lh :=
  PublicPollEgressAt.tcp_step_ethernet_sent (fun eq h => reached_of_udp_eq h eq) run atStart medium coherent

/-- The native TCP retry appends only the actual Link wake action; its
device does not write a frame and UDP sees the same sockets. -/
theorem PublicPollEgressAt.tcp_step_retry_aligned
    (keeps : ∀ {before after : Sockets}, after.udp = before.udp →
      socketHistory before → socketHistory after)
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets} {lh : List PollLinkEv}
    (run : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (.Retry, s', dev', set')) (atStart : AlignedWith[socketHistory] start lh) :
    EgressLinkDeviceReached driver now (AlignedWith[socketHistory]) start ⟨s', dev', set'⟩ lh := by
  obtain ⟨cache, le, ie, ihe, lower⟩ := atStart.2
  obtain ⟨_, _, le', _, _, returned, next, _, socks, _, device⟩ :=
    tcp_step_retry_lower_of_run run lower atStart.1.ready atStart.1.sources cache
  have aligned : ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor s'.stack
      (ll ++ (le ++ le')) lh (il ++ ie) (ih ++ ihe) := by
    simpa only [List.append_assoc] using next
  refine ⟨[], [], ?_, device⟩
  simp only [List.append_nil]
  exact ⟨⟨⟨s'.stack.last_now, le ++ le', ie, ihe, Or.inr aligned⟩, returned.ready, returned.sources,
    keeps (by rw [socks]) atStart.1.udpHistory⟩, returned.cache, _, _, _, aligned⟩

#print axioms PublicPollEgressAt.transport_turn_with_readiness
#print axioms PublicPollEgressAt.tcp_step_full
#print axioms PublicPollEgressAt.tcp_step_full_preserves_history
#print axioms PublicPollEgressAt.tcp_step_ip_sent
#print axioms PublicPollEgressAt.tcp_step_ethernet_sent
#print axioms PublicPollEgressAt.tcp_step_retry_aligned
#print axioms IndexedPublicPollEgressAt.of_stack_udp_eq
#print axioms IndexedPublicPollEgressAt.tcp_step_nothing
#print axioms IndexedPublicPollEgressAt.transport_turn_of_steps
#print axioms IndexedPublicPollEgressAt.transport_turn_with_readiness
#print axioms IndexedPublicPollEgressAt.tcp_step_full
#print axioms IndexedPublicPollEgressAt.tcp_step_ip_sent
#print axioms IndexedPublicPollEgressAt.tcp_step_ethernet_sent

end StackGlue.Poll
