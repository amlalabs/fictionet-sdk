import StackProofs.Top.Glue.PollTcpActiveNetworkHistory
import StackProofs.Top.Glue.PollUdpActiveNetworkHistory

/-! Branch-level terminal `.Nothing` adapters for the configured TCP/UDP
egress history fold, requiring no `ExactLowerQuiet` premise.

Each adapter consumes a previously observed `.afterLowerIdle` lower writeback
at most once via `egress_idle_cursor_exact_of_schedule`, reuses the existing
addressed idle receipts (`addressed_udp_idle_of_step_exact`,
`addressed_udp_idle_of_turn_exact`, `terminal_tcp_idle_of_addressed_transport_api`,
`tcp_idle_reaches_by_rows`), preserves the opposite transport view and any
native TCP `egress_done` writeback, and appends zero device frames. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (networkTakes transportsTakes)
open StackGlue (tcpLayer udpLayer)

set_option autoImplicit false

namespace StackGlue.Poll

section UdpTerminalIdle

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst
local notation "NetworkOps" => StackDriven.Prepare.networkTakes R MB
local notation "TransportOps" => StackDriven.Prepare.transportsTakes
  tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst

/-- Branch-level receipt for a native `InterfaceOf.udp_step = ok (.Nothing, ...)`
from any `EgressCursor` (`.exact` or `.afterLowerIdle`) over
`pollAddressedTransportApi`: consumes a prior lower-idle writeback once via
`egress_idle_cursor_exact_of_schedule`, reuses `addressed_udp_idle_of_step_exact`,
preserves the opposite TCP view (`midPt.joined.upper.first = before.joined.upper.first`,
`after.sockets.tcp = ready.sockets.tcp`), and emits zero device frames. -/
theorem udp_step_nothing_receipt_at_cursor
    {isIp : Bool} {Q A Q' A' : Type} {base : Api Layers Q A} {scheduler : Api Layers Q' A'}
    {initial : Layers} {inv : Point → Prop} {dev0 : D} {ready after : State}
    (scheduleLift : ∀ {before after}, PollReach tcp udp
      (chainScheduleApi NetworkOps (TransportOps).LayerInst scheduler) before after →
      PollReach tcp udp base before after)
    (invRelated : ∀ pt : Point, inv pt →
      RelatedByRows TcpRows pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined)
    (invIdle : UdpIdleInv tcp udp inv inv)
    (cursor : EgressCursor driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial inv dev0 ready)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (.Nothing, after.toTuple)) :
    ∃ before midPt ops idleUdp,
      before.concrete = ready ∧
      after.ifaceState = ready.ifaceState ∧
      after.dev = ready.dev ∧
      after.sockets = { ready.sockets with udp := { ready.sockets.udp with udp := idleUdp } } ∧
      midPt.concrete = after ∧
      AddressedUdpIdleReceipt driver now tcp udp (pollAddressedTransportApi tcp udp base)
        initial inv dev0 before midPt ops idleUdp ∧
      TxDeviceTrace driver now ready.dev [] after.dev ∧
      TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base)
        initial inv dev0 .Nothing after := by
  obtain ⟨pt, ops, hConc, hReach, hTx, hLive⟩ := egress_idle_cursor_exact_of_schedule
    (fun ran => with_addressed_transport_api (scheduleLift ran)) cursor
  subst hConc
  obtain ⟨midPt, idleUdp, hS, hDev, hSet, receipt⟩ :=
    addressed_udp_idle_of_step_exact invRelated invIdle hReach hTx hLive step
  have hAfter : after = midPt.concrete := by
    rcases after with ⟨sA, devA, setA⟩
    rw [receipt.concreteEq]
    dsimp only at hS hDev hSet
    rw [hS, hDev, hSet]
  have hOutcome : TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial inv dev0 .Nothing after := by
    rw [hAfter]
    exact .settled (fun impossible => nomatch impossible) receipt.reach receipt.tx receipt.live
  exact ⟨pt, midPt, ops, idleUdp, rfl, hS, hDev, hSet, hAfter.symm, receipt,
    hDev.symm ▸ .nil _, hOutcome⟩

/-- Direct `TurnHistoryOutcome` projection of `udp_step_nothing_receipt_at_cursor`,
requiring no `ExactLowerQuiet` premise. -/
theorem udp_step_nothing_outcome_at_cursor
    {isIp : Bool} {Q A Q' A' : Type} {base : Api Layers Q A} {scheduler : Api Layers Q' A'}
    {initial : Layers} {inv : Point → Prop} {dev0 : D} {ready after : State}
    (scheduleLift : ∀ {before after}, PollReach tcp udp
      (chainScheduleApi NetworkOps (TransportOps).LayerInst scheduler) before after →
      PollReach tcp udp base before after)
    (invRelated : ∀ pt : Point, inv pt →
      RelatedByRows TcpRows pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined)
    (invIdle : UdpIdleInv tcp udp inv inv)
    (cursor : EgressCursor driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial inv dev0 ready)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (.Nothing, after.toTuple)) :
    TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial inv dev0 .Nothing after := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, outcome⟩ :=
    udp_step_nothing_receipt_at_cursor scheduleLift invRelated invIdle cursor step
  exact outcome

/-- Configured `openPollAddressedConfigApi` specialization of
`udp_step_nothing_outcome_at_cursor` for `UdpNetworkLiveEgressPoint` and any
`networkLive`, dropping straight into the `| Nothing =>` branch of
`configured_egress_history_of_scheduled_sends` and
`udpStepOutcomeAtCursor_of_configured_transport_with_network` with zero
`ExactLowerQuiet` premise. -/
theorem udp_step_nothing_outcome_of_addressed_config
    {deviceMtu : U32} {allowTcp : Bool} {isIp : Bool} {initial : Layers}
    {networkLive : Stack R MB → Network R MB → Prop} {dev0 : D} {ready after : State}
    (udpRows : RowsLawful UdpRows)
    (cursor : EgressCursor driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      initial (UdpNetworkLiveEgressPoint tcp udp networkLive) dev0 ready)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (.Nothing, after.toTuple)) :
    TurnHistoryOutcome driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      initial (UdpNetworkLiveEgressPoint tcp udp networkLive) dev0 .Nothing after :=
  udp_step_nothing_outcome_at_cursor
    (base := chainRoutesApi (chainSocketSyncApi tcp udp (openPollAcquireApi tcp udp deviceMtu) allowTcp))
    (scheduler := pollUdpCallsApi udp (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu))
    (fun ran => (ran.withAcquireCalls.withSocketSyncCalls allowTcp).withRoutesCalls)
    (fun _ live => live.1.1) (udpActive_udpIdleInv_udpNetworkLive udpRows) cursor step

private theorem udpTurnRun_sent_mono {isIp tcpDue : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {sent finalSent : Bool} {went : iface.Went}
    (run : UdpTurnRun isIp driver tcp udp now tcpDue s dev set sent s' dev' set' finalSent went)
    (hSent : sent = true) : finalSent = true := by
  induction run with
  | stop => exact hSent
  | sentYield => rfl
  | sentMore _ _ _ ih => exact ih rfl

/-- Zero-send terminal `.Nothing` adapter for `InterfaceOf.udp_turn` from any
`EgressCursor` (covering both `tcpDue = true` with arbitrary `changed`, and
`tcpDue = false` with `changed = false` and `marked = false`): consumes any
prior `.afterLowerIdle` writeback once, reuses `addressed_udp_idle_of_turn_exact`
or `udp_step_nothing_receipt_at_cursor`, preserves the opposite TCP view, and
emits zero device frames. -/
theorem udp_turn_zero_send_nothing_outcome_at_cursor
    {isIp tcpDue changed marked : Bool} {Q A Q' A' : Type}
    {base : Api Layers Q A} {scheduler : Api Layers Q' A'}
    {initial : Layers} {inv : Point → Prop} {dev0 : D} {ready after : State}
    (scheduleLift : ∀ {before after}, PollReach tcp udp
      (chainScheduleApi NetworkOps (TransportOps).LayerInst scheduler) before after →
      PollReach tcp udp base before after)
    (invRelated : ∀ pt : Point, inv pt →
      RelatedByRows TcpRows pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined)
    (invIdle : UdpIdleInv tcp udp inv inv)
    (cursor : EgressCursor driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial inv dev0 ready)
    (zeroSend : tcpDue = true ∨ (changed = false ∧ marked = false))
    (returned : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets tcpDue changed =
      ok (.Nothing, after.ifaceState, after.dev, after.sockets, marked)) :
    ∃ before midPt ops idleUdp,
      before.concrete = ready ∧
      after.ifaceState = ready.ifaceState ∧
      after.dev = ready.dev ∧
      after.sockets = { ready.sockets with udp := { ready.sockets.udp with udp := idleUdp } } ∧
      midPt.concrete = after ∧
      AddressedUdpIdleReceipt driver now tcp udp (pollAddressedTransportApi tcp udp base)
        initial inv dev0 before midPt ops idleUdp ∧
      TxDeviceTrace driver now ready.dev [] after.dev ∧
      TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base)
        initial inv dev0 .Nothing after := by
  rcases zeroSend with rfl | ⟨rfl, rfl⟩
  · obtain ⟨pt, ops, hConc, hReach, hTx, hLive⟩ := egress_idle_cursor_exact_of_schedule
      (fun ran => with_addressed_transport_api (scheduleLift ran)) cursor
    subst hConc
    obtain ⟨midPt, idleUdp, hS, hDev, _, hSet, receipt⟩ :=
      addressed_udp_idle_of_turn_exact invRelated invIdle hReach hTx hLive returned
    have hAfter : after = midPt.concrete := by
      rcases after with ⟨sA, devA, setA⟩
      rw [receipt.concreteEq]
      dsimp only at hS hDev hSet
      rw [hS, hDev, hSet]
    have hOutcome : TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base)
        initial inv dev0 .Nothing after := by
      rw [hAfter]
      exact .settled (fun impossible => nomatch impossible) receipt.reach receipt.tx receipt.live
    exact ⟨pt, midPt, ops, idleUdp, rfl, hS, hDev, hSet, hAfter.symm, receipt,
      hDev.symm ▸ .nil _, hOutcome⟩
  · obtain ⟨finalSent, run, hMarked⟩ := udp_turn_to_run returned
    have hZero : finalSent = false := by simpa only [Bool.false_or] using hMarked.symm
    cases run with
    | stop _ step =>
      exact udp_step_nothing_receipt_at_cursor scheduleLift invRelated invIdle cursor step
    | sentMore _ _ rest =>
      cases hZero.symm.trans (udpTurnRun_sent_mono rest rfl)

private theorem udp_turn_run_nothing_of_sent
    {isIp tcpDue sent finalSent : Bool} {Q A : Type} {api : Api Layers Q A}
    {initial : Layers} {inv : Point → Prop} {dev0 : D} {ready after : State}
    (replaySent : ∀ {start out : State},
      EgressCursor driver now tcp udp api initial inv dev0 start →
      iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now
        start.dev start.sockets = ok (.Sent, out.toTuple) →
      TurnHistoryOutcome driver now tcp udp api initial inv dev0 .Sent out)
    (replayNothing : ∀ {start out : State},
      EgressCursor driver now tcp udp api initial inv dev0 start →
      iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now
        start.dev start.sockets = ok (.Nothing, out.toTuple) →
      TurnHistoryOutcome driver now tcp udp api initial inv dev0 .Nothing out)
    (cursor : EgressCursor driver now tcp udp api initial inv dev0 ready)
    (run : UdpTurnRun isIp driver tcp udp now tcpDue ready.ifaceState ready.dev ready.sockets sent
      after.ifaceState after.dev after.sockets finalSent .Nothing) :
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 .Nothing after := by
  rcases ready with ⟨s0, d0, ss0⟩
  rcases after with ⟨sA, dA, ssA⟩
  dsimp only at run
  revert cursor
  generalize hW : iface.Went.Nothing = went at run
  induction run with
  | stop _ step =>
    subst hW; intro cursor; exact replayNothing cursor step
  | sentYield => cases hW
  | @sentMore _ mid _ _ midDev _ _ midSet _ _ _ _ step _ _ ih =>
    subst hW; intro cursor
    exact ih rfl ((replaySent (out := ⟨mid, midDev, midSet⟩) cursor step).exactCursor
      (fun impossible => nomatch impossible))

/-- General terminal `.Nothing` adapter for `InterfaceOf.udp_turn` (covering
both zero-send `.Nothing` and multi-datagram `.Sent` bursts ending in `.Nothing`),
requiring only `replaySent` for `.Sent` and `udp_step_nothing_outcome_at_cursor`
for `.Nothing` — zero `ExactLowerQuiet` premise. -/
theorem udp_turn_nothing_outcome_at_cursor
    {isIp tcpDue changed marked : Bool} {Q A Q' A' : Type}
    {base : Api Layers Q A} {scheduler : Api Layers Q' A'}
    {initial : Layers} {inv : Point → Prop} {dev0 : D} {ready after : State}
    (scheduleLift : ∀ {before after}, PollReach tcp udp
      (chainScheduleApi NetworkOps (TransportOps).LayerInst scheduler) before after →
      PollReach tcp udp base before after)
    (invRelated : ∀ pt : Point, inv pt →
      RelatedByRows TcpRows pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined)
    (invIdle : UdpIdleInv tcp udp inv inv)
    (replaySent : ∀ {start out : State},
      EgressCursor driver now tcp udp (pollAddressedTransportApi tcp udp base) initial inv dev0 start →
      iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now
        start.dev start.sockets = ok (.Sent, out.toTuple) →
      TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base)
        initial inv dev0 .Sent out)
    (cursor : EgressCursor driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial inv dev0 ready)
    (returned : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets tcpDue changed =
      ok (.Nothing, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial inv dev0 .Nothing after := by
  obtain ⟨_, run, _⟩ := udp_turn_to_run returned
  exact udp_turn_run_nothing_of_sent replaySent
    (fun c step => udp_step_nothing_outcome_at_cursor scheduleLift invRelated invIdle c step)
    cursor run

end UdpTerminalIdle

section ConfiguredUdpTurn

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer}
variable {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
variable {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
  List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
variable {initial : Joined R MB TM UM B G C O U P Rows Addr}

/-- Configured `openPollAddressedConfigApi` specialization of
`udp_turn_nothing_outcome_at_cursor`, wiring `udp_sent_outcome_at_cursor_with_network`
and `udp_step_nothing_outcome_of_addressed_config` with zero `ExactLowerQuiet`. -/
theorem udp_turn_nothing_outcome_of_addressed_config
    {deviceMtu : U32} {isIp tcpDue changed marked : Bool} {stackReady : Stack R MB → Prop}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {dev0 : D} {ready after : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    (hooks : UdpActiveNetworkHooks driver now bundle isIp stackReady)
    (keepStackReady : UdpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (extract : ∀ {s}, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial s →
      LayerStatesLive bundle s)
    (cursor : EgressCursor driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial
      (UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady)) dev0 ready)
    (returned : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets tcpDue changed =
      ok (.Nothing, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial
      (UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady))
      dev0 .Nothing after := by
  refine udp_turn_nothing_outcome_at_cursor
    (base := chainRoutesApi (chainSocketSyncApi tcp udp (openPollAcquireApi tcp udp deviceMtu)))
    (scheduler := pollUdpCallsApi udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu))
    (fun ran => ran.withAcquireCalls.withSocketSyncCalls.withRoutesCalls)
    (fun _ live => live.1.1) (udpActive_udpIdleInv_udpNetworkLive hooks.udpRows)
    ?_ cursor returned
  intro start out c step
  exact udp_sent_outcome_at_cursor_with_network
    (fun ran => ran.withAcquireCalls.withSocketSyncCalls.withRoutesCalls)
    hooks keepStackReady extract c step

end ConfiguredUdpTurn

#print axioms udp_step_nothing_receipt_at_cursor
#print axioms udp_step_nothing_outcome_at_cursor
#print axioms udp_step_nothing_outcome_of_addressed_config
#print axioms udp_turn_zero_send_nothing_outcome_at_cursor
#print axioms udp_turn_nothing_outcome_at_cursor
#print axioms udp_turn_nothing_outcome_of_addressed_config

end StackGlue.Poll
