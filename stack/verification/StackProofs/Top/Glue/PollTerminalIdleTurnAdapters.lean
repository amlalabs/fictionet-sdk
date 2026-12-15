import StackProofs.Top.Glue.PollTerminalIdleAdapters

/-! TCP, paired-fallback, and full-round terminal `.Nothing` branch adapters
for the configured TCP/UDP egress history fold, requiring no `ExactLowerQuiet`
premise.

Reuses `egress_idle_cursor_exact_of_schedule`, `tcp_idle_reaches_by_rows`,
`terminal_tcp_idle_of_addressed_transport_api`, and the UDP `.Nothing` adapters
in `PollTerminalIdleAdapters` without duplicating completed idle proofs. Every
adapter consumes a previously observed `.afterLowerIdle` writeback at most once,
preserves the opposite transport view and native TCP `egress_done` writeback
where present, and emits zero device frames on zero-send idle branches. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (networkTakes transportsTakes)
open StackGlue (tcpLayer udpLayer)

set_option autoImplicit false

namespace StackGlue.Poll

section TcpAndFallbackTerminalIdle

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "NetworkOps" => StackDriven.Prepare.networkTakes R MB
local notation "TransportOps" => StackDriven.Prepare.transportsTakes
  tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst

/-- Branch-level receipt for a native `InterfaceOf.tcp_step = ok (.Nothing, ...)`
(before `egress_done`) from any `EgressCursor` over `pollAddressedTransportApi`:
consumes a prior `.afterLowerIdle` writeback once via
`egress_idle_cursor_exact_of_schedule`, reuses `tcp_step_nothing_inv` and
`tcp_idle_reaches_by_rows`, preserves the opposite UDP view and lower/pending
fields, and emits zero device frames. -/
theorem tcp_step_nothing_receipt_at_cursor
    {isIp : Bool} {Q A Q' A' : Type} {base : Api Layers Q A} {scheduler : Api Layers Q' A'}
    {initial : Layers} {inv : Point → Prop} {dev0 : D} {ready after : State}
    (scheduleLift : ∀ {before after}, PollReach tcp udp
      (chainScheduleApi NetworkOps (TransportOps).LayerInst scheduler) before after →
      PollReach tcp udp base before after)
    (tcpRowsLaw : RowsLawful TcpRows)
    (invRelated : ∀ pt : Point, inv pt →
      RelatedByRows TcpRows pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined)
    (invIdle : TcpIdleInv tcp inv inv)
    (cursor : EgressCursor driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial inv dev0 ready)
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (.Nothing, after.toTuple)) :
    ∃ (before : Point) (joined' : Layers) (idleTcp : fictionet_layer_tcp.Tcp TM B G C O),
      before.concrete = ready ∧
      after.ifaceState = ready.ifaceState ∧
      after.dev = ready.dev ∧
      after.sockets = { ready.sockets with tcp := { ready.sockets.tcp with host := idleTcp } } ∧
      PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial joined' ∧
      joined'.lower = before.joined.lower ∧
      joined'.pending = before.joined.pending ∧
      joined'.upper.second = before.joined.upper.second ∧
      joined'.upper.turn = before.joined.upper.turn ∧
      joined'.upper.holder = before.joined.upper.holder ∧
      RelatedByRows TcpRows after.ifaceState after.sockets before.control joined' ∧
      TxDeviceTrace driver now ready.dev [] after.dev ∧
      inv ⟨after, before.control, joined'⟩ ∧
      TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base)
        initial inv dev0 .Nothing after := by
  obtain ⟨pt, _, hConc, hReach, hTx, hLive⟩ := egress_idle_cursor_exact_of_schedule
    (fun ran => with_addressed_transport_api (scheduleLift ran)) cursor
  subst hConc
  obtain ⟨hS, hDev, idleTcp, hTcpIdle, hSet⟩ := tcp_step_nothing_inv step
  obtain ⟨joined', hReach', hLo, hPend, hSec, hTurn, hHold, hRel'⟩ :=
    tcp_idle_reaches_by_rows tcpRowsLaw (invRelated pt hLive) hReach hTcpIdle
  have hAfter : after = { pt.concrete with sockets :=
      { pt.concrete.sockets with tcp := { pt.concrete.sockets.tcp with host := idleTcp } } } := by
    rcases after with ⟨sA, devA, setA⟩
    dsimp only at hS hDev hSet
    rw [hS, hDev, hSet]
  have hRelAfter : RelatedByRows TcpRows after.ifaceState after.sockets pt.control joined' := by
    rw [hAfter]; exact hRel'
  have hLiveAfter : inv ⟨after, pt.control, joined'⟩ := by
    rw [hAfter]; exact invIdle pt idleTcp joined' hLive hTcpIdle hLo hPend hSec hRel'
  have hOutcome : TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial inv dev0 .Nothing after :=
    .settled (went := .Nothing) (pt := ⟨after, pt.control, joined'⟩)
      (fun impossible => nomatch impossible) hReach' (hDev.symm ▸ hTx) hLiveAfter
  exact ⟨pt, joined', idleTcp, rfl, hS, hDev, hSet, hReach', hLo, hPend, hSec, hTurn, hHold,
    hRelAfter, hDev.symm ▸ .nil _, hLiveAfter, hOutcome⟩

/-- Branch-level adapter for native `InterfaceOf.tcp_step = ok (.Nothing, ...)`
paired with `TcpSockets.egress_done`: reuses `tcp_step_nothing_inv` and
`terminal_tcp_idle_of_addressed_transport_api`, consumes `.afterLowerIdle` once,
preserves UDP sockets and `egress_done`, and emits zero frames. -/
theorem tcp_step_nothing_with_done_outcome_at_cursor
    {isIp active : Bool} {Q A Q' A' : Type} {base : Api Layers Q A} {scheduler : Api Layers Q' A'}
    {initial : Layers} {inv : Point → Prop} {dev0 : D} {ready : State}
    {s1 : iface.InterfaceOf R MB} {dev1 : D} {set1 : Sockets}
    {tcpDone : sockets.tcp.TcpSockets TM TE B G C O}
    (scheduleLift : ∀ {before after}, PollReach tcp udp
      (chainScheduleApi NetworkOps (TransportOps).LayerInst scheduler) before after →
      PollReach tcp udp base before after)
    (tcpRowsLaw : RowsLawful TcpRows)
    (invRelated : ∀ pt : Point, inv pt →
      RelatedByRows TcpRows pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined)
    (invIdle : TcpIdleInv tcp inv inv) (doneInv : LiveTcpDoneInv tcp inv)
    (cursor : EgressCursor driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial inv dev0 ready)
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (.Nothing, s1, dev1, set1))
    (done : sockets.tcp.TcpSockets.egress_done tcp set1.tcp active = ok tcpDone) :
    s1 = ready.ifaceState ∧ dev1 = ready.dev ∧ set1.udp = ready.sockets.udp ∧
    TxDeviceTrace driver now ready.dev [] dev1 ∧
    TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial inv dev0 .Nothing ⟨s1, dev1, { set1 with tcp := tcpDone }⟩ := by
  obtain ⟨rfl, rfl, idleTcp, hTcpIdle, rfl⟩ := tcp_step_nothing_inv step
  exact ⟨rfl, rfl, rfl, .nil _,
    terminal_tcp_idle_of_addressed_transport_api scheduleLift tcpRowsLaw invRelated invIdle
      doneInv cursor hTcpIdle done⟩

/-- Configured `openPollAddressedConfigApi` specialization of
`tcp_step_nothing_with_done_outcome_at_cursor` for `UdpNetworkLiveEgressPoint`
and any `networkLive`, with zero `ExactLowerQuiet` premise. -/
theorem tcp_step_nothing_with_done_of_addressed_config
    {deviceMtu : U32} {isIp active : Bool} {initial : Layers}
    {networkLive : Stack R MB → Network R MB → Prop} {dev0 : D} {ready : State}
    {s1 : iface.InterfaceOf R MB} {dev1 : D} {set1 : Sockets}
    {tcpDone : sockets.tcp.TcpSockets TM TE B G C O}
    (tcpRowsLaw : RowsLawful TcpRows)
    (cursor : EgressCursor driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu)
      initial (UdpNetworkLiveEgressPoint tcp udp networkLive) dev0 ready)
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (.Nothing, s1, dev1, set1))
    (done : sockets.tcp.TcpSockets.egress_done tcp set1.tcp active = ok tcpDone) :
    s1 = ready.ifaceState ∧ dev1 = ready.dev ∧ set1.udp = ready.sockets.udp ∧
    TxDeviceTrace driver now ready.dev [] dev1 ∧
    TurnHistoryOutcome driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu)
      initial (UdpNetworkLiveEgressPoint tcp udp networkLive)
      dev0 .Nothing ⟨s1, dev1, { set1 with tcp := tcpDone }⟩ :=
  tcp_step_nothing_with_done_outcome_at_cursor
    (base := chainRoutesApi (chainSocketSyncApi tcp udp (openPollAcquireApi tcp udp deviceMtu)))
    (scheduler := pollUdpCallsApi udp (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu))
    (fun ran => ran.withAcquireCalls.withSocketSyncCalls.withRoutesCalls)
    tcpRowsLaw (fun _ live => live.1.1) tcpIdleInv_udpNetworkLive liveTcpDoneInv_udpNetworkLive
    cursor step done

private theorem tcpTurnRun_sent_mono_local {isIp udpMay : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {sent finalSent : Bool} {went : iface.Went}
    (run : TcpTurnRun isIp driver tcp udp now udpMay s dev set sent s' dev' set' finalSent went)
    (hSent : sent = true) : finalSent = true := by
  induction run with
  | stop => exact hSent
  | sentIdle | sentYieldWake | sentYield => rfl
  | sentMoreWake _ _ _ _ _ _ ih | sentMore _ _ _ _ ih => exact ih rfl

/-- Zero-send terminal `.Nothing` adapter for `InterfaceOf.tcp_turn ... false =
ok (.Nothing, ..., false)` from any `EgressCursor` over `pollAddressedTransportApi`:
consumes `.afterLowerIdle` once, preserves UDP sockets and native `egress_done`,
and emits zero device frames. -/
theorem tcp_turn_zero_send_nothing_outcome_at_cursor
    {isIp udpMay : Bool} {Q A Q' A' : Type} {base : Api Layers Q A} {scheduler : Api Layers Q' A'}
    {initial : Layers} {inv : Point → Prop} {dev0 : D} {ready after : State}
    (scheduleLift : ∀ {before after}, PollReach tcp udp
      (chainScheduleApi NetworkOps (TransportOps).LayerInst scheduler) before after →
      PollReach tcp udp base before after)
    (tcpRowsLaw : RowsLawful TcpRows)
    (invRelated : ∀ pt : Point, inv pt →
      RelatedByRows TcpRows pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined)
    (invIdle : TcpIdleInv tcp inv inv) (doneInv : LiveTcpDoneInv tcp inv)
    (cursor : EgressCursor driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial inv dev0 ready)
    (returned : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets udpMay false =
      ok (.Nothing, after.ifaceState, after.dev, after.sockets, false)) :
    after.ifaceState = ready.ifaceState ∧ after.dev = ready.dev ∧
    after.sockets.udp = ready.sockets.udp ∧ TxDeviceTrace driver now ready.dev [] after.dev ∧
    TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial inv dev0 .Nothing after := by
  obtain ⟨setMid, finalSent, tcpDone, run, swept, hSetOut, hMarked⟩ := tcp_turn_to_run returned
  have hZero : finalSent = false := by simpa only [Bool.false_or] using hMarked.symm
  have hAfterEq : after = ⟨after.ifaceState, after.dev, { setMid with tcp := tcpDone }⟩ := by
    rcases after with ⟨sA, dA, ssA⟩; exact congrArg (EgressState.mk sA dA) hSetOut
  cases run with
  | stop _ step =>
    have hSwept : sockets.tcp.TcpSockets.egress_done tcp setMid.tcp false = ok tcpDone := by
      simpa only [Bool.false_or, wentActive] using swept
    obtain ⟨hS, hD, hU, hTx0, hOut⟩ := tcp_step_nothing_with_done_outcome_at_cursor
      scheduleLift tcpRowsLaw invRelated invIdle doneInv cursor step hSwept
    rw [hAfterEq]; exact ⟨hS, hD, hU, hTx0, hOut⟩
  | sentIdle => cases hZero
  | sentMoreWake _ _ _ _ _ rest => cases hZero.symm.trans (tcpTurnRun_sent_mono_local rest rfl)
  | sentMore _ _ _ rest => cases hZero.symm.trans (tcpTurnRun_sent_mono_local rest rfl)

private theorem tcp_turn_run_nothing_of_sent
    {isIp udpMay sent finalSent : Bool} {Q A : Type} {api : Api Layers Q A}
    {initial : Layers} {inv : Point → Prop} {dev0 : D}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    (wakeInv : LiveTcpWakeInv tcp inv) (doneInv : LiveTcpDoneInv tcp inv)
    (replaySent : TcpSentOutcomeAtCursor driver now tcp udp api initial inv isIp dev0)
    (replayIdle : ∀ {start : State} {active : Bool}
      {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
      {tcpDone : sockets.tcp.TcpSockets TM TE B G C O},
      EgressCursor driver now tcp udp api initial inv dev0 start →
      (tcpLayer Tcp).prepare start.sockets.tcp.host start.ifaceState.stack.last_now = ok (none, idleTcp) →
      sockets.tcp.TcpSockets.egress_done tcp { start.sockets.tcp with host := idleTcp } active = ok tcpDone →
      TurnHistoryOutcome driver now tcp udp api initial inv dev0 .Nothing
        { start with sockets := { start.sockets with tcp := tcpDone } })
    (run : TcpTurnRun isIp driver tcp udp now udpMay s dev set sent s' dev' set' finalSent .Nothing) :
    ∀ {tcpDone : sockets.tcp.TcpSockets TM TE B G C O} {after : State},
      EgressCursor driver now tcp udp api initial inv dev0 ⟨s, dev, set⟩ →
      sockets.tcp.TcpSockets.egress_done tcp set'.tcp (finalSent || wentActive .Nothing) = ok tcpDone →
      after = ⟨s', dev', { set' with tcp := tcpDone }⟩ →
      TurnHistoryOutcome driver now tcp udp api initial inv dev0 .Nothing after := by
  generalize hW : iface.Went.Nothing = went at run
  induction run with
  | stop _ step =>
    intro tcpDone after cursor swept hAfter
    subst hW
    obtain ⟨rfl, rfl, idleTcp, hTcpIdle, rfl⟩ := tcp_step_nothing_inv step
    rw [hAfter]
    exact replayIdle cursor hTcpIdle swept
  | @sentIdle _ s2 _ dev2 _ setRaw _ wake step idle nz _ =>
    intro tcpDone after cursor swept hAfter
    let mid : State := ⟨s2, dev2, setRaw⟩
    obtain ⟨c, j, _, hReach', hTx, liveMid⟩ := (replaySent (out := mid) cursor step).sent_parts
    let wakedPt : Point := ⟨⟨s2, dev2, { setRaw with tcp := { setRaw.tcp with due_at := wake } }⟩, c, j⟩
    rw [hAfter]
    exact .settled (pt := { wakedPt with concrete := { wakedPt.concrete with
        sockets := { wakedPt.concrete.sockets with tcp := tcpDone } } })
      (fun h => by cases h) hReach' hTx
      (doneInv wakedPt _ tcpDone (wakeInv ⟨mid, c, j⟩ wake liveMid idle nz) swept)
  | sentYieldWake _ _ _ _ _ | sentYield _ _ _ => cases hW
  | @sentMoreWake _ sMid _ _ devMid _ _ setMid' _ _ _ wake _ step idle nz _ _ _ ih =>
    intro tcpDone after cursor swept hAfter
    subst hW
    let mid : State := ⟨sMid, devMid, setMid'⟩
    obtain ⟨c, j, _, hReach', hTx, liveMid⟩ := (replaySent (out := mid) cursor step).sent_parts
    let wakedPt : Point :=
      ⟨⟨sMid, devMid, { setMid' with tcp := { setMid'.tcp with due_at := wake } }⟩, c, j⟩
    exact ih rfl (.exact hReach' hTx (wakeInv ⟨mid, c, j⟩ wake liveMid idle nz)) swept hAfter
  | @sentMore _ sMid _ _ devMid _ _ setMid' _ _ _ _ step _ _ _ ih =>
    intro tcpDone after cursor swept hAfter
    subst hW
    let mid : State := ⟨sMid, devMid, setMid'⟩
    obtain ⟨c, j, _, hReach', hTx, liveMid⟩ := (replaySent (out := mid) cursor step).sent_parts
    exact ih rfl (.exact hReach' hTx liveMid) swept hAfter

/-- General terminal `.Nothing` adapter for `InterfaceOf.tcp_turn` (covering
zero-send `stop`, `sentIdle` + `single_row_idle_wake` + `egress_done`, and
multi-segment `.Sent` bursts ending in `.Nothing`), using only `replaySent` and
`terminal_tcp_idle_of_addressed_transport_api` — zero `ExactLowerQuiet`. -/
theorem tcp_turn_nothing_outcome_at_cursor
    {isIp udpMay changed marked : Bool} {Q A Q' A' : Type}
    {base : Api Layers Q A} {scheduler : Api Layers Q' A'}
    {initial : Layers} {inv : Point → Prop} {dev0 : D} {ready after : State}
    (scheduleLift : ∀ {before after}, PollReach tcp udp
      (chainScheduleApi NetworkOps (TransportOps).LayerInst scheduler) before after →
      PollReach tcp udp base before after)
    (tcpRowsLaw : RowsLawful TcpRows)
    (invRelated : ∀ pt : Point, inv pt →
      RelatedByRows TcpRows pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined)
    (invIdle : TcpIdleInv tcp inv inv) (wakeInv : LiveTcpWakeInv tcp inv)
    (doneInv : LiveTcpDoneInv tcp inv)
    (replaySent : TcpSentOutcomeAtCursor driver now tcp udp
      (pollAddressedTransportApi tcp udp base) initial inv isIp dev0)
    (cursor : EgressCursor driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial inv dev0 ready)
    (returned : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets udpMay changed =
      ok (.Nothing, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial inv dev0 .Nothing after := by
  obtain ⟨setMid, _, tcpDone, run, swept, hSetOut, _⟩ := tcp_turn_to_run returned
  have hAfter : after = ⟨after.ifaceState, after.dev, { setMid with tcp := tcpDone }⟩ := by
    rcases after with ⟨sA, dA, ssA⟩; exact congrArg (EgressState.mk sA dA) hSetOut
  exact tcp_turn_run_nothing_of_sent wakeInv doneInv replaySent
    (fun c idle done =>
      terminal_tcp_idle_of_addressed_transport_api scheduleLift tcpRowsLaw invRelated
        invIdle doneInv c idle done)
    run cursor swept hAfter

/-- Paired zero-send fallback (`UDP .Nothing` followed by `TCP .Nothing` +
`egress_done`) over `pollAddressedTransportApi`: consumes a prior
`.afterLowerIdle` writeback once in the UDP idle step via
`udp_turn_zero_send_nothing_outcome_at_cursor`, then closes TCP idle +
`egress_done` via `tcp_step_nothing_with_done_outcome_at_cursor`, with zero
device frames and zero `ExactLowerQuiet`. -/
theorem tcp_nothing_fallback_after_udp_nothing_at_cursor
    {isIp changed changed1 : Bool} {Q A Q' A' : Type}
    {base : Api Layers Q A} {scheduler : Api Layers Q' A'}
    {initial : Layers} {inv : Point → Prop} {dev0 : D} {ready mid : State}
    {s2 : iface.InterfaceOf R MB} {dev2 : D} {set2 : Sockets}
    {tcpDone : sockets.tcp.TcpSockets TM TE B G C O}
    (scheduleLift : ∀ {before after}, PollReach tcp udp
      (chainScheduleApi NetworkOps (TransportOps).LayerInst scheduler) before after →
      PollReach tcp udp base before after)
    (tcpRowsLaw : RowsLawful TcpRows)
    (invRelated : ∀ pt : Point, inv pt →
      RelatedByRows TcpRows pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined)
    (invUdpIdle : UdpIdleInv tcp udp inv inv) (invTcpIdle : TcpIdleInv tcp inv inv)
    (doneInv : LiveTcpDoneInv tcp inv)
    (cursor : EgressCursor driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial inv dev0 ready)
    (udpRan : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets true changed =
      ok (.Nothing, mid.ifaceState, mid.dev, mid.sockets, changed1))
    (tcpStep : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp mid.ifaceState now
      mid.dev mid.sockets = ok (.Nothing, s2, dev2, set2))
    (done : sockets.tcp.TcpSockets.egress_done tcp set2.tcp false = ok tcpDone) :
    s2 = ready.ifaceState ∧ dev2 = ready.dev ∧ TxDeviceTrace driver now ready.dev [] dev2 ∧
    TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial inv dev0 .Nothing ⟨s2, dev2, { set2 with tcp := tcpDone }⟩ := by
  obtain ⟨_, midPt, _, _, _, hS1, hD1, _, hMidEq, receipt, _, _⟩ :=
    udp_turn_zero_send_nothing_outcome_at_cursor scheduleLift invRelated invUdpIdle cursor
      (Or.inl rfl) udpRan
  have hMidCursor : EgressCursor driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial inv dev0 mid := hMidEq ▸ receipt.toCursor
  obtain ⟨hS2, hD2, _, _, hOut⟩ := tcp_step_nothing_with_done_outcome_at_cursor
    scheduleLift tcpRowsLaw invRelated invTcpIdle doneInv hMidCursor tcpStep done
  exact ⟨hS2.trans hS1, hD2.trans hD1, (hD2.trans hD1).symm ▸ .nil _, hOut⟩

/-- Paired zero-send fallback (`TCP .Nothing` + `egress_done` followed by
`UDP .Nothing`) over `pollAddressedTransportApi`: consumes a prior
`.afterLowerIdle` writeback once in the TCP idle step via
`tcp_step_nothing_with_done_outcome_at_cursor`, then closes UDP idle via
`udp_step_nothing_receipt_at_cursor`, preserving the TCP `egress_done`
writeback with zero device frames and zero `ExactLowerQuiet`. -/
theorem udp_nothing_fallback_after_tcp_nothing_at_cursor
    {isIp : Bool} {Q A Q' A' : Type}
    {base : Api Layers Q A} {scheduler : Api Layers Q' A'}
    {initial : Layers} {inv : Point → Prop} {dev0 : D} {ready after : State}
    {s1 : iface.InterfaceOf R MB} {dev1 : D} {set1 : Sockets}
    {tcpDone : sockets.tcp.TcpSockets TM TE B G C O}
    (scheduleLift : ∀ {before after}, PollReach tcp udp
      (chainScheduleApi NetworkOps (TransportOps).LayerInst scheduler) before after →
      PollReach tcp udp base before after)
    (tcpRowsLaw : RowsLawful TcpRows)
    (invRelated : ∀ pt : Point, inv pt →
      RelatedByRows TcpRows pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined)
    (invTcpIdle : TcpIdleInv tcp inv inv) (doneInv : LiveTcpDoneInv tcp inv)
    (invUdpIdle : UdpIdleInv tcp udp inv inv)
    (cursor : EgressCursor driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial inv dev0 ready)
    (tcpStep : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (.Nothing, s1, dev1, set1))
    (done : sockets.tcp.TcpSockets.egress_done tcp set1.tcp false = ok tcpDone)
    (udpStep : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s1 now
      dev1 { set1 with tcp := tcpDone } = ok (.Nothing, after.toTuple)) :
    after.ifaceState = ready.ifaceState ∧ after.dev = ready.dev ∧
    after.sockets.tcp = tcpDone ∧ TxDeviceTrace driver now ready.dev [] after.dev ∧
    TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial inv dev0 .Nothing after := by
  obtain ⟨hS1, hD1, _, _, hTcpOut⟩ := tcp_step_nothing_with_done_outcome_at_cursor
    scheduleLift tcpRowsLaw invRelated invTcpIdle doneInv cursor tcpStep done
  obtain ⟨_, _, _, _, _, hS2, hD2, hSet2, _, _, _, hUdpOut⟩ :=
    udp_step_nothing_receipt_at_cursor scheduleLift invRelated invUdpIdle
      (hTcpOut.exactCursor (fun impossible => nomatch impossible)) udpStep
  have hTcpEq : after.sockets.tcp = tcpDone := by rw [hSet2]
  exact ⟨hS2.trans hS1, hD2.trans hD1, hTcpEq, (hD2.trans hD1).symm ▸ .nil _, hUdpOut⟩

/-- Full-round terminal `.Nothing` adapter for `InterfaceOf.turn ... =
ok (.Nothing, ...)` across all four `(turn, due, waits)` branches (TCP-only,
UDP-only, TCP→UDP fallback, UDP→TCP fallback), consuming any prior
`.afterLowerIdle` writeback once and requiring only `.Sent` replay plus
addressed idle — zero `ExactLowerQuiet`. -/
theorem egress_turn_nothing_outcome_at_cursor
    {isIp due waits changed marked : Bool} {Q A Q' A' : Type}
    {base : Api Layers Q A} {scheduler : Api Layers Q' A'}
    {initial : Layers} {inv : Point → Prop} {dev0 : D} {ready after : State}
    (scheduleLift : ∀ {before after}, PollReach tcp udp
      (chainScheduleApi NetworkOps (TransportOps).LayerInst scheduler) before after →
      PollReach tcp udp base before after)
    (tcpRowsLaw : RowsLawful TcpRows)
    (invRelated : ∀ pt : Point, inv pt →
      RelatedByRows TcpRows pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined)
    (invTcpIdle : TcpIdleInv tcp inv inv) (wakeInv : LiveTcpWakeInv tcp inv)
    (doneInv : LiveTcpDoneInv tcp inv) (invUdpIdle : UdpIdleInv tcp udp inv inv)
    (replayTcpSent : TcpSentOutcomeAtCursor driver now tcp udp
      (pollAddressedTransportApi tcp udp base) initial inv isIp dev0)
    (replayUdpSent : ∀ {start out : State},
      EgressCursor driver now tcp udp (pollAddressedTransportApi tcp udp base) initial inv dev0 start →
      iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now
        start.dev start.sockets = ok (.Sent, out.toTuple) →
      TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base)
        initial inv dev0 .Sent out)
    (cursor : EgressCursor driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial inv dev0 ready)
    (active : (due || waits) = true)
    (returned : iface.egress.InterfaceOf.turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets (due, waits) changed =
      ok (.Nothing, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial inv dev0 .Nothing after := by
  have tcpTurn {start out : State} {udpMay c m : Bool}
      (c0 : EgressCursor driver now tcp udp (pollAddressedTransportApi tcp udp base)
        initial inv dev0 start)
      (ran : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp start.ifaceState now
        start.dev start.sockets udpMay c =
        ok (.Nothing, out.ifaceState, out.dev, out.sockets, m)) :=
    tcp_turn_nothing_outcome_at_cursor scheduleLift tcpRowsLaw invRelated invTcpIdle wakeInv
      doneInv replayTcpSent c0 ran
  have udpTurn {start out : State} {tcpDue c m : Bool}
      (c0 : EgressCursor driver now tcp udp (pollAddressedTransportApi tcp udp base)
        initial inv dev0 start)
      (ran : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp start.ifaceState now
        start.dev start.sockets tcpDue c =
        ok (.Nothing, out.ifaceState, out.dev, out.sockets, m)) :=
    udp_turn_nothing_outcome_at_cursor scheduleLift invRelated invUdpIdle replayUdpSent c0 ran
  cases hTurn : ready.ifaceState.stack.turn with
  | First =>
    rw [turn_tcp_first_eq isIp driver tcp udp ready.ifaceState now ready.dev ready.sockets
      due waits changed hTurn] at returned
    cases due with
    | false =>
      cases waits with
      | false => cases active
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at returned
        exact udpTurn cursor returned
    | true =>
      simp only [↓reduceIte] at returned
      obtain ⟨⟨first, s1, dev1, set1, c1⟩, hTcp, hRest⟩ := Library.bind_ok_inv returned
      cases first with
      | Nothing =>
        cases waits with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hRest
          have hEq := Library.ok_inj hRest
          simp only [Prod.mk.injEq] at hEq
          obtain ⟨_, hS, hD, hSet, _⟩ := hEq
          exact tcpTurn cursor (by simpa only [hS, hD, hSet] using hTcp)
        | true =>
          simp only [↓reduceIte] at hRest
          exact udpTurn ((tcpTurn (out := ⟨s1, dev1, set1⟩) cursor hTcp).exactCursor
            (fun impossible => nomatch impossible)) hRest
      | Sent | Full | Retry => cases (Prod.mk.inj (Library.ok_inj hRest)).1
  | Second =>
    rw [turn_udp_first_eq isIp driver tcp udp ready.ifaceState now ready.dev ready.sockets
      due waits changed hTurn] at returned
    cases waits with
    | false =>
      cases due with
      | false => cases active
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at returned
        exact tcpTurn cursor returned
    | true =>
      simp only [↓reduceIte] at returned
      obtain ⟨⟨first, s1, dev1, set1, c1⟩, hUdp, hRest⟩ := Library.bind_ok_inv returned
      cases first with
      | Nothing =>
        cases due with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hRest
          have hEq := Library.ok_inj hRest
          simp only [Prod.mk.injEq] at hEq
          obtain ⟨_, hS, hD, hSet, _⟩ := hEq
          exact udpTurn cursor (by simpa only [hS, hD, hSet] using hUdp)
        | true =>
          simp only [↓reduceIte] at hRest
          exact tcpTurn ((udpTurn (out := ⟨s1, dev1, set1⟩) cursor hUdp).exactCursor
            (fun impossible => nomatch impossible)) hRest
      | Sent | Full | Retry => cases (Prod.mk.inj (Library.ok_inj hRest)).1

end TcpAndFallbackTerminalIdle

section ConfiguredTerminalTurns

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
`tcp_turn_nothing_outcome_at_cursor`, wiring
`tcp_sent_outcome_at_cursor_of_addressed_config` and
`terminal_tcp_idle_of_addressed_transport_api` with zero `ExactLowerQuiet`. -/
theorem tcp_turn_nothing_outcome_of_addressed_config
    {deviceMtu : U32} {isIp udpMay changed marked : Bool} {stackReady : Stack R MB → Prop}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {dev0 : D} {ready after : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    (extract : ∀ {s}, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial s →
      LayerStatesLive bundle s)
    (hooks : TcpActiveNetworkHooks driver now tcp udp isIp bundle stackReady)
    (keepStackReady : TcpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (cursor : EgressCursor driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial
      (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)) dev0 ready)
    (returned : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets udpMay changed =
      ok (.Nothing, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial
      (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady))
      dev0 .Nothing after :=
  tcp_turn_nothing_outcome_at_cursor
    (base := chainRoutesApi (chainSocketSyncApi tcp udp (openPollAcquireApi tcp udp deviceMtu)))
    (scheduler := pollUdpCallsApi udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu))
    (fun ran => ran.withAcquireCalls.withSocketSyncCalls.withRoutesCalls)
    hooks.rowsLaw (fun _ live => live.1.1) tcpIdleInv_udpNetworkLive
    liveTcpWakeInv_udpNetworkLive liveTcpDoneInv_udpNetworkLive
    (tcp_sent_outcome_at_cursor_of_addressed_config extract hooks keepStackReady)
    cursor returned

/-- Configured `openPollAddressedConfigApi` specialization of
`egress_turn_nothing_outcome_at_cursor`, settling every native `InterfaceOf.turn`
returning `.Nothing` across all four `(turn, due, waits)` branches with zero
`ExactLowerQuiet`. -/
theorem egress_turn_nothing_outcome_of_addressed_config
    {deviceMtu : U32} {isIp due waits changed marked : Bool} {stackReady : Stack R MB → Prop}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {dev0 : D} {ready after : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    (extract : ∀ {s}, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial s →
      LayerStatesLive bundle s)
    (tcpHooks : TcpActiveNetworkHooks driver now tcp udp isIp bundle stackReady)
    (udpHooks : UdpActiveNetworkHooks driver now bundle isIp stackReady)
    (keepTcpReady : TcpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (keepUdpReady : UdpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (cursor : EgressCursor driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial
      (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)) dev0 ready)
    (active : (due || waits) = true)
    (returned : iface.egress.InterfaceOf.turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets (due, waits) changed =
      ok (.Nothing, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial
      (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady))
      dev0 .Nothing after :=
  egress_turn_nothing_outcome_at_cursor
    (base := chainRoutesApi (chainSocketSyncApi tcp udp (openPollAcquireApi tcp udp deviceMtu)))
    (scheduler := pollUdpCallsApi udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu))
    (fun ran => ran.withAcquireCalls.withSocketSyncCalls.withRoutesCalls)
    tcpHooks.rowsLaw (fun _ live => live.1.1) tcpIdleInv_udpNetworkLive
    liveTcpWakeInv_udpNetworkLive liveTcpDoneInv_udpNetworkLive
    (udpActive_udpIdleInv_udpNetworkLive udpHooks.udpRows)
    (tcp_sent_outcome_at_cursor_of_addressed_config extract tcpHooks keepTcpReady)
    (fun c step => udp_sent_outcome_at_cursor_with_network
      (fun ran => ran.withAcquireCalls.withSocketSyncCalls.withRoutesCalls)
      udpHooks keepUdpReady extract c step)
    cursor active returned

end ConfiguredTerminalTurns

#print axioms tcp_step_nothing_receipt_at_cursor
#print axioms tcp_step_nothing_with_done_outcome_at_cursor
#print axioms tcp_step_nothing_with_done_of_addressed_config
#print axioms tcp_turn_zero_send_nothing_outcome_at_cursor
#print axioms tcp_turn_nothing_outcome_at_cursor
#print axioms tcp_nothing_fallback_after_udp_nothing_at_cursor
#print axioms udp_nothing_fallback_after_tcp_nothing_at_cursor
#print axioms egress_turn_nothing_outcome_at_cursor
#print axioms tcp_turn_nothing_outcome_of_addressed_config
#print axioms egress_turn_nothing_outcome_of_addressed_config

end StackGlue.Poll
