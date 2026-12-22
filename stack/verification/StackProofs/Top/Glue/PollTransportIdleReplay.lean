import StackProofs.Top.Glue.PollTransportIdleSpec
import StackProofs.Top.Glue.PollTcpEgressConcreteCache
import StackProofs.Top.Glue.PollTcpEgressSpecCore
import StackProofs.Top.Glue.PollTcpFallbackPrep
import StackProofs.Top.Glue.PollTcpPrepareRows

/-! Concrete reach and socket-live replay for single-member addressed idle
prepares under `chainTransportIdleApi`:
- Row-agreement single-member TCP-idle and UDP-idle replay (`RelatedByRows`,
  no row-table extensionality or stale-selection assumption),
- Concrete `PrefixSockets` and `LiveEgressPoint` preservation,
- Terminal TCP-idle closure with UDP skipped (supporting arbitrary `egress_done`
  `active : Bool` for both zero-send turns and continuing bursts, without
  requiring `skippedUdpPrepare` or `exactLowerQuiet`, preserving stale
  `udp.chosen`),
- Reusable addressed UDP-idle receipts before actual TCP fallback (feeding
  `TcpFallbackPrep` / `PollTcpEgressConcrete` or composing directly with
  terminal TCP-idle without simultaneous idle-pair replay). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_packets (Frame)
open StackDriven.Prepare (networkTakes transportsTakes)
open StackGlue (tcpLayer udpLayer)
open Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `chainTransportIdleApi` wrapped around `chainScheduleApi` for `EgressCursor` replay. -/
abbrev scheduleTransportIdleApi
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A) :=
  chainTransportIdleApi tcp udp
    (chainScheduleApi (networkTakes R MB)
      (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst).LayerInst api)

/-- Narrow invariant preservation hook for a single-member addressed TCP-idle step. -/
abbrev TcpIdleInv
    (tcp : sockets.TcpMemory TM TE B G C O) (inv outInv : Point → Prop) : Prop :=
  ∀ (p : Point) (written : fictionet_layer_tcp.Tcp TM B G C O) (joined' : Layers),
    inv p →
    (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare
      p.concrete.sockets.tcp.host p.concrete.ifaceState.stack.last_now = ok (none, written) →
    joined'.lower = p.joined.lower → joined'.pending = p.joined.pending →
    joined'.upper.second = p.joined.upper.second →
    RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      p.concrete.ifaceState
      { p.concrete.sockets with tcp := { p.concrete.sockets.tcp with host := written } }
      p.control joined' →
    outInv ⟨{ p.concrete with sockets :=
        { p.concrete.sockets with tcp := { p.concrete.sockets.tcp with host := written } } },
      p.control, joined'⟩

/-- Narrow invariant preservation hook for a single-member addressed UDP-idle step. -/
abbrev UdpIdleInv
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (inv outInv : Point → Prop) : Prop :=
  ∀ (p : Point) (written : fictionet_layer_udp.Udp UM U P Rows Addr) (joined' : Layers),
    inv p →
    (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare
      p.concrete.sockets.udp.udp p.concrete.ifaceState.stack.last_now = ok (none, written) →
    joined'.lower = p.joined.lower → joined'.pending = p.joined.pending →
    joined'.upper.first = p.joined.upper.first →
    RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      p.concrete.ifaceState
      { p.concrete.sockets with udp := { p.concrete.sockets.udp with udp := written } }
      p.control joined' →
    outInv ⟨{ p.concrete with sockets :=
        { p.concrete.sockets with udp := { p.concrete.sockets.udp with udp := written } } },
      p.control, joined'⟩

/-! ## Section 1: Row-agreement single-member idle replay -/

/-- Replay one actual idle TCP prepare under `RelatedByRows` and any
`chainTransportIdleApi tcp udp api`. Updates only TCP while leaving UDP
(including any stale `udp.chosen`), lower state, `holder`, persistent `turn`,
and incoming outer reservation (`pending`) unchanged. -/
theorem tcp_idle_reaches_by_rows
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {before : Point} {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    (tcpRowsLaw : RowsLawful TcpRows)
    (related : RelatedByRows TcpRows before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (reach : PollReach tcp udp (chainTransportIdleApi tcp udp api) initial before.joined)
    (tcpIdle : (tcpLayer Tcp).prepare before.concrete.sockets.tcp.host
      before.concrete.ifaceState.stack.last_now = ok (none, idleTcp)) :
    ∃ joined',
      PollReach tcp udp (chainTransportIdleApi tcp udp api) initial joined' ∧
      joined'.lower = before.joined.lower ∧ joined'.pending = before.joined.pending ∧
      joined'.upper.second = before.joined.upper.second ∧
      joined'.upper.turn = before.joined.upper.turn ∧
      joined'.upper.holder = before.joined.upper.holder ∧
      RelatedByRows TcpRows before.concrete.ifaceState
        { before.concrete.sockets with tcp := { before.concrete.sockets.tcp with host := idleTcp } }
        before.control joined' := by
  obtain ⟨written, hPrep, hAgree⟩ := tcp_prepare_rows (tcp := Tcp) tcpRowsLaw related.1 tcpIdle
  have hHostEq : before.joined.upper.first =
      { before.concrete.sockets.tcp.host with rows := before.joined.upper.first.rows } :=
    congrArg (fun j : Layers => j.upper.first) related.2
  have hPrepJoined : (tcpLayer Tcp).prepare before.joined.upper.first
      before.concrete.ifaceState.stack.last_now = ok (none, { idleTcp with rows := written }) := by
    rw [hHostEq]; exact hPrep
  let joined' : Layers :=
    { before.joined with upper := { before.joined.upper with first := { idleTcp with rows := written } } }
  have hRel' : RelatedByRows TcpRows before.concrete.ifaceState
      { before.concrete.sockets with tcp := { before.concrete.sockets.tcp with host := idleTcp } }
      before.control joined' := by
    refine ⟨hAgree, ?_⟩; dsimp only [joined']; rw [related.2]; rfl
  exact ⟨joined', tcp_idle_prepare_reaches reach hPrepJoined, rfl, rfl, rfl, rfl, rfl, hRel'⟩

/-- Replay one actual idle UDP prepare under `RelatedByRows` and any
`chainTransportIdleApi tcp udp api`. Updates only UDP (carrying
`udp_prepare_none_idempotent`) while leaving TCP, lower state, `holder`,
persistent `turn`, and incoming outer reservation (`pending`) unchanged. -/
theorem udp_idle_reaches_by_rows
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {before : Point} {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    (related : RelatedByRows TcpRows before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (reach : PollReach tcp udp (chainTransportIdleApi tcp udp api) initial before.joined)
    (udpIdle : (udpLayer Udp).prepare before.concrete.sockets.udp.udp
      before.concrete.ifaceState.stack.last_now = ok (none, idleUdp)) :
    ∃ joined',
      PollReach tcp udp (chainTransportIdleApi tcp udp api) initial joined' ∧
      joined'.lower = before.joined.lower ∧ joined'.pending = before.joined.pending ∧
      joined'.upper.first = before.joined.upper.first ∧
      joined'.upper.turn = before.joined.upper.turn ∧
      joined'.upper.holder = before.joined.upper.holder ∧
      RelatedByRows TcpRows before.concrete.ifaceState
        { before.concrete.sockets with udp := { before.concrete.sockets.udp with udp := idleUdp } }
        before.control joined' ∧
      (udpLayer Udp).prepare idleUdp before.concrete.ifaceState.stack.last_now = ok (none, idleUdp) := by
  have hUdpEq : before.joined.upper.second = before.concrete.sockets.udp.udp :=
    congrArg (fun j : Layers => j.upper.second) related.2
  have hPrepJoined : (udpLayer Udp).prepare before.joined.upper.second
      before.concrete.ifaceState.stack.last_now = ok (none, idleUdp) := by
    rw [hUdpEq]; exact udpIdle
  let joined' : Layers :=
    { before.joined with upper := { before.joined.upper with second := idleUdp } }
  have hRel' : RelatedByRows TcpRows before.concrete.ifaceState
      { before.concrete.sockets with udp := { before.concrete.sockets.udp with udp := idleUdp } }
      before.control joined' := by
    refine ⟨related.1, ?_⟩; dsimp only [joined']; rw [related.2]; rfl
  exact ⟨joined', udp_idle_prepare_reaches reach hPrepJoined, rfl, rfl, rfl, rfl, rfl, hRel',
    udp_prepare_none_idempotent Udp udpIdle⟩

/-! ## Section 2: Concrete `PrefixSockets` and `LiveEgressPoint` preservation -/

private theorem tcpDueCacheOk_rowsAgree
    {ts : sockets.tcp.TcpSockets TM TE B G C O} {rows' : C} {tick : U64}
    (same : RowsAgree TcpRows ts.host.rows rows') (okCache : TcpDueCacheOk tcp ts tick) :
    TcpDueCacheOk tcp { ts with host := { ts.host with rows := rows' } } tick := by
  rcases okCache with hDue | ⟨hLt, hRes, hClk, hReason⟩
  · exact .inl hDue
  · refine .inr ⟨hLt, hRes, hClk, ?_⟩
    rcases hReason with
      ⟨wake, hFast, hNz, hEarly, hHostEarly⟩ | ⟨hEmpty, hOwed, hDef⟩ |
      ⟨count, hCount, hOwed, hDef, hQuiet⟩ | ⟨hDef, hClockDef, hClockLe, hOwedDef, count, hCount, hQuiet⟩
    · refine .inl ⟨wake, ?_, hNz, hEarly, hHostEarly⟩
      unfold fictionet_layer_tcp.Tcp.single_row_idle_wake at hFast ⊢
      simpa only [← same.count, ← same.row] using hFast
    · exact .inr (.inl ⟨same.count.symm.trans hEmpty, hOwed, hDef⟩)
    · refine .inr (.inr (.inl ⟨count, same.count.symm.trans hCount, hOwed, hDef, ?_⟩))
      intro i row hi hRead; exact hQuiet i row hi ((same.row i).trans hRead)
    · refine .inr (.inr (.inr ⟨hDef, hClockDef, hClockLe, hOwedDef, count,
        same.count.symm.trans hCount, ?_⟩))
      intro i row hi hRead; exact hQuiet i row hi ((same.row i).trans hRead)

/-- An idle TCP prepare preserves `PrefixSockets` unconditionally under `RowsLawful TcpRows`. -/
theorem prefixSockets_of_tcp_prepare_none
    (tcpRowsLaw : RowsLawful TcpRows)
    {lastNow : U64} {ss : Sockets} {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    (live : PrefixSockets tcp udp lastNow ss)
    (tcpIdle : (tcpLayer Tcp).prepare ss.tcp.host lastNow = ok (none, idleTcp)) :
    PrefixSockets tcp udp lastNow { ss with tcp := { ss.tcp with host := idleTcp } } where
  cache := fun tick hTick hMax => by
    by_cases hDue : ss.tcp.due_at ≤ lastNow
    · exact .inl (le_trans hDue (show lastNow ≤ tick from hTick))
    · have hLastMax : lastNow ≤ facade.MAX_INSTANT_MS :=
        le_trans (show lastNow ≤ tick from hTick) hMax
      rcases live.cache lastNow (Nat.le_refl _) hLastMax with hLe | ⟨_, hRes, _, hReason⟩
      · exact (hDue hLe).elim
      · obtain ⟨writtenRows, hPrep, hAgree⟩ := tcp_quiet_reason_prepare_none_related
          Tcp tcpRowsLaw (Machines.Storage.RowsAgree.refl TcpRows ss.tcp.host.rows) hRes hReason
        have hIdleEq : idleTcp = { ss.tcp.host with rows := writtenRows } :=
          (Prod.mk.inj (Library.ok_inj (tcpIdle.symm.trans hPrep))).2
        rw [hIdleEq]; exact tcpDueCacheOk_rowsAgree hAgree (live.cache tick hTick hMax)
  ready := live.ready

/-- An idle UDP prepare preserves `PrefixSockets` unconditionally under `RowsLawful UdpRows`. -/
theorem prefixSockets_of_udp_prepare_none
    (udpRowsLaw : RowsLawful UdpRows)
    {lastNow : U64} {ss : Sockets} {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    (live : PrefixSockets tcp udp lastNow ss)
    (udpIdle : (udpLayer Udp).prepare ss.udp.udp lastNow = ok (none, idleUdp)) :
    PrefixSockets tcp udp lastNow { ss with udp := { ss.udp with udp := idleUdp } } where
  cache := live.cache
  ready := prefixUdp_of_prepare_none udpRowsLaw live.ready udpIdle

/-- Combined reach + `LiveEgressPoint` preservation for a single-member idle TCP prepare. -/
theorem tcp_idle_live_by_rows
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {before : Point} {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    (tcpRowsLaw : RowsLawful TcpRows)
    (live : LiveEgressPoint tcp (ConcreteSocketsReady tcp udp) before)
    (reach : PollReach tcp udp (chainTransportIdleApi tcp udp api) initial before.joined)
    (tcpIdle : (tcpLayer Tcp).prepare before.concrete.sockets.tcp.host
      before.concrete.ifaceState.stack.last_now = ok (none, idleTcp)) :
    ∃ joined',
      PollReach tcp udp (chainTransportIdleApi tcp udp api) initial joined' ∧
      joined'.lower = before.joined.lower ∧ joined'.pending = before.joined.pending ∧
      joined'.upper.second = before.joined.upper.second ∧
      LiveEgressPoint tcp (ConcreteSocketsReady tcp udp)
        ⟨{ before.concrete with sockets :=
            { before.concrete.sockets with tcp := { before.concrete.sockets.tcp with host := idleTcp } } },
         before.control, joined'⟩ := by
  obtain ⟨joined', hReach', hLo, hPend, hSec, _, _, hRel'⟩ :=
    tcp_idle_reaches_by_rows tcpRowsLaw live.1 reach tcpIdle
  exact ⟨joined', hReach', hLo, hPend, hSec, hRel',
    prefixSockets_of_tcp_prepare_none tcpRowsLaw live.2 tcpIdle⟩

/-- Combined reach + `LiveEgressPoint` + idempotence for a single-member idle UDP prepare. -/
theorem udp_idle_live_by_rows
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {before : Point} {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    (udpRowsLaw : RowsLawful UdpRows)
    (live : LiveEgressPoint tcp (ConcreteSocketsReady tcp udp) before)
    (reach : PollReach tcp udp (chainTransportIdleApi tcp udp api) initial before.joined)
    (udpIdle : (udpLayer Udp).prepare before.concrete.sockets.udp.udp
      before.concrete.ifaceState.stack.last_now = ok (none, idleUdp)) :
    ∃ joined',
      PollReach tcp udp (chainTransportIdleApi tcp udp api) initial joined' ∧
      joined'.lower = before.joined.lower ∧ joined'.pending = before.joined.pending ∧
      joined'.upper.first = before.joined.upper.first ∧
      LiveEgressPoint tcp (ConcreteSocketsReady tcp udp)
        ⟨{ before.concrete with sockets :=
            { before.concrete.sockets with udp := { before.concrete.sockets.udp with udp := idleUdp } } },
         before.control, joined'⟩ ∧
      (udpLayer Udp).prepare idleUdp before.concrete.ifaceState.stack.last_now = ok (none, idleUdp) := by
  obtain ⟨joined', hReach', hLo, hPend, hFst, _, _, hRel', hIdem⟩ :=
    udp_idle_reaches_by_rows live.1 reach udpIdle
  exact ⟨joined', hReach', hLo, hPend, hFst,
    ⟨hRel', prefixSockets_of_udp_prepare_none udpRowsLaw live.2 udpIdle⟩, hIdem⟩

/-! ## Section 3: Terminal TCP-idle with UDP skipped (arbitrary `egress_done` `active`) -/

/-- Convert any `EgressCursor` (`.exact` or `.afterLowerIdle`) over
`scheduleTransportIdleApi tcp udp api` into an exact reachable point. -/
theorem egress_cursor_exact_with_transport_idle
    {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {ready : State}
    (cursor : EgressCursor driver now tcp udp (scheduleTransportIdleApi tcp udp api)
      initial inv dev0 ready) :
    ∃ pt ops,
      pt.concrete = ready ∧
      PollReach tcp udp (scheduleTransportIdleApi tcp udp api) initial pt.joined ∧
      TxDeviceTrace driver now dev0 ops ready.dev ∧ inv pt := by
  cases cursor with
  | exact reach tx live => exact ⟨_, _, rfl, reach, tx, live⟩
  | afterLowerIdle reach tx lower _ _ _ live =>
    exact ⟨_, _, rfl, lower_idle_reaches_with_transport_idle reach lower, tx, live⟩

/-- Direct terminal TCP-idle closure with UDP skipped from an exact point, given
TCP `prepare = ok (none, idleTcp)` and `egress_done` with arbitrary `active : Bool`. -/
theorem terminal_tcp_idle_udp_skipped_prepare_exact
    {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {ops0 : List (FrameOp D)} {pt : Point}
    {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpDone : sockets.tcp.TcpSockets TM TE B G C O} {active : Bool}
    (tcpRowsLaw : RowsLawful TcpRows)
    (invRelated : ∀ p : Point, inv p →
      RelatedByRows TcpRows p.concrete.ifaceState p.concrete.sockets p.control p.joined)
    (invTcpIdle : TcpIdleInv tcp inv inv) (doneInv : LiveTcpDoneInv tcp inv)
    (reach : PollReach tcp udp (chainTransportIdleApi tcp udp api) initial pt.joined)
    (tx : TxDeviceTrace driver now dev0 ops0 pt.concrete.dev) (livePt : inv pt)
    (tcpIdle : (tcpLayer Tcp).prepare pt.concrete.sockets.tcp.host
      pt.concrete.ifaceState.stack.last_now = ok (none, idleTcp))
    (done : sockets.tcp.TcpSockets.egress_done tcp
      { pt.concrete.sockets.tcp with host := idleTcp } active = ok tcpDone) :
    TurnHistoryOutcome driver now tcp udp (chainTransportIdleApi tcp udp api) initial inv dev0
      .Nothing { pt.concrete with sockets := { pt.concrete.sockets with tcp := tcpDone } } := by
  obtain ⟨joined', hReach', hLo, hPend, hSec, _, _, hRel'⟩ :=
    tcp_idle_reaches_by_rows tcpRowsLaw (invRelated pt livePt) reach tcpIdle
  let midPt : Point :=
    ⟨{ pt.concrete with sockets :=
        { pt.concrete.sockets with tcp := { pt.concrete.sockets.tcp with host := idleTcp } } },
     pt.control, joined'⟩
  have hLiveMid : inv midPt := invTcpIdle pt idleTcp joined' livePt tcpIdle hLo hPend hSec hRel'
  exact .settled (pt := { midPt with concrete := { midPt.concrete with
      sockets := { midPt.concrete.sockets with tcp := tcpDone } } })
    (fun h => by cases h) hReach' tx (doneInv midPt active tcpDone hLiveMid done)

/-- Direct terminal TCP-idle closure from any `EgressCursor` over `scheduleTransportIdleApi`
for TCP `prepare = ok (none, idleTcp)` and `egress_done` with arbitrary `active : Bool`. -/
theorem terminal_tcp_idle_udp_skipped_prepare_cursor
    {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {ready : State} {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpDone : sockets.tcp.TcpSockets TM TE B G C O} {active : Bool}
    (tcpRowsLaw : RowsLawful TcpRows)
    (invRelated : ∀ p : Point, inv p →
      RelatedByRows TcpRows p.concrete.ifaceState p.concrete.sockets p.control p.joined)
    (invTcpIdle : TcpIdleInv tcp inv inv) (doneInv : LiveTcpDoneInv tcp inv)
    (cursor : EgressCursor driver now tcp udp (scheduleTransportIdleApi tcp udp api)
      initial inv dev0 ready)
    (tcpIdle : (tcpLayer Tcp).prepare ready.sockets.tcp.host ready.ifaceState.stack.last_now =
      ok (none, idleTcp))
    (done : sockets.tcp.TcpSockets.egress_done tcp
      { ready.sockets.tcp with host := idleTcp } active = ok tcpDone) :
    TurnHistoryOutcome driver now tcp udp (scheduleTransportIdleApi tcp udp api) initial inv dev0
      .Nothing { ready with sockets := { ready.sockets with tcp := tcpDone } } := by
  obtain ⟨pt, _, hConc, hReach, hTx, hLive⟩ := egress_cursor_exact_with_transport_idle cursor
  subst hConc
  exact terminal_tcp_idle_udp_skipped_prepare_exact tcpRowsLaw invRelated invTcpIdle doneInv
    hReach hTx hLive tcpIdle done

/-- Terminal TCP-idle closure from an exact point given `tcp_step = ok (.Nothing, ...)` and `active : Bool`. -/
theorem terminal_tcp_idle_udp_skipped_exact
    {isIp active : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {inv : Point → Prop} {dev0 : D} {ops0 : List (FrameOp D)} {pt : Point}
    {s1 : iface.InterfaceOf R MB} {dev1 : D} {set1 : Sockets}
    {tcpDone : sockets.tcp.TcpSockets TM TE B G C O}
    (tcpRowsLaw : RowsLawful TcpRows)
    (invRelated : ∀ p : Point, inv p →
      RelatedByRows TcpRows p.concrete.ifaceState p.concrete.sockets p.control p.joined)
    (invTcpIdle : TcpIdleInv tcp inv inv) (doneInv : LiveTcpDoneInv tcp inv)
    (reach : PollReach tcp udp (chainTransportIdleApi tcp udp api) initial pt.joined)
    (tx : TxDeviceTrace driver now dev0 ops0 pt.concrete.dev) (livePt : inv pt)
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp pt.concrete.ifaceState now
      pt.concrete.dev pt.concrete.sockets = ok (.Nothing, s1, dev1, set1))
    (done : sockets.tcp.TcpSockets.egress_done tcp set1.tcp active = ok tcpDone) :
    TurnHistoryOutcome driver now tcp udp (chainTransportIdleApi tcp udp api) initial inv dev0
      .Nothing ⟨s1, dev1, { set1 with tcp := tcpDone }⟩ := by
  obtain ⟨rfl, rfl, idleTcp, hTcpIdle, rfl⟩ := tcp_step_nothing_inv step
  exact terminal_tcp_idle_udp_skipped_prepare_exact tcpRowsLaw invRelated invTcpIdle doneInv
    reach tx livePt hTcpIdle done

/-- Terminal TCP-idle closure from any `EgressCursor` given `tcp_step = ok (.Nothing, ...)` and `active : Bool`. -/
theorem terminal_tcp_idle_udp_skipped_cursor
    {isIp active : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {inv : Point → Prop} {dev0 : D} {ready : State}
    {s1 : iface.InterfaceOf R MB} {dev1 : D} {set1 : Sockets}
    {tcpDone : sockets.tcp.TcpSockets TM TE B G C O}
    (tcpRowsLaw : RowsLawful TcpRows)
    (invRelated : ∀ p : Point, inv p →
      RelatedByRows TcpRows p.concrete.ifaceState p.concrete.sockets p.control p.joined)
    (invTcpIdle : TcpIdleInv tcp inv inv) (doneInv : LiveTcpDoneInv tcp inv)
    (cursor : EgressCursor driver now tcp udp (scheduleTransportIdleApi tcp udp api)
      initial inv dev0 ready)
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (.Nothing, s1, dev1, set1))
    (done : sockets.tcp.TcpSockets.egress_done tcp set1.tcp active = ok tcpDone) :
    TurnHistoryOutcome driver now tcp udp (scheduleTransportIdleApi tcp udp api) initial inv dev0
      .Nothing ⟨s1, dev1, { set1 with tcp := tcpDone }⟩ := by
  obtain ⟨pt, _, hConc, hReach, hTx, hLive⟩ := egress_cursor_exact_with_transport_idle cursor
  subst hConc
  exact terminal_tcp_idle_udp_skipped_exact tcpRowsLaw invRelated invTcpIdle doneInv
    hReach hTx hLive step done

private theorem tcpTurnRun_sent_mono {isIp udpMay : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {sent finalSent : Bool} {went : iface.Went}
    (run : TcpTurnRun isIp driver tcp udp now udpMay s dev set sent s' dev' set' finalSent went)
    (hSent : sent = true) : finalSent = true := by
  induction run with
  | stop => exact hSent
  | sentIdle | sentYieldWake | sentYield => rfl
  | sentMoreWake _ _ _ _ _ _ ih | sentMore _ _ _ _ ih => exact ih rfl

/-- Specialized zero-send (`active = false`) closure for `tcp_turn ... false = ok (.Nothing, ..., false)`. -/
theorem terminal_tcp_turn_zero_send_udp_skipped
    {isIp udpMay : Bool} {Q A : Type} {api : Api Layers Q A}
    {initial : Layers} {inv : Point → Prop} {dev0 : D} {ready after : State}
    (tcpRowsLaw : RowsLawful TcpRows)
    (invRelated : ∀ p : Point, inv p →
      RelatedByRows TcpRows p.concrete.ifaceState p.concrete.sockets p.control p.joined)
    (invTcpIdle : TcpIdleInv tcp inv inv) (doneInv : LiveTcpDoneInv tcp inv)
    (cursor : EgressCursor driver now tcp udp (scheduleTransportIdleApi tcp udp api)
      initial inv dev0 ready)
    (returned : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets udpMay false =
      ok (.Nothing, after.ifaceState, after.dev, after.sockets, false)) :
    TurnHistoryOutcome driver now tcp udp (scheduleTransportIdleApi tcp udp api)
      initial inv dev0 .Nothing after := by
  obtain ⟨setMid, finalSent, tcpDone, run, swept, hSetOut, hMarked⟩ := tcp_turn_to_run returned
  have hZeroSent : finalSent = false := by simpa only [Bool.false_or] using hMarked.symm
  have hAfterEq : after = ⟨after.ifaceState, after.dev, { setMid with tcp := tcpDone }⟩ := by
    rcases after with ⟨sA, devA, setA⟩; exact congrArg (EgressState.mk sA devA) hSetOut
  cases run with
  | stop _ step =>
    rw [hAfterEq]
    have hSwept : sockets.tcp.TcpSockets.egress_done tcp setMid.tcp false = ok tcpDone := by
      simpa only [Bool.false_or, wentActive] using swept
    exact terminal_tcp_idle_udp_skipped_cursor tcpRowsLaw invRelated invTcpIdle doneInv
      cursor step hSwept
  | sentIdle => cases hZeroSent
  | sentMoreWake _ _ _ _ _ rest => cases hZeroSent.symm.trans (tcpTurnRun_sent_mono rest rfl)
  | sentMore _ _ _ rest => cases hZeroSent.symm.trans (tcpTurnRun_sent_mono rest rfl)

/-- Concrete `LiveEgressPoint ∧ Extra` specialization of `terminal_tcp_idle_udp_skipped_prepare_cursor`. -/
theorem terminal_tcp_idle_udp_skipped_live
    {active : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {Extra : Point → Prop} {dev0 : D} {ready : State}
    {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpDone : sockets.tcp.TcpSockets TM TE B G C O}
    (tcpRowsLaw : RowsLawful TcpRows)
    (extraTcpIdle : TcpIdleInv tcp
      (fun pt => LiveEgressPoint tcp (ConcreteSocketsReady tcp udp) pt ∧ Extra pt) Extra)
    (extraDone : ∀ (p : Point) (act : Bool) (doneS : sockets.tcp.TcpSockets TM TE B G C O),
      LiveEgressPoint tcp (ConcreteSocketsReady tcp udp) p → Extra p →
      sockets.tcp.TcpSockets.egress_done tcp p.concrete.sockets.tcp act = ok doneS →
      ((act || p.concrete.sockets.tcp.input) = false →
        p.concrete.sockets.tcp.host.prepared = .Nothing ∧
        p.concrete.sockets.tcp.host.clock ≤ p.concrete.ifaceState.stack.last_now ∧
        p.concrete.sockets.tcp.host.deferred_mask = 0#u8 ∧
        ∀ row, (TcpRows).row p.concrete.sockets.tcp.host.rows 0#usize = ok (some row) →
          row.owes = false) ∧
      Extra { p with concrete := { p.concrete with sockets := { p.concrete.sockets with
        tcp := doneS } } })
    (cursor : EgressCursor driver now tcp udp (scheduleTransportIdleApi tcp udp api) initial
      (fun pt => LiveEgressPoint tcp (ConcreteSocketsReady tcp udp) pt ∧ Extra pt) dev0 ready)
    (tcpIdle : (tcpLayer Tcp).prepare ready.sockets.tcp.host ready.ifaceState.stack.last_now =
      ok (none, idleTcp))
    (done : sockets.tcp.TcpSockets.egress_done tcp
      { ready.sockets.tcp with host := idleTcp } active = ok tcpDone) :
    TurnHistoryOutcome driver now tcp udp (scheduleTransportIdleApi tcp udp api) initial
      (fun pt => LiveEgressPoint tcp (ConcreteSocketsReady tcp udp) pt ∧ Extra pt) dev0
      .Nothing { ready with sockets := { ready.sockets with tcp := tcpDone } } :=
  terminal_tcp_idle_udp_skipped_prepare_cursor tcpRowsLaw (fun _ h => h.1.1)
    (fun p w j' h hPrep hLo hPend hSec hRel =>
      ⟨⟨hRel, prefixSockets_of_tcp_prepare_none tcpRowsLaw h.1.2 hPrep⟩,
        extraTcpIdle p w j' h hPrep hLo hPend hSec hRel⟩)
    (fun p act doneS h hDone => by
      obtain ⟨hQuiet, hEx⟩ := extraDone p act doneS h.1 h.2 hDone
      exact ⟨liveEgressPoint_doneInv h.1 hDone (fun hF => (hQuiet hF).1)
          (fun hF => (hQuiet hF).2.1) (fun hF => (hQuiet hF).2.2), hEx⟩)
    cursor tcpIdle done

/-! ## Section 4: Reusable addressed UDP-idle receipt before actual TCP fallback -/

/-- Exact post-UDP-idle receipt produced by one addressed `TransportIdleCall.udp`
step at `midPt` with device trace `ops`. Carries exact `PollReach`, unchanged
`TxDeviceTrace`, `RelatedByRows`, idempotent idle UDP prepare, preserved
lower/pending/TCP/turn/holder fields, and `inv midPt`. -/
structure AddressedUdpIdleReceipt
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A) (initial : Layers) (inv : Point → Prop)
    (dev0 : D) (before midPt : Point) (ops : List (FrameOp D))
    (idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr) : Prop where
  concreteEq :
    midPt.concrete =
      { before.concrete with sockets :=
          { before.concrete.sockets with udp := { before.concrete.sockets.udp with udp := idleUdp } } }
  controlEq : midPt.control = before.control
  reach : PollReach tcp udp api initial midPt.joined
  tx : TxDeviceTrace driver now dev0 ops midPt.concrete.dev
  related :
    RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      midPt.concrete.ifaceState midPt.concrete.sockets midPt.control midPt.joined
  udpIdle :
    (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare
      before.concrete.sockets.udp.udp before.concrete.ifaceState.stack.last_now = ok (none, idleUdp)
  udpIdem :
    (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare
      idleUdp midPt.concrete.ifaceState.stack.last_now = ok (none, idleUdp)
  lowerEq : midPt.joined.lower = before.joined.lower
  pendingEq : midPt.joined.pending = before.joined.pending
  tcpEq : midPt.joined.upper.first = before.joined.upper.first
  turnEq : midPt.joined.upper.turn = before.joined.upper.turn
  holderEq : midPt.joined.upper.holder = before.joined.upper.holder
  live : inv midPt

/-- Package an `AddressedUdpIdleReceipt` as an exact `EgressCursor` at `midPt`. -/
theorem AddressedUdpIdleReceipt.toCursor
    {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {before midPt : Point} {ops : List (FrameOp D)}
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    (receipt : AddressedUdpIdleReceipt driver now tcp udp api initial inv dev0 before midPt ops idleUdp) :
    EgressCursor driver now tcp udp api initial inv dev0 midPt.concrete :=
  .exact receipt.reach receipt.tx receipt.live

private theorem addressed_udp_idle_of_prepare_exact
    {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {ops0 : List (FrameOp D)} {pt : Point}
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    (invRelated : ∀ p : Point, inv p →
      RelatedByRows TcpRows p.concrete.ifaceState p.concrete.sockets p.control p.joined)
    (invUdpIdle : UdpIdleInv tcp udp inv inv)
    (reach : PollReach tcp udp (chainTransportIdleApi tcp udp api) initial pt.joined)
    (tx : TxDeviceTrace driver now dev0 ops0 pt.concrete.dev) (livePt : inv pt)
    (udpIdle : (udpLayer Udp).prepare pt.concrete.sockets.udp.udp
      pt.concrete.ifaceState.stack.last_now = ok (none, idleUdp)) :
    ∃ midPt,
      AddressedUdpIdleReceipt driver now tcp udp (chainTransportIdleApi tcp udp api) initial inv
        dev0 pt midPt ops0 idleUdp := by
  obtain ⟨joined', hReach', hLo, hPend, hFst, hTurn, hHold, hRel', hIdem⟩ :=
    udp_idle_reaches_by_rows (invRelated pt livePt) reach udpIdle
  exact ⟨⟨{ pt.concrete with sockets :=
      { pt.concrete.sockets with udp := { pt.concrete.sockets.udp with udp := idleUdp } } },
      pt.control, joined'⟩,
    { concreteEq := rfl, controlEq := rfl, reach := hReach', tx := tx, related := hRel',
      udpIdle := udpIdle, udpIdem := hIdem, lowerEq := hLo, pendingEq := hPend,
      tcpEq := hFst, turnEq := hTurn, holderEq := hHold,
      live := invUdpIdle pt idleUdp joined' livePt udpIdle hLo hPend hFst hRel' }⟩

/-- Reusable addressed UDP-idle receipt from an exact point and `udp_step = ok (.Nothing, ...)`. -/
theorem addressed_udp_idle_of_step_exact
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {ops0 : List (FrameOp D)} {pt : Point}
    {s1 : iface.InterfaceOf R MB} {dev1 : D} {set1 : Sockets}
    (invRelated : ∀ p : Point, inv p →
      RelatedByRows TcpRows p.concrete.ifaceState p.concrete.sockets p.control p.joined)
    (invUdpIdle : UdpIdleInv tcp udp inv inv)
    (reach : PollReach tcp udp (chainTransportIdleApi tcp udp api) initial pt.joined)
    (tx : TxDeviceTrace driver now dev0 ops0 pt.concrete.dev) (livePt : inv pt)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp pt.concrete.ifaceState now
      pt.concrete.dev pt.concrete.sockets = ok (.Nothing, s1, dev1, set1)) :
    ∃ midPt idleUdp,
      s1 = pt.concrete.ifaceState ∧ dev1 = pt.concrete.dev ∧
      set1 = { pt.concrete.sockets with udp := { pt.concrete.sockets.udp with udp := idleUdp } } ∧
      AddressedUdpIdleReceipt driver now tcp udp (chainTransportIdleApi tcp udp api) initial inv
        dev0 pt midPt ops0 idleUdp := by
  obtain ⟨rfl, rfl, idleUdp, hUdpIdle, rfl⟩ := udp_step_nothing_inv step
  obtain ⟨midPt, receipt⟩ :=
    addressed_udp_idle_of_prepare_exact invRelated invUdpIdle reach tx livePt hUdpIdle
  exact ⟨midPt, idleUdp, rfl, rfl, rfl, receipt⟩

/-- Reusable addressed UDP-idle receipt from an exact point and `udp_turn ... true = ok (.Nothing, ...)`. -/
theorem addressed_udp_idle_of_turn_exact
    {isIp changed c1 : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {inv : Point → Prop} {dev0 : D} {ops0 : List (FrameOp D)} {pt : Point}
    {s1 : iface.InterfaceOf R MB} {dev1 : D} {set1 : Sockets}
    (invRelated : ∀ p : Point, inv p →
      RelatedByRows TcpRows p.concrete.ifaceState p.concrete.sockets p.control p.joined)
    (invUdpIdle : UdpIdleInv tcp udp inv inv)
    (reach : PollReach tcp udp (chainTransportIdleApi tcp udp api) initial pt.joined)
    (tx : TxDeviceTrace driver now dev0 ops0 pt.concrete.dev) (livePt : inv pt)
    (ran : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp pt.concrete.ifaceState now
      pt.concrete.dev pt.concrete.sockets true changed = ok (.Nothing, s1, dev1, set1, c1)) :
    ∃ midPt idleUdp,
      s1 = pt.concrete.ifaceState ∧ dev1 = pt.concrete.dev ∧ c1 = changed ∧
      set1 = { pt.concrete.sockets with udp := { pt.concrete.sockets.udp with udp := idleUdp } } ∧
      AddressedUdpIdleReceipt driver now tcp udp (chainTransportIdleApi tcp udp api) initial inv
        dev0 pt midPt ops0 idleUdp := by
  obtain ⟨rfl, rfl, rfl, idleUdp, hUdpIdle, rfl⟩ := udp_turn_nothing_when_tcp_due ran
  obtain ⟨midPt, receipt⟩ :=
    addressed_udp_idle_of_prepare_exact invRelated invUdpIdle reach tx livePt hUdpIdle
  exact ⟨midPt, idleUdp, rfl, rfl, rfl, rfl, receipt⟩

/-- Reusable addressed UDP-idle receipt from any `EgressCursor` and `udp_turn ... true = ok (.Nothing, ...)`. -/
theorem addressed_udp_idle_of_turn_cursor
    {isIp changed c1 : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {inv : Point → Prop} {dev0 : D} {ready : State}
    {s1 : iface.InterfaceOf R MB} {dev1 : D} {set1 : Sockets}
    (invRelated : ∀ p : Point, inv p →
      RelatedByRows TcpRows p.concrete.ifaceState p.concrete.sockets p.control p.joined)
    (invUdpIdle : UdpIdleInv tcp udp inv inv)
    (cursor : EgressCursor driver now tcp udp (scheduleTransportIdleApi tcp udp api)
      initial inv dev0 ready)
    (ran : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets true changed = ok (.Nothing, s1, dev1, set1, c1)) :
    ∃ before midPt ops idleUdp,
      before.concrete = ready ∧ s1 = ready.ifaceState ∧ dev1 = ready.dev ∧ c1 = changed ∧
      set1 = { ready.sockets with udp := { ready.sockets.udp with udp := idleUdp } } ∧
      AddressedUdpIdleReceipt driver now tcp udp (scheduleTransportIdleApi tcp udp api) initial inv
        dev0 before midPt ops idleUdp := by
  obtain ⟨pt, ops, hConc, hReach, hTx, hLive⟩ := egress_cursor_exact_with_transport_idle cursor
  subst hConc
  obtain ⟨midPt, idleUdp, rfl, rfl, rfl, rfl, receipt⟩ :=
    addressed_udp_idle_of_turn_exact invRelated invUdpIdle hReach hTx hLive ran
  exact ⟨pt, midPt, ops, idleUdp, rfl, rfl, rfl, rfl, rfl, receipt⟩

/-- Addressed UDP idle changes only sockets. A quiet prepare at the
predecessor therefore gives the same receipt for the TCP fallback. -/
theorem addressed_udp_idle_preserves_lower_quiet
    {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {before midPt : Point} {ops : List (FrameOp D)}
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr} {networkPending : _}
    (receipt : AddressedUdpIdleReceipt driver now tcp udp api initial inv dev0 before midPt ops idleUdp)
    (quiet : (networkTakes R MB).LayerInst.prepare
      (joinedView before.concrete.ifaceState before.concrete.sockets before.control).lower
      before.concrete.ifaceState.stack.last_now =
      ok (none, ⟨before.concrete.ifaceState.stack.link, before.concrete.ifaceState.stack.ip, networkPending⟩)) :
    (networkTakes R MB).LayerInst.prepare
      (joinedView midPt.concrete.ifaceState midPt.concrete.sockets midPt.control).lower
      midPt.concrete.ifaceState.stack.last_now =
      ok (none, ⟨midPt.concrete.ifaceState.stack.link, midPt.concrete.ifaceState.stack.ip, networkPending⟩) := by
  rw [receipt.concreteEq, receipt.controlEq]
  exact quiet

/-- The stack-only fixed point also transfers directly through UDP idle. -/
theorem AddressedUdpIdleReceipt.networkPrepareQuiet
    {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {before midPt : Point} {ops : List (FrameOp D)}
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    (receipt : AddressedUdpIdleReceipt driver now tcp udp api initial inv dev0 before midPt ops idleUdp)
    (quiet : NetworkPrepareQuiet before.concrete.ifaceState.stack) :
    NetworkPrepareQuiet midPt.concrete.ifaceState.stack := by
  rw [receipt.concreteEq]
  exact quiet

/-- Build the exact TCP fallback from the quiet network prepare and the
idempotent UDP prepare recorded by the addressed idle step. -/
theorem addressed_udp_idle_to_fallback_prep_of_quiet
    {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {before midPt : Point} {ops : List (FrameOp D)}
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr} {networkPending : _}
    (receipt : AddressedUdpIdleReceipt driver now tcp udp api initial inv dev0 before midPt ops idleUdp)
    (udpFirst : midPt.concrete.ifaceState.stack.turn = .Second)
    (quiet : (networkTakes R MB).LayerInst.prepare
      (joinedView midPt.concrete.ifaceState midPt.concrete.sockets midPt.control).lower
      midPt.concrete.ifaceState.stack.last_now =
      ok (none, ⟨midPt.concrete.ifaceState.stack.link, midPt.concrete.ifaceState.stack.ip, networkPending⟩)) :
    TcpFallbackPrep tcp udp midPt midPt.concrete networkPending midPt.concrete.sockets.udp.udp := by
  have hUdpMid : midPt.concrete.sockets.udp.udp = idleUdp := by rw [receipt.concreteEq]
  have hUdpIdem : (udpLayer Udp).prepare midPt.concrete.sockets.udp.udp
      midPt.concrete.ifaceState.stack.last_now = ok (none, midPt.concrete.sockets.udp.udp) := by
    rw [hUdpMid]; exact receipt.udpIdem
  exact TcpFallbackPrep.ofExactSkipped receipt.related udpFirst hUdpIdem quiet

/-- A predecessor's stack-only quiet receipt suffices for TCP fallback
after an addressed UDP idle. -/
theorem addressed_udp_idle_to_fallback_prep_of_prior_quiet
    {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {before midPt : Point} {ops : List (FrameOp D)}
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    (receipt : AddressedUdpIdleReceipt driver now tcp udp api initial inv dev0 before midPt ops idleUdp)
    (udpFirst : midPt.concrete.ifaceState.stack.turn = .Second)
    (quiet : NetworkPrepareQuiet before.concrete.ifaceState.stack) :
    ∃ pending, TcpFallbackPrep tcp udp midPt midPt.concrete pending midPt.concrete.sockets.udp.udp := by
  obtain ⟨pending, prepared⟩ :=
    (networkPrepareQuiet_iff midPt.concrete.ifaceState.stack midPt.control.networkPending).mp
      (receipt.networkPrepareQuiet quiet)
  exact ⟨pending, addressed_udp_idle_to_fallback_prep_of_quiet receipt udpFirst prepared⟩

/-- Convert an `AddressedUdpIdleReceipt` (`turn = .Second`, `LowerQuietSettled`) into `TcpFallbackPrep`. -/
theorem addressed_udp_idle_to_fallback_prep
    {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {before midPt : Point} {ops : List (FrameOp D)}
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    (receipt : AddressedUdpIdleReceipt driver now tcp udp api initial inv dev0 before midPt ops idleUdp)
    (udpFirst : midPt.concrete.ifaceState.stack.turn = .Second)
    (settled : LowerQuietSettled midPt.concrete.ifaceState.stack) :
    ∃ networkPending,
      TcpFallbackPrep tcp udp midPt midPt.concrete networkPending midPt.concrete.sockets.udp.udp := by
  obtain ⟨networkPending, hQuiet⟩ := exactLowerQuiet_of_settled settled
  exact ⟨networkPending, addressed_udp_idle_to_fallback_prep_of_quiet receipt udpFirst hQuiet⟩

/-- Concrete `LiveEgressPoint ∧ Extra` specialization of `addressed_udp_idle_of_turn_cursor`. -/
theorem addressed_udp_idle_live_of_turn_cursor
    {isIp changed c1 : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {Extra : Point → Prop} {dev0 : D} {ready : State}
    {s1 : iface.InterfaceOf R MB} {dev1 : D} {set1 : Sockets}
    (udpRowsLaw : RowsLawful UdpRows)
    (extraUdpIdle : UdpIdleInv tcp udp
      (fun pt => LiveEgressPoint tcp (ConcreteSocketsReady tcp udp) pt ∧ Extra pt) Extra)
    (cursor : EgressCursor driver now tcp udp (scheduleTransportIdleApi tcp udp api) initial
      (fun pt => LiveEgressPoint tcp (ConcreteSocketsReady tcp udp) pt ∧ Extra pt) dev0 ready)
    (ran : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets true changed = ok (.Nothing, s1, dev1, set1, c1)) :
    ∃ before midPt ops idleUdp,
      before.concrete = ready ∧ s1 = ready.ifaceState ∧ dev1 = ready.dev ∧ c1 = changed ∧
      set1 = { ready.sockets with udp := { ready.sockets.udp with udp := idleUdp } } ∧
      AddressedUdpIdleReceipt driver now tcp udp (scheduleTransportIdleApi tcp udp api) initial
        (fun pt => LiveEgressPoint tcp (ConcreteSocketsReady tcp udp) pt ∧ Extra pt)
        dev0 before midPt ops idleUdp :=
  addressed_udp_idle_of_turn_cursor (fun _ h => h.1.1)
    (fun p w j' h hPrep hLo hPend hFst hRel =>
      ⟨⟨hRel, prefixSockets_of_udp_prepare_none udpRowsLaw h.1.2 hPrep⟩,
        extraUdpIdle p w j' h hPrep hLo hPend hFst hRel⟩)
    cursor ran

/-- Compose addressed UDP-idle and addressed TCP-idle (arbitrary `active : Bool`) without `exactLowerQuiet`. -/
theorem terminal_fallback_udp_idle_then_tcp_idle
    {isIp changed c1 active : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {inv : Point → Prop} {dev0 : D} {ready : State}
    {s1 : iface.InterfaceOf R MB} {dev1 : D} {set1 : Sockets}
    {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpDone : sockets.tcp.TcpSockets TM TE B G C O}
    (tcpRowsLaw : RowsLawful TcpRows)
    (invRelated : ∀ p : Point, inv p →
      RelatedByRows TcpRows p.concrete.ifaceState p.concrete.sockets p.control p.joined)
    (invUdpIdle : UdpIdleInv tcp udp inv inv) (invTcpIdle : TcpIdleInv tcp inv inv)
    (doneInv : LiveTcpDoneInv tcp inv)
    (cursor : EgressCursor driver now tcp udp (scheduleTransportIdleApi tcp udp api)
      initial inv dev0 ready)
    (udpRan : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets true changed = ok (.Nothing, s1, dev1, set1, c1))
    (tcpIdle : (tcpLayer Tcp).prepare set1.tcp.host s1.stack.last_now = ok (none, idleTcp))
    (done : sockets.tcp.TcpSockets.egress_done tcp { set1.tcp with host := idleTcp } active = ok tcpDone) :
    TurnHistoryOutcome driver now tcp udp (scheduleTransportIdleApi tcp udp api) initial inv dev0
      .Nothing ⟨s1, dev1, { set1 with tcp := tcpDone }⟩ := by
  obtain ⟨before, midPt, _, idleUdp, hBefore, rfl, rfl, _, rfl, receipt⟩ :=
    addressed_udp_idle_of_turn_cursor invRelated invUdpIdle cursor udpRan
  have hMidEq : midPt.concrete = ⟨ready.ifaceState, ready.dev,
      { ready.sockets with udp := { ready.sockets.udp with udp := idleUdp } }⟩ := by
    rw [receipt.concreteEq, hBefore]
  have hTcpMid : (tcpLayer Tcp).prepare midPt.concrete.sockets.tcp.host
      midPt.concrete.ifaceState.stack.last_now = ok (none, idleTcp) := by rw [hMidEq]; exact tcpIdle
  have hDoneMid : sockets.tcp.TcpSockets.egress_done tcp
      { midPt.concrete.sockets.tcp with host := idleTcp } active = ok tcpDone := by
    rw [hMidEq]; exact done
  have hOut := terminal_tcp_idle_udp_skipped_prepare_exact tcpRowsLaw invRelated invTcpIdle doneInv
    receipt.reach receipt.tx receipt.live hTcpMid hDoneMid
  simpa only [hMidEq] using hOut

#print axioms tcp_idle_reaches_by_rows
#print axioms udp_idle_reaches_by_rows
#print axioms prefixSockets_of_tcp_prepare_none
#print axioms prefixSockets_of_udp_prepare_none
#print axioms tcp_idle_live_by_rows
#print axioms udp_idle_live_by_rows
#print axioms egress_cursor_exact_with_transport_idle
#print axioms terminal_tcp_idle_udp_skipped_prepare_exact
#print axioms terminal_tcp_idle_udp_skipped_prepare_cursor
#print axioms terminal_tcp_idle_udp_skipped_exact
#print axioms terminal_tcp_idle_udp_skipped_cursor
#print axioms terminal_tcp_turn_zero_send_udp_skipped
#print axioms terminal_tcp_idle_udp_skipped_live
#print axioms AddressedUdpIdleReceipt.toCursor
#print axioms addressed_udp_idle_of_step_exact
#print axioms addressed_udp_idle_of_turn_exact
#print axioms addressed_udp_idle_of_turn_cursor
#print axioms addressed_udp_idle_preserves_lower_quiet
#print axioms AddressedUdpIdleReceipt.networkPrepareQuiet
#print axioms addressed_udp_idle_to_fallback_prep_of_quiet
#print axioms addressed_udp_idle_to_fallback_prep_of_prior_quiet
#print axioms addressed_udp_idle_to_fallback_prep
#print axioms addressed_udp_idle_live_of_turn_cursor
#print axioms terminal_fallback_udp_idle_then_tcp_idle

end StackGlue.Poll
