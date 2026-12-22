import StackProofs.Top.Glue.PollLowerRun
import StackProofs.Top.Glue.PollUdpTcpFrame
import StackProofs.Top.Glue.PollEgressTransportHistory
import StackProofs.Top.Glue.PollEntryLiveSocket
import StackProofs.Top.Glue.PollReceivePrepPull

/-! Match a UDP send or retry when the native scheduler skips TCP but the
joined pair first reads a quiet TCP row table. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Use the quiet TCP table to match the UDP operation, then restore the
actual skipped TCP table in the native observation. Both versions have
the same UDP and device calls. -/
theorem udp_active_step_with_skipped_tcp
    {isIp : Bool} {before : Point} {ready out : State} {went : iface.Went} {written : C}
    (active : went ≠ .Nothing)
    (rows : RowsAgree TcpRows ready.sockets.tcp.host.rows written)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState now ready.dev ready.sockets =
      ok (went, out.toTuple))
    (matched : ∀ {replayed : State},
      iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState now ready.dev
        { ready.sockets with tcp := { ready.sockets.tcp with host := { ready.sockets.tcp.host with rows := written } } } =
        ok (went, replayed.toTuple) →
      ∃ control joined frames,
        TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
          before.concrete.sockets before.control before.joined went frames
          replayed.ifaceState replayed.dev replayed.sockets control joined) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  have stepEq := step
  dsimp only [EgressState.toTuple] at stepEq
  have tcpEq := udp_step_tcp_eq isIp stepEq
  let replayed : State := { out with sockets := { out.sockets with
    tcp := { out.sockets.tcp with host := { out.sockets.tcp.host with rows := written } } } }
  have replayedStep : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState now ready.dev
        { ready.sockets with tcp := { ready.sockets.tcp with host := { ready.sockets.tcp.host with rows := written } } } =
        ok (went, replayed.toTuple) := by
    simpa only [replayed, EgressState.toTuple, tcpEq] using
      udp_step_with_tcp isIp stepEq
        { ready.sockets.tcp with host := { ready.sockets.tcp.host with rows := written } }
  obtain ⟨control, joined, frames, replay⟩ := matched replayedStep
  have writtenBack : RowsAgree TcpRows replayed.sockets.tcp.host.rows out.sockets.tcp.host.rows := by
    simpa only [replayed, tcpEq] using rows.symm
  exact ⟨control, joined, frames, replay.withNativeTcpRows active (Machines.Storage.RowsAgree.refl _ _) writtenBack⟩

abbrev LiveUdpStepByRows (isIp : Bool) (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (live : iface.InterfaceOf R MB → D → Socks → Control → Layers → Prop) : Prop :=
  ∀ {s0 s1 : iface.InterfaceOf R MB} {dev0 dev1 : D} {set0 set1 : Socks}
    {c0 : Control} {j0 : Layers} {went : iface.Went},
    live s0 dev0 set0 c0 j0 →
    iface.egress.InterfaceOf.udp_step isIp driver tcp udp s0 now dev0 set0 =
      ok (went, s1, dev1, set1) →
    ∃ c1 j1 ops,
      TurnStepJoinedByRows driver tcp udp now s0 dev0 set0 c0 j0 went ops s1 dev1 set1 c1 j1 ∧
      live s1 dev1 set1 c1 j1

/-- Lift a UDP burst on the same row relation used by the public poll.
Every successful iteration keeps its ordered device operation. -/
theorem udp_turn_run_lift_by_rows
    {isIp tcpDue : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Socks} {sent finalSent : Bool} {went : iface.Went}
    (run : UdpTurnRun isIp driver tcp udp now tcpDue s dev set sent s' dev' set' finalSent went)
    (live : iface.InterfaceOf R MB → D → Socks → Control → Layers → Prop)
    (liftStep : LiveUdpStepByRows isIp driver now tcp udp live) :
    ∀ {control : Control} {joined : Layers}, live s dev set control joined →
      ∃ control' joined' ops,
        UdpTurnTraceByRows isIp driver tcp udp now tcpDue s dev set control joined sent
          s' dev' set' control' joined' finalSent went ops ∧ live s' dev' set' control' joined' := by
  induction run with
  | stop notSent step =>
    intro control joined stateLive
    obtain ⟨c1, j1, ops, witness, kept⟩ := liftStep stateLive step
    have noFrame : ops = [] := by
      cases witness <;> first | rfl | exact (notSent rfl).elim
    subst ops
    exact ⟨c1, j1, [], .stop notSent step witness, kept⟩
  | sentYield step yield =>
    intro control joined stateLive
    obtain ⟨c1, j1, ops, witness, kept⟩ := liftStep stateLive step
    cases witness with
    | sent pre prepare mid clock transmit size emit send post clear =>
      exact ⟨c1, j1, [_], .sentYield step
        (.sent pre prepare mid clock transmit size emit send post clear) yield, kept⟩
  | sentMore step noYield _ ih =>
    intro control joined stateLive
    obtain ⟨c1, j1, ops, witness, kept⟩ := liftStep stateLive step
    cases witness with
    | sent pre prepare mid clock transmit size emit send post clear =>
      obtain ⟨c2, j2, restOps, rest, preserved⟩ := ih kept
      exact ⟨c2, j2, _ :: restOps, .sentMore step
        (.sent pre prepare mid clock transmit size emit send post clear) noYield rest, preserved⟩

/-- Fold a native UDP turn from a reached point into the scheduler's
ordered history, retaining an idle or retry handoff when one was returned. -/
theorem udp_turn_history_from_reached {Q A : Type} {api : Api Layers Q A}
    {initial : Layers} {isIp tcpDue changed marked : Bool} {before : Point} {after : State}
    {went : iface.Went} {dev0 : D} {txPrefix : List (FrameOp D)}
    (live : iface.InterfaceOf R MB → D → Socks → Control → Layers → Prop)
    (liftStep : LiveUdpStepByRows isIp driver now tcp udp live)
    (startLive : live before.concrete.ifaceState before.concrete.dev before.concrete.sockets
      before.control before.joined)
    (reached : PollReach tcp udp api initial before.joined)
    (tx : TxDeviceTrace driver now dev0 txPrefix before.concrete.dev)
    (returned : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp before.concrete.ifaceState
      now before.concrete.dev before.concrete.sockets tcpDue changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    ∃ control joined ops,
      TransportLegHistory driver now tcp udp api initial dev0 went ops ⟨after, control, joined⟩ ∧
      live after.ifaceState after.dev after.sockets control joined := by
  obtain ⟨_, run, _⟩ := udp_turn_to_run returned
  obtain ⟨control, joined, ops, trace, kept⟩ := udp_turn_run_lift_by_rows run live liftStep startLive
  exact ⟨control, joined, txPrefix ++ ops, udp_transport_trace_history trace reached tx, kept⟩

private theorem active_leg_to_outcome {Q A : Type} {api : Api Layers Q A}
    {initial : Layers} {dev0 : D} {went : iface.Went} {after : Point} {ops : List (FrameOp D)}
    {inv : Point → Prop}
    (history : TransportLegHistory driver now tcp udp api initial dev0 went ops after)
    (live : inv after) (active : went ≠ .Nothing) :
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after.concrete := by
  cases history with
  | reached notRetry reach tx => exact .settled notRetry reach tx live
  | idle => exact (active rfl).elim
  | retry reach tx handoff => exact .retry reach tx handoff live

/-- A UDP turn which sends, is denied, or hands a retry to the lower
drain directly supplies the active scheduler outcome. -/
theorem udp_active_turn_outcome_from_reached {Q A : Type} {api : Api Layers Q A}
    {initial : Layers} {isIp tcpDue changed marked : Bool} {before : Point} {after : State}
    {went : iface.Went} {dev0 : D} {txPrefix : List (FrameOp D)}
    (live : iface.InterfaceOf R MB → D → Socks → Control → Layers → Prop)
    (liftStep : LiveUdpStepByRows isIp driver now tcp udp live)
    (startLive : live before.concrete.ifaceState before.concrete.dev before.concrete.sockets
      before.control before.joined)
    (reached : PollReach tcp udp api initial before.joined)
    (tx : TxDeviceTrace driver now dev0 txPrefix before.concrete.dev)
    (active : went ≠ .Nothing)
    (returned : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp before.concrete.ifaceState
      now before.concrete.dev before.concrete.sockets tcpDue changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp api initial
      (fun point => live point.concrete.ifaceState point.concrete.dev point.concrete.sockets
        point.control point.joined) dev0 went after := by
  obtain ⟨control, joined, _, history, kept⟩ :=
    udp_turn_history_from_reached live liftStep startLive reached tx returned
  exact active_leg_to_outcome history kept active

/-- The first active UDP step can consume a previously run idle lower
prepare. Any continuation runs on the exact point reached by that step. -/
theorem udp_active_turn_run_after_idle_lower {Q A : Type} {api : Api Layers Q A}
    {initial : Layers} {isIp tcpDue finalSent : Bool} {before ready : Point} {after : State}
    {went : iface.Went} {dev0 : D} {txPrefix : List (FrameOp D)}
    (live : iface.InterfaceOf R MB → D → Socks → Control → Layers → Prop)
    (liftFirst : ∀ {s1 : iface.InterfaceOf R MB} {dev1 : D} {set1 : Socks} {w : iface.Went},
      w ≠ .Nothing →
      iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.concrete.ifaceState
        now ready.concrete.dev ready.concrete.sockets = ok (w, s1, dev1, set1) →
      ∃ c1 j1 ops,
        TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
          before.concrete.sockets before.control before.joined w ops s1 dev1 set1 c1 j1 ∧
        live s1 dev1 set1 c1 j1)
    (liftStep : LiveUdpStepByRows isIp driver now tcp udp live)
    (reached : PollReach tcp udp api initial before.joined)
    (tx : TxDeviceTrace driver now dev0 txPrefix ready.concrete.dev)
    (idle : LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst before .Nothing none ready)
    (active : went ≠ .Nothing)
    (run : UdpTurnRun isIp driver tcp udp now tcpDue ready.concrete.ifaceState ready.concrete.dev
      ready.concrete.sockets false after.ifaceState after.dev after.sockets finalSent went) :
    TurnHistoryOutcome driver now tcp udp api initial
      (fun point => live point.concrete.ifaceState point.concrete.dev point.concrete.sockets
        point.control point.joined) dev0 went after := by
  have clock := idle.idle_keeps_last_now
  have devEq : ready.concrete.dev = before.concrete.dev := by
    cases idle with
    | idle _ _ _ _ same => exact same
  have txBefore : TxDeviceTrace driver now dev0 txPrefix before.concrete.dev := devEq ▸ tx
  let inv (point : Point) : Prop := live point.concrete.ifaceState point.concrete.dev
    point.concrete.sockets point.control point.joined
  rcases ready with ⟨⟨readyIface, readyDev, readySocks⟩, readyControl, readyJoined⟩
  rcases after with ⟨finalIface, finalDev, finalSocks⟩
  dsimp only at liftFirst clock run ⊢
  cases run with
  | stop _ step =>
    obtain ⟨c1, j1, ops, witness, kept⟩ := liftFirst active step
    refine turnHistoryOutcome_of_turnStepJoined (inv := inv)
      (after := ⟨⟨finalIface, finalDev, finalSocks⟩, c1, j1⟩)
      reached txBefore witness ?_ (fun h => (active h).elim) kept
    intro retry
    exact (udp_step_retry_keeps_clock (by simpa only [retry] using step)).trans clock
  | sentYield step _ =>
    obtain ⟨c1, j1, ops, witness, kept⟩ := liftFirst (fun h => by cases h) step
    exact turnHistoryOutcome_of_turnStepJoined (inv := inv)
      (after := ⟨⟨finalIface, finalDev, finalSocks⟩, c1, j1⟩) reached txBefore witness
      (fun h => by cases h) (fun h => by cases h) kept
  | sentMore step noYield rest =>
    rename_i mid midDev midSet
    obtain ⟨c1, j1, ops1, first, live1⟩ := liftFirst (fun h => by cases h) step
    obtain ⟨reached1, tx1⟩ :=
      turn_transmit_reaches (after := ⟨⟨mid, midDev, midSet⟩, c1, j1⟩) reached first (Or.inl rfl)
    obtain ⟨c2, j2, ops2, tail, kept⟩ := udp_turn_run_lift_by_rows rest live liftStep live1
    exact active_leg_to_outcome (inv := inv)
      (udp_transport_trace_history (before := ⟨⟨mid, midDev, midSet⟩, c1, j1⟩)
        (out := ⟨⟨finalIface, finalDev, finalSocks⟩, c2, j2⟩) tail reached1 (txBefore.append tx1))
      kept active

/-- A UDP scheduler step starts from one reachable joined point, possibly
before the lower prepare or TCP's idle prepare. A final empty step must
close its joined prepare so that the scheduler can return immediately. -/
abbrev UdpStepReplay {Q A : Type} (api : Api Layers Q A) (inv : Point → Prop)
    (isIp tcpDue : Bool) (before : Point) (ready : State) : Prop :=
  ∀ {after : State} {went : iface.Went},
    (went ≠ .Nothing ∨ tcpDue = false) →
    iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState
      now ready.dev ready.sockets = ok (went, after.toTuple) →
    ∃ control joined ops,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went ops
        after.ifaceState after.dev after.sockets control joined ∧
      (went = .Nothing → PollReach tcp udp api before.joined joined) ∧
      inv ⟨after, control, joined⟩

/-- Replay every native UDP step in order. The initial step can consume
prepares already run by the scheduler. After each send the continuation
starts from the exact state reached by that send. -/
theorem udp_turn_run_outcome
    {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {isIp tcpDue sent finalSent : Bool} {ready after : State}
    {went : iface.Went} {dev0 : D}
    (exactStep : ∀ pt : Point, tcpDue = false → inv pt →
      UdpStepReplay (driver := driver) (now := now) (tcp := tcp) (udp := udp)
        api inv isIp tcpDue pt pt.concrete)
    (run : UdpTurnRun isIp driver tcp udp now tcpDue ready.ifaceState ready.dev
      ready.sockets sent after.ifaceState after.dev after.sockets finalSent went) :
    ∀ {before : Point} {ops : List (FrameOp D)},
      ready.ifaceState.stack.last_now = before.concrete.ifaceState.stack.last_now →
      UdpStepReplay (driver := driver) (now := now) (tcp := tcp) (udp := udp)
        api inv isIp tcpDue before ready →
      (went ≠ .Nothing ∨ tcpDue = false) →
      PollReach tcp udp api initial before.joined →
      TxDeviceTrace driver now dev0 ops before.concrete.dev →
      TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after := by
  rcases ready with ⟨s, dev, set⟩
  rcases after with ⟨out, outDev, outSet⟩
  dsimp only at run ⊢
  induction run with
  | @stop s s' dev dev' set set' sent went _ step =>
    intro before ops clock first selected reach tx
    let final : State := ⟨s', dev', set'⟩
    obtain ⟨control, joined, frames, witness, idle, kept⟩ := first (after := final) selected step
    refine turnHistoryOutcome_of_turnStepJoined (after := ⟨final, control, joined⟩)
      reach tx witness ?_ (fun h => reach.append (idle h)) kept
    intro retry
    exact (udp_step_retry_keeps_clock (by simpa only [retry] using step)).trans clock
  | @sentYield s s' dev dev' set set' sent step _ =>
    intro before ops clock first selected reach tx
    let final : State := ⟨s', dev', set'⟩
    obtain ⟨control, joined, frames, witness, idle, kept⟩ := first (after := final) selected step
    exact turnHistoryOutcome_of_turnStepJoined (after := ⟨final, control, joined⟩)
      reach tx witness (fun h => by cases h) (fun h => reach.append (idle h)) kept
  | @sentMore s mid s' dev midDev dev' set midSet set' sent finalSent went step noYield _ ih =>
    intro before ops clock first selected reach tx
    let middle : State := ⟨mid, midDev, midSet⟩
    obtain ⟨control, joined, frames, witness, _, kept⟩ := first (after := middle) (.inl (fun h => by cases h)) step
    let point : Point := ⟨middle, control, joined⟩
    obtain ⟨next, sentTx⟩ :=
      turn_transmit_reaches (after := point) reach witness (Or.inl rfl)
    exact ih (before := point) rfl (exactStep point noYield kept) selected next (tx.append sentTx)

/-- A checked first UDP step and the exact continuation close all native
turn outcomes, including a burst that ends on an empty prepare. -/
theorem udp_turn_outcome_with_first
    {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {isIp tcpDue changed marked : Bool} {before : Point} {ready after : State}
    {went : iface.Went} {dev0 : D} {ops : List (FrameOp D)}
    (exactStep : ∀ pt : Point, tcpDue = false → inv pt →
      UdpStepReplay (driver := driver) (now := now) (tcp := tcp) (udp := udp)
        api inv isIp tcpDue pt pt.concrete)
    (clock : ready.ifaceState.stack.last_now = before.concrete.ifaceState.stack.last_now)
    (first : UdpStepReplay (driver := driver) (now := now) (tcp := tcp) (udp := udp)
      api inv isIp tcpDue before ready)
    (selected : went ≠ .Nothing ∨ tcpDue = false)
    (reach : PollReach tcp udp api initial before.joined)
    (tx : TxDeviceTrace driver now dev0 ops before.concrete.dev)
    (returned : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp ready.ifaceState
      now ready.dev ready.sockets tcpDue changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after := by
  obtain ⟨_, run, _⟩ := udp_turn_to_run returned
  exact udp_turn_run_outcome (ready := ready) exactStep run clock first selected reach tx

private theorem udp_turn_run_keeps_tcp_clock
    {isIp due sent finalSent : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Socks} {went : iface.Went}
    (run : UdpTurnRun isIp driver tcp udp now due s dev set sent s' dev' set' finalSent went) :
    set'.tcp = set.tcp ∧ s'.stack.last_now = s.stack.last_now := by
  induction run with
  | stop _ step | sentYield step _ =>
    exact ⟨udp_step_tcp_eq isIp step, udp_step_keeps_clock step⟩
  | sentMore step _ _ rest =>
    exact ⟨rest.1.trans (udp_step_tcp_eq isIp step), rest.2.trans (udp_step_keeps_clock step)⟩

/-- A whole UDP leg preserves the TCP scheduler state and poll clock.
A TCP quiet reason therefore stays valid through the burst. -/
theorem udp_turn_keeps_tcp_clock
    {isIp due changed marked : Bool} {before after : State} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp before.ifaceState
      now before.dev before.sockets due changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    after.sockets.tcp = before.sockets.tcp ∧ after.ifaceState.stack.last_now = before.ifaceState.stack.last_now := by
  obtain ⟨_, run, _⟩ := udp_turn_to_run returned
  exact udp_turn_run_keeps_tcp_clock run

/-- An active UDP step witnesses a nonempty named-socket set and preserves its readable table. -/
theorem PrefixUdp.udp_step_active
    {isIp : Bool} {went : iface.Went} {before after : State}
    (rows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (live : PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst before.sockets.udp.count before.sockets.udp.udp)
    (readable : ∃ count,
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
        after.sockets.udp.udp.rows = ok count)
    (active : went ≠ .Nothing)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp before.ifaceState now
      before.dev before.sockets = ok (went, after.toTuple)) :
    PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst after.sockets.udp.count after.sockets.udp.udp := by
  have namedSame := (udp_step_schedule_frame step).2
  have named : after.sockets.udp.count ≠ 0#usize := by
    intro zero
    obtain ⟨_, countRead⟩ := live.readable
    obtain ⟨written, prepared⟩ := udp_prepare_no_frame_when_rows_empty
      udp.fictionet_layer_udpmemoryMemoryInst rows before.sockets.udp.udp
      before.ifaceState.stack.last_now countRead (live.empty _ countRead (namedSame.symm.trans zero))
    have idle := udp_step_nothing_eq driver tcp udp isIp before.ifaceState before.sockets
      now before.dev written prepared
    exact active (congrArg Prod.fst (Library.ok_inj (step.symm.trans idle)))
  exact ⟨readable, fun _ _ zero => (named zero).elim⟩

/-- An active UDP step preserves TCP scheduling facts. An offer also witnesses
a nonempty named-socket set, since an empty set can only prepare an idle result. -/
theorem PrefixSockets.udp_step_active
    {isIp : Bool} {went : iface.Went} {before after : State}
    (rows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (live : PrefixSockets tcp udp before.ifaceState.stack.last_now before.sockets)
    (readable : ∃ count,
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
        after.sockets.udp.udp.rows = ok count)
    (active : went ≠ .Nothing)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp before.ifaceState now
      before.dev before.sockets = ok (went, after.toTuple)) :
    PrefixSockets tcp udp after.ifaceState.stack.last_now after.sockets := by
  have tcpSame := udp_step_tcp_eq isIp step
  have clock := udp_step_keeps_clock step
  refine ⟨?_, PrefixUdp.udp_step_active rows live.ready readable active step⟩
  intro tick later legal
  rw [tcpSame]
  exact live.cache tick (by simpa only [clock] using later) legal

#print axioms PrefixUdp.udp_step_active
#print axioms PrefixSockets.udp_step_active
#print axioms udp_active_step_with_skipped_tcp
#print axioms udp_turn_run_lift_by_rows
#print axioms udp_turn_history_from_reached
#print axioms udp_active_turn_outcome_from_reached
#print axioms udp_active_turn_run_after_idle_lower
#print axioms udp_turn_run_outcome
#print axioms udp_turn_outcome_with_first
#print axioms udp_turn_keeps_tcp_clock

end StackGlue.Poll
