import StackProofs.Top.Glue.PollEgressTransportHistory
import StackProofs.Top.Glue.PollLiveEgress
import StackProofs.Top.Glue.PollTurnRows

/-! Lift finite `InterfaceOf.tcp_turn` runs from any `EgressCursor` (or from a
matched first step after an idle lower call or idle UDP primary leg) into
`TurnHistoryOutcome`, preserving exact socket writebacks, `RelatedByRows`,
`PollReach`, ordered `TxDeviceTrace`, and shared-prepare `RetryHandoff`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls Machines.Storage
open StackGlue (tcpLayer udpLayer)
open StackDriven.Prepare (chainPrepare)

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
local notation "rowOps" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

section Framing

/-- A `RetryHandoff` depends only on the interface, device, and joined layers;
updating socket bookkeeping (such as `egress_done` or `due_at`) preserves it. -/
theorem retryHandoff_with_sockets
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {preRetry mid : Point} (sockets' : Sockets)
    (handoff : RetryHandoff driver now tcp udp api initial preRetry mid) :
    RetryHandoff driver now tcp udp api initial preRetry
      { mid with concrete := { mid.concrete with sockets := sockets' } } := by
  intro went frame after hReach lower
  have lower0 :
      LowerCall driver now Tcp Udp mid went frame
        { after with concrete := { after.concrete with sockets := mid.concrete.sockets } } := by
    simpa only using lower.withSockets mid.concrete.sockets
  obtain ⟨ops, hReach', hTx, hBytes⟩ := handoff hReach lower0
  exact ⟨ops, hReach', hTx, hBytes⟩

/-- Updating `tcp.due_at` leaves `tcp.host` and `RelatedByRows` unchanged. -/
theorem tcp_due_at_keeps_relatedByRows
    {pt : Point} (wake : U64)
    (related : RelatedByRows rowOps pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined) :
    RelatedByRows rowOps pt.concrete.ifaceState
      { pt.concrete.sockets with tcp := { pt.concrete.sockets.tcp with due_at := wake } }
      pt.control pt.joined :=
  related

/-- `TcpSockets.egress_done` never mutates `tcp.host`, preserving `RelatedByRows`
and all non-`tcp` socket state. -/
theorem egress_done_keeps_relatedByRows_point
    {pt : Point} {active : Bool} {done : sockets.tcp.TcpSockets TM TE B G C O}
    (related : RelatedByRows rowOps pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined)
    (swept : sockets.tcp.TcpSockets.egress_done tcp pt.concrete.sockets.tcp active = ok done) :
    done.host = pt.concrete.sockets.tcp.host ∧
    RelatedByRows rowOps pt.concrete.ifaceState
      { pt.concrete.sockets with tcp := done } pt.control pt.joined := by
  unfold sockets.tcp.TcpSockets.egress_done at swept
  split at swept
  · obtain rfl := Library.ok_inj swept
    exact ⟨rfl, related⟩
  · obtain ⟨_, -, eq⟩ := Library.bind_ok_inv swept
    obtain rfl := Library.ok_inj eq
    exact ⟨rfl, related⟩

private theorem transportStep_ops_nil_of_not_sent
    {relatedState : TurnRelation R MB TM UM TE UE B G C O U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {control control' : Control} {joined joined' : Layers}
    {went : iface.Went} {ops : List (FrameOp D)}
    (notSent : went ≠ .Sent)
    (step : TransportStep driver tcp udp now relatedState s dev set control joined
      went ops s' dev' set' control' joined') :
    ops = [] := by
  cases step with
  | sent => exact (notSent rfl).elim
  | fullNone | fullShort | retry | nothingJoined | nothingHalf => rfl

private theorem transportStep_ops_sent
    {relatedState : TurnRelation R MB TM UM TE UE B G C O U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {control control' : Control} {joined joined' : Layers} {ops : List (FrameOp D)}
    (step : TransportStep driver tcp udp now relatedState s dev set control joined
      .Sent ops s' dev' set' control' joined') :
    ∃ op, ops = [op] := by
  cases step with
  | sent => exact ⟨_, rfl⟩

end Framing

section StepInterfaces

/-- Per-step row-agreement lifting for `InterfaceOf.tcp_step` on an `inv`-live point. -/
def LiveTcpStepByRows
    (isIp : Bool) (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (inv : Point → Prop) : Prop :=
  ∀ (before : Point) (after : State) (went : iface.Went),
    inv before →
    iface.egress.InterfaceOf.tcp_step isIp driver tcp udp before.concrete.ifaceState now
      before.concrete.dev before.concrete.sockets = ok (went, after.toTuple) →
    ∃ control joined ops,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went ops
        after.ifaceState after.dev after.sockets control joined ∧
      inv ⟨after, control, joined⟩

/-- First-step row-agreement lifting for `InterfaceOf.tcp_step` immediately after
an unconsumed `LowerCall.idle`, consuming that lower prepare into one joined step
from `pre`. -/
def LiveTcpFirstAfterIdle
    (isIp : Bool) (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (inv : Point → Prop) : Prop :=
  ∀ (pre post : Point) (after : State) (went : iface.Went),
    LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst pre .Nothing none post →
    post.concrete.sockets = pre.concrete.sockets →
    post.concrete.ifaceState =
      { pre.concrete.ifaceState with stack := post.concrete.ifaceState.stack } →
    inv pre → inv post →
    iface.egress.InterfaceOf.tcp_step isIp driver tcp udp post.concrete.ifaceState now
      post.concrete.dev post.concrete.sockets = ok (went, after.toTuple) →
    ∃ control joined ops,
      TurnStepJoinedByRows driver tcp udp now pre.concrete.ifaceState pre.concrete.dev
        pre.concrete.sockets pre.control pre.joined went ops
        after.ifaceState after.dev after.sockets control joined ∧
      inv ⟨after, control, joined⟩

/-- Invariance of `inv` under `Tcp.single_row_idle_wake`'s `due_at` writeback. -/
def LiveTcpWakeInv
    (tcp : sockets.TcpMemory TM TE B G C O) (inv : Point → Prop) : Prop :=
  ∀ (pt : Point) (tick : U64),
    inv pt →
    fictionet_layer_tcp.Tcp.single_row_idle_wake tcp.fictionet_layer_tcpmemoryMemoryInst
      pt.concrete.sockets.tcp.host = ok tick →
    tick ≠ 0#u64 →
    inv { pt with concrete := { pt.concrete with sockets := { pt.concrete.sockets with
      tcp := { pt.concrete.sockets.tcp with due_at := tick } } } }

/-- Invariance of `inv` under `TcpSockets.egress_done`'s final writeback. -/
def LiveTcpDoneInv
    (tcp : sockets.TcpMemory TM TE B G C O) (inv : Point → Prop) : Prop :=
  ∀ (pt : Point) (active : Bool) (done : sockets.tcp.TcpSockets TM TE B G C O),
    inv pt →
    sockets.tcp.TcpSockets.egress_done tcp pt.concrete.sockets.tcp active = ok done →
    inv { pt with concrete := { pt.concrete with sockets := { pt.concrete.sockets with
      tcp := done } } }

/-- Lift any exact-`Related` `LiveTurnStep` (such as `PollTcpReadyLive` or
`PollTcpRetryLive`) to `LiveTcpStepByRows` using only `RowsLawful`. -/
theorem liveTcpStepByRows_of_exact
    {isIp : Bool} (rowsLaw : RowsLawful rowOps) (inv : Point → Prop)
    (invRel : ∀ pt, inv pt →
      RelatedByRows rowOps pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined)
    (invView : ∀ pt, inv pt →
      inv { pt with joined := joinedView pt.concrete.ifaceState pt.concrete.sockets pt.control })
    (invRows : ∀ pt rows, inv pt → RowsAgree rowOps pt.joined.upper.first.rows rows →
      inv (pt.withRows rows))
    (exactStep : LiveTurnStep driver now tcp udp inv
      (fun state => iface.egress.InterfaceOf.tcp_step isIp driver tcp udp
        state.ifaceState now state.dev state.sockets)) :
    LiveTcpStepByRows isIp driver now tcp udp inv := by
  intro before after went live returned
  have hRel := invRel before live
  let view : Point :=
    { before with joined := joinedView before.concrete.ifaceState before.concrete.sockets before.control }
  obtain ⟨control, joined, ops, step, liveAfter⟩ :=
    exactStep view after went rfl (invView before live) returned
  obtain ⟨written, replayed, agrees⟩ := step.replayRows rowsLaw hRel.1
  have hBeforeEq : withTcpRows view.joined before.joined.upper.first.rows = before.joined := hRel.2.symm
  rw [hBeforeEq] at replayed
  exact ⟨control, withTcpRows joined written, ops, replayed,
    invRows ⟨after, control, joined⟩ written liveAfter agrees⟩

end StepInterfaces

section LoopLift

/-- Lift a finite `TcpTurnRun` on row-related `inv`-live states into an ordered
`TcpTurnTraceByRows` witness preserving `inv`. -/
theorem tcp_turn_run_lift_by_rows
    {isIp udpMay sent finalSent : Bool} {inv : Point → Prop}
    {before : Point} {after : State} {went : iface.Went}
    (stepByRows : LiveTcpStepByRows isIp driver now tcp udp inv)
    (wakeInv : LiveTcpWakeInv tcp inv)
    (live : inv before)
    (run : TcpTurnRun isIp driver tcp udp now udpMay before.concrete.ifaceState
      before.concrete.dev before.concrete.sockets sent after.ifaceState after.dev
      after.sockets finalSent went) :
    ∃ control joined ops,
      TcpTurnTraceByRows isIp driver tcp udp now udpMay before.concrete.ifaceState
        before.concrete.dev before.concrete.sockets before.control before.joined sent
        after.ifaceState after.dev after.sockets control joined finalSent went ops ∧
      inv ⟨after, control, joined⟩ := by
  rcases before with ⟨⟨s, dev, set⟩, control, joined⟩
  rcases after with ⟨s', dev', set'⟩
  dsimp only at run live ⊢
  induction run generalizing control joined with
  | stop notSent step =>
    obtain ⟨c', j', ops, witness, live'⟩ :=
      stepByRows ⟨⟨_, _, _⟩, control, joined⟩ ⟨_, _, _⟩ _ live step
    obtain rfl := transportStep_ops_nil_of_not_sent notSent witness
    exact ⟨c', j', [], .stop notSent step witness, live'⟩
  | sentIdle step idle nz future =>
    obtain ⟨c', j', ops, witness, live'⟩ :=
      stepByRows ⟨⟨_, _, _⟩, control, joined⟩ ⟨_, _, _⟩ _ live step
    obtain ⟨op, rfl⟩ := transportStep_ops_sent witness
    exact ⟨c', j', [op], .sentIdle step witness idle nz future,
      wakeInv ⟨⟨_, _, _⟩, c', j'⟩ _ live' idle nz⟩
  | sentYieldWake step idle nz due yield =>
    obtain ⟨c', j', ops, witness, live'⟩ :=
      stepByRows ⟨⟨_, _, _⟩, control, joined⟩ ⟨_, _, _⟩ _ live step
    obtain ⟨op, rfl⟩ := transportStep_ops_sent witness
    exact ⟨c', j', [op], .sentYieldWake step witness idle nz due yield,
      wakeInv ⟨⟨_, _, _⟩, c', j'⟩ _ live' idle nz⟩
  | sentMoreWake step idle nz due noYield _ ih =>
    obtain ⟨c1, j1, ops1, witness1, live1⟩ :=
      stepByRows ⟨⟨_, _, _⟩, control, joined⟩ ⟨_, _, _⟩ _ live step
    obtain ⟨op, rfl⟩ := transportStep_ops_sent witness1
    have live1' := wakeInv ⟨⟨_, _, _⟩, c1, j1⟩ _ live1 idle nz
    obtain ⟨c2, j2, ops2, restTrace, live2⟩ := ih c1 j1 live1'
    exact ⟨c2, j2, op :: ops2,
      .sentMoreWake step witness1 idle nz due noYield restTrace, live2⟩
  | sentYield step idle yield =>
    obtain ⟨c', j', ops, witness, live'⟩ :=
      stepByRows ⟨⟨_, _, _⟩, control, joined⟩ ⟨_, _, _⟩ _ live step
    obtain ⟨op, rfl⟩ := transportStep_ops_sent witness
    exact ⟨c', j', [op], .sentYield step witness idle yield, live'⟩
  | sentMore step idle noYield _ ih =>
    obtain ⟨c1, j1, ops1, witness1, live1⟩ :=
      stepByRows ⟨⟨_, _, _⟩, control, joined⟩ ⟨_, _, _⟩ _ live step
    obtain ⟨op, rfl⟩ := transportStep_ops_sent witness1
    obtain ⟨c2, j2, ops2, restTrace, live2⟩ := ih c1 j1 live1
    exact ⟨c2, j2, op :: ops2, .sentMore step witness1 idle noYield restTrace, live2⟩

/-- Fold a finite `TcpTurnRun` starting from an exact settled point into
`TransportLegHistory` while preserving `inv`. -/
theorem tcp_turn_run_history_from_exact
    {isIp udpMay sent finalSent : Bool}
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {inv : Point → Prop} {dev0 : D} {ops0 : List (FrameOp D)}
    {before : Point} {after : State} {went : iface.Went}
    (reach : PollReach tcp udp api initial before.joined)
    (tx : TxDeviceTrace driver now dev0 ops0 before.concrete.dev)
    (stepByRows : LiveTcpStepByRows isIp driver now tcp udp inv)
    (wakeInv : LiveTcpWakeInv tcp inv)
    (live : inv before)
    (run : TcpTurnRun isIp driver tcp udp now udpMay before.concrete.ifaceState
      before.concrete.dev before.concrete.sockets sent after.ifaceState after.dev
      after.sockets finalSent went) :
    ∃ out ops,
      out.concrete = after ∧
      TransportLegHistory driver now tcp udp api initial dev0 went ops out ∧
      inv out := by
  obtain ⟨control, joined, ops1, trace, liveOut⟩ :=
    tcp_turn_run_lift_by_rows stepByRows wakeInv live run
  let out : Point := ⟨after, control, joined⟩
  exact ⟨out, ops0 ++ ops1, rfl,
    tcp_transport_trace_history (before := before) (out := out) trace reach tx, liveOut⟩

/-- Fold a finite `TcpTurnRun` whose first `tcp_step` executes on `nativeStart`
(e.g. after an unconsumed `LowerCall.idle`, or after an idle UDP primary leg, or
both) and matches a single joined transition from `pre`. Any continuing `.Sent`
iterations (`sentMoreWake`/`sentMore`, only when `udpMay = false`) fold from the
now-settled post-send state via `tcp_turn_run_history_from_exact`. -/
theorem tcp_turn_run_history_from_first
    {isIp udpMay sent finalSent : Bool}
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {inv : Point → Prop} {dev0 : D} {ops0 : List (FrameOp D)}
    {pre : Point} {nativeStart after : State} {went : iface.Went}
    (reach : PollReach tcp udp api initial pre.joined)
    (tx : TxDeviceTrace driver now dev0 ops0 pre.concrete.dev)
    (clockEq : nativeStart.ifaceState.stack.last_now = pre.concrete.ifaceState.stack.last_now)
    (firstStep : ∀ (out : State) (w : iface.Went),
      iface.egress.InterfaceOf.tcp_step isIp driver tcp udp nativeStart.ifaceState now
        nativeStart.dev nativeStart.sockets = ok (w, out.toTuple) →
      ∃ control joined ops,
        TurnStepJoinedByRows driver tcp udp now pre.concrete.ifaceState pre.concrete.dev
          pre.concrete.sockets pre.control pre.joined w ops
          out.ifaceState out.dev out.sockets control joined ∧
        inv ⟨out, control, joined⟩)
    (nextStep : LiveTcpStepByRows isIp driver now tcp udp inv)
    (wakeInv : LiveTcpWakeInv tcp inv)
    (run : TcpTurnRun isIp driver tcp udp now udpMay nativeStart.ifaceState nativeStart.dev
      nativeStart.sockets sent after.ifaceState after.dev after.sockets finalSent went) :
    ∃ out ops,
      out.concrete = after ∧
      TransportLegHistory driver now tcp udp api initial dev0 went ops out ∧
      inv out := by
  rcases after with ⟨s', dev', set'⟩
  dsimp only at run ⊢
  cases run with
  | stop notSent step1 =>
    obtain ⟨c', j', ops1, witness, live'⟩ := firstStep ⟨s', dev', set'⟩ went step1
    obtain rfl := transportStep_ops_nil_of_not_sent notSent witness
    let out : Point := ⟨⟨s', dev', set'⟩, c', j'⟩
    have txOut : TxDeviceTrace driver now dev0 ops0 dev' := by
      simpa only [List.append_nil] using tx.append (turn_step_tx_trace witness)
    have hClock : s'.stack.last_now = pre.concrete.ifaceState.stack.last_now :=
      (tcp_step_keeps_udp isIp driver tcp udp step1).2.trans clockEq
    cases went with
    | Sent => exact (notSent rfl).elim
    | Full =>
      have hReach' := (turn_transmit_reaches (before := pre) (after := out) reach witness (Or.inr rfl)).1
      exact ⟨out, ops0, rfl, .reached (fun h => by cases h) hReach' txOut, live'⟩
    | Nothing =>
      exact ⟨out, ops0, rfl, .idle reach txOut witness, live'⟩
    | Retry =>
      exact ⟨out, ops0, rfl,
        .retry reach txOut (retryHandoff_of_turnStepJoined (preRetry := pre) (mid := out) witness hClock),
        live'⟩
  | @sentIdle _ _ _ _ _ set1 _ wake step1 idle nz _ =>
    obtain ⟨c1, j1, ops1, witness, live1⟩ := firstStep ⟨s', dev', set1⟩ .Sent step1
    obtain ⟨op, rfl⟩ := transportStep_ops_sent witness
    let mid : Point := ⟨⟨s', dev', set1⟩, c1, j1⟩
    obtain ⟨hReach1, hTx1⟩ := turn_transmit_reaches (before := pre) (after := mid) reach witness (Or.inl rfl)
    let out : Point := ⟨⟨s', dev', { set1 with tcp := { set1.tcp with due_at := wake } }⟩, c1, j1⟩
    exact ⟨out, ops0 ++ [op], rfl, .reached (fun h => by cases h) hReach1 (tx.append hTx1),
      wakeInv mid wake live1 idle nz⟩
  | @sentYieldWake _ _ _ _ _ set1 _ wake step1 idle nz _ _ =>
    obtain ⟨c1, j1, ops1, witness, live1⟩ := firstStep ⟨s', dev', set1⟩ .Sent step1
    obtain ⟨op, rfl⟩ := transportStep_ops_sent witness
    let mid : Point := ⟨⟨s', dev', set1⟩, c1, j1⟩
    obtain ⟨hReach1, hTx1⟩ := turn_transmit_reaches (before := pre) (after := mid) reach witness (Or.inl rfl)
    let out : Point := ⟨⟨s', dev', { set1 with tcp := { set1.tcp with due_at := wake } }⟩, c1, j1⟩
    exact ⟨out, ops0 ++ [op], rfl, .reached (fun h => by cases h) hReach1 (tx.append hTx1),
      wakeInv mid wake live1 idle nz⟩
  | @sentMoreWake _ s1 _ _ dev1 _ _ set1 _ _ _ wake _ step1 idle nz _ _ rest =>
    obtain ⟨c1, j1, ops1, witness, live1⟩ := firstStep ⟨s1, dev1, set1⟩ .Sent step1
    obtain ⟨op, rfl⟩ := transportStep_ops_sent witness
    let mid : Point := ⟨⟨s1, dev1, set1⟩, c1, j1⟩
    obtain ⟨hReach1, hTx1⟩ := turn_transmit_reaches (before := pre) (after := mid) reach witness (Or.inl rfl)
    let midW : Point := ⟨⟨s1, dev1, { set1 with tcp := { set1.tcp with due_at := wake } }⟩, c1, j1⟩
    exact tcp_turn_run_history_from_exact (before := midW) (after := ⟨s', dev', set'⟩)
      hReach1 (tx.append hTx1) nextStep wakeInv (wakeInv mid wake live1 idle nz) rest
  | sentYield step1 _ _ =>
    obtain ⟨c1, j1, ops1, witness, live1⟩ := firstStep ⟨s', dev', set'⟩ .Sent step1
    obtain ⟨op, rfl⟩ := transportStep_ops_sent witness
    let mid : Point := ⟨⟨s', dev', set'⟩, c1, j1⟩
    obtain ⟨hReach1, hTx1⟩ := turn_transmit_reaches (before := pre) (after := mid) reach witness (Or.inl rfl)
    exact ⟨mid, ops0 ++ [op], rfl, .reached (fun h => by cases h) hReach1 (tx.append hTx1), live1⟩
  | @sentMore _ s1 _ _ dev1 _ _ set1 _ _ _ _ step1 _ _ rest =>
    obtain ⟨c1, j1, ops1, witness, live1⟩ := firstStep ⟨s1, dev1, set1⟩ .Sent step1
    obtain ⟨op, rfl⟩ := transportStep_ops_sent witness
    let mid : Point := ⟨⟨s1, dev1, set1⟩, c1, j1⟩
    obtain ⟨hReach1, hTx1⟩ := turn_transmit_reaches (before := pre) (after := mid) reach witness (Or.inl rfl)
    exact tcp_turn_run_history_from_exact (before := mid) (after := ⟨s', dev', set'⟩)
      hReach1 (tx.append hTx1) nextStep wakeInv live1 rest

/-- Specialization of `tcp_turn_run_history_from_first` for an
`EgressCursor.afterLowerIdle` cursor. -/
theorem tcp_turn_run_history_from_after_idle
    {isIp udpMay sent finalSent : Bool}
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {inv : Point → Prop} {dev0 : D} {ops0 : List (FrameOp D)}
    {pre post : Point} {after : State} {went : iface.Went}
    (reach : PollReach tcp udp api initial pre.joined)
    (tx : TxDeviceTrace driver now dev0 ops0 post.concrete.dev)
    (lower : LowerCall driver now Tcp Udp pre .Nothing none post)
    (socketsEq : post.concrete.sockets = pre.concrete.sockets)
    (ifaceEq : post.concrete.ifaceState =
      { pre.concrete.ifaceState with stack := post.concrete.ifaceState.stack })
    (livePre : inv pre) (livePost : inv post)
    (firstAfterIdle : LiveTcpFirstAfterIdle isIp driver now tcp udp inv)
    (nextStep : LiveTcpStepByRows isIp driver now tcp udp inv)
    (wakeInv : LiveTcpWakeInv tcp inv)
    (run : TcpTurnRun isIp driver tcp udp now udpMay post.concrete.ifaceState post.concrete.dev
      post.concrete.sockets sent after.ifaceState after.dev after.sockets finalSent went) :
    ∃ out ops,
      out.concrete = after ∧
      TransportLegHistory driver now tcp udp api initial dev0 went ops out ∧
      inv out := by
  have hDevEq : post.concrete.dev = pre.concrete.dev := by
    cases lower with | idle _ _ _ _ hDev => exact hDev
  exact tcp_turn_run_history_from_first reach (hDevEq ▸ tx) lower.idle_keeps_last_now
    (fun out w hStep => firstAfterIdle pre post out w lower socketsEq ifaceEq livePre livePost hStep)
    nextStep wakeInv run

end LoopLift

section TurnOutcome

/-- Outcome of a full `InterfaceOf.tcp_turn` (including `TcpSockets.egress_done`
writeback): either already a complete `TurnHistoryOutcome` (`.Sent`, `.Full`,
`.Retry`, `sentIdle` `.Nothing`, or `nothingJoined` `.Nothing`), or a terminal
`.nothingHalf` step ready for peer fallback or quiet-pair completion. -/
inductive TcpTurnOutcome
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A) (initial : Layers)
    (inv : Point → Prop) (dev0 : D) :
    iface.Went → State → Prop
  | outcome {went : iface.Went} {after : State}
      (res : TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after) :
      TcpTurnOutcome driver now tcp udp api initial inv dev0 went after
  | halfIdle {pre raw out : Point} {ops : List (FrameOp D)} {active : Bool}
      {done : sockets.tcp.TcpSockets TM TE B G C O}
      (reach : PollReach tcp udp api initial pre.joined)
      (tx : TxDeviceTrace driver now dev0 ops out.concrete.dev)
      (step : TurnStepJoinedByRows driver tcp udp now pre.concrete.ifaceState pre.concrete.dev
        pre.concrete.sockets pre.control pre.joined .Nothing []
        raw.concrete.ifaceState raw.concrete.dev raw.concrete.sockets raw.control raw.joined)
      (swept : sockets.tcp.TcpSockets.egress_done tcp raw.concrete.sockets.tcp active = ok done)
      (outEq : out = { raw with concrete := { raw.concrete with sockets := { raw.concrete.sockets with
        tcp := done } } })
      (liveRaw : inv raw) (liveOut : inv out) :
      TcpTurnOutcome driver now tcp udp api initial inv dev0 .Nothing out.concrete

private theorem tcpTurnOutcome_of_legHistory
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {inv : Point → Prop} {dev0 : D} {ops : List (FrameOp D)}
    {raw : Point} {after : State} {went : iface.Went} {active : Bool}
    {done : sockets.tcp.TcpSockets TM TE B G C O}
    (hist : TransportLegHistory driver now tcp udp api initial dev0 went ops raw)
    (liveRaw : inv raw)
    (doneInv : LiveTcpDoneInv tcp inv)
    (swept : sockets.tcp.TcpSockets.egress_done tcp raw.concrete.sockets.tcp active = ok done)
    (afterEq : after = { raw.concrete with sockets := { raw.concrete.sockets with tcp := done } }) :
    TcpTurnOutcome driver now tcp udp api initial inv dev0 went after := by
  subst afterEq
  let out : Point :=
    { raw with concrete := { raw.concrete with sockets := { raw.concrete.sockets with tcp := done } } }
  have liveOut : inv out := doneInv raw active done liveRaw swept
  cases hist with
  | reached notRetry hReach hTx =>
    exact .outcome (.settled (pt := out) notRetry hReach hTx liveOut)
  | retry hReach hTx hHandoff =>
    exact .outcome (.retry (mid := out) hReach hTx (retryHandoff_with_sockets _ hHandoff) liveOut)
  | @idle pre _ _ hReach hTx step =>
    rcases pre with ⟨⟨sP, devP, setP⟩, cP, jP⟩
    rcases raw with ⟨⟨sR, devR, setR⟩, cR, jR⟩
    dsimp only at hReach hTx step liveRaw swept out liveOut ⊢
    cases step with
    | nothingJoined _ hPrep _ _ =>
      exact .outcome (.settled (pt := out) (fun h => by cases h) (Reach.prepare hReach hPrep) hTx liveOut)
    | nothingHalf hPre hHalf hPost =>
      exact .halfIdle (pre := ⟨⟨sP, devP, setP⟩, cP, jP⟩) (raw := ⟨⟨sP, devP, setR⟩, cP, jR⟩)
        (out := out) hReach hTx (.nothingHalf hPre hHalf hPost) swept rfl liveRaw liveOut

/-- Full `InterfaceOf.tcp_turn` lift from a matched first step (covering
`afterLowerIdle` and/or UDP-fallback `TcpFallbackPrep` uniformly). -/
theorem tcp_turn_live_outcome_from_first_step
    {isIp udpMay changed marked : Bool}
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {inv : Point → Prop} {dev0 : D} {ops0 : List (FrameOp D)}
    {pre : Point} {nativeStart after : State} {went : iface.Went}
    (reach : PollReach tcp udp api initial pre.joined)
    (tx : TxDeviceTrace driver now dev0 ops0 nativeStart.dev)
    (devEq : nativeStart.dev = pre.concrete.dev)
    (clockEq : nativeStart.ifaceState.stack.last_now = pre.concrete.ifaceState.stack.last_now)
    (firstStep : ∀ (out : State) (w : iface.Went),
      iface.egress.InterfaceOf.tcp_step isIp driver tcp udp nativeStart.ifaceState now
        nativeStart.dev nativeStart.sockets = ok (w, out.toTuple) →
      ∃ control joined ops,
        TurnStepJoinedByRows driver tcp udp now pre.concrete.ifaceState pre.concrete.dev
          pre.concrete.sockets pre.control pre.joined w ops
          out.ifaceState out.dev out.sockets control joined ∧
        inv ⟨out, control, joined⟩)
    (nextStep : LiveTcpStepByRows isIp driver now tcp udp inv)
    (wakeInv : LiveTcpWakeInv tcp inv)
    (doneInv : LiveTcpDoneInv tcp inv)
    (returned : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets udpMay changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    TcpTurnOutcome driver now tcp udp api initial inv dev0 went after := by
  obtain ⟨setMid, finalSent, tcpDone, run, swept, hSetOut, _⟩ := tcp_turn_to_run returned
  obtain ⟨raw, ops, hRawEq, hist, liveRaw⟩ :=
    tcp_turn_run_history_from_first (after := ⟨after.ifaceState, after.dev, setMid⟩)
      reach (devEq ▸ tx) clockEq firstStep nextStep wakeInv run
  have hSwept : sockets.tcp.TcpSockets.egress_done tcp raw.concrete.sockets.tcp
      (finalSent || wentActive went) = ok tcpDone := by
    rw [hRawEq]; exact swept
  have hAfterEq : after = { raw.concrete with sockets := { raw.concrete.sockets with tcp := tcpDone } } := by
    rcases after with ⟨sA, devA, setA⟩
    dsimp only at hSetOut hRawEq ⊢
    rw [hRawEq]
    exact congrArg (EgressState.mk sA devA) hSetOut
  exact tcpTurnOutcome_of_legHistory hist liveRaw doneInv hSwept hAfterEq

/-- Full `InterfaceOf.tcp_turn` lift from ANY `EgressCursor` (`exact` or
`afterLowerIdle`), preserving exact socket writebacks, `RelatedByRows`,
`PollReach`, ordered `TxDeviceTrace`, and shared-prepare `RetryHandoff`. -/
theorem tcp_turn_live_outcome
    {isIp udpMay changed marked : Bool}
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {inv : Point → Prop} {dev0 : D} {ready after : State} {went : iface.Went}
    (cursor : EgressCursor driver now tcp udp api initial inv dev0 ready)
    (stepByRows : LiveTcpStepByRows isIp driver now tcp udp inv)
    (firstAfterIdle : LiveTcpFirstAfterIdle isIp driver now tcp udp inv)
    (wakeInv : LiveTcpWakeInv tcp inv)
    (doneInv : LiveTcpDoneInv tcp inv)
    (returned : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets udpMay changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    TcpTurnOutcome driver now tcp udp api initial inv dev0 went after := by
  cases cursor with
  | exact reach tx livePt =>
    exact tcp_turn_live_outcome_from_first_step reach tx rfl rfl
      (fun out w hStep => stepByRows _ out w livePt hStep)
      stepByRows wakeInv doneInv returned
  | @afterLowerIdle pre post _ reach tx lower socketsEq ifaceEq livePre livePost =>
    have hDevEq : post.concrete.dev = pre.concrete.dev := by
      cases lower with | idle _ _ _ _ hDev => exact hDev
    exact tcp_turn_live_outcome_from_first_step reach tx hDevEq lower.idle_keeps_last_now
      (fun out w hStep => firstAfterIdle pre post out w lower socketsEq ifaceEq livePre livePost hStep)
      stepByRows wakeInv doneInv returned

/-- Whenever `tcp_turn` returns an active outcome (`Sent`, `Full`, or `Retry`),
`TcpTurnOutcome` collapses unconditionally to `TurnHistoryOutcome`. -/
theorem turnHistoryOutcome_of_tcp_turn_active
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {inv : Point → Prop} {dev0 : D} {after : State} {went : iface.Went}
    (outcome : TcpTurnOutcome driver now tcp udp api initial inv dev0 went after)
    (active : went ≠ .Nothing) :
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after := by
  cases outcome with
  | outcome res => exact res
  | halfIdle => exact (active rfl).elim

/-- Close any `TcpTurnOutcome` (including `.Nothing`) into `TurnHistoryOutcome`
given a handler for the `.nothingHalf` terminal case. -/
theorem turnHistoryOutcome_of_tcp_turn
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {inv : Point → Prop} {dev0 : D} {after : State} {went : iface.Went}
    (outcome : TcpTurnOutcome driver now tcp udp api initial inv dev0 went after)
    (closeHalfIdle :
      ∀ {pre raw out : Point} {ops : List (FrameOp D)} {active : Bool}
        {done : sockets.tcp.TcpSockets TM TE B G C O},
        PollReach tcp udp api initial pre.joined →
        TxDeviceTrace driver now dev0 ops out.concrete.dev →
        TurnStepJoinedByRows driver tcp udp now pre.concrete.ifaceState pre.concrete.dev
          pre.concrete.sockets pre.control pre.joined .Nothing []
          raw.concrete.ifaceState raw.concrete.dev raw.concrete.sockets raw.control raw.joined →
        sockets.tcp.TcpSockets.egress_done tcp raw.concrete.sockets.tcp active = ok done →
        out = { raw with concrete := { raw.concrete with sockets := { raw.concrete.sockets with
          tcp := done } } } →
        inv raw → inv out →
        TurnHistoryOutcome driver now tcp udp api initial inv dev0 .Nothing out.concrete) :
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after := by
  cases outcome with
  | outcome res => exact res
  | halfIdle reach tx step swept outEq liveRaw liveOut =>
    exact closeHalfIdle reach tx step swept outEq liveRaw liveOut

/-- Close a `TcpTurnOutcome` into `TurnHistoryOutcome.settled` when `.nothingHalf`
is paired with idle lower and peer prepares via `egress_complete_idle_pair`. -/
theorem turnHistoryOutcome_of_tcp_turn_quiet_pair
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {inv : Point → Prop} {dev0 : D} {after : State} {went : iface.Went}
    (rowsLaw : RowsLawful rowOps)
    (outcome : TcpTurnOutcome driver now tcp udp api initial inv dev0 went after)
    (quietPair :
      ∀ {pre raw : Point},
        inv raw →
        raw.concrete.ifaceState = pre.concrete.ifaceState →
        (((tcpLayer Tcp).prepare pre.concrete.sockets.tcp.host pre.concrete.ifaceState.stack.last_now =
            ok (none, raw.concrete.sockets.tcp.host) ∧
          raw.concrete.sockets.udp.udp = pre.concrete.sockets.udp.udp) ∨
         ((udpLayer Udp).prepare pre.concrete.sockets.udp.udp pre.concrete.ifaceState.stack.last_now =
            ok (none, raw.concrete.sockets.udp.udp) ∧
          raw.concrete.sockets.tcp.host = pre.concrete.sockets.tcp.host)) →
        ∃ networkPending',
          chainPrepare R MB pre.joined.lower pre.concrete.ifaceState.stack.last_now =
            ok (none, ⟨raw.concrete.ifaceState.stack.link, raw.concrete.ifaceState.stack.ip,
              networkPending'⟩) ∧
          (tcpLayer Tcp).prepare pre.concrete.sockets.tcp.host pre.concrete.ifaceState.stack.last_now =
            ok (none, raw.concrete.sockets.tcp.host) ∧
          (udpLayer Udp).prepare pre.concrete.sockets.udp.udp pre.concrete.ifaceState.stack.last_now =
            ok (none, raw.concrete.sockets.udp.udp) ∧
          ∀ joined,
            RelatedByRows rowOps raw.concrete.ifaceState raw.concrete.sockets
              { pre.control with networkPending := networkPending', transportPending := .Nothing }
              joined →
            inv ⟨raw.concrete,
              { pre.control with networkPending := networkPending', transportPending := .Nothing },
              joined⟩)
    (doneInv : LiveTcpDoneInv tcp inv) :
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after := by
  refine turnHistoryOutcome_of_tcp_turn outcome ?_
  intro pre raw out ops active done reach tx step swept outEq liveRaw _
  rcases pre with ⟨⟨sP, devP, setP⟩, cP, jP⟩
  rcases raw with ⟨⟨sR, devR, setR⟩, cR, jR⟩
  dsimp only at reach tx step swept outEq liveRaw ⊢
  cases step with
  | nothingJoined _ hPrep _ _ =>
    subst outEq
    exact .settled (pt := { concrete := ⟨sR, devP, { setR with tcp := done }⟩, control := cR, joined := jR })
      (fun h => by cases h) (Reach.prepare reach hPrep) tx
      (doneInv ⟨⟨sR, devP, setR⟩, cR, jR⟩ active done liveRaw swept)
  | nothingHalf hPre hHalf _ =>
    let prePt : Point := ⟨⟨sP, devP, setP⟩, cP, jP⟩
    let rawPt : Point := ⟨⟨sP, devP, setR⟩, cP, jR⟩
    obtain ⟨netPend', hLowerIdle, hTcpIdle, hUdpIdle, hInvJoined⟩ :=
      quietPair (pre := prePt) (raw := rawPt) liveRaw rfl hHalf
    let rawP : Point :=
      { rawPt with control := { cP with networkPending := netPend', transportPending := .Nothing } }
    obtain ⟨joined', hPrep, hRel'⟩ :=
      egress_complete_idle_pair (before := prePt) (after := rawP)
        rowsLaw hPre hLowerIdle rfl hTcpIdle hUdpIdle
    let rawJ : Point :=
      ⟨rawPt.concrete, { cP with networkPending := netPend', transportPending := .Nothing }, joined'⟩
    let outJ : Point :=
      { rawJ with concrete := { rawJ.concrete with sockets := { rawJ.concrete.sockets with tcp := done } } }
    have hOutConcrete : outJ.concrete = out.concrete := by rw [outEq]
    have hTxJ : TxDeviceTrace driver now dev0 ops outJ.concrete.dev := by
      simpa only [hOutConcrete] using tx
    have hLiveJ : inv outJ := doneInv rawJ active done (hInvJoined joined' hRel') swept
    rw [← hOutConcrete]
    exact .settled (pt := outJ) (fun h => by cases h) (Reach.prepare reach hPrep) hTxJ hLiveJ

end TurnOutcome

#print axioms retryHandoff_with_sockets
#print axioms tcp_due_at_keeps_relatedByRows
#print axioms egress_done_keeps_relatedByRows_point
#print axioms liveTcpStepByRows_of_exact
#print axioms tcp_turn_run_lift_by_rows
#print axioms tcp_turn_run_history_from_exact
#print axioms tcp_turn_run_history_from_first
#print axioms tcp_turn_run_history_from_after_idle
#print axioms tcp_turn_live_outcome_from_first_step
#print axioms tcp_turn_live_outcome
#print axioms turnHistoryOutcome_of_tcp_turn_active
#print axioms turnHistoryOutcome_of_tcp_turn
#print axioms turnHistoryOutcome_of_tcp_turn_quiet_pair

end StackGlue.Poll
