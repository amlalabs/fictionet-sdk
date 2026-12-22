import StackProofs.Top.Glue.PollTransportRows
import StackProofs.Top.Glue.PollTurnLive

/-! The two scheduler turns keep their native state and replay the
ordered transport calls with the actual joined TCP table. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

open Machines.Storage (RowsAgree)

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "rowOps" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Substitute the joined table while retaining the native state at the point. -/
def EgressPoint.withRows (point : Point) (rows : C) : Point :=
  { point with joined := withTcpRows point.joined rows }

private def RelatedPoint (tcp : sockets.TcpMemory TM TE B G C O) (point : Point) : Prop :=
  RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
    point.concrete.ifaceState point.concrete.sockets point.control point.joined

private def IfRowsEligible (tcp : sockets.TcpMemory TM TE B G C O) (eligible : Bool)
    (leg : Point → iface.Went → List (FrameOp D) → Point → Prop)
    (before : Point) (went : iface.Went) (ops : List (FrameOp D)) (after : Point) : Prop :=
  if eligible then leg before went ops after
  else went = .Nothing ∧ ops = [] ∧ after = before ∧ RelatedPoint tcp before

private def TcpLegRows
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpMay : Bool) (before : Point) (went : iface.Went)
    (ops : List (FrameOp D)) (after : Point) : Prop :=
  ∃ raw sent done,
    TcpTurnTraceByRows isIp driver tcp udp now udpMay before.concrete.ifaceState
      before.concrete.dev before.concrete.sockets before.control before.joined false
      after.concrete.ifaceState after.concrete.dev raw after.control after.joined sent went ops ∧
    sockets.tcp.TcpSockets.egress_done tcp raw.tcp (sent || wentActive went) = ok done ∧
    after.concrete.sockets = { raw with tcp := done }

private def UdpLegRows
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp tcpDue : Bool) (before : Point) (went : iface.Went)
    (ops : List (FrameOp D)) (after : Point) : Prop :=
  ∃ sent, UdpTurnTraceByRows isIp driver tcp udp now tcpDue before.concrete.ifaceState
    before.concrete.dev before.concrete.sockets before.control before.joined false
    after.concrete.ifaceState after.concrete.dev after.concrete.sockets after.control after.joined
    sent went ops

private theorem replay_if_eligible {eligible : Bool}
    {leg legRows : Point → iface.Went → List (FrameOp D) → Point → Prop}
    (replay : ∀ {before after went frames other}, leg before went frames after →
      RowsAgree rowOps before.joined.upper.first.rows other →
      ∃ written, legRows (before.withRows other) went frames (after.withRows written) ∧
        RowsAgree rowOps after.joined.upper.first.rows written)
    {before after : Point} {went : iface.Went} {frames : List (FrameOp D)} {other : C}
    (trace : IfEligible eligible leg before went frames after)
    (same : RowsAgree rowOps before.joined.upper.first.rows other) :
    ∃ written, IfRowsEligible tcp eligible legRows (before.withRows other) went frames (after.withRows written) ∧
      RowsAgree rowOps after.joined.upper.first.rows written := by
  cases eligible with
  | false =>
    obtain ⟨rfl, rfl, rfl, related⟩ := trace
    exact ⟨other, ⟨rfl, rfl, rfl, related.byRows.writeTcpRows same⟩, same⟩
  | true => exact replay trace same

private theorem tcp_leg_replay (law : Machines.Storage.RowsLawful rowOps)
    {isIp eligible udpMay : Bool} {before after : Point} {went : iface.Went}
    {frames : List (FrameOp D)} {other : C}
    (trace : IfEligible eligible (TcpLeg driver now tcp udp isIp udpMay) before went frames after)
    (same : RowsAgree rowOps before.joined.upper.first.rows other) :
    ∃ written, IfRowsEligible tcp eligible (TcpLegRows driver now tcp udp isIp udpMay)
      (before.withRows other) went frames (after.withRows written) ∧
      RowsAgree rowOps after.joined.upper.first.rows written := by
  refine replay_if_eligible ?_ trace same
  intro before after went frames other leg shares
  obtain ⟨raw, sent, done, trace, egress, sockets⟩ := leg
  obtain ⟨written, replayed, agrees⟩ := trace.replayRows law shares
  exact ⟨written, ⟨raw, sent, done, replayed, egress, sockets⟩, agrees⟩

private theorem udp_leg_replay (law : Machines.Storage.RowsLawful rowOps)
    {isIp eligible tcpDue : Bool} {before after : Point} {went : iface.Went}
    {frames : List (FrameOp D)} {other : C}
    (trace : IfEligible eligible (UdpLeg driver now tcp udp isIp tcpDue) before went frames after)
    (same : RowsAgree rowOps before.joined.upper.first.rows other) :
    ∃ written, IfRowsEligible tcp eligible (UdpLegRows driver now tcp udp isIp tcpDue)
      (before.withRows other) went frames (after.withRows written) ∧
      RowsAgree rowOps after.joined.upper.first.rows written := by
  refine replay_if_eligible ?_ trace same
  intro before after went frames other leg shares
  obtain ⟨sent, trace⟩ := leg
  obtain ⟨written, replayed, agrees⟩ := trace.replayRows law shares
  exact ⟨written, ⟨sent, replayed⟩, agrees⟩

private theorem replay_continued
    {primary fallback primaryRows fallbackRows : Point → iface.Went → List (FrameOp D) → Point → Prop}
    (first : ∀ {before after went frames other}, primary before went frames after →
      RowsAgree rowOps before.joined.upper.first.rows other →
      ∃ written, primaryRows (before.withRows other) went frames (after.withRows written) ∧
        RowsAgree rowOps after.joined.upper.first.rows written)
    (second : ∀ {before after went frames other}, fallback before went frames after →
      RowsAgree rowOps before.joined.upper.first.rows other →
      ∃ written, fallbackRows (before.withRows other) went frames (after.withRows written) ∧
        RowsAgree rowOps after.joined.upper.first.rows written)
    {before after : Point} {went : iface.Went} {frames : List (FrameOp D)} {other : C}
    (trace : ContinueTurn primary fallback before went frames after)
    (same : RowsAgree rowOps before.joined.upper.first.rows other) :
    ∃ written, ContinueTurn primaryRows fallbackRows (before.withRows other) went frames
      (after.withRows written) ∧ RowsAgree rowOps after.joined.upper.first.rows written := by
  cases trace with
  | stop step active =>
    obtain ⟨written, lifted, ready⟩ := first step same
    exact ⟨written, .stop lifted active, ready⟩
  | next prefixStep suffixStep =>
    obtain ⟨_, prefixLifted, ready⟩ := first prefixStep same
    obtain ⟨written, suffixLifted, final⟩ := second suffixStep ready
    exact ⟨written, .next prefixLifted suffixLifted, final⟩

/-- Both choices of first transport retain the actual joined TCP table
through a fallback, with the same ordered frames and socket set. -/
def TurnOrderByRows
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp tcpDue udpMay : Bool) (start : Point)
    (went : iface.Went) (ops : List (FrameOp D)) (after : Point) : Prop :=
  match start.concrete.ifaceState.stack.turn with
  | .First =>
    ContinueTurn (IfRowsEligible tcp tcpDue (TcpLegRows driver now tcp udp isIp udpMay))
      (IfRowsEligible tcp udpMay (UdpLegRows driver now tcp udp isIp false)) start went ops after
  | .Second =>
    ContinueTurn (IfRowsEligible tcp udpMay (UdpLegRows driver now tcp udp isIp tcpDue))
      (IfRowsEligible tcp tcpDue (TcpLegRows driver now tcp udp isIp false)) start went ops after

theorem TurnOrder.replayRows (law : Machines.Storage.RowsLawful rowOps)
    {isIp tcpDue udpMay : Bool} {before after : Point} {went : iface.Went}
    {frames : List (FrameOp D)} {other : C}
    (trace : TurnOrder driver now tcp udp isIp tcpDue udpMay before went frames after)
    (same : RowsAgree rowOps before.joined.upper.first.rows other) :
    ∃ written, TurnOrderByRows driver now tcp udp isIp tcpDue udpMay (before.withRows other)
      went frames (after.withRows written) ∧ RowsAgree rowOps after.joined.upper.first.rows written := by
  unfold TurnOrder at trace
  unfold TurnOrderByRows
  cases turn : before.concrete.ifaceState.stack.turn with
  | First =>
    rw [turn] at trace
    simp only [EgressPoint.withRows, turn]
    exact replay_continued (tcp_leg_replay law) (udp_leg_replay law) trace same
  | Second =>
    rw [turn] at trace
    simp only [EgressPoint.withRows, turn]
    exact replay_continued (udp_leg_replay law) (tcp_leg_replay law) trace same

/-- Lift a native scheduled turn by using the matched native projection
to recover the calls, and replay those calls on the original joined table. -/
theorem turn_to_live_order_by_rows
    {isIp : Bool} (law : Machines.Storage.RowsLawful rowOps) (inv : Point → Prop)
    (tcpStep : LiveTurnStep driver now tcp udp inv
      (fun state => iface.egress.InterfaceOf.tcp_step isIp driver tcp udp
        state.ifaceState now state.dev state.sockets))
    (udpStep : LiveTurnStep driver now tcp udp inv
      (fun state => iface.egress.InterfaceOf.udp_step isIp driver tcp udp
        state.ifaceState now state.dev state.sockets))
    (wake : ∀ point tick, inv point →
      fictionet_layer_tcp.Tcp.single_row_idle_wake tcp.fictionet_layer_tcpmemoryMemoryInst
        point.concrete.sockets.tcp.host = ok tick → tick ≠ 0#u64 →
      inv { point with concrete := { point.concrete with sockets := { point.concrete.sockets with
        tcp := { point.concrete.sockets.tcp with due_at := tick } } } })
    (done : ∀ point changed after, inv point →
      sockets.tcp.TcpSockets.egress_done tcp point.concrete.sockets.tcp changed = ok after →
      inv { point with concrete := { point.concrete with
        sockets := { point.concrete.sockets with tcp := after } } })
    {before : Point} {after : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {due waits changed marked : Bool} {went : iface.Went}
    (related : RelatedPoint tcp before)
    (live : inv { before with joined := joinedView before.concrete.ifaceState before.concrete.sockets before.control })
    (returned : iface.egress.InterfaceOf.turn isIp driver tcp udp before.concrete.ifaceState now
      before.concrete.dev before.concrete.sockets (due, waits) changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    ∃ control joined ops,
      let out : Point := ⟨after, control, joined⟩
      TurnOrderByRows driver now tcp udp isIp due waits before went ops out ∧
      RelatedPoint tcp out ∧
      inv { out with joined := joinedView out.concrete.ifaceState out.concrete.sockets out.control } ∧
      TxDeviceTrace driver now before.concrete.dev ops after.dev := by
  let view : Point := { before with
    joined := joinedView before.concrete.ifaceState before.concrete.sockets before.control }
  have exactView : view.related := rfl
  obtain ⟨control, joined, ops, order, relatedOut, liveOut, observed⟩ :=
    turn_to_live_order inv tcpStep udpStep wake done (before := view) exactView live returned
  have shares : RowsAgree rowOps view.joined.upper.first.rows before.joined.upper.first.rows := related.1
  obtain ⟨written, lifted, sameOut⟩ := order.replayRows law shares
  have initial : view.withRows before.joined.upper.first.rows = before := by
    cases before
    simp only [view, EgressPoint.withRows]
    rw [← related.2]
  rw [initial] at lifted
  have finalRelated := RelatedByRows.writeTcpRows (Related.byRows relatedOut) sameOut
  have finalLive : inv ⟨after, control, joinedView after.ifaceState after.sockets control⟩ := by
    change inv (⟨after, control, joined⟩ : Point) at liveOut
    rw [← relatedOut]
    exact liveOut
  exact ⟨control, withTcpRows joined written, ops, lifted, finalRelated, finalLive, observed⟩

#print axioms turn_to_live_order_by_rows

#print axioms TurnOrder.replayRows

end StackGlue.Poll
