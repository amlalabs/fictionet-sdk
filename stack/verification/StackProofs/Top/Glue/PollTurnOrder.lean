import StackProofs.Top.Glue.PollLowerRun
import StackProofs.Top.Glue.PollTurnDispatch
import StackProofs.Top.Glue.PollTurnTrace

/-! Compose the two transport traces in the order chosen by the concrete turn. -/
open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp : Bool}

local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr

def EgressPoint.related (p : Point) : Prop :=
  Related p.concrete.ifaceState p.concrete.sockets p.control p.joined

/-- A skipped leg preserves the entire point, including the device and control. -/
def IfEligible (eligible : Bool)
    (leg : Point → iface.Went → List (FrameOp D) → Point → Prop)
    (before : Point) (went : iface.Went) (ops : List (FrameOp D)) (after : Point) : Prop :=
  if eligible then leg before went ops after
  else went = .Nothing ∧ ops = [] ∧ after = before ∧ before.related

def TcpLeg
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpMay : Bool) (before : Point) (went : iface.Went)
    (ops : List (FrameOp D)) (after : Point) : Prop :=
  ∃ raw sent done,
    TcpTurnTrace isIp driver tcp udp now udpMay before.concrete.ifaceState
      before.concrete.dev before.concrete.sockets before.control before.joined false
      after.concrete.ifaceState after.concrete.dev raw after.control after.joined sent went ops ∧
    sockets.tcp.TcpSockets.egress_done tcp raw.tcp (sent || wentActive went) = ok done ∧
    after.concrete.sockets = { raw with tcp := done }

def UdpLeg
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp tcpDue : Bool) (before : Point) (went : iface.Went)
    (ops : List (FrameOp D)) (after : Point) : Prop :=
  ∃ sent, UdpTurnTrace isIp driver tcp udp now tcpDue before.concrete.ifaceState
    before.concrete.dev before.concrete.sockets before.control before.joined false
    after.concrete.ifaceState after.concrete.dev after.concrete.sockets after.control after.joined
    sent went ops

/-- A fallback starts at the first leg's complete output, even when it returned Nothing. -/
inductive ContinueTurn
    (primary fallback : Point → iface.Went → List (FrameOp D) → Point → Prop)
    (start : Point) : iface.Went → List (FrameOp D) → Point → Prop
  | stop {went ops after} (first : primary start went ops after) (active : went ≠ .Nothing) :
      ContinueTurn primary fallback start went ops after
  | next {went ops rest mid after}
      (first : primary start .Nothing ops mid) (second : fallback mid went rest after) :
      ContinueTurn primary fallback start went (ops ++ rest) after

/-- Both scheduling orders retain the observations of each leg. -/
def TurnOrder
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp tcpDue udpMay : Bool) (start : Point)
    (went : iface.Went) (ops : List (FrameOp D)) (after : Point) : Prop :=
  match start.concrete.ifaceState.stack.turn with
  | .First =>
    ContinueTurn (IfEligible tcpDue (TcpLeg driver now tcp udp isIp udpMay))
      (IfEligible udpMay (UdpLeg driver now tcp udp isIp false)) start went ops after
  | .Second =>
    ContinueTurn (IfEligible udpMay (UdpLeg driver now tcp udp isIp tcpDue))
      (IfEligible tcpDue (TcpLeg driver now tcp udp isIp false)) start went ops after

private theorem tcp_leg_of_trace {before after : Point}
    {eligible udpMay changed : Bool} {went : iface.Went} {ops : List (FrameOp D)}
    (trace : IfEligible eligible (TcpLeg driver now tcp udp isIp udpMay) before went ops after) :
    (if eligible then iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp
      before.concrete.ifaceState now before.concrete.dev before.concrete.sockets udpMay changed
      else ok (.Nothing, before.concrete.ifaceState, before.concrete.dev, before.concrete.sockets, changed)) =
      ok (went, after.concrete.ifaceState, after.concrete.dev, after.concrete.sockets,
        changed || !ops.isEmpty) ∧ after.related := by
  cases eligible with
  | false =>
    obtain ⟨rfl, rfl, rfl, related⟩ := trace
    exact ⟨by simp, related⟩
  | true =>
    obtain ⟨raw, sent, done, trace, wrote, sockets⟩ := trace
    have matched := tcp_turn_of_trace (changed := changed) trace wrote
    exact ⟨by simpa only [↓reduceIte, sockets] using matched.1,
      by simpa only [EgressPoint.related, sockets] using matched.2.1⟩

private theorem udp_leg_of_trace {before after : Point}
    {eligible tcpDue changed : Bool} {went : iface.Went} {ops : List (FrameOp D)}
    (trace : IfEligible eligible (UdpLeg driver now tcp udp isIp tcpDue) before went ops after) :
    (if eligible then iface.egress.InterfaceOf.udp_turn isIp driver tcp udp
      before.concrete.ifaceState now before.concrete.dev before.concrete.sockets tcpDue changed
      else ok (.Nothing, before.concrete.ifaceState, before.concrete.dev, before.concrete.sockets, changed)) =
      ok (went, after.concrete.ifaceState, after.concrete.dev, after.concrete.sockets,
        changed || !ops.isEmpty) ∧ after.related := by
  cases eligible with
  | false =>
    obtain ⟨rfl, rfl, rfl, related⟩ := trace
    exact ⟨by simp, related⟩
  | true =>
    obtain ⟨sent, trace⟩ := trace
    have matched := udp_turn_of_trace (changed := changed) trace
    exact ⟨matched.1, matched.2.1⟩

private theorem frames_marked (xs ys : List (FrameOp D)) :
    (!(xs ++ ys).isEmpty) = (!xs.isEmpty || !ys.isEmpty) := by
  cases xs <;> rfl

theorem turn_of_order {start after : Point} {tcpDue udpMay changed : Bool}
    {went : iface.Went} {ops : List (FrameOp D)}
    (trace : TurnOrder driver now tcp udp isIp tcpDue udpMay start went ops after) :
    iface.egress.InterfaceOf.turn isIp driver tcp udp start.concrete.ifaceState now
      start.concrete.dev start.concrete.sockets (tcpDue, udpMay) changed =
      ok (went, after.concrete.ifaceState, after.concrete.dev, after.concrete.sockets,
        changed || !ops.isEmpty) ∧ after.related := by
  unfold TurnOrder at trace
  cases order : start.concrete.ifaceState.stack.turn with
  | First =>
    rw [turn_tcp_first_eq _ _ _ _ _ _ _ _ _ _ _ order]
    simp only [order] at trace
    cases trace with
    | stop first active =>
      obtain ⟨matched, related⟩ := tcp_leg_of_trace (changed := changed) first
      refine ⟨?_, related⟩
      rw [matched, Std.bind_ok, uncurry_apply_pair]
      cases went <;> first | rfl | exact (active rfl).elim
    | @next earlier _ _ _ first second =>
      obtain ⟨matched, _⟩ := tcp_leg_of_trace (changed := changed) first
      rw [matched, Std.bind_ok, uncurry_apply_pair]
      obtain ⟨finished, related⟩ := udp_leg_of_trace (changed := changed || !earlier.isEmpty) second
      refine ⟨?_, related⟩
      dsimp
      rw [frames_marked, ← Bool.or_assoc]
      exact finished
  | Second =>
    rw [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ order]
    simp only [order] at trace
    cases trace with
    | stop first active =>
      obtain ⟨matched, related⟩ := udp_leg_of_trace (changed := changed) first
      refine ⟨?_, related⟩
      rw [matched, Std.bind_ok, uncurry_apply_pair]
      cases went <;> first | rfl | exact (active rfl).elim
    | @next earlier _ _ _ first second =>
      obtain ⟨matched, _⟩ := udp_leg_of_trace (changed := changed) first
      rw [matched, Std.bind_ok, uncurry_apply_pair]
      obtain ⟨finished, related⟩ := tcp_leg_of_trace (changed := changed || !earlier.isEmpty) second
      refine ⟨?_, related⟩
      dsimp
      rw [frames_marked, ← Bool.or_assoc]
      exact finished

#print axioms turn_of_order

end StackGlue.Poll
