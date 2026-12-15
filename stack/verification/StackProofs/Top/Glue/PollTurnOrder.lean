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

local notation "Answer" => iface.Went ×
  iface.InterfaceOf R MB × D × sockets.SocketSet TM UM TE B G C O UE U P Rows Addr × Bool

def nativeTcpLeg (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp eligible udpMay : Bool) (start : Point) (changed : Bool) : Result Answer :=
  if eligible then
    iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp start.concrete.ifaceState now
      start.concrete.dev start.concrete.sockets udpMay changed
  else ok (.Nothing, start.concrete.ifaceState, start.concrete.dev, start.concrete.sockets, changed)

def nativeUdpLeg (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp eligible tcpDue : Bool) (start : Point) (changed : Bool) : Result Answer :=
  if eligible then
    iface.egress.InterfaceOf.udp_turn isIp driver tcp udp start.concrete.ifaceState now
      start.concrete.dev start.concrete.sockets tcpDue changed
  else ok (.Nothing, start.concrete.ifaceState, start.concrete.dev, start.concrete.sockets, changed)

private theorem tcp_leg_of_trace {before after : Point}
    {eligible udpMay changed : Bool} {went : iface.Went} {ops : List (FrameOp D)}
    (trace : IfEligible eligible (TcpLeg driver now tcp udp isIp udpMay) before went ops after) :
    nativeTcpLeg driver now tcp udp isIp eligible udpMay before changed =
      ok (went, after.concrete.ifaceState, after.concrete.dev, after.concrete.sockets,
        changed || !ops.isEmpty) ∧ after.related := by
  cases eligible with
  | false =>
    obtain ⟨rfl, rfl, rfl, related⟩ := trace
    exact ⟨by simp [nativeTcpLeg], related⟩
  | true =>
    obtain ⟨raw, sent, done, trace, wrote, sockets⟩ := trace
    have matched := tcp_turn_of_trace (changed := changed) trace wrote
    exact ⟨by simpa only [nativeTcpLeg, ↓reduceIte, sockets] using matched.1,
      by simpa only [EgressPoint.related, sockets] using matched.2.1⟩

private theorem udp_leg_of_trace {before after : Point}
    {eligible tcpDue changed : Bool} {went : iface.Went} {ops : List (FrameOp D)}
    (trace : IfEligible eligible (UdpLeg driver now tcp udp isIp tcpDue) before went ops after) :
    nativeUdpLeg driver now tcp udp isIp eligible tcpDue before changed =
      ok (went, after.concrete.ifaceState, after.concrete.dev, after.concrete.sockets,
        changed || !ops.isEmpty) ∧ after.related := by
  cases eligible with
  | false =>
    obtain ⟨rfl, rfl, rfl, related⟩ := trace
    exact ⟨by simp [nativeUdpLeg], related⟩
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
      unfold nativeTcpLeg at matched
      rw [matched, Std.bind_ok, uncurry_apply_pair]
      cases went <;> first | rfl | exact (active rfl).elim
    | @next earlier _ _ _ first second =>
      obtain ⟨matched, _⟩ := tcp_leg_of_trace (changed := changed) first
      unfold nativeTcpLeg at matched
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
      unfold nativeUdpLeg at matched
      rw [matched, Std.bind_ok, uncurry_apply_pair]
      cases went <;> first | rfl | exact (active rfl).elim
    | @next earlier _ _ _ first second =>
      obtain ⟨matched, _⟩ := udp_leg_of_trace (changed := changed) first
      unfold nativeUdpLeg at matched
      rw [matched, Std.bind_ok, uncurry_apply_pair]
      obtain ⟨finished, related⟩ := tcp_leg_of_trace (changed := changed || !earlier.isEmpty) second
      refine ⟨?_, related⟩
      dsimp
      rw [frames_marked, ← Bool.or_assoc]
      exact finished

/-- A leg can be lifted on any live input, keeping its full concrete result. -/
def LiftsLeg (inv : Point → Prop)
    (native : Point → Bool → Result Answer)
    (joined : Point → iface.Went → List (FrameOp D) → Point → Prop) : Prop :=
  ∀ start before went state dev sockets marked, inv start →
    native start before = ok (went, state, dev, sockets, marked) →
    ∃ control layers ops,
      let out : Point := ⟨⟨state, dev, sockets⟩, control, layers⟩
      joined start went ops out ∧ inv out

private theorem order_of_legs
    {inv : Point → Prop} {primary fallback : Point → Bool → Result Answer}
    {first second : Point → iface.Went → List (FrameOp D) → Point → Prop}
    (liftFirst : LiftsLeg inv primary first)
    (liftSecond : LiftsLeg inv fallback second)
    {start : Point} {changed : Bool} {out : Answer}
    (live : inv start)
    (returned : (do
      let (went, state, dev, sockets, marked) ← primary start changed
      match went with
      | .Nothing => fallback ⟨⟨state, dev, sockets⟩, start.control, start.joined⟩ marked
      | other => ok (other, state, dev, sockets, marked)) = ok out)
    (fallbackConcrete : ∀ concrete c c' j j' marked,
      fallback ⟨concrete, c, j⟩ marked = fallback ⟨concrete, c', j'⟩ marked) :
    ∃ control layers ops,
      let after : Point := ⟨⟨out.2.1, out.2.2.1, out.2.2.2.1⟩, control, layers⟩
      ContinueTurn first second start out.1 ops after ∧ inv after := by
  obtain ⟨⟨went, state, dev, sockets, marked⟩, ran, rest⟩ := Library.bind_ok_inv returned
  obtain ⟨control, layers, ops, matched, preserved⟩ := liftFirst _ _ _ _ _ _ _ live ran
  cases went with
  | Nothing =>
    have runs : fallback ⟨⟨state, dev, sockets⟩, control, layers⟩ marked = ok out :=
      (fallbackConcrete _ _ _ _ _ _).trans rest
    rcases out with ⟨went, state', dev', sockets', marked'⟩
    obtain ⟨control', layers', ops', matched', preserved'⟩ := liftSecond _ _ _ _ _ _ _ preserved runs
    exact ⟨control', layers', ops ++ ops', .next matched matched', preserved'⟩
  | Sent =>
    cases (Library.ok_inj rest)
    exact ⟨control, layers, ops, .stop matched (by intro equal; cases equal), preserved⟩
  | Full =>
    cases (Library.ok_inj rest)
    exact ⟨control, layers, ops, .stop matched (by intro equal; cases equal), preserved⟩
  | Retry =>
    cases (Library.ok_inj rest)
    exact ⟨control, layers, ops, .stop matched (by intro equal; cases equal), preserved⟩

/-- Lift a returned scheduler turn using the live matches for each visited leg.
The fallback uses the joined state established by the first leg. -/
theorem turn_to_order
    (inv : Point → Prop)
    (matchTcp : ∀ eligible udpMay, LiftsLeg inv (nativeTcpLeg driver now tcp udp isIp eligible udpMay)
      (IfEligible eligible (TcpLeg driver now tcp udp isIp udpMay)))
    (matchUdp : ∀ eligible tcpDue, LiftsLeg inv (nativeUdpLeg driver now tcp udp isIp eligible tcpDue)
      (IfEligible eligible (UdpLeg driver now tcp udp isIp tcpDue)))
    {start : Point} {after : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {tcpDue udpMay before marked : Bool} {went : iface.Went} (live : inv start)
    (returned : iface.egress.InterfaceOf.turn isIp driver tcp udp start.concrete.ifaceState now
      start.concrete.dev start.concrete.sockets (tcpDue, udpMay) before =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    ∃ control layers ops,
      let out : Point := ⟨after, control, layers⟩
      TurnOrder driver now tcp udp isIp tcpDue udpMay start went ops out ∧ inv out := by
  cases after
  cases order : start.concrete.ifaceState.stack.turn with
  | First =>
    rw [turn_tcp_first_eq _ _ _ _ _ _ _ _ _ _ _ order] at returned
    obtain ⟨control, layers, ops, matched, kept⟩ :=
      order_of_legs (matchTcp tcpDue udpMay) (matchUdp udpMay false) live returned
        (fun _ _ _ _ _ _ => rfl)
    exact ⟨control, layers, ops, by simpa only [TurnOrder, order] using matched, kept⟩
  | Second =>
    rw [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ order] at returned
    obtain ⟨control, layers, ops, matched, kept⟩ :=
      order_of_legs (matchUdp udpMay tcpDue) (matchTcp tcpDue false) live returned
        (fun _ _ _ _ _ _ => rfl)
    exact ⟨control, layers, ops, by simpa only [TurnOrder, order] using matched, kept⟩

#print axioms turn_to_order

private theorem tcp_leg_sent {before after : Point}
    {eligible otherReady : Bool} {ops : List (FrameOp D)}
    (leg : IfEligible eligible (TcpLeg driver now tcp udp isIp otherReady)
      before .Sent ops after) : ops ≠ [] := by
  cases eligible with
  | false =>
    have impossible : iface.Went.Sent = .Nothing := leg.1
    cases impossible
  | true =>
    obtain ⟨_, _, _, trace, _, _⟩ := leg
    cases trace with
    | stop notSent => exact (notSent rfl).elim
    | _ => simp

private theorem udp_leg_sent {before after : Point}
    {eligible otherReady : Bool} {ops : List (FrameOp D)}
    (leg : IfEligible eligible (UdpLeg driver now tcp udp isIp otherReady)
      before .Sent ops after) : ops ≠ [] := by
  cases eligible with
  | false =>
    have impossible : iface.Went.Sent = .Nothing := leg.1
    cases impossible
  | true =>
    obtain ⟨_, trace⟩ := leg
    cases trace with
    | stop notSent => exact (notSent rfl).elim
    | _ => simp

/-- A turn reporting Sent has a frame observation, even on fallback. -/
theorem turn_order_sent {start after : Point} {tcpDue udpMay : Bool} {ops : List (FrameOp D)}
    (trace : TurnOrder driver now tcp udp isIp tcpDue udpMay start .Sent ops after) :
    ops ≠ [] := by
  unfold TurnOrder at trace
  cases order : start.concrete.ifaceState.stack.turn with
  | First =>
    simp only [order] at trace
    cases trace with
    | stop primary _ => exact tcp_leg_sent primary
    | next _ fallback =>
      intro empty
      exact udp_leg_sent fallback (List.append_eq_nil_iff.mp empty).2
  | Second =>
    simp only [order] at trace
    cases trace with
    | stop primary _ => exact udp_leg_sent primary
    | next _ fallback =>
      intro empty
      exact tcp_leg_sent fallback (List.append_eq_nil_iff.mp empty).2

#print axioms turn_order_sent

#print axioms turn_of_order

end StackGlue.Poll
