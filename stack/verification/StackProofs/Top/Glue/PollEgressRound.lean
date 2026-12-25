import Library
import StackProofs.Effect.Iface.Quiet
import StackProofs.Top.Glue.PollEgressEnd
import StackProofs.Top.Glue.PollEgressState
import FictionetStack.Groups.iface_egress_InterfaceOf_egress_until_blocked_loop
import FictionetStack.Groups.iface_egress_InterfaceOf_lower_drain_loop
import FictionetStack.Groups.iface_egress_InterfaceOf_lower_step
import FictionetStack.Groups.sockets_tcp_TcpSockets_egress_due
import FictionetStack.Groups.sockets_udp_UdpSockets_waiting

/-! A round of the egress loop either keeps going or returns with the
actual changed bit and the way it ended. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- The next action of the scheduler, including its entire writeback. -/
inductive EgressAdvance (S : Type) where
  | next (state : S) (changed : Bool)
  | stop (state : S) (changed : Bool) (ended : EgressEnd)

/-- One round, with the recursive and terminal continuations left open.
The retry leg sends the lower frame first and drains any remaining lower
frames. Whether or not the device had room for them, it runs the UDP pull when
TCP has the next turn. With nothing more from the transports the egress is to
resume when IP owes a message it can send now, or when UDP, asked for a datagram,
gave none and still wants a poll now. -/
def egressRoundBody {Out : Type}
    (isIp udpEmpty tcpIdle : Bool) (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : EgressState R MB D TM UM TE UE B G C O U P Rows Addr) (changed : Bool)
    (next : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Bool → Result Out)
    (stop : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Bool → EgressEnd → Result Out) :
    Result Out := do
  let tick ← Stack.impl.last_now s.ifaceState.stack
  let due ← if tcpIdle then ok false else
    sockets.tcp.TcpSockets.egress_due tcp { s.sockets.tcp with now := tick } tick
  let (udpState, waits) ← if udpEmpty then ok (s.sockets.udp, false) else do
    let waiting ← if core.option.Option.is_none s.sockets.udp.udp.send_error then
      sockets.udp.UdpSockets.waiting udp s.sockets.udp
    else ok false
    ok (s.sockets.udp, waiting)
  let ready := { s with sockets := { s.sockets with tcp := { s.sockets.tcp with now := tick }, udp := udpState } }
  if due || waits then
    let (went, ifaceState, dev, socketSet, marked) ← iface.egress.InterfaceOf.turn
      isIp driver tcp udp ready.ifaceState now ready.dev ready.sockets (due, waits) changed
    let turned := { ready with ifaceState, dev, sockets := socketSet }
    match went with
    | .Sent => next turned true
    | .Retry =>
      let (lower, stack, nextDev) ← iface.egress.InterfaceOf.lower_step
        driver turned.ifaceState.stack now turned.dev
      let lowerState := { turned with ifaceState := { turned.ifaceState with stack }, dev := nextDev }
      match lower with
      | .Sent =>
        let (continues, ifaceState, dev, marked) ← iface.egress.InterfaceOf.lower_drain
          driver lowerState.ifaceState now lowerState.dev true
        let drained := { lowerState with ifaceState, dev }
        let sockets ← pullAfterRetry udp drained
        if continues then next { drained with sockets } marked else stop { drained with sockets } marked .full
      | .Retry => stop lowerState true (.quiet true)
      | .Nothing => stop lowerState true (.quiet true)
      | .Full =>
        let sockets ← pullAfterRetry udp lowerState
        stop { lowerState with sockets } true .full
    | .Nothing =>
      let resume ← StackEffect.goesOn udp turned.ifaceState.stack turned.sockets.udp.udp waits
      stop turned (marked || resume) (.quiet resume)
    | .Full => stop turned marked .full
  else
    stop ready (changed || StackEffect.owesNow ready.ifaceState.stack)
      (.quiet (StackEffect.owesNow ready.ifaceState.stack))

/-- A round with its result retained for the loop invariant. -/
def egressRound
    (isIp udpEmpty tcpIdle : Bool) (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : EgressState R MB D TM UM TE UE B G C O U P Rows Addr) (changed : Bool) :
    Result (EgressAdvance (EgressState R MB D TM UM TE UE B G C O U P Rows Addr)) :=
  egressRoundBody isIp udpEmpty tcpIdle driver now tcp udp s changed
    (fun state marked => ok (.next state marked)) (fun state marked ended => ok (.stop state marked ended))

/-- Interpreting a round's result runs the corresponding continuation.
This lets the finite-round proof reason about the scheduler once, without
depending on its recursive call. -/
theorem egressRound_bind {Out : Type}
    (isIp udpEmpty tcpIdle : Bool) (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : EgressState R MB D TM UM TE UE B G C O U P Rows Addr) (changed : Bool)
    (next : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Bool → Result Out)
    (stop : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Bool → EgressEnd → Result Out) :
    Std.bind (egressRound isIp udpEmpty tcpIdle driver now tcp udp s changed)
      (fun result => match result with
        | .next state marked => next state marked
        | .stop state marked ended => stop state marked ended) =
      egressRoundBody isIp udpEmpty tcpIdle driver now tcp udp s changed next stop := by
  unfold egressRound egressRoundBody
  simp only [Std.bind_assoc]
  congr 1
  funext tick
  congr 1
  funext due
  congr 1
  funext input
  obtain ⟨udpState, waits⟩ := input
  simp only [uncurry_apply_pair]
  by_cases ready : (due || waits) = true
  · simp only [ready, ↓reduceIte, Std.bind_assoc]
    congr 1
    funext receipt
    obtain ⟨went, state, dev, socketSet, marked⟩ := receipt
    simp only [uncurry_apply_pair]
    cases went <;> simp only [Std.bind_ok, Std.bind_assoc]
    congr 1
    funext lowered
    obtain ⟨answer, stack, nextDev⟩ := lowered
    simp only [uncurry_apply_pair]
    cases answer <;> simp only [Std.bind_ok, Std.bind_assoc]
    congr 1
    funext drained
    obtain ⟨continues, state, dev, marked⟩ := drained
    simp only [uncurry_apply_pair, Std.bind_assoc]
    congr 1
    funext socketSet
    cases continues <;> simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
  · simp only [ready, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]

theorem choose_either {Out : Type} (a b : Bool) (yes no : Out) :
    (if a || b then yes else no) = (if a then yes else if b then yes else no) := by
  cases a <;> cases b <;> rfl

/-- The translated loop performs one scheduler round, using its own
recursion for the continuation. A round that stops settles its end. -/
theorem egress_until_blocked_unroll
    (isIp udpEmpty tcpIdle : Bool) (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : EgressState R MB D TM UM TE UE B G C O U P Rows Addr) (changed : Bool) :
    iface.egress.InterfaceOf.egress_until_blocked_loop isIp udpEmpty tcpIdle driver tcp udp
      s.ifaceState now s.dev s.sockets changed =
    egressRoundBody isIp udpEmpty tcpIdle driver now tcp udp s changed
      (fun next marked => iface.egress.InterfaceOf.egress_until_blocked_loop
        isIp udpEmpty tcpIdle driver tcp udp next.ifaceState now next.dev next.sockets marked)
      (fun stop marked ended => do
        let out ← ended.settle tcp stop
        ok ((marked, ended.resumes), out.toTuple)) := by
  rw [iface.egress.InterfaceOf.egress_until_blocked_loop.eq_def]
  simp only [StackEffect.quiet_unasked]
  simp only [egressRoundBody, pullAfterRetry, udpPulled, choose_either, EgressState.toTuple, StackEffect.quiet_eq,
    StackEffect.full_eq, EgressEnd.settle, EgressEnd.resumes, Std.bind_ok, Std.bind_assoc]
  congr 1

/-- A continuing scheduler round sent a transport frame or sent a lower frame
after a transport retry. All other outcomes take a stop continuation. -/
theorem egress_round_sent_of_next
    {isIp udpEmpty tcpIdle : Bool} {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {changed marked : Bool}
    (step : egressRound isIp udpEmpty tcpIdle driver now tcp udp start changed = ok (.next out marked)) :
    ∃ tick udpState due waits went ifaceState dev afterSockets changedAfter,
      Stack.impl.last_now start.ifaceState.stack = ok tick ∧ (due || waits) = true ∧
      iface.egress.InterfaceOf.turn isIp driver tcp udp start.ifaceState now start.dev
        { start.sockets with tcp := { start.sockets.tcp with now := tick }, udp := udpState }
        (due, waits) changed =
        ok (went, ifaceState, dev, afterSockets, changedAfter) ∧
      (went = .Sent ∨ went = .Retry ∧
        ∃ stack devOut, iface.egress.InterfaceOf.lower_step driver ifaceState.stack now dev =
          ok (.Sent, stack, devOut)) := by
  unfold egressRound egressRoundBody at step
  obtain ⟨tick, clock, step⟩ := Library.bind_ok_inv step
  obtain ⟨due, _, step⟩ := Library.bind_ok_inv step
  obtain ⟨⟨udpState, waits⟩, _, step⟩ := Library.bind_ok_inv step
  simp only [uncurry_apply_pair] at step
  by_cases enabled : (due || waits) = true
  · simp only [enabled, ↓reduceIte] at step
    obtain ⟨⟨went, state, dev, sockets, changedAfter⟩, turn, step⟩ := Library.bind_ok_inv step
    refine ⟨tick, udpState, due, waits, went, state, dev, sockets, changedAfter, clock, enabled, turn, ?_⟩
    cases went with
    | Sent => exact .inl rfl
    | Retry =>
      obtain ⟨⟨lower, stack, devOut⟩, sent, step⟩ := Library.bind_ok_inv step
      cases lower with
      | Sent => exact .inr ⟨rfl, stack, devOut, sent⟩
      | Retry => cases Library.ok_inj step
      | Nothing => cases Library.ok_inj step
      | Full => obtain ⟨_, _, step⟩ := Library.bind_ok_inv step; cases Library.ok_inj step
    | Nothing => obtain ⟨_, _, step⟩ := Library.bind_ok_inv step; cases Library.ok_inj step
    | Full => cases Library.ok_inj step
  · simp only [enabled] at step
    cases Library.ok_inj step

#print axioms egress_round_sent_of_next

#print axioms egress_until_blocked_unroll

end StackGlue.Poll
