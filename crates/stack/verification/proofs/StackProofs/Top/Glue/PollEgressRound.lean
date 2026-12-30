import Library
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
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- How the phase ends where a transport's turn found no room. -/
def EgressEnd.ofTurn (s : ifaceOn! lm im) : EgressEnd :=
  if s.local_turns ≥ iface.egress.LOCAL_TURN_LIMIT then .spent else .full

/-- The calls that the loop returns with there. -/
theorem EgressEnd.settle_ofTurn {Out : Type} (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (face : ifaceOn! lm im) (dev : D)
    (set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) (marked : Bool)
    (next : (Bool × Bool) × EgressState lm im D TM UM TE UE B G C O U P Rows Addr → Result Out) :
    Std.bind ((EgressEnd.ofTurn face).settle tcp udp ⟨face, dev, set⟩ marked) next =
      (if face.local_turns ≥ iface.egress.LOCAL_TURN_LIMIT then do
        let ((_, goes), quiet, heard) ← iface.egress.InterfaceOf.quiet lm.mem im.mem tcp udp face set false marked
        if goes then next ((true, true), ⟨quiet, dev, heard⟩) else do
          let (answer, last, sockets) ← iface.egress.InterfaceOf.full lm.mem im.mem tcp udp quiet heard marked
          next (answer, ⟨last, dev, sockets⟩)
      else do
        let (answer, last, sockets) ← iface.egress.InterfaceOf.full lm.mem im.mem tcp udp face set marked
        next (answer, ⟨last, dev, sockets⟩)) := by
  unfold EgressEnd.ofTurn
  split <;> simp only [EgressEnd.settle, Std.bind_assoc, Std.bind_ok]
  · refine congrArg (Std.bind _) (funext fun ⟨⟨_, goes⟩, _, _⟩ => ?_)
    cases goes <;> simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, Std.bind_assoc, Std.bind_ok]
    rfl
  · rfl

/-- The next action of the scheduler, including its entire writeback. -/
inductive EgressAdvance (S : Type) where
  | next (state : S) (changed : Bool)
  | stop (state : S) (changed : Bool) (ended : EgressEnd)

/-- One round, with the recursive and terminal continuations left open.
The retry leg sends the lower frame first and drains any remaining lower
frames. Whether or not the device had room for them, it runs the UDP pull when
TCP has the next turn. -/
def egressRoundBody {Out : Type}
    (isIp udpEmpty tcpIdle : Bool) (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : EgressState lm im D TM UM TE UE B G C O U P Rows Addr) (changed : Bool)
    (next : EgressState lm im D TM UM TE UE B G C O U P Rows Addr → Bool → Result Out)
    (stop : EgressState lm im D TM UM TE UE B G C O U P Rows Addr → Bool → EgressEnd → Result Out) :
    Result Out := do
  let tick ← Stack.impl.last_now lm.mem im.mem s.ifaceState.stack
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
      isIp lm.mem im.mem driver tcp udp ready.ifaceState now ready.dev ready.sockets (due, waits) changed
    let turned := { ready with ifaceState, dev, sockets := socketSet }
    match went with
    | .Sent => next turned true
    | .Retry =>
      let (lower, stack, nextDev) ← iface.egress.InterfaceOf.lower_step
        lm.mem im.mem driver turned.ifaceState.stack now turned.dev
      let lowerState := { turned with ifaceState := { turned.ifaceState with stack }, dev := nextDev }
      match lower with
      | .Sent =>
        let (continues, ifaceState, dev, marked) ← iface.egress.InterfaceOf.lower_drain
          lm.mem im.mem driver lowerState.ifaceState now lowerState.dev true
        let drained := { lowerState with ifaceState, dev }
        let sockets ← pullAfterRetry udp drained
        if continues then next { drained with sockets } marked else stop { drained with sockets } marked .full
      | .Retry => stop lowerState true .again
      | .Nothing => stop lowerState true .again
      | .Full =>
        let sockets ← pullAfterRetry udp lowerState
        stop { lowerState with sockets } true .full
    | .Nothing => stop turned marked (.quiet waits)
    | .Full => stop turned marked (.ofTurn turned.ifaceState)
  else stop ready changed (.quiet false)

/-- A round with its result retained for the loop invariant. -/
def egressRound
    (isIp udpEmpty tcpIdle : Bool) (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : EgressState lm im D TM UM TE UE B G C O U P Rows Addr) (changed : Bool) :
    Result (EgressAdvance (EgressState lm im D TM UM TE UE B G C O U P Rows Addr)) :=
  egressRoundBody isIp udpEmpty tcpIdle driver now tcp udp s changed
    (fun state marked => ok (.next state marked)) (fun state marked ended => ok (.stop state marked ended))

/-- Interpreting a round's result runs the corresponding continuation.
This lets the finite-round proof reason about the scheduler once, without
depending on its recursive call. -/
theorem egressRound_bind {Out : Type}
    (isIp udpEmpty tcpIdle : Bool) (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : EgressState lm im D TM UM TE UE B G C O U P Rows Addr) (changed : Bool)
    (next : EgressState lm im D TM UM TE UE B G C O U P Rows Addr → Bool → Result Out)
    (stop : EgressState lm im D TM UM TE UE B G C O U P Rows Addr → Bool → EgressEnd → Result Out) :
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
    (s : EgressState lm im D TM UM TE UE B G C O U P Rows Addr) (changed : Bool) :
    iface.egress.InterfaceOf.egress_until_blocked_loop isIp udpEmpty tcpIdle lm.mem im.mem driver tcp udp
      s.ifaceState now s.dev s.sockets changed =
    egressRoundBody isIp udpEmpty tcpIdle driver now tcp udp s changed
      (fun next marked => iface.egress.InterfaceOf.egress_until_blocked_loop
        isIp udpEmpty tcpIdle lm.mem im.mem driver tcp udp next.ifaceState now next.dev next.sockets marked)
      (fun stop marked ended => do
        let (answer, out) ← ended.settle tcp udp stop marked
        ok (answer, out.toTuple)) := by
  rw [iface.egress.InterfaceOf.egress_until_blocked_loop.eq_def]
  simp only [egressRoundBody, pullAfterRetry, udpPulled, choose_either, EgressState.toTuple, EgressEnd.settle_ofTurn]
  simp only [EgressEnd.settle, Std.bind_ok, Std.bind_assoc]
  congr 1

#print axioms egress_until_blocked_unroll

end StackGlue.Poll
