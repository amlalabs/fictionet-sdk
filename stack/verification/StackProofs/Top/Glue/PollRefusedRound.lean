import StackProofs.Top.Glue.PollEgressRound
import StackProofs.Top.Glue.LowerDrain

/-! # One round of the egress scheduler, by what its steps answered

`EgressRoundAnswered` holds the native equations of a round: what it read, the answer of
its turn, and after a Retry the answer of its lower step and of its drain, and the UDP pull
that follows a lower step that sent or answered Full. Its last index is false exactly in the
cases where one of these answered Full. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- What a round reads before its turn: whether TCP is due, whether UDP waits, and the
sockets with the tick. It takes no device. -/
def egressRoundReads (udpEmpty tcpIdle : Bool) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (s : State) : Result (Bool × Bool × Socks) := do
  let tick ← Stack.impl.last_now s.ifaceState.stack
  let due ← if tcpIdle then ok false else
    sockets.tcp.TcpSockets.egress_due tcp { s.sockets.tcp with now := tick } tick
  let (udpState, waits) ← if udpEmpty then ok (s.sockets.udp, false) else do
    let waiting ← if core.option.Option.is_none s.sockets.udp.udp.send_error then
      sockets.udp.UdpSockets.waiting udp s.sockets.udp
    else ok false
    ok (s.sockets.udp, waiting)
  ok (due, waits, { s.sockets with tcp := { s.sockets.tcp with now := tick }, udp := udpState })

/-- One round from `s`: the state it leaves, whether the loop goes on, and whether no step
of it answered Full. -/
inductive EgressRoundAnswered (isIp udpEmpty tcpIdle : Bool) (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → Bool → EgressAdvance State → Bool → Prop
  /-- Neither transport was due: no turn. The phase is run again when a layer below has a message to send now. -/
  | quiet {s : State} {set : Socks} {due waits before : Bool}
      (reads : egressRoundReads udpEmpty tcpIdle tcp udp s = ok (due, waits, set))
      (idle : ¬ (due || waits) = true) :
      EgressRoundAnswered isIp udpEmpty tcpIdle driver now tcp udp s before
        (.stop { s with sockets := set } (before || StackEffect.owesNow s.ifaceState.stack)
          (.quiet (StackEffect.owesNow s.ifaceState.stack))) true
  /-- The turn answered Nothing. The phase is run again when a layer below has a message to send now, or UDP still
  wants a poll now. -/
  | nothing {s : State} {set set' : Socks} {due waits before marked resume : Bool} {st : iface.InterfaceOf R MB} {dev : D}
      (reads : egressRoundReads udpEmpty tcpIdle tcp udp s = ok (due, waits, set))
      (enabled : (due || waits) = true)
      (turn : iface.egress.InterfaceOf.turn isIp driver tcp udp s.ifaceState now s.dev set (due, waits) before =
        ok (.Nothing, st, dev, set', marked))
      (goes : StackEffect.goesOn udp st.stack set'.udp.udp waits = ok resume) :
      EgressRoundAnswered isIp udpEmpty tcpIdle driver now tcp udp s before
        (.stop ⟨st, dev, set'⟩ (marked || resume) (.quiet resume)) true
  /-- The turn answered Full. -/
  | full {s : State} {set set' : Socks} {due waits before marked : Bool} {st : iface.InterfaceOf R MB} {dev : D}
      (reads : egressRoundReads udpEmpty tcpIdle tcp udp s = ok (due, waits, set))
      (enabled : (due || waits) = true)
      (turn : iface.egress.InterfaceOf.turn isIp driver tcp udp s.ifaceState now s.dev set (due, waits) before =
        ok (.Full, st, dev, set', marked)) :
      EgressRoundAnswered isIp udpEmpty tcpIdle driver now tcp udp s before (.stop ⟨st, dev, set'⟩ marked .full) false
  /-- The turn answered Sent: the loop goes on, with no lower step. -/
  | sent {s : State} {set set' : Socks} {due waits before marked : Bool} {st : iface.InterfaceOf R MB} {dev : D}
      (reads : egressRoundReads udpEmpty tcpIdle tcp udp s = ok (due, waits, set))
      (enabled : (due || waits) = true)
      (turn : iface.egress.InterfaceOf.turn isIp driver tcp udp s.ifaceState now s.dev set (due, waits) before =
        ok (.Sent, st, dev, set', marked)) :
      EgressRoundAnswered isIp udpEmpty tcpIdle driver now tcp udp s before (.next ⟨st, dev, set'⟩ true) true
  /-- The turn answered Retry and the lower step had nothing to send: the phase is run again. -/
  | retryIdle {s : State} {set set' : Socks} {due waits before marked : Bool} {st : iface.InterfaceOf R MB}
      {dev nextDev : D} {lower : iface.Went} {stack : Stack R MB}
      (reads : egressRoundReads udpEmpty tcpIdle tcp udp s = ok (due, waits, set))
      (enabled : (due || waits) = true)
      (turn : iface.egress.InterfaceOf.turn isIp driver tcp udp s.ifaceState now s.dev set (due, waits) before =
        ok (.Retry, st, dev, set', marked))
      (step : iface.egress.InterfaceOf.lower_step driver st.stack now dev = ok (lower, stack, nextDev))
      (idle : lower = .Nothing ∨ lower = .Retry) :
      EgressRoundAnswered isIp udpEmpty tcpIdle driver now tcp udp s before
        (.stop ⟨{ st with stack }, nextDev, set'⟩ true (.quiet true)) true
  /-- The turn answered Retry and the lower step answered Full. Then the UDP pull, and the
  loop stops. -/
  | retryFull {s : State} {set set' ready : Socks} {due waits before marked : Bool} {st : iface.InterfaceOf R MB}
      {dev nextDev : D} {stack : Stack R MB}
      (reads : egressRoundReads udpEmpty tcpIdle tcp udp s = ok (due, waits, set))
      (enabled : (due || waits) = true)
      (turn : iface.egress.InterfaceOf.turn isIp driver tcp udp s.ifaceState now s.dev set (due, waits) before =
        ok (.Retry, st, dev, set', marked))
      (step : iface.egress.InterfaceOf.lower_step driver st.stack now dev = ok (.Full, stack, nextDev))
      (pulled : pullAfterRetry udp ⟨{ st with stack }, nextDev, set'⟩ = ok ready) :
      EgressRoundAnswered isIp udpEmpty tcpIdle driver now tcp udp s before
        (.stop ⟨{ st with stack }, nextDev, ready⟩ true .full) false
  /-- The turn answered Retry, the lower step sent, and a step of the drain answered Full.
  Then the UDP pull, and the loop stops. -/
  | retryBlocked {s : State} {set set' ready : Socks} {due waits before marked changed : Bool}
      {st : iface.InterfaceOf R MB} {dev nextDev lastDev : D} {stack last : Stack R MB}
      (reads : egressRoundReads udpEmpty tcpIdle tcp udp s = ok (due, waits, set))
      (enabled : (due || waits) = true)
      (turn : iface.egress.InterfaceOf.turn isIp driver tcp udp s.ifaceState now s.dev set (due, waits) before =
        ok (.Retry, st, dev, set', marked))
      (step : iface.egress.InterfaceOf.lower_step driver st.stack now dev = ok (.Sent, stack, nextDev))
      (drain : LowerDrain driver now stack nextDev true last lastDev false changed)
      (pulled : pullAfterRetry udp ⟨{ st with stack := last }, lastDev, set'⟩ = ok ready) :
      EgressRoundAnswered isIp udpEmpty tcpIdle driver now tcp udp s before
        (.stop ⟨{ st with stack := last }, lastDev, ready⟩ changed .full) false
  /-- The turn answered Retry, the lower step sent, and the drain ended with nothing more to
  send. Then the UDP pull, and the loop goes on. -/
  | retryDrained {s : State} {set set' ready : Socks} {due waits before marked changed : Bool}
      {st : iface.InterfaceOf R MB} {dev nextDev lastDev : D} {stack last : Stack R MB}
      (reads : egressRoundReads udpEmpty tcpIdle tcp udp s = ok (due, waits, set))
      (enabled : (due || waits) = true)
      (turn : iface.egress.InterfaceOf.turn isIp driver tcp udp s.ifaceState now s.dev set (due, waits) before =
        ok (.Retry, st, dev, set', marked))
      (step : iface.egress.InterfaceOf.lower_step driver st.stack now dev = ok (.Sent, stack, nextDev))
      (drain : LowerDrain driver now stack nextDev true last lastDev true changed)
      (pulled : pullAfterRetry udp ⟨{ st with stack := last }, lastDev, set'⟩ = ok ready) :
      EgressRoundAnswered isIp udpEmpty tcpIdle driver now tcp udp s before
        (.next ⟨{ st with stack := last }, lastDev, ready⟩ changed) true

end StackGlue.Poll
