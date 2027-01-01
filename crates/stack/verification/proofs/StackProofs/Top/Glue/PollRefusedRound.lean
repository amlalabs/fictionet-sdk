import StackProofs.Top.Glue.PollEgressRound
import StackProofs.Top.Glue.LowerDrain
import StackProofs.Top.Glue.InsideNoPlace

/-! # One round of the egress scheduler, by what its steps answered

`EgressRoundAnswered` holds the native equations of a round: what it read, the answer of
its turn, and after a Retry the answer of its lower step and of its drain, and the UDP pull
that follows a lower step that sent or answered Full. Its last index is false exactly in the
cases where the device refused one of them a frame. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- What a round reads before its turn: whether TCP is due, whether UDP waits, and the
sockets with the tick. It takes no device. -/
def egressRoundReads (udpEmpty tcpIdle : Bool) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (s : State) : Result (Bool × Bool × Socks) := do
  let tick ← Stack.impl.last_now lm.mem im.mem s.ifaceState.stack
  let due ← if tcpIdle then ok false else
    sockets.tcp.TcpSockets.egress_due tcp { s.sockets.tcp with now := tick } tick
  let (udpState, waits) ← if udpEmpty then ok (s.sockets.udp, false) else do
    let waiting ← if core.option.Option.is_none s.sockets.udp.udp.send_error then
      sockets.udp.UdpSockets.waiting udp s.sockets.udp
    else ok false
    ok (s.sockets.udp, waiting)
  ok (due, waits, { s.sockets with tcp := { s.sockets.tcp with now := tick }, udp := udpState })

/-- One round from `s`: the state it leaves, whether the loop goes on, and whether the device
refused no step of it a frame. -/
inductive EgressRoundAnswered (isIp udpEmpty tcpIdle : Bool) (driver : device.Device D) (now : fictionet_core.Time)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → Bool → EgressAdvance State → Bool → Prop
  /-- Neither transport was due: no turn. -/
  | quiet {s : State} {set : Socks} {due waits before : Bool}
      (reads : egressRoundReads udpEmpty tcpIdle tcp udp s = ok (due, waits, set))
      (idle : ¬ (due || waits) = true) :
      EgressRoundAnswered isIp udpEmpty tcpIdle driver now tcp udp s before
        (.stop { s with sockets := set } before (.quiet false)) true
  /-- The turn answered Nothing. -/
  | nothing {s : State} {set set' : Socks} {due waits before marked : Bool} {st : ifaceOn! lm im} {dev : D}
      (reads : egressRoundReads udpEmpty tcpIdle tcp udp s = ok (due, waits, set))
      (enabled : (due || waits) = true)
      (turn : iface.egress.InterfaceOf.turn isIp lm.mem im.mem driver tcp udp s.ifaceState now s.dev set (due, waits) before =
        ok (.Nothing, st, dev, set', marked)) :
      EgressRoundAnswered isIp udpEmpty tcpIdle driver now tcp udp s before
        (.stop ⟨st, dev, set'⟩ marked (.quiet waits)) true
  /-- The turn answered Full: the device refused a frame, or a packet to the host itself had no place inside. -/
  | full {s : State} {set set' : Socks} {due waits before marked noFull : Bool} {st : ifaceOn! lm im} {dev : D}
      (reads : egressRoundReads udpEmpty tcpIdle tcp udp s = ok (due, waits, set))
      (enabled : (due || waits) = true)
      (turn : iface.egress.InterfaceOf.turn isIp lm.mem im.mem driver tcp udp s.ifaceState now s.dev set (due, waits) before =
        ok (.Full, st, dev, set', marked)) (place : noFull = true → NoPlaceInside st) :
      EgressRoundAnswered isIp udpEmpty tcpIdle driver now tcp udp s before
        (.stop ⟨st, dev, set'⟩ marked (.ofTurn st)) noFull
  /-- The turn answered Sent: the loop goes on, with no lower step. -/
  | sent {s : State} {set set' : Socks} {due waits before marked : Bool} {st : ifaceOn! lm im} {dev : D}
      (reads : egressRoundReads udpEmpty tcpIdle tcp udp s = ok (due, waits, set))
      (enabled : (due || waits) = true)
      (turn : iface.egress.InterfaceOf.turn isIp lm.mem im.mem driver tcp udp s.ifaceState now s.dev set (due, waits) before =
        ok (.Sent, st, dev, set', marked)) :
      EgressRoundAnswered isIp udpEmpty tcpIdle driver now tcp udp s before (.next ⟨st, dev, set'⟩ true) true
  /-- The turn answered Retry and the lower step had nothing to send: the phase is run again. -/
  | retryIdle {s : State} {set set' : Socks} {due waits before marked : Bool} {st : ifaceOn! lm im}
      {dev nextDev : D} {lower : iface.Went} {stack : stackOn! lm im}
      (reads : egressRoundReads udpEmpty tcpIdle tcp udp s = ok (due, waits, set))
      (enabled : (due || waits) = true)
      (turn : iface.egress.InterfaceOf.turn isIp lm.mem im.mem driver tcp udp s.ifaceState now s.dev set (due, waits) before =
        ok (.Retry, st, dev, set', marked))
      (step : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver st.stack now dev = ok (lower, stack, nextDev))
      (idle : lower = .Nothing ∨ lower = .Retry) :
      EgressRoundAnswered isIp udpEmpty tcpIdle driver now tcp udp s before
        (.stop ⟨{ st with stack }, nextDev, set'⟩ true .again) true
  /-- The turn answered Retry and the lower step answered Full. Then the UDP pull, and the
  loop stops. -/
  | retryFull {s : State} {set set' ready : Socks} {due waits before marked : Bool} {st : ifaceOn! lm im}
      {dev nextDev : D} {stack : stackOn! lm im}
      (reads : egressRoundReads udpEmpty tcpIdle tcp udp s = ok (due, waits, set))
      (enabled : (due || waits) = true)
      (turn : iface.egress.InterfaceOf.turn isIp lm.mem im.mem driver tcp udp s.ifaceState now s.dev set (due, waits) before =
        ok (.Retry, st, dev, set', marked))
      (step : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver st.stack now dev = ok (.Full, stack, nextDev))
      (pulled : pullAfterRetry udp ⟨{ st with stack }, nextDev, set'⟩ = ok ready) :
      EgressRoundAnswered isIp udpEmpty tcpIdle driver now tcp udp s before
        (.stop ⟨{ st with stack }, nextDev, ready⟩ true .full) false
  /-- The turn answered Retry, the lower step sent, and a step of the drain answered Full.
  Then the UDP pull, and the loop stops. -/
  | retryBlocked {s : State} {set set' ready : Socks} {due waits before marked changed : Bool}
      {st : ifaceOn! lm im} {dev nextDev lastDev : D} {stack last : stackOn! lm im}
      (reads : egressRoundReads udpEmpty tcpIdle tcp udp s = ok (due, waits, set))
      (enabled : (due || waits) = true)
      (turn : iface.egress.InterfaceOf.turn isIp lm.mem im.mem driver tcp udp s.ifaceState now s.dev set (due, waits) before =
        ok (.Retry, st, dev, set', marked))
      (step : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver st.stack now dev = ok (.Sent, stack, nextDev))
      (drain : LowerDrain driver now stack nextDev true last lastDev false changed)
      (pulled : pullAfterRetry udp ⟨{ st with stack := last }, lastDev, set'⟩ = ok ready) :
      EgressRoundAnswered isIp udpEmpty tcpIdle driver now tcp udp s before
        (.stop ⟨{ st with stack := last }, lastDev, ready⟩ changed .full) false
  /-- The turn answered Retry, the lower step sent, and the drain ended with nothing more to
  send. Then the UDP pull, and the loop goes on. -/
  | retryDrained {s : State} {set set' ready : Socks} {due waits before marked changed : Bool}
      {st : ifaceOn! lm im} {dev nextDev lastDev : D} {stack last : stackOn! lm im}
      (reads : egressRoundReads udpEmpty tcpIdle tcp udp s = ok (due, waits, set))
      (enabled : (due || waits) = true)
      (turn : iface.egress.InterfaceOf.turn isIp lm.mem im.mem driver tcp udp s.ifaceState now s.dev set (due, waits) before =
        ok (.Retry, st, dev, set', marked))
      (step : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver st.stack now dev = ok (.Sent, stack, nextDev))
      (drain : LowerDrain driver now stack nextDev true last lastDev true changed)
      (pulled : pullAfterRetry udp ⟨{ st with stack := last }, lastDev, set'⟩ = ok ready) :
      EgressRoundAnswered isIp udpEmpty tcpIdle driver now tcp udp s before
        (.next ⟨{ st with stack := last }, lastDev, ready⟩ changed) true

end StackGlue.Poll
