import StackProofs.Top.Glue.PollEgressRound
import StackProofs.Top.Glue.InsideNoPlace

/-! # One round of the egress scheduler, by what its steps answered

`EgressRoundAnswered` holds the native equations of a round: what it read and the answer of
its turn. Its last index is false exactly where the device refused the turn a frame. -/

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
      (turn : iface.egress.InterfaceOf.turn isIp false lm.mem im.mem driver tcp udp s.ifaceState now s.dev set (due, waits) before =
        ok (.Nothing, st, dev, set', marked)) :
      EgressRoundAnswered isIp udpEmpty tcpIdle driver now tcp udp s before
        (.stop ⟨st, dev, set'⟩ marked (.quiet waits)) true
  /-- The turn answered Full: the device refused a frame, or a packet to the host itself had no place inside. -/
  | full {s : State} {set set' : Socks} {due waits before marked noFull : Bool} {st : ifaceOn! lm im} {dev : D}
      (reads : egressRoundReads udpEmpty tcpIdle tcp udp s = ok (due, waits, set))
      (enabled : (due || waits) = true)
      (turn : iface.egress.InterfaceOf.turn isIp false lm.mem im.mem driver tcp udp s.ifaceState now s.dev set (due, waits) before =
        ok (.Full, st, dev, set', marked)) (place : noFull = true → NoPlaceInside st) :
      EgressRoundAnswered isIp udpEmpty tcpIdle driver now tcp udp s before
        (.stop ⟨st, dev, set'⟩ marked (.ofTurn st)) noFull
  /-- The turn answered Sent: the loop goes on. -/
  | sent {s : State} {set set' : Socks} {due waits before marked : Bool} {st : ifaceOn! lm im} {dev : D}
      (reads : egressRoundReads udpEmpty tcpIdle tcp udp s = ok (due, waits, set))
      (enabled : (due || waits) = true)
      (turn : iface.egress.InterfaceOf.turn isIp false lm.mem im.mem driver tcp udp s.ifaceState now s.dev set (due, waits) before =
        ok (.Sent, st, dev, set', marked)) :
      EgressRoundAnswered isIp udpEmpty tcpIdle driver now tcp udp s before (.next ⟨st, dev, set'⟩ true) true
  /-- The turn answered Retry: the phase is run again. -/
  | retry {s : State} {set set' : Socks} {due waits before marked : Bool} {st : ifaceOn! lm im} {dev : D}
      (reads : egressRoundReads udpEmpty tcpIdle tcp udp s = ok (due, waits, set))
      (enabled : (due || waits) = true)
      (turn : iface.egress.InterfaceOf.turn isIp false lm.mem im.mem driver tcp udp s.ifaceState now s.dev set (due, waits) before =
        ok (.Retry, st, dev, set', marked)) :
      EgressRoundAnswered isIp udpEmpty tcpIdle driver now tcp udp s before (.stop ⟨st, dev, set'⟩ marked .again) true

end StackGlue.Poll
