import StackProofs.Top.Glue.PollRefusedRound
import StackProofs.Top.Glue.PollEgressPhase

/-! # The egress loop, by what its steps answered

The same shapes as `UntilRun`, `UntilBlockedRun`, `ResumeRun` and `EgressLoopRun`, over
`EgressRoundAnswered`. The last index of each is true exactly when no lower step, no drain
and no turn of the run answered Full. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Rounds up to the first that stops. -/
inductive EgressRoundsAnswered (isIp udpEmpty tcpIdle : Bool) (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → Bool → State → Bool → Bool → Bool → Prop
  | stop {s out : State} {before changed resume noFull : Bool}
      (done : EgressRoundAnswered isIp udpEmpty tcpIdle driver now tcp udp s before (.stop out changed resume)
        noFull) :
      EgressRoundsAnswered isIp udpEmpty tcpIdle driver now tcp udp s before out changed resume noFull
  | next {s mid out : State} {before after changed resume noFull later : Bool}
      (advanced : EgressRoundAnswered isIp udpEmpty tcpIdle driver now tcp udp s before (.next mid after) noFull)
      (rest : EgressRoundsAnswered isIp udpEmpty tcpIdle driver now tcp udp mid after out changed resume later) :
      EgressRoundsAnswered isIp udpEmpty tcpIdle driver now tcp udp s before out changed resume (noFull && later)

/-- One phase: the first drain, then the rounds when the drain may continue. -/
inductive EgressPhaseAnswered (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty tcpIdle : Bool) : State → Bool → State → Bool → Bool → Bool → Prop
  /-- A step of the first drain answered Full, and the reassemblies past their deadline end. -/
  | full {start : State} {stack : Stack R MB} {ip : StackEffect.StackIp R MB} {dev : D} {before changed : Bool}
      (lower : LowerDrain driver now start.ifaceState.stack start.dev before stack dev false changed)
      (ended : fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) stack.ip stack.last_now = ok ip) :
      EgressPhaseAnswered driver now tcp udp isIp udpEmpty tcpIdle start before
        { start with ifaceState := { start.ifaceState with stack := { stack with ip } }, dev } changed false false
  | ready {start out : State} {stack : Stack R MB} {dev : D} {before after changed resume noFull : Bool}
      (lower : LowerDrain driver now start.ifaceState.stack start.dev before stack dev true after)
      (turns : EgressRoundsAnswered isIp udpEmpty tcpIdle driver now tcp udp
        { start with ifaceState := { start.ifaceState with stack }, dev } after out changed resume noFull) :
      EgressPhaseAnswered driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume noFull

/-- The phases run again after a retry: each after its UDP pull, up to the first that does
not ask for another. -/
inductive EgressResumeAnswered (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty tcpIdle : Bool) : State → State → Bool → Prop
  | stop {start finish : State} {ready : Socks} {changed noFull : Bool}
      (pulled : pullAfterRetry udp start = ok ready)
      (phase : EgressPhaseAnswered driver now tcp udp isIp udpEmpty tcpIdle { start with sockets := ready } true
        finish changed false noFull) :
      EgressResumeAnswered driver now tcp udp isIp udpEmpty tcpIdle start finish noFull
  | again {start mid finish : State} {ready : Socks} {changed noFull later : Bool}
      (pulled : pullAfterRetry udp start = ok ready)
      (phase : EgressPhaseAnswered driver now tcp udp isIp udpEmpty tcpIdle { start with sockets := ready } true
        mid changed true noFull)
      (rest : EgressResumeAnswered driver now tcp udp isIp udpEmpty tcpIdle mid finish later) :
      EgressResumeAnswered driver now tcp udp isIp udpEmpty tcpIdle start finish (noFull && later)

/-- The whole egress loop of a poll: its first phase, and the phases it runs again. The
last index is true exactly when no lower step, no drain and no turn of it answered Full. -/
inductive EgressLoopAnswered (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty : Bool) : State → State → Bool → Bool → Bool → Prop
  | once {start out : State} {tcpIdle before changed noFull : Bool}
      (choice : EgressQueueChoice tcp start udpEmpty tcpIdle)
      (phase : EgressPhaseAnswered driver now tcp udp isIp udpEmpty tcpIdle start before out changed false noFull) :
      EgressLoopAnswered driver now tcp udp isIp udpEmpty start out before changed noFull
  | resumed {start mid out : State} {tcpIdle before changed noFull later : Bool}
      (choice : EgressQueueChoice tcp start udpEmpty tcpIdle)
      (phase : EgressPhaseAnswered driver now tcp udp isIp udpEmpty tcpIdle start before mid changed true noFull)
      (tail : EgressResumeAnswered driver now tcp udp isIp udpEmpty tcpIdle mid out later) :
      EgressLoopAnswered driver now tcp udp isIp udpEmpty start out before changed (noFull && later)

end StackGlue.Poll
