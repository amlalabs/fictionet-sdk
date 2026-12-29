import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollRefusedRound
import StackProofs.Top.Glue.PollRefusedRun
import StackProofs.Top.Glue.PollEgressPhase

/-! # The egress loop, by what its steps answered

The same shapes as `UntilRun`, `UntilBlockedRun`, `ResumeRun` and `EgressLoopRun`, over
`EgressRoundAnswered`. The last index of each is true exactly when no lower step, no drain
and no turn of the run answered Full. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Rounds up to the first that stops. -/
inductive EgressRoundsAnswered (isIp udpEmpty tcpIdle : Bool) (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → Bool → State → Bool → EgressEnd → Bool → Prop
  | stop {s out : State} {before changed noFull : Bool} {ended : EgressEnd}
      (done : EgressRoundAnswered isIp udpEmpty tcpIdle driver now tcp udp s before (.stop out changed ended)
        noFull) :
      EgressRoundsAnswered isIp udpEmpty tcpIdle driver now tcp udp s before out changed ended noFull
  | next {s mid out : State} {before after changed noFull later : Bool} {ended : EgressEnd}
      (advanced : EgressRoundAnswered isIp udpEmpty tcpIdle driver now tcp udp s before (.next mid after) noFull)
      (rest : EgressRoundsAnswered isIp udpEmpty tcpIdle driver now tcp udp mid after out changed ended later) :
      EgressRoundsAnswered isIp udpEmpty tcpIdle driver now tcp udp s before out changed ended (noFull && later)

/-- Rounds in which no step answered Full do not end on a full device. -/
theorem EgressRoundsAnswered.not_full {isIp udpEmpty tcpIdle : Bool} {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr} {s out : State}
    {before changed noFull : Bool} {ended : EgressEnd}
    (run : EgressRoundsAnswered isIp udpEmpty tcpIdle driver now tcp udp s before out changed ended noFull)
    (none : noFull = true) : ended ≠ .full := by
  induction run with
  | stop done => subst none; cases done <;> nofun
  | next _ _ ih => exact ih (noFull_and.mpr none).2

/-- One phase: the first drain, then the rounds when the drain may continue, and what its end asks for. -/
inductive EgressPhaseAnswered (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty tcpIdle : Bool) : State → Bool → State → Bool → Bool → Bool → Prop
  /-- A step of the first drain answered Full, and the reassemblies past their deadline end. -/
  | full {start out : State} {stack : stackOn! lm R MB} {ip : StackEffect.StackIp R MB} {dev : D}
      {before marked changed : Bool}
      (lower : LowerDrain driver now start.ifaceState.stack start.dev before stack dev false marked)
      (ended : fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) stack.ip stack.last_now = ok ip)
      (settled : EgressEnd.full.settle tcp udp
        { start with ifaceState := { start.ifaceState with stack := { stack with ip } }, dev } marked =
          ok ((changed, false), out)) :
      EgressPhaseAnswered driver now tcp udp isIp udpEmpty tcpIdle start before out changed false false
  | ready {start mid out : State} {stack : stackOn! lm R MB} {dev : D} {before after marked changed resume noFull : Bool}
      {ended : EgressEnd}
      (lower : LowerDrain driver now start.ifaceState.stack start.dev before stack dev true after)
      (turns : EgressRoundsAnswered isIp udpEmpty tcpIdle driver now tcp udp
        { start with ifaceState := { start.ifaceState with stack }, dev } after mid marked ended noFull)
      (settled : ended.settle tcp udp mid marked = ok ((changed, resume), out)) :
      EgressPhaseAnswered driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume noFull

/-- The phases that are taken again: each after a whole pull phase and over all queues, up to the first that
does not ask for another. -/
inductive EgressResumeAnswered (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp : Bool) : State → State → Bool → Prop
  | stop {start finish : State} {face : ifaceOn! lm R MB} {set : Socks} {quiet changed noFull : Bool}
      (pulled : iface.InterfaceOf.pull_phase lm.mem tcp udp start.ifaceState start.sockets = ok (quiet, face, set))
      (phase : EgressPhaseAnswered driver now tcp udp isIp false false ⟨face, start.dev, set⟩ true finish changed false
        noFull) :
      EgressResumeAnswered driver now tcp udp isIp start finish noFull
  | again {start mid finish : State} {face : ifaceOn! lm R MB} {set : Socks} {quiet changed noFull later : Bool}
      (pulled : iface.InterfaceOf.pull_phase lm.mem tcp udp start.ifaceState start.sockets = ok (quiet, face, set))
      (phase : EgressPhaseAnswered driver now tcp udp isIp false false ⟨face, start.dev, set⟩ true mid changed true
        noFull)
      (rest : EgressResumeAnswered driver now tcp udp isIp mid finish later) :
      EgressResumeAnswered driver now tcp udp isIp start finish (noFull && later)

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
      (tail : EgressResumeAnswered driver now tcp udp isIp mid out later) :
      EgressLoopAnswered driver now tcp udp isIp udpEmpty start out before changed (noFull && later)

end StackGlue.Poll
