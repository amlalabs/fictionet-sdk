import StackProofs.Top.Glue.PollRefusedRound
import StackProofs.Top.Glue.PollRefusedRun
import StackProofs.Top.Glue.PollEgressPhase

/-! # The egress loop, by what its steps answered

The same shapes as `UntilRun`, `UntilBlockedRun`, `ResumeRun` and `EgressLoopRun`, over
`EgressRoundAnswered`. The last index of each is true exactly when no lower step, no drain
and no turn of the run answered Full. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Rounds up to the first that stops. -/
inductive EgressRoundsAnswered (isIp udpEmpty tcpIdle : Bool) (driver : device.Device D) (now : fictionet_core.Time)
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

/-- Where the device refused nothing and the rounds end as at a full device, a packet to the host itself had no place, with
turns left. -/
theorem EgressRoundsAnswered.held {isIp udpEmpty tcpIdle : Bool} {driver : device.Device D} {now : fictionet_core.Time}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr} {s out : State}
    {before changed noFull : Bool} {ended : EgressEnd}
    (run : EgressRoundsAnswered isIp udpEmpty tcpIdle driver now tcp udp s before out changed ended noFull)
    (held : ended = .full) (none_ : noFull = true) :
    ¬ iface.egress.LOCAL_TURN_LIMIT ≤ out.ifaceState.local_turns ∧ NoPlaceInside out.ifaceState := by
  induction run with
  | stop done =>
    cases done with
    | full _ _ _ place =>
      unfold EgressEnd.ofTurn at held
      split at held
      · cases held
      · exact ⟨‹_›, place none_⟩
    | retryFull | retryBlocked => cases none_
    | _ => cases held
  | next _ _ ih => exact ih held (noFull_and.mpr none_).2

/-- One phase: what IP owes the host itself, the first drain, then the rounds when the drain may continue, and what its end
asks for. -/
inductive EgressPhaseAnswered (driver : device.Device D) (now : fictionet_core.Time)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty tcpIdle : Bool) : State → Bool → State → Bool → Bool → Bool → Prop
  /-- A step of the first drain answered Full. -/
  | full {start begins out : State} {stack : stackOn! lm im} {dev : D} {before marked changed : Bool}
      (inside : PhaseSettles tcp udp start begins)
      (lower : LowerDrain driver now begins.ifaceState.stack begins.dev before stack dev false marked)
      (settled : EgressEnd.full.settle tcp udp { begins with ifaceState := { begins.ifaceState with stack }, dev } marked =
          ok ((changed, false), out)) :
      EgressPhaseAnswered driver now tcp udp isIp udpEmpty tcpIdle start before out changed false false
  | ready {start begins mid out : State} {stack : stackOn! lm im} {dev : D} {before after marked changed resume noFull : Bool}
      {ended : EgressEnd} (inside : PhaseSettles tcp udp start begins)
      (lower : LowerDrain driver now begins.ifaceState.stack begins.dev before stack dev true after)
      (turns : EgressRoundsAnswered isIp udpEmpty tcpIdle driver now tcp udp
        { begins with ifaceState := { begins.ifaceState with stack }, dev } after mid marked ended noFull)
      (settled : ended.settle tcp udp mid marked = ok ((changed, resume), out)) :
      EgressPhaseAnswered driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume noFull

/-- The phases that are taken again: each after a whole pull phase and over all queues, up to the first that
does not ask for another. -/
inductive EgressResumeAnswered (driver : device.Device D) (now : fictionet_core.Time)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp : Bool) : State → State → Bool → Prop
  | stop {start finish : State} {face : ifaceOn! lm im} {set : Socks} {quiet changed noFull : Bool}
      (pulled : iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp start.ifaceState start.sockets = ok (quiet, face, set))
      (phase : EgressPhaseAnswered driver now tcp udp isIp false false ⟨face, start.dev, set⟩ true finish changed false
        noFull) :
      EgressResumeAnswered driver now tcp udp isIp start finish noFull
  | again {start mid finish : State} {face : ifaceOn! lm im} {set : Socks} {quiet changed noFull later : Bool}
      (pulled : iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp start.ifaceState start.sockets = ok (quiet, face, set))
      (phase : EgressPhaseAnswered driver now tcp udp isIp false false ⟨face, start.dev, set⟩ true mid changed true
        noFull)
      (rest : EgressResumeAnswered driver now tcp udp isIp mid finish later) :
      EgressResumeAnswered driver now tcp udp isIp start finish (noFull && later)

/-- The whole egress loop of a poll: its first phase, and the phases it runs again. The
last index is true exactly when the device refused none of its steps a frame. -/
inductive EgressLoopAnswered (driver : device.Device D) (now : fictionet_core.Time)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty : Bool) : State → State → Bool → Bool → Bool → Prop
  | once {start out : State} {tcpIdle before changed noFull : Bool}
      (choice : EgressQueueChoice tcp start udpEmpty tcpIdle)
      (phase : EgressPhaseAnswered driver now tcp udp isIp udpEmpty tcpIdle start.begun before out changed false noFull) :
      EgressLoopAnswered driver now tcp udp isIp udpEmpty start out before changed noFull
  | resumed {start mid out : State} {tcpIdle before changed noFull later : Bool}
      (choice : EgressQueueChoice tcp start udpEmpty tcpIdle)
      (phase : EgressPhaseAnswered driver now tcp udp isIp udpEmpty tcpIdle start.begun before mid changed true noFull)
      (tail : EgressResumeAnswered driver now tcp udp isIp mid out later) :
      EgressLoopAnswered driver now tcp udp isIp udpEmpty start out before changed (noFull && later)

end StackGlue.Poll
