import StackProofs.Top.Glue.PollRefusedLoop
import StackProofs.Top.Glue.PollEndTcpTurn

/-! # How the egress loop of a poll ended for TCP, when no step of it answered Full

NOT a proved clause of the whole-stack statement, and nothing here is said of a layer's log: these
are facts of the native run alone, read off `EgressLoopAnswered`.

When no lower step, no drain and no turn of the loop answered Full (exactly when none of its device
calls is `.noRoom`, `egress_loop_answered`), the loop stopped at a round that did not ask for
another phase, and at that round one of these holds (`EgressTcpEnd`):

* `quiet`: the round read that TCP is not due and UDP does not wait; no turn ran.
* `skipped`: the round read that TCP is not due; UDP's turn ran and the turn answered Nothing.
* `asked`: the round read that TCP is due, and its turn answered Nothing: TCP's last step prepared
  no segment, or it sent one and the single row's wake is then past the table's clock
  (`TurnTcpNothing`, `TcpTurnLast`).

After the loop the poll still runs `finish_egress_poll`, which may settle TCP rows; that call is
not part of the loop and is not read here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The last round of an egress loop in which no step answered Full, by what it did with TCP.
The index is the state the loop left. -/
inductive EgressTcpEnd (isIp udpEmpty tcpIdle : Bool) (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) : State → Prop
  /-- TCP was not due and UDP did not wait: no turn. -/
  | quiet {s : State} {set : Socks}
      (reads : egressRoundReads udpEmpty tcpIdle tcp udp s = ok (false, false, set)) :
      EgressTcpEnd isIp udpEmpty tcpIdle driver now tcp udp { s with sockets := set }
  /-- TCP was not due, and the turn, which asked UDP alone, answered Nothing. -/
  | skipped {s : State} {set set' : Socks} {waits before marked : Bool} {st : iface.InterfaceOf R MB} {dev : D}
      (reads : egressRoundReads udpEmpty tcpIdle tcp udp s = ok (false, waits, set))
      (turn : iface.egress.InterfaceOf.turn isIp driver tcp udp s.ifaceState now s.dev set (false, waits) before =
        ok (.Nothing, st, dev, set', marked)) :
      EgressTcpEnd isIp udpEmpty tcpIdle driver now tcp udp ⟨st, dev, set'⟩
  /-- TCP was due, and the turn answered Nothing. -/
  | asked {s : State} {set set' : Socks} {waits before marked : Bool} {st : iface.InterfaceOf R MB} {dev : D}
      (reads : egressRoundReads udpEmpty tcpIdle tcp udp s = ok (true, waits, set))
      (turn : iface.egress.InterfaceOf.turn isIp driver tcp udp s.ifaceState now s.dev set (true, waits) before =
        ok (.Nothing, st, dev, set', marked))
      (ended : TurnTcpNothing isIp driver tcp udp now st dev set') :
      EgressTcpEnd isIp udpEmpty tcpIdle driver now tcp udp ⟨st, dev, set'⟩

private theorem tcp_end_of_quiet {s : State} {set : Socks} {due waits : Bool}
    (reads : egressRoundReads udpEmpty tcpIdle tcp udp s = ok (due, waits, set)) (idle : ¬ (due || waits) = true) :
    EgressTcpEnd isIp udpEmpty tcpIdle driver now tcp udp { s with sockets := set } := by
  cases due with
  | true => exact absurd (Bool.true_or _) idle
  | false =>
    cases waits with
    | true => exact absurd (Bool.or_true _) idle
    | false => exact .quiet reads

private theorem tcp_end_of_nothing {s : State} {set set' : Socks} {due waits before marked : Bool}
    {st : iface.InterfaceOf R MB} {dev : D}
    (reads : egressRoundReads udpEmpty tcpIdle tcp udp s = ok (due, waits, set))
    (turn : iface.egress.InterfaceOf.turn isIp driver tcp udp s.ifaceState now s.dev set (due, waits) before =
      ok (.Nothing, st, dev, set', marked)) :
    EgressTcpEnd isIp udpEmpty tcpIdle driver now tcp udp ⟨st, dev, set'⟩ := by
  cases due with
  | false => exact .skipped reads turn
  | true => exact .asked reads turn (turn_tcp_nothing turn)

/-- A round that stopped the loop, asked for no other phase and answered no Full. -/
theorem EgressRoundAnswered.tcp_end {s out : State} {before changed : Bool} {ended : EgressEnd}
    (done : EgressRoundAnswered isIp udpEmpty tcpIdle driver now tcp udp s before (.stop out changed ended) true)
    (once : ended.resumes = false) :
    EgressTcpEnd isIp udpEmpty tcpIdle driver now tcp udp out := by
  cases done with
  | quiet reads idle => exact tcp_end_of_quiet reads idle
  | nothing reads _ turn => exact tcp_end_of_nothing reads turn
  | _ => cases once

theorem EgressRoundsAnswered.tcp_end {s out : State} {before changed noFull : Bool} {ended : EgressEnd}
    (run : EgressRoundsAnswered isIp udpEmpty tcpIdle driver now tcp udp s before out changed ended noFull)
    (once : ended.resumes = false) (none : noFull = true) : EgressTcpEnd isIp udpEmpty tcpIdle driver now tcp udp out := by
  induction run with
  | stop done => subst none; exact done.tcp_end once
  | next _ _ ih => exact ih once (noFull_and.mpr none).2

/-- Rounds that answered no Full leave nothing to settle. -/
theorem EgressRoundsAnswered.settled {s mid out : State} {before changed noFull : Bool} {ended : EgressEnd}
    (run : EgressRoundsAnswered isIp udpEmpty tcpIdle driver now tcp udp s before mid changed ended noFull)
    (none : noFull = true) (settled : ended.settle tcp mid = ok out) : mid = out := by
  induction run with
  | stop done => subst none; cases done <;> exact Library.ok_inj settled
  | next _ _ ih => exact ih (noFull_and.mpr none).2 settled

theorem EgressPhaseAnswered.tcp_end {start out : State} {before changed resume noFull : Bool}
    (phase : EgressPhaseAnswered driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume noFull)
    (once : resume = false) (none : noFull = true) : EgressTcpEnd isIp udpEmpty tcpIdle driver now tcp udp out := by
  cases phase with
  | full => cases none
  | ready _ turns settled => exact turns.settled none settled ▸ turns.tcp_end once none

theorem EgressResumeAnswered.tcp_end {start out : State} {noFull : Bool}
    (run : EgressResumeAnswered driver now tcp udp isIp udpEmpty tcpIdle start out noFull) (none : noFull = true) :
    EgressTcpEnd isIp udpEmpty tcpIdle driver now tcp udp out := by
  induction run with
  | stop _ phase => exact phase.tcp_end rfl none
  | again _ _ _ ih => exact ih (noFull_and.mpr none).2

/-- The whole loop, when no step of it answered Full. -/
theorem EgressLoopAnswered.tcp_end {start out : State} {before changed noFull : Bool}
    (run : EgressLoopAnswered driver now tcp udp isIp udpEmpty start out before changed noFull) (none : noFull = true) :
    ∃ tcpIdle, EgressQueueChoice tcp start udpEmpty tcpIdle ∧
      EgressTcpEnd isIp udpEmpty tcpIdle driver now tcp udp out := by
  cases run with
  | once choice phase => exact ⟨_, choice, phase.tcp_end rfl none⟩
  | resumed choice _ tail => exact ⟨_, choice, tail.tcp_end (noFull_and.mpr none).2⟩

/-- **How the egress loop ended for TCP.** With the entries its recorded run leaves: when none of
its device calls is `.noRoom`, the loop ended for TCP in one of the ways of `EgressTcpEnd`. -/
theorem egress_loop_tcp_end {start out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed) :
    ∃ noFull,
      PublicAnsweredRun driver now start.dev out.dev (noFull = true) (fun a b =>
        EgressLoopRun (recordingDevice driver) now tcp udp isIp udpEmpty (start.recorded a) (out.recorded b) before
          changed) ∧
      (noFull = true → ∃ tcpIdle, EgressQueueChoice tcp start udpEmpty tcpIdle ∧
        EgressTcpEnd isIp udpEmpty tcpIdle driver now tcp udp out) := by
  obtain ⟨noFull, answered, calls⟩ := egress_loop_answered run
  exact ⟨noFull, calls, answered.tcp_end⟩

#print axioms EgressLoopAnswered.tcp_end
#print axioms egress_loop_tcp_end

end StackGlue.Poll
