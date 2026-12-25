import StackProofs.Effect.Iface.Quiet
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedPullAllRun
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingGuardedRoundPath
import StackProofs.Top.Glue.PollEgressRound
import StackProofs.Top.Glue.LowerDrain

/-! # What one native egress round did while cold wildcards wait

`ColdWildcardResolvingGuardedRound` has one case for each way native
`egress_round` ends. Each case holds the native calls it made, the state each
call returned, the whole-stack condition there, and the history at its sockets.
`ColdWildcardResolvingGuardedPull` is the pull before the scheduler goes on,
whether native code made it or left it out. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The state after the round writes the stack's clock into TCP. -/
def EgressState.clocked (s : State) : State :=
  { s with sockets := { s.sockets with tcp := { s.sockets.tcp with now := s.ifaceState.stack.last_now } } }

/-- `due` and `waits` are what the native round read before it chose to run a
transport turn. -/
structure EgressRoundAsked (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (udpEmpty tcpIdle : Bool) (start : State) (due waits : Bool) : Prop where
  tcpAsked : (if tcpIdle then ok false else
    sockets.tcp.TcpSockets.egress_due tcp start.clocked.sockets.tcp start.ifaceState.stack.last_now) = ok due
  udpAsked : (if udpEmpty then ok false else
    if start.sockets.udp.udp.send_error.isNone then sockets.udp.UdpSockets.waiting udp start.sockets.udp
    else ok false) = ok waits

/-- A native lower drain with the whole-stack condition after every step. The
sockets `set` are the same at each. -/
inductive GuardedLowerDrain (driver : device.Device D) (now : time.Instant) (ready : State → Prop)
    (base : iface.InterfaceOf R MB) (set : Sockets) :
    Stack R MB → D → Bool → Stack R MB → D → Bool → Bool → Prop
  | idle {s next : Stack R MB} {dev nextDev : D} {changed : Bool}
      (step : iface.egress.InterfaceOf.lower_step driver s now dev = ok (.Nothing, next, nextDev))
      (atReady : ready ⟨{ base with stack := next }, nextDev, set⟩) :
      GuardedLowerDrain driver now ready base set s dev changed next nextDev true changed
  | retry {s next : Stack R MB} {dev nextDev : D} {changed : Bool}
      (step : iface.egress.InterfaceOf.lower_step driver s now dev = ok (.Retry, next, nextDev))
      (atReady : ready ⟨{ base with stack := next }, nextDev, set⟩) :
      GuardedLowerDrain driver now ready base set s dev changed next nextDev true changed
  | blocked {s next : Stack R MB} {dev nextDev : D} {changed : Bool}
      (step : iface.egress.InterfaceOf.lower_step driver s now dev = ok (.Full, next, nextDev))
      (atReady : ready ⟨{ base with stack := next }, nextDev, set⟩) :
      GuardedLowerDrain driver now ready base set s dev changed next nextDev false changed
  | sent {s mid next : Stack R MB} {dev midDev nextDev : D} {changed continued finalChanged : Bool}
      (step : iface.egress.InterfaceOf.lower_step driver s now dev = ok (.Sent, mid, midDev))
      (atReady : ready ⟨{ base with stack := mid }, midDev, set⟩)
      (rest : GuardedLowerDrain driver now ready base set mid midDev true next nextDev continued finalChanged) :
      GuardedLowerDrain driver now ready base set s dev changed next nextDev continued finalChanged

/-- Native `pull_all`, from `state` with `history` to the sockets `set` with `final`. `reports` is what
UDP handed up, in order. `done` lists its reads, a report that was owed first. -/
inductive ColdWildcardResolvingGuardedReports (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (ready : State → Prop)
    (state : State) (history : ColdWildcardResolvingHistory) :
    Sockets → ColdWildcardResolvingHistory → List Ab → Prop where
  | taken {after : sockets.udp.UdpSockets UM UE U P Rows Addr} {final : ColdWildcardResolvingHistory}
      {reads : List (ColdWildcardPullRead UM U P Rows Addr)} {last : ColdWildcardPullRead UM U P Rows Addr}
      (clock : Stack.impl.last_now state.ifaceState.stack = ok state.ifaceState.stack.last_now)
      {handed : Bool} (run : sockets.udp.UdpSockets.pull_all udp state.sockets.udp state.ifaceState.stack.last_now = ok (handed, after))
      (frame : UdpSetAfter udp state.sockets.udp after after.udp (udpPullReports (reads.map (·.answer))))
      (done : ColdWildcardPullAllDone udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n
        state.ifaceState.stack.last_now history final state.sockets.udp.udp after.udp reads last)
      (atReady : ready { state with sockets := { state.sockets with udp := after } })
      (at_ : final.At udp c₀ facts₀ n { state.sockets with udp := after }) :
      ColdWildcardResolvingGuardedReports udp c₀ facts₀ n ready state history { state.sockets with udp := after } final
        (udpPullReports (reads.map (·.answer)))

/-- The pull before the scheduler goes on inside a round. -/
inductive ColdWildcardResolvingGuardedPull (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (ready : State → Prop)
    (state : State) (history : ColdWildcardResolvingHistory) :
    Sockets → ColdWildcardResolvingHistory → List Ab → Prop where
  /-- UDP goes next: native code does not call `pull_all`. -/
  | skipped (udpNext : tx.Stack.tcp_first state.ifaceState.stack = ok false)
      (atReady : ready state) (at_ : history.At udp c₀ facts₀ n state.sockets) :
      ColdWildcardResolvingGuardedPull udp c₀ facts₀ n ready state history state.sockets history []
  /-- TCP goes next: native `pull_all` runs at the clock of this stack. -/
  | pulled {set : Sockets} {final : ColdWildcardResolvingHistory} {reports : List Ab}
      (tcpNext : tx.Stack.tcp_first state.ifaceState.stack = ok true)
      (taken : ColdWildcardResolvingGuardedReports udp c₀ facts₀ n ready state history set final reports) :
      ColdWildcardResolvingGuardedPull udp c₀ facts₀ n ready state history set final reports

/-- The transport turn inside a round: the literal native call, and each native
step it made with the history at the state that step returned. -/
structure ColdWildcardResolvingGuardedTurn
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty tcpIdle : Bool) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (ready : State → Prop)
    (start : State) (before : Bool) (history : ColdWildcardResolvingHistory)
    (went : iface.Went) (out : State) (marked : Bool) (middle : ColdWildcardResolvingHistory) : Prop where
  native : ∃ due waits, EgressRoundAsked tcp udp udpEmpty tcpIdle start due waits ∧ (due || waits) = true ∧
    iface.egress.InterfaceOf.turn isIp driver tcp udp start.ifaceState now start.dev start.clocked.sockets
      (due, waits) before = ok (went, out.ifaceState, out.dev, out.sockets, marked)
  path : ColdWildcardResolvingGuardedPath driver now tcp udp isIp c₀ facts₀ n ready start.clocked history out middle

/-- One native egress round, from `start` with `history` to its result with
`final`. `reports` is what the pull at its end handed up. -/
inductive ColdWildcardResolvingGuardedRound
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty tcpIdle : Bool) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (ready : State → Prop)
    (start : State) (before : Bool) (history : ColdWildcardResolvingHistory) :
    EgressAdvance State → ColdWildcardResolvingHistory → List Ab → Prop where
  /-- Neither transport asked for a turn. The loop resumes when IP has a message to send now. -/
  | idle (asked : EgressRoundAsked tcp udp udpEmpty tcpIdle start false false)
      (atReady : ready start.clocked) (at_ : history.At udp c₀ facts₀ n start.clocked.sockets) :
      ColdWildcardResolvingGuardedRound driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready start before
        history (.stop start.clocked (before || StackEffect.owesNow start.ifaceState.stack)
          (.quiet (StackEffect.owesNow start.ifaceState.stack))) history []
  /-- The turn sent: the loop goes on. -/
  | sent {out : State} {marked : Bool} {middle : ColdWildcardResolvingHistory}
      (turn : ColdWildcardResolvingGuardedTurn driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready start
        before history .Sent out marked middle) :
      ColdWildcardResolvingGuardedRound driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready start before
        history (.next out true) middle []
  /-- The turn found nothing to send. The loop resumes when IP has a message to send now, or when UDP was
  asked for a datagram and still wants a poll now. -/
  | ended {out : State} {due waits marked resume : Bool} {middle : ColdWildcardResolvingHistory}
      (turn : ColdWildcardResolvingGuardedTurn driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready start
        before history .Nothing out marked middle)
      (asked : EgressRoundAsked tcp udp udpEmpty tcpIdle start due waits)
      (goes : StackEffect.goesOn udp out.ifaceState.stack out.sockets.udp.udp waits = ok resume) :
      ColdWildcardResolvingGuardedRound driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready start before
        history (.stop out (marked || resume) (.quiet resume)) middle []
  /-- The device had no room, and the loop ends. -/
  | full {out : State} {marked : Bool} {middle : ColdWildcardResolvingHistory}
      (turn : ColdWildcardResolvingGuardedTurn driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready start
        before history .Full out marked middle) :
      ColdWildcardResolvingGuardedRound driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready start before
        history (.stop out marked .full) middle []
  /-- The turn answered `Retry` and the lower step had no frame. The loop may resume later. -/
  | lowerEnded {went : iface.Went} {out : State} {marked : Bool} {middle : ColdWildcardResolvingHistory}
      {stack : Stack R MB} {dev : D}
      (turn : ColdWildcardResolvingGuardedTurn driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready start
        before history .Retry out marked middle)
      (notSent : went ≠ .Sent) (room : went ≠ .Full)
      (lower : iface.egress.InterfaceOf.lower_step driver out.ifaceState.stack now out.dev = ok (went, stack, dev))
      (atReady : ready { out with ifaceState := { out.ifaceState with stack }, dev }) :
      ColdWildcardResolvingGuardedRound driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready start before
        history (.stop { out with ifaceState := { out.ifaceState with stack }, dev } true (.quiet true)) middle []
  /-- The turn answered `Retry` and the device had no room for a lower frame. The pull is made or left out
  there, and the loop ends. -/
  | lowerFull {out : State} {marked : Bool} {middle final : ColdWildcardResolvingHistory}
      {stack : Stack R MB} {dev : D} {set : Sockets} {reports : List Ab}
      (turn : ColdWildcardResolvingGuardedTurn driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready start
        before history .Retry out marked middle)
      (lower : iface.egress.InterfaceOf.lower_step driver out.ifaceState.stack now out.dev = ok (.Full, stack, dev))
      (atReady : ready { out with ifaceState := { out.ifaceState with stack }, dev })
      (pull : ColdWildcardResolvingGuardedPull udp c₀ facts₀ n ready
        { out with ifaceState := { out.ifaceState with stack }, dev } middle set final reports) :
      ColdWildcardResolvingGuardedRound driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready start before
        history (.stop { ifaceState := { out.ifaceState with stack }, dev, sockets := set } true .full) final reports
  /-- The turn answered `Retry`, a lower frame went out, and the device had no
  room for a later one. The pull is made or left out there, and the loop ends. -/
  | drainFull {out : State} {marked drainMarked : Bool} {middle final : ColdWildcardResolvingHistory}
      {stack stack' : Stack R MB} {dev dev' : D} {set : Sockets} {reports : List Ab}
      (turn : ColdWildcardResolvingGuardedTurn driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready start
        before history .Retry out marked middle)
      (lower : iface.egress.InterfaceOf.lower_step driver out.ifaceState.stack now out.dev = ok (.Sent, stack, dev))
      (lowerReady : ready { out with ifaceState := { out.ifaceState with stack }, dev })
      (drain : GuardedLowerDrain driver now ready out.ifaceState out.sockets stack dev true stack' dev' false drainMarked)
      (atReady : ready { out with ifaceState := { out.ifaceState with stack := stack' }, dev := dev' })
      (pull : ColdWildcardResolvingGuardedPull udp c₀ facts₀ n ready
        { out with ifaceState := { out.ifaceState with stack := stack' }, dev := dev' } middle set final reports) :
      ColdWildcardResolvingGuardedRound driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready start before
        history (.stop { ifaceState := { out.ifaceState with stack := stack' }, dev := dev', sockets := set } drainMarked
          .full) final reports
  /-- The turn answered `Retry` and the lower frames went out. The pull is made
  or left out at the stack the drain returned, and the loop goes on. -/
  | drained {out : State} {marked drainMarked : Bool} {middle final : ColdWildcardResolvingHistory}
      {stack stack' : Stack R MB} {dev dev' : D} {set : Sockets} {reports : List Ab}
      (turn : ColdWildcardResolvingGuardedTurn driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready start
        before history .Retry out marked middle)
      (lower : iface.egress.InterfaceOf.lower_step driver out.ifaceState.stack now out.dev = ok (.Sent, stack, dev))
      (lowerReady : ready { out with ifaceState := { out.ifaceState with stack }, dev })
      (drain : GuardedLowerDrain driver now ready out.ifaceState out.sockets stack dev true stack' dev' true drainMarked)
      (pull : ColdWildcardResolvingGuardedPull udp c₀ facts₀ n ready
        { out with ifaceState := { out.ifaceState with stack := stack' }, dev := dev' } middle set final reports) :
      ColdWildcardResolvingGuardedRound driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready start before
        history (.next { ifaceState := { out.ifaceState with stack := stack' }, dev := dev', sockets := set } drainMarked)
        final reports

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {ready : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Prop}

/-- The steps of a guarded lower drain are the ones of the native run. -/
theorem GuardedLowerDrain.run {base : iface.InterfaceOf R MB} {set : Sockets} {s s' : Stack R MB} {dev dev' : D}
    {before continues marked : Bool}
    (drain : GuardedLowerDrain driver now ready base set s dev before s' dev' continues marked) :
    LowerDrain driver now s dev before s' dev' continues marked ∧ ready ⟨{ base with stack := s' }, dev', set⟩ := by
  induction drain with
  | idle step atReady => exact ⟨.idle step, atReady⟩
  | retry step atReady => exact ⟨.retry step, atReady⟩
  | blocked step atReady => exact ⟨.blocked step, atReady⟩
  | sent step _ _ ih => exact ⟨.sent step ih.1, ih.2⟩

/-- What holds where the pull ends. -/
theorem ColdWildcardResolvingGuardedReports.reached {state : State} {history final : ColdWildcardResolvingHistory}
    {set : Sockets} {reports : List Ab}
    (pull : ColdWildcardResolvingGuardedReports udp c₀ facts₀ n ready state history set final reports) :
    ready { state with sockets := set } ∧ final.At udp c₀ facts₀ n set ∧ history.Extends final := by
  obtain ⟨_, _, _, done, atReady, at_⟩ := pull
  obtain ⟨_, _, _, _, _, totals⟩ := done.trace
  obtain ⟨ordinary, ordinaryEq⟩ := totals.ordinary
  have pulls := totals.pulls
  have wildcards := totals.wildcards
  dsimp only [ColdWildcardResolvingHistory.pullAt] at ordinaryEq pulls wildcards
  have events : final.base.events = history.base.events.append ⟨ordinary, _, _⟩ :=
    congr (congrArg₂ ColdWildcardEgressEvents.mk ordinaryEq pulls) wildcards
  exact ⟨atReady, at_, _, _, events, totals.log⟩

/-- The same reports with a condition that the native `pull_all` keeps. -/
theorem ColdWildcardResolvingGuardedReports.with_ready {any ready : State → Prop} {state : State}
    {history final : ColdWildcardResolvingHistory} {set : Sockets} {reports : List Ab}
    (pull : ColdWildcardResolvingGuardedReports udp c₀ facts₀ n any state history set final reports)
    (keeps : ∀ {after : sockets.udp.UdpSockets UM UE U P Rows Addr} {tick : U64} {handed : Bool},
      Stack.impl.last_now state.ifaceState.stack = ok tick →
      sockets.udp.UdpSockets.pull_all udp state.sockets.udp tick = ok (handed, after) →
      ready { state with sockets := { state.sockets with udp := after } }) :
    ColdWildcardResolvingGuardedReports udp c₀ facts₀ n ready state history set final reports := by
  cases pull with
  | taken clock run frame done _ at_ => exact .taken clock run frame done (keeps clock run) at_

theorem ColdWildcardResolvingGuardedPull.reached {state : State} {history final : ColdWildcardResolvingHistory}
    {set : Sockets} {reports : List Ab}
    (pull : ColdWildcardResolvingGuardedPull udp c₀ facts₀ n ready state history set final reports) :
    ready { state with sockets := set } ∧ final.At udp c₀ facts₀ n set ∧ history.Extends final := by
  cases pull with
  | skipped _ atReady at_ => exact ⟨atReady, at_, history.extends_self⟩
  | pulled _ taken => exact taken.reached

/-- A pull receipt with a condition that holds where the pull began and that the
native `pull_all` keeps. -/
theorem ColdWildcardResolvingGuardedPull.with_ready {any ready : State → Prop} {state : State}
    {history final : ColdWildcardResolvingHistory} {set : Sockets} {reports : List Ab}
    (pull : ColdWildcardResolvingGuardedPull udp c₀ facts₀ n any state history set final reports)
    (atStart : ready state)
    (keeps : ∀ {after : sockets.udp.UdpSockets UM UE U P Rows Addr} {tick : U64} {handed : Bool},
      Stack.impl.last_now state.ifaceState.stack = ok tick →
      sockets.udp.UdpSockets.pull_all udp state.sockets.udp tick = ok (handed, after) →
      ready { state with sockets := { state.sockets with udp := after } }) :
    ColdWildcardResolvingGuardedPull udp c₀ facts₀ n ready state history set final reports := by
  cases pull with
  | skipped udpNext _ at_ => exact .skipped udpNext atStart at_
  | pulled tcpNext taken => exact .pulled tcpNext (taken.with_ready keeps)

/-- What holds at the state a round returned, whether the loop stops there or
goes on. -/
theorem ColdWildcardResolvingGuardedRound.reached {start : State} {before : Bool}
    {history final : ColdWildcardResolvingHistory} {result : EgressAdvance State} {reports : List Ab}
    (round : ColdWildcardResolvingGuardedRound driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready start
      before history result final reports) :
    ready result.state ∧ final.At udp c₀ facts₀ n result.state.sockets ∧ history.Extends final := by
  cases round with
  | idle _ atReady at_ => exact ⟨atReady, at_, history.extends_self⟩
  | sent turn | ended turn | full turn => exact turn.path.reached
  | lowerEnded turn _ _ _ atReady => exact ⟨atReady, turn.path.reached.2⟩
  | lowerFull turn _ _ pull | drainFull turn _ _ _ _ pull | drained turn _ _ _ pull =>
    obtain ⟨atReady, at_, extend⟩ := pull.reached
    exact ⟨atReady, at_, turn.path.reached.2.2.trans extend⟩

#print axioms GuardedLowerDrain.run
#print axioms ColdWildcardResolvingGuardedReports.reached
#print axioms ColdWildcardResolvingGuardedReports.with_ready
#print axioms ColdWildcardResolvingGuardedPull.reached
#print axioms ColdWildcardResolvingGuardedPull.with_ready
#print axioms ColdWildcardResolvingGuardedRound.reached

end StackGlue.Poll
