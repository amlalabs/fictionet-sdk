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

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {ready : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Prop}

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

#print axioms ColdWildcardResolvingGuardedReports.with_ready
#print axioms ColdWildcardResolvingGuardedPull.with_ready
end StackGlue.Poll
