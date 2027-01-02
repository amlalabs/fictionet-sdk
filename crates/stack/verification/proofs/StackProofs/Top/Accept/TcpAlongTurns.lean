import StackProofs.Top.Accept.DeviceClock
import StackProofs.Top.Glue.PollNetTraceTurnStarts
import StackProofs.Top.Glue.PollReturnsTcpTablePolls
import StackProofs.Top.Glue.PollPublicTcpClock

/-! # The TCP table that each step of a poll starts with

Up to the end of its egress loop a poll settles no row, so at each step of a transport every row is where it was when the
call began (`RunsKept`), and a number that is new is the clock's from the time of the poll on (`NumbersFrom`):
`PublicReached.tcp_along_turns`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines (callTime)
open TcpLayerTopJoin (RunsKept)
open TcpTop (Counted NumbersFrom)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m : PublicModel p}

/-- Each row of `two` was in `one`, and a new number is the clock's from `reads` on. -/
def TcpRowsStood (p : PublicProfile) (reads : U64)
    (one two : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O) : Prop :=
  RunsKept p.tcp.fictionet_layer_tcpmemoryMemoryInst one two ∧
    (Counted p.tcp.fictionet_layer_tcpmemoryMemoryInst one →
      NumbersFrom p.tcp.fictionet_layer_tcpmemoryMemoryInst (callTime reads) one two)

theorem TcpRowsStood.trans {reads : U64} {one two three : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O}
    (first : TcpRowsStood p reads one two) (second : TcpRowsStood p reads two three) : TcpRowsStood p reads one three :=
  ⟨first.1.trans second.1, fun counted => (first.2 counted).trans (second.2 ((first.2 counted).counted counted))⟩

theorem _root_.StackGlue.Poll.TcpSocketsPolled.stood {reads : U64} {one two : p.TcpTable}
    (polled : TcpSocketsPolled p.tcp reads one two) :
    TcpRowsStood p reads one.host two.host :=
  ⟨polled.numbers p.storage.tcpLayer, polled.chosen p.storage.tcpLayer⟩

/-- From one native state of the loop to another: the stack's clock stands, and so do the rows. -/
private def Stood (p : PublicProfile) (one two : p.Iface × p.Sockets) : Prop :=
  two.1.stack.last_now = one.1.stack.last_now ∧ (one.1.stack.last_now.val ≤ U64.max / 1000 →
    TcpRowsStood p one.1.stack.last_now one.2.tcp.host two.2.tcp.host)

private theorem _root_.StackGlue.Poll.EgressTcpPolled.stood {face face' : p.Iface} {set set' : p.Sockets}
    (polled : EgressTcpPolled p.tcp face set face' set') : Stood p (face, set) (face', set') :=
  ⟨polled.clock, fun bound => (polled.tcp bound).stood⟩

private theorem stood_walk {isIp : Bool} {now : fictionet_core.Time} : EgressWalk p isIp now (Stood p) where
  trans first second := ⟨second.1.trans first.1, fun bound =>
    (first.2 bound).trans (first.1 ▸ second.2 (first.1.symm ▸ bound))⟩
  counted host := ⟨rfl, fun _ => by dsimp only; rw [host]; exact ⟨.refl _, fun _ => .refl _⟩⟩
  lower_step ran := ⟨lower_step_keeps_last_now ran, fun _ => ⟨.refl _, fun _ => .refl _⟩⟩
  clocks clocked := by cases clocked; exact ⟨rfl, fun _ => ⟨.refl _, fun _ => .refl _⟩⟩
  between := ⟨rfl, fun _ => ⟨.refl _, fun _ => .refl _⟩⟩
  settles ran := (ran.tcp_polled p.storage.tcpLayer.rows).stood
  tcp_step ran := let polled := tcp_step_polled p.storage.tcpLayer.rows ran
    ⟨polled.clock, fun bound => (polled.tcp bound).stood⟩
  udp_step ran := (udp_step_tcp_polled p.storage.tcpLayer.rows ran).stood
  tcp_turn ran := (tcp_turn_polled p.storage.tcpLayer.rows ran).stood
  udp_turn {_ after _ _ _ _} ran := by
    obtain ⟨_, _, _⟩ := after
    obtain ⟨_, turns, _⟩ := udp_turn_to_run ran
    exact (udp_turn_run_polled p.storage.tcpLayer.rows turns).stood
  turn ran := (turn_polled p.storage.tcpLayer.rows ran).stood
  round {_ _ _ _ advance} ran := by
    have polled := egress_round_polled p.storage.tcpLayer.rows ran
    cases advance <;> exact polled.stood
  phase ran := (until_blocked_polled p.storage.tcpLayer.rows ran).stood
  pull ran := ⟨(pull_phase_keeps_due ran).2.1, fun bound =>
    (pull_phase_tcp_polled p.storage.tcpLayer.rows p.storage.tcpEntries bound ran).1.stood⟩

/-- The TCP table that a poll starts with, its clock at the time of the poll. -/
abbrev clockedHost (before after : p.State) : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O :=
  (clockedSockets before.sockets after.ifaceState.stack.last_now after.ifaceState.clockMicros).tcp.host

/-- **The TCP table that a transport's step of a call returned**: its rows stand since the call began, and a number that
is new is the clock's from the time of the call on. -/
theorem _root_.StackGlue.Poll.PublicReached.tcp_along_turns (reached : PublicReached p before m)
    {call : PublicCall p before after} {steps : List (IpStepMade p.ip p.TransportTurn)} (listed : call.IpSteps steps)
    {step : IpStepMade p.ip p.TransportTurn} (mem : step ∈ steps) {turn : p.TransportTurn}
    (is : step.kind.turn = some turn) :
    TcpRowsStood p after.ifaceState.stack.last_now (clockedHost before after) turn.nextSockets.tcp.host := by
  have states := IpStepKind.states_of_turn is
  have quiet := listed.no_turns
  cases call with
  | poll _ _ _ ran =>
    obtain ⟨_, _, _, _, _, input, _, _, _, advance, -, -, entered, routes, receive, egress, rfl⟩ := listed
    obtain ⟨_, _, _, _, entered', loop, _, _, final, _⟩ :=
      (public_poll_run_iff p.driver p.tcp p.udp _ _ _ _).mp ran
    obtain rfl := Library.ok_inj (entered.symm.trans entered')
    have mem := (List.mem_append.mp mem).resolve_left fun early =>
      nomatch (routes.no_turns.append receive.no_turns step early).symm.trans states
    obtain ⟨_, _, advance', first, bound⟩ := poll_before_egress_tcp_polled p.storage.tcpLayer.rows
      p.storage.tcpEntries reached.lower.maxTime reached.lower.timeRead entered
    have later := (egress.along stood_walk step mem).2.2 turn is
    have clock := (egress_loop_tcp_polled p.storage.tcpLayer.rows p.storage.tcpEntries loop).clock
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (advance'.symm.trans advance)
    have now := (poll_clock reached.lower.ready ran entered).trans
      ((show input.now = _ by cases receive <;> rfl).trans (advance_time_gives_now advance).symm)
    rw [clockedHost, iface.InterfaceOf.clockMicros, now, ← final, clock]
    exact first.stood.trans (later.2 bound)
  | pollEgress _ _ _ ran =>
    obtain ⟨_, _, cfg, _, _, entry, _, _, _, _, out, _, _, _, _, _, run, -, routes, pull, egress, rfl⟩ := listed
    obtain rfl : out = after := by
      have same := (standalone_egress_run_iff p.driver p.tcp p.udp).mpr ⟨_, _, _, _, _, _, _, _, _, run⟩
      cases out; cases after
      cases Library.ok_inj (same.symm.trans ran)
      rfl
    have mem := (List.mem_append.mp mem).resolve_left fun early =>
      nomatch (routes.no_turns.append pull.no_turns step early).symm.trans states
    obtain ⟨first, clock, bound⟩ := reached.egress_entered_polled run
    have later := (egress.along stood_walk step mem).2.2 turn is
    have looped := (egress_loop_tcp_polled p.storage.tcpLayer.rows p.storage.tcpEntries run.loop).clock
    have now := (poll_egress_clock reached.lower.ready ran run.advance).trans (advance_time_gives_now run.advance).symm
    rw [clockedHost, iface.InterfaceOf.clockMicros, now, run.final, looped, clock]
    exact first.stood.trans (clock ▸ later.2 (clock.symm ▸ bound))
  | _ => exact nomatch (quiet step mem).symm.trans states

#print axioms PublicReached.tcp_along_turns

end StackAccept
