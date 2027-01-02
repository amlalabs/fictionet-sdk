import StackProofs.Effect.Sockets.FinishEgressPoll
import StackProofs.Effect.Sockets.PullTransports
import StackProofs.Effect.Sockets.EndEgressPoll
import StackProofs.Effect.Sockets.FinishPoll
import StackProofs.Top.Glue.PollPublicReachedSettingsTable
import StackProofs.Top.Glue.PollBetween
import StackProofs.Top.Glue.PollEgressPhase
import StackProofs.Top.Glue.InsideTurns
import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Top.Glue.PollTurnDispatch
import StackProofs.Top.Glue.PollUdpTurn
import StackProofs.Top.Glue.PollUdpRetryClock
import StackProofs.Top.Glue.PollRankTcp
import StackProofs.Top.Glue.PollRankUdpFrame
import StackProofs.Effect.Sockets.TcpSweepLeaving
import StackProofs.Effect.Tx.SendTcpIp
import StackProofs.Effect.Tx.SendTcpEth

/-! # The egress loop and the closing sweep of a poll, for a fact about the TCP entries

No step of egress writes an entry or a told buffer size. The sweep is the one `TcpPollFrame` names. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines.Storage

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

variable {driver : device.Device D} {now : fictionet_core.Time}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {I : sockets.tcp.TcpSockets TM TE B G C O → Prop}

/-- What the sockets hear leaves the entries of TCP's table. -/
private theorem heard_entries {ss after : Socks} {tick : U64} (run : ReceiveUpperRun (socketUpper tcp udp) tick ss after) :
    after.tcp.entries = ss.tcp.entries := by
  induction run with
  | same => exact .refl _
  | unblock run => obtain ⟨_, _, -, -, rfl⟩ := StackEffect.socket_unblocked_ran run; exact rfl
  | arrive run =>
    rcases socket_arrive_tcp run with same | ⟨-, entries, -⟩
    · rw [same]
    · exact entries
  | learn run =>
    change sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken tcp udp _ = _ at run
    unfold sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken at run
    obtain ⟨⟨first, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases first with
    | some => cases Library.ok_inj run; exact rfl
    | none =>
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run; exact rfl
  | trans _ _ first next => exact next.trans first

private theorem tcp_step_entries {isIp : Bool} {s s' : ifaceOn! lm im} {dev dev' : D} {set set' : Socks}
    {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set')) :
    set'.tcp.entries = set.tcp.entries := by
  obtain ⟨_, heard⟩ := tcp_step_sockets step
  exact (heard_entries heard :)

private theorem tcp_turn_run_entries {isIp udpMay : Bool} {s s' : ifaceOn! lm im} {dev dev' : D}
    {set set' : Socks} {sent finalSent : Bool} {went : iface.Went}
    (run : TcpTurnRun isIp driver tcp udp now udpMay s dev set sent s' dev' set' finalSent went) :
    set'.tcp.entries = set.tcp.entries := by
  induction run with
  | stop _ step => exact tcp_step_entries step
  | sentIdle step _ _ | sentYield step _ _ _ =>
    have kept := tcp_step_entries step; exact kept
  | sentMore step _ _ _ _ ih =>
    have kept := tcp_step_entries step; exact ih.trans kept

private theorem udp_turn_entries {isIp : Bool} {s s' : ifaceOn! lm im} {dev dev' : D} {start set set' : Socks}
    {tcpDue changed marked : Bool} {went : iface.Went}
    (turn : iface.egress.InterfaceOf.udp_turn isIp lm.mem im.mem driver tcp udp s now dev set tcpDue changed =
      ok (went, s', dev', set', marked)) (same : set.tcp.entries = start.tcp.entries) : set'.tcp.entries = start.tcp.entries :=
  udp_turn_keeps_tcp (Kept := (·.entries = start.tcp.entries)) (fun heard kept => (heard_entries heard).trans kept) turn same

private theorem tcp_turn_entries {isIp udpMay changed changed' : Bool} {s s' : ifaceOn! lm im} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (run : iface.egress.InterfaceOf.tcp_turn isIp lm.mem im.mem driver tcp udp s now dev set udpMay changed =
      ok (went, s', dev', set', changed')) : set'.tcp.entries = set.tcp.entries := by
  obtain ⟨setMid, _, tcpDone, turns, done, rfl, -⟩ := tcp_turn_to_run run
  refine Eq.trans ?_ (tcp_turn_run_entries turns)
  unfold sockets.tcp.TcpSockets.egress_done at done
  split at done
  · cases Library.ok_inj done; exact rfl
  · obtain ⟨_, _, done⟩ := Library.bind_ok_inv done
    cases Library.ok_inj done; exact rfl

private theorem turn_entries {isIp one : Bool} {s s' : ifaceOn! lm im} {dev dev' : D} {set set' : Socks}
    {tcpDue udpMay changed marked : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.turn isIp one lm.mem im.mem driver tcp udp s now dev set (tcpDue, udpMay) changed =
      ok (went, s', dev', set', marked)) : set'.tcp.entries = set.tcp.entries :=
  turn_keeps (Holds := fun a : State => a.sockets.tcp.entries = set.tcp.entries) (s := ⟨s, dev, set⟩) (out := ⟨s', dev', set'⟩)
    (fun kept ran => (tcp_turn_entries ran).trans kept)
    (fun kept ran => udp_turn_entries ran kept) rfl run

private theorem egress_round_entries {isIp udpEmpty tcpIdle : Bool} {s : State} {changed : Bool}
    {adv : EgressAdvance State}
    (round : egressRound isIp udpEmpty tcpIdle driver now tcp udp s changed = ok adv) :
    match adv with
    | .next out _ | .stop out _ _ => out.sockets.tcp.entries = s.sockets.tcp.entries := by
  unfold egressRound egressRoundBody at round
  obtain ⟨_, _, round⟩ := Library.bind_ok_inv round
  obtain ⟨due, _, round⟩ := Library.bind_ok_inv round
  obtain ⟨⟨_, waits⟩, _, round⟩ := Library.bind_ok_inv round
  simp only [uncurry_apply_pair] at round
  by_cases active : (due || waits) = true
  · rw [ite_eq_left active] at round
    obtain ⟨⟨went, _, _, _, _⟩, turn, round⟩ := Library.bind_ok_inv round
    simp only [uncurry_apply_pair] at round
    have kept := turn_entries turn
    cases went <;> (cases Library.ok_inj round; exact kept)
  · rw [ite_eq_right active] at round
    cases Library.ok_inj round; exact rfl

private theorem lower_drain_entries {isIp : Bool} {s out : State} {before changed : Bool} {went : iface.Went}
    (run : LowerDrain isIp driver now tcp udp s before went out changed) :
    out.sockets.tcp.entries = s.sockets.tcp.entries :=
  run.keeps (Rel := fun a b => b.sockets.tcp.entries = a.sockets.tcp.entries) (fun first next => next.trans first)
    (fun ran => by
      obtain ⟨_, _, same⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj same; rfl)
    fun {a _ _} ran => between_keeps (Holds := fun s => s.sockets.tcp.entries = a.sockets.tcp.entries)
      (Turn := fun s => s.sockets.tcp.entries = a.sockets.tcp.entries) ran rfl (fun clocked => by cases clocked; rfl)
      (fun kept _ turned => (turn_entries turned).trans kept) id id

private theorem until_blocked_entries (frame : TcpPollFrame tcp I) {isIp udpEmpty tcpIdle : Bool} {start out : State}
    {before changed resume : Bool} (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume)
    (held : I start.sockets.tcp) : I out.sockets.tcp := by
  have rounds {a b : State} {x y : Bool} {z : EgressEnd}
      (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) a x b y z) :
      b.sockets.tcp.entries = a.sockets.tcp.entries := by
    induction run with
    | stop ran => exact egress_round_entries ran
    | next ran _ ih => exact ih.trans (egress_round_entries ran)
  obtain ⟨_, _, _, _, ⟨call⟩, run, ended⟩ := run
  have heard := frame.phase.heard (StackEffect.Tx.SettlesInside.of_due call).heard held
  have lookups {a b : State} (turn : LookupsTurn tcp udp a b) (kept : I a.sockets.tcp) : I b.sockets.tcp := by
    cases turn with
    | turn => exact kept
    | told _ _ _ above =>
      obtain ⟨_, _, -, -, rfl⟩ := StackEffect.socket_unblocked_ran above
      exact frame.same kept rfl
  refine EgressEnd.settle_keeps (Holds := fun s => I s.sockets.tcp) {
    place := fun _ => id
    lookups
    textWaits := fun _ kept => frame.same kept rfl
    runTimers := fun _ kept => frame.same kept rfl } ended (frame.same heard ?_)
  exact run.keeps (Rel := fun a b => b.sockets.tcp.entries = a.sockets.tcp.entries) (fun first next => next.trans first)
    lower_drain_entries rounds

namespace TcpPollFrame

/-- The whole egress loop: what the sockets hear and a pull phase are the frame's own; the rounds leave the entries. -/
theorem egress_loop (frame : TcpPollFrame tcp I) {isIp udpEmpty : Bool} {start out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed) (held : I start.sockets.tcp) :
    I out.sockets.tcp :=
  run.keeps (Rel := fun a b => I a.sockets.tcp → I b.sockets.tcp) (fun first rest held => rest (first held))
    (fun pulled => frame.phase.pull_phase pulled) (fun ran => until_blocked_entries frame ran) held

private theorem settle_pending (frame : TcpPollFrame tcp I) {a b : sockets.tcp.TcpSockets TM TE B G C O} {told : Bool}
    (run : sockets.tcp.TcpSockets.settle_pending tcp a = ok (told, b)) (start : I a) : I b := by
  obtain ⟨_, _, sweep, _, ends⟩ := StackEffect.tcpSockets_settle_pending_iff.mp run
  have first := frame.sweep_leaving sweep start
  rcases ends with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact frame.same first rfl

/-- The sweep that ends a poll. -/
theorem finish_egress_poll (frame : TcpPollFrame tcp I) {ss after : Socks} {swept : Bool}
    (run : sockets.upper.SocketSet.finish_egress_poll tcp udp ss = ok (swept, after)) (start : I ss.tcp) :
    I after.tcp := by
  replace run := StackEffect.socketSet_finish_egress_poll_ran run
  obtain ⟨_, _, run, -, -, rfl⟩ := run
  unfold sockets.upper.SocketSet.finish_tcp_poll at run
  split at run
  · obtain ⟨⟨entries, _, _⟩, marks, run⟩ := Library.bind_ok_inv run
    have mid : I { ss.tcp with entries } := by
      have left := (StackEffect.rooms_ended marks).left
      split at left
      · exact frame.forgot left start
      · exact frame.same start left
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨⟨_, _⟩, settle, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact frame.settle_pending settle (frame.same mid rfl)
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact frame.same mid rfl
  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact frame.same start rfl

/-- The end of a poll that takes one frame. -/
theorem finish_poll (frame : TcpPollFrame tcp I) {ss after : Socks} {swept : Bool} {now : U64}
    (run : sockets.upper.SocketSet.finish_poll tcp udp ss now = ok (swept, after)) (start : I ss.tcp) : I after.tcp :=
  let ⟨_, _, sweep⟩ := StackEffect.socketSet_finish_poll_iff.mp run
  frame.finish_egress_poll sweep (frame.same start rfl)

/-- The end of a poll that sends: TCP's reports, then the sweep. -/
theorem end_egress_poll (frame : TcpPollFrame tcp I) {ss after : Socks} {swept : Bool} {now : U64}
    (run : sockets.upper.SocketSet.end_egress_poll tcp udp ss now = ok (swept, after)) (start : I ss.tcp) :
    I after.tcp :=
  let ⟨_, told, sweep⟩ := StackEffect.socketSet_end_egress_poll_keeps run (I := (I ·.tcp)) start fun tell => by
    obtain ⟨_, _, pull, rfl⟩ := StackEffect.socketSet_pull_tcp_iff.mp tell
    exact frame.same (frame.pull_reports pull start) rfl
  frame.finish_egress_poll sweep told

end TcpPollFrame

end StackGlue.Poll
