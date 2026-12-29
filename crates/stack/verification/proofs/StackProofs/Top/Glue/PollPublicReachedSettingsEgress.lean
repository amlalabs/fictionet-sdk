import StackProofs.Effect.Sockets.PullTransports
import StackProofs.Effect.Sockets.EndEgressPoll
import StackProofs.Effect.Sockets.FinishPoll
import StackProofs.Top.Glue.PollPublicReachedSettingsTable
import StackProofs.Top.Glue.PollEgressPhase
import StackProofs.Top.Glue.PollTcpTurn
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

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {I : sockets.tcp.TcpSockets TM TE B G C O → Prop}

private theorem tcp_step_entries {isIp : Bool} {s s' : ifaceOn! lm im} {dev dev' : D} {set set' : Socks}
    {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set')) :
    TcpEntriesSame set'.tcp set.tcp := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨tis, _, host⟩, _, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases tis with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact ⟨rfl, rfl, rfl⟩
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
      simp only [uncurry_apply_pair] at step
      cases StackEffect.Tx.SendTcpIp.of_run sent with
      | refused _ =>
        split at step <;>
          (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact ⟨rfl, rfl, rfl⟩)
      | sent _ _ _ =>
        split at step <;>
          (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact ⟨rfl, rfl, rfl⟩)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨tis, _, host⟩, _, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases tis with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact ⟨rfl, rfl, rfl⟩
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
      simp only [uncurry_apply_pair] at step
      cases StackEffect.Tx.SendTcpEth.of_run sent with
      | refused _ | sent _ _ _ =>
        split at step <;>
          (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact ⟨rfl, rfl, rfl⟩)

private theorem tcp_turn_run_entries {isIp udpMay : Bool} {s s' : ifaceOn! lm im} {dev dev' : D}
    {set set' : Socks} {sent finalSent : Bool} {went : iface.Went}
    (run : TcpTurnRun isIp driver tcp udp now udpMay s dev set sent s' dev' set' finalSent went) :
    TcpEntriesSame set'.tcp set.tcp := by
  induction run with
  | stop _ step | sentYield step _ _ => exact tcp_step_entries step
  | sentIdle step _ _ _ | sentYieldWake step _ _ _ _ =>
    have kept := tcp_step_entries step; exact ⟨kept.entries, kept.receive, kept.send⟩
  | sentMore step _ _ _ ih => exact ih.trans (tcp_step_entries step)
  | sentMoreWake step _ _ _ _ _ ih =>
    have kept := tcp_step_entries step; exact ih.trans ⟨kept.entries, kept.receive, kept.send⟩

private theorem udp_turn_run_entries {isIp tcpDue : Bool} {s s' : ifaceOn! lm im} {dev dev' : D}
    {set set' : Socks} {sent finalSent : Bool} {went : iface.Went}
    (run : UdpTurnRun isIp driver tcp udp now tcpDue s dev set sent s' dev' set' finalSent went) :
    TcpEntriesSame set'.tcp set.tcp := by
  induction run with
  | stop _ step | sentYield step _ => rw [udp_step_keeps_tcp isIp driver tcp udp step]
  | sentMore step _ _ ih => exact ih.trans (by rw [udp_step_keeps_tcp isIp driver tcp udp step])

private theorem tcp_turn_entries {isIp udpMay changed changed' : Bool} {s s' : ifaceOn! lm im} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (run : iface.egress.InterfaceOf.tcp_turn isIp lm.mem im.mem driver tcp udp s now dev set udpMay changed =
      ok (went, s', dev', set', changed')) : TcpEntriesSame set'.tcp set.tcp := by
  obtain ⟨setMid, _, tcpDone, turns, done, rfl, -⟩ := tcp_turn_to_run run
  refine TcpEntriesSame.trans ?_ (tcp_turn_run_entries turns)
  unfold sockets.tcp.TcpSockets.egress_done at done
  split at done
  · cases Library.ok_inj done; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, _, done⟩ := Library.bind_ok_inv done
    cases Library.ok_inj done; exact ⟨rfl, rfl, rfl⟩

private theorem turn_entries {isIp : Bool} {s s' : ifaceOn! lm im} {dev dev' : D} {set set' : Socks}
    {tcpDue udpMay changed marked : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.turn isIp lm.mem im.mem driver tcp udp s now dev set (tcpDue, udpMay) changed =
      ok (went, s', dev', set', marked)) : TcpEntriesSame set'.tcp set.tcp := by
  unfold iface.egress.InterfaceOf.turn at run
  obtain ⟨firstTcp, _, run⟩ := Library.bind_ok_inv run
  cases firstTcp with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨s1, dev1, set1, _, w1⟩, first, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have h1 : TcpEntriesSame set1.tcp set.tcp := by
      cases tcpDue with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨-, -, rfl, -⟩ := first; exact ⟨rfl, rfl, rfl⟩
      | true =>
        simp only [↓reduceIte] at first
        obtain ⟨⟨_, _, _, _, _⟩, turn, first⟩ := Library.bind_ok_inv first
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨-, -, rfl, -⟩ := first
        exact tcp_turn_entries turn
    cases w1 with
    | Sent | Retry | Full =>
      simp only [ok.injEq, Prod.mk.injEq] at run; obtain ⟨-, -, -, rfl, -⟩ := run; exact h1
    | Nothing =>
      cases udpMay with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
        obtain ⟨-, -, -, rfl, -⟩ := run; exact h1
      | true =>
        simp only [↓reduceIte] at run
        obtain ⟨_, turns, _⟩ := udp_turn_to_run run
        exact (udp_turn_run_entries turns).trans h1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨⟨s1, dev1, set1, _, w1⟩, first, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have h1 : TcpEntriesSame set1.tcp set.tcp := by
      cases udpMay with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨-, -, rfl, -⟩ := first; exact ⟨rfl, rfl, rfl⟩
      | true =>
        simp only [↓reduceIte] at first
        obtain ⟨⟨_, _, _, _, _⟩, turn, first⟩ := Library.bind_ok_inv first
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨-, -, rfl, -⟩ := first
        obtain ⟨_, turns, _⟩ := udp_turn_to_run turn
        exact udp_turn_run_entries turns
    cases w1 with
    | Sent | Retry | Full =>
      simp only [ok.injEq, Prod.mk.injEq] at run; obtain ⟨-, -, -, rfl, -⟩ := run; exact h1
    | Nothing =>
      cases tcpDue with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
        obtain ⟨-, -, -, rfl, -⟩ := run; exact h1
      | true =>
        simp only [↓reduceIte] at run
        exact (tcp_turn_entries run).trans h1

private theorem egress_round_entries {isIp udpEmpty tcpIdle : Bool} {s : State} {changed : Bool}
    {adv : EgressAdvance State}
    (round : egressRound isIp udpEmpty tcpIdle driver now tcp udp s changed = ok adv) :
    match adv with
    | .next out _ | .stop out _ _ => TcpEntriesSame out.sockets.tcp s.sockets.tcp := by
  unfold egressRound egressRoundBody at round
  obtain ⟨_, _, round⟩ := Library.bind_ok_inv round
  obtain ⟨due, _, round⟩ := Library.bind_ok_inv round
  obtain ⟨⟨_, waits⟩, _, round⟩ := Library.bind_ok_inv round
  simp only [uncurry_apply_pair] at round
  by_cases active : (due || waits) = true
  · rw [ite_eq_left active] at round
    obtain ⟨⟨went, iface1, dev1, ss1, marked1⟩, turn, round⟩ := Library.bind_ok_inv round
    simp only [uncurry_apply_pair] at round
    have h1 : TcpEntriesSame ss1.tcp s.sockets.tcp := by
      have kept := turn_entries turn
      exact ⟨kept.entries, kept.receive, kept.send⟩
    cases went with
    | Sent | Full | Nothing => cases Library.ok_inj round; exact h1
    | Retry =>
      obtain ⟨⟨lower, st2, dev2⟩, _, round⟩ := Library.bind_ok_inv round
      simp only [uncurry_apply_pair] at round
      cases lower with
      | Retry | Nothing => cases Library.ok_inj round; exact h1
      | Full =>
        obtain ⟨_, pulled, round⟩ := Library.bind_ok_inv round
        rcases pullAfterRetry_cases pulled with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;>
          (cases Library.ok_inj round; exact h1)
      | Sent =>
        obtain ⟨⟨continues, iface3, dev3, marked3⟩, _, round⟩ := Library.bind_ok_inv round
        simp only [uncurry_apply_pair] at round
        obtain ⟨_, pulled, round⟩ := Library.bind_ok_inv round
        rcases pullAfterRetry_cases pulled with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;>
          cases continues <;> (cases Library.ok_inj round; exact h1)
  · rw [ite_eq_right active] at round
    cases Library.ok_inj round; exact ⟨rfl, rfl, rfl⟩

private theorem until_blocked_entries {isIp udpEmpty tcpIdle : Bool} {start out : State} {before changed resume : Bool}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume) :
    TcpEntriesSame out.sockets.tcp start.sockets.tcp := by
  have rounds {a b : State} {x y : Bool} {z : EgressEnd}
      (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) a x b y z) :
      TcpEntriesSame b.sockets.tcp a.sockets.tcp := by
    induction run with
    | stop ran => exact egress_round_entries ran
    | next ran _ ih => exact ih.trans (egress_round_entries ran)
  refine run.keeps {
    lookups := fun turn kept => match turn with
      | .turn .. => kept
      | .told _ _ above => by
        obtain ⟨_, _, -, -, rfl⟩ := StackEffect.socket_unblocked_ran above
        exact ⟨kept.entries, kept.receive, kept.send⟩
    textWaits := fun _ kept => ⟨kept.entries, kept.receive, kept.send⟩
    runTimers := fun _ kept => ⟨kept.entries, kept.receive, kept.send⟩ } fun run => ?_
  cases run with
  | full _ => exact ⟨rfl, rfl, rfl⟩
  | ready _ turns => have kept := rounds turns; exact ⟨kept.entries, kept.receive, kept.send⟩

namespace TcpPollFrame

/-- The whole egress loop: a phase leaves the entries, and a pull phase is the frame's own. -/
theorem egress_loop (frame : TcpPollFrame tcp I) {isIp udpEmpty : Bool} {start out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed) (held : I start.sockets.tcp) :
    I out.sockets.tcp :=
  run.keeps (Rel := fun a b => I a.sockets.tcp → I b.sockets.tcp) (fun first rest held => rest (first held))
    (fun pulled => frame.phase.pull_phase pulled) (fun ran held => frame.same held (until_blocked_entries ran)) held

private theorem settle_pending (frame : TcpPollFrame tcp I) {a b : sockets.tcp.TcpSockets TM TE B G C O} {told : Bool}
    (run : sockets.tcp.TcpSockets.settle_pending tcp a = ok (told, b)) (start : I a) : I b := by
  obtain ⟨_, _, sweep, _, ends⟩ := StackEffect.tcpSockets_settle_pending_iff.mp run
  have first := frame.sweep_leaving sweep start
  rcases ends with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact frame.same first ⟨rfl, rfl, rfl⟩

/-- The sweep that ends a poll. -/
theorem finish_egress_poll (frame : TcpPollFrame tcp I) {ss after : Socks} {swept : Bool}
    (run : sockets.upper.SocketSet.finish_egress_poll tcp udp ss = ok (swept, after)) (start : I ss.tcp) :
    I after.tcp := by
  unfold sockets.upper.SocketSet.finish_egress_poll at run
  split at run
  · obtain ⟨⟨entries, _, _⟩, marks, run⟩ := Library.bind_ok_inv run
    have mid : I { ss.tcp with entries } := by
      have left := (StackEffect.rooms_ended marks).left
      split at left
      · exact frame.forgot left start
      · exact frame.same start ⟨left, rfl, rfl⟩
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨⟨_, _⟩, settle, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact frame.settle_pending settle (frame.same mid ⟨rfl, rfl, rfl⟩)
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact frame.same mid ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact frame.same start ⟨rfl, rfl, rfl⟩

/-- The end of a poll that takes one frame. -/
theorem finish_poll (frame : TcpPollFrame tcp I) {ss after : Socks} {swept : Bool} {now : U64}
    (run : sockets.upper.SocketSet.finish_poll tcp udp ss now = ok (swept, after)) (start : I ss.tcp) : I after.tcp :=
  let ⟨_, _, sweep⟩ := StackEffect.socketSet_finish_poll_iff.mp run
  frame.finish_egress_poll sweep (frame.same start ⟨rfl, rfl, rfl⟩)

/-- The end of a poll that sends: TCP's reports, then the sweep. -/
theorem end_egress_poll (frame : TcpPollFrame tcp I) {ss after : Socks} {swept : Bool} {now : U64}
    (run : sockets.upper.SocketSet.end_egress_poll tcp udp ss now = ok (swept, after)) (start : I ss.tcp) :
    I after.tcp :=
  let ⟨_, told, sweep⟩ := StackEffect.socketSet_end_egress_poll_keeps run (I := (I ·.tcp)) start fun tell => by
    obtain ⟨_, _, pull, rfl⟩ := StackEffect.socketSet_pull_tcp_iff.mp tell
    exact frame.same (frame.pull_reports pull start) ⟨rfl, rfl, rfl⟩
  frame.finish_egress_poll sweep told

end TcpPollFrame

end StackGlue.Poll
