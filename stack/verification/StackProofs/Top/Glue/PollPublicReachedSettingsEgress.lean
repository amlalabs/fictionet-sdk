import StackProofs.Top.Glue.PollPublicReachedSettingsFrame
import StackProofs.Top.Glue.PollEgressFrame
import StackProofs.Top.Glue.PollUdpRetryClock
import StackProofs.Top.Glue.PollRankComposeCore
import StackProofs.Top.Glue.PollRankTcp
import StackProofs.Top.Glue.PollRankUdpFrame

/-! # The egress loop and the closing sweep of a poll, for a fact about the TCP entries

No step of egress writes an entry. The sweep is the one `TcpEntriesFrame` names. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {I : sockets.tcp.TcpSockets TM TE B G C O → Prop}

private theorem tcp_step_entries {isIp : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Socks}
    {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set = ok (went, s', dev', set')) :
    set'.tcp.entries = set.tcp.entries := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨tis, _, host⟩, _, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases tis with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; rfl
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
      simp only [uncurry_apply_pair] at step
      unfold iface.egress.InterfaceOf.send_tcp_ip at sent
      obtain ⟨⟨lent, _⟩, -, sent⟩ := Library.bind_ok_inv sent
      simp only [uncurry_apply_pair] at sent
      cases lent with
      | none =>
        simp only [ok.injEq, Prod.mk.injEq] at sent; obtain ⟨-, -, rfl, -⟩ := sent
        split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; rfl)
      | some _ =>
        obtain ⟨⟨_, _, _⟩, -, sent⟩ := Library.bind_ok_inv sent
        simp only [uncurry_apply_pair] at sent
        obtain ⟨_, -, sent⟩ := Library.bind_ok_inv sent
        simp only [ok.injEq, Prod.mk.injEq] at sent; obtain ⟨-, -, rfl, -⟩ := sent
        split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; rfl)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨tis, _, host⟩, _, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases tis with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; rfl
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
      simp only [uncurry_apply_pair] at step
      unfold iface.egress.InterfaceOf.send_tcp_eth at sent
      obtain ⟨⟨lent, _⟩, -, sent⟩ := Library.bind_ok_inv sent
      simp only [uncurry_apply_pair] at sent
      cases lent with
      | none =>
        simp only [ok.injEq, Prod.mk.injEq] at sent; obtain ⟨-, -, rfl, -⟩ := sent
        split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; rfl)
      | some _ =>
        obtain ⟨⟨_, _, _⟩, -, sent⟩ := Library.bind_ok_inv sent
        simp only [uncurry_apply_pair] at sent
        obtain ⟨_, -, sent⟩ := Library.bind_ok_inv sent
        simp only [ok.injEq, Prod.mk.injEq] at sent; obtain ⟨-, -, rfl, -⟩ := sent
        split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; rfl)

private theorem tcp_turn_run_entries {isIp udpMay : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Socks} {sent finalSent : Bool} {went : iface.Went}
    (run : TcpTurnRun isIp driver tcp udp now udpMay s dev set sent s' dev' set' finalSent went) :
    set'.tcp.entries = set.tcp.entries := by
  induction run with
  | stop _ step | sentYield step _ _ => exact tcp_step_entries step
  | sentIdle step _ _ _ | sentYieldWake step _ _ _ _ => have kept := tcp_step_entries step; exact kept
  | sentMore step _ _ _ ih => exact ih.trans (tcp_step_entries step)
  | sentMoreWake step _ _ _ _ _ ih => have kept := tcp_step_entries step; exact ih.trans kept

private theorem udp_turn_run_entries {isIp tcpDue : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Socks} {sent finalSent : Bool} {went : iface.Went}
    (run : UdpTurnRun isIp driver tcp udp now tcpDue s dev set sent s' dev' set' finalSent went) :
    set'.tcp.entries = set.tcp.entries := by
  induction run with
  | stop _ step | sentYield step _ => rw [udp_step_keeps_tcp isIp driver tcp udp step]
  | sentMore step _ _ ih => exact ih.trans (by rw [udp_step_keeps_tcp isIp driver tcp udp step])

private theorem tcp_turn_entries {isIp udpMay changed changed' : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (run : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp s now dev set udpMay changed =
      ok (went, s', dev', set', changed')) : set'.tcp.entries = set.tcp.entries := by
  obtain ⟨setMid, _, tcpDone, turns, done, rfl, -⟩ := tcp_turn_to_run run
  refine Eq.trans ?_ (tcp_turn_run_entries turns)
  unfold sockets.tcp.TcpSockets.egress_done at done
  split at done
  · cases Library.ok_inj done; rfl
  · obtain ⟨_, _, done⟩ := Library.bind_ok_inv done
    cases Library.ok_inj done; rfl

private theorem turn_entries {isIp : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Socks}
    {tcpDue udpMay changed marked : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.turn isIp driver tcp udp s now dev set (tcpDue, udpMay) changed =
      ok (went, s', dev', set', marked)) : set'.tcp.entries = set.tcp.entries := by
  unfold iface.egress.InterfaceOf.turn at run
  obtain ⟨firstTcp, _, run⟩ := Library.bind_ok_inv run
  cases firstTcp with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨s1, dev1, set1, _, w1⟩, first, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have h1 : set1.tcp.entries = set.tcp.entries := by
      cases tcpDue with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨-, -, rfl, -⟩ := first; rfl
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
    have h1 : set1.tcp.entries = set.tcp.entries := by
      cases udpMay with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨-, -, rfl, -⟩ := first; rfl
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
    | .next out _ | .stop out _ _ => out.sockets.tcp.entries = s.sockets.tcp.entries := by
  unfold egressRound egressRoundBody at round
  obtain ⟨_, _, round⟩ := Library.bind_ok_inv round
  obtain ⟨due, _, round⟩ := Library.bind_ok_inv round
  obtain ⟨⟨_, waits⟩, _, round⟩ := Library.bind_ok_inv round
  simp only [uncurry_apply_pair] at round
  by_cases active : (due || waits) = true
  · rw [ite_eq_left active] at round
    obtain ⟨⟨went, iface1, dev1, ss1, marked1⟩, turn, round⟩ := Library.bind_ok_inv round
    simp only [uncurry_apply_pair] at round
    have h1 : ss1.tcp.entries = s.sockets.tcp.entries := by
      have kept := turn_entries turn
      exact kept
    cases went with
    | Sent | Nothing | Full => cases Library.ok_inj round; exact h1
    | Retry =>
      obtain ⟨⟨lower, st2, dev2⟩, _, round⟩ := Library.bind_ok_inv round
      simp only [uncurry_apply_pair] at round
      cases lower with
      | Retry | Nothing | Full => cases Library.ok_inj round; exact h1
      | Sent =>
        obtain ⟨⟨continues, iface3, dev3, marked3⟩, _, round⟩ := Library.bind_ok_inv round
        simp only [uncurry_apply_pair] at round
        cases continues with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at round
          cases Library.ok_inj round; exact h1
        | true =>
          simp only [↓reduceIte] at round
          obtain ⟨tcpFirst, _, round⟩ := Library.bind_ok_inv round
          cases tcpFirst with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at round
            cases Library.ok_inj round; exact h1
          | true =>
            simp only [↓reduceIte] at round
            obtain ⟨_, _, round⟩ := Library.bind_ok_inv round
            obtain ⟨_, _, round⟩ := Library.bind_ok_inv round
            cases Library.ok_inj round; exact h1
  · rw [ite_eq_right active] at round
    cases Library.ok_inj round; rfl

private theorem until_blocked_entries {isIp udpEmpty tcpIdle : Bool} {start out : State} {before changed resume : Bool}
    (run : UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume) :
    out.sockets.tcp.entries = start.sockets.tcp.entries := by
  have rounds {a b : State} {x y z : Bool}
      (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) a x b y z) :
      b.sockets.tcp.entries = a.sockets.tcp.entries := by
    induction run with
    | stop ran => exact egress_round_entries ran
    | next ran _ ih => exact ih.trans (egress_round_entries ran)
  cases run with
  | full _ => rfl
  | ready _ turns => have kept := rounds turns; exact kept

private theorem pull_after_retry_entries {s : State} {ready : Socks} (run : pullAfterRetry udp s = ok ready) :
    ready.tcp.entries = s.sockets.tcp.entries := by
  unfold pullAfterRetry at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run; rfl
  · cases Library.ok_inj run; rfl

/-- The whole egress loop leaves the TCP entries. -/
theorem egress_loop_tcp_entries {isIp udpEmpty : Bool} {start out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed) :
    out.sockets.tcp.entries = start.sockets.tcp.entries := by
  obtain ⟨tcpIdle, mid, resume, _, blocking, tail⟩ := run
  have again {a b : State} (run : ResumeRun driver now tcp udp isIp udpEmpty tcpIdle a b) :
      b.sockets.tcp.entries = a.sockets.tcp.entries := by
    induction run with
    | @stop st _ ready _ pulled phase =>
      exact (until_blocked_entries (egress_phase_to_run (start := { st with sockets := ready }) phase)).trans
        (pull_after_retry_entries pulled)
    | @again st _ _ ready _ pulled phase _ ih =>
      exact ih.trans ((until_blocked_entries
        (egress_phase_to_run (start := { st with sockets := ready }) phase)).trans (pull_after_retry_entries pulled))
  cases resume with
  | false => cases tail; exact until_blocked_entries blocking
  | true => exact (again tail).trans (until_blocked_entries blocking)

namespace TcpEntriesFrame

private theorem settle_pending (frame : TcpEntriesFrame tcp I) {a b : sockets.tcp.TcpSockets TM TE B G C O}
    (run : sockets.tcp.TcpSockets.settle_pending tcp a = ok b) (start : I a) : I b := by
  unfold sockets.tcp.TcpSockets.settle_pending at run
  obtain ⟨⟨_, mid⟩, sweep, run⟩ := Library.bind_ok_inv run
  have first := frame.sweep sweep start
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · cases Library.ok_inj run; exact frame.same first rfl
  · split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run; exact frame.same first rfl
    · cases Library.ok_inj run; exact frame.same first rfl

/-- The sweep that ends a poll. -/
theorem finish_egress_poll (frame : TcpEntriesFrame tcp I) {ss after : Socks} {swept : Bool}
    (run : sockets.upper.SocketSet.finish_egress_poll tcp udp ss = ok (swept, after)) (start : I ss.tcp) :
    I after.tcp := by
  unfold sockets.upper.SocketSet.finish_egress_poll at run
  split at run
  · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨_, settle, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact frame.settle_pending settle (frame.same start rfl)
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact frame.same start rfl
  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact frame.same start rfl

end TcpEntriesFrame

#print axioms egress_loop_tcp_entries
#print axioms TcpEntriesFrame.finish_egress_poll

end StackGlue.Poll
