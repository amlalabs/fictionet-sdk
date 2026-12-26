import TcpLayer.Effect.Tcp.HeldTextWaits
import TcpLayer.Top.Calls.RunTimers
import StackProofs.Top.Glue.PollEgressPathNoticeSpec
import StackProofs.Top.Glue.PollEgressFrame
import StackProofs.Top.Glue.PollClosingRelated
import StackProofs.Top.Glue.PollEntryPrefixPull
import StackProofs.Top.Glue.PollPublicPollJoinPullPhaseNative
import UdpLayer.Top.CheckSources

/-! Unconditional preservation of the TCP and UDP `too_big` option fields
across native egress turn loops, rounds, pull phases, full `EgressLoopRun`,
and the closing sweep (`finish_egress_poll`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

private theorem tcp_egress_done_keeps_host
    {tcp : sockets.TcpMemory TM TE B G C O}
    {before after : sockets.tcp.TcpSockets TM TE B G C O} {sent : Bool}
    (done : sockets.tcp.TcpSockets.egress_done tcp before sent = ok after) :
    after.host = before.host := by
  unfold sockets.tcp.TcpSockets.egress_done at done
  split at done
  · cases Library.ok_inj done; rfl
  · obtain ⟨_, _, done⟩ := Library.bind_ok_inv done
    cases Library.ok_inj done; rfl

/-- Every returned `TcpTurnRun` preserves both `tcp.host.too_big` and
`udp.udp.too_big` unconditionally. -/
theorem tcp_turn_run_keeps_too_big {isIp udpMay : Bool}
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ts : time.Instant} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Sockets} {sent finalSent : Bool} {went : iface.Went}
    (run : TcpTurnRun isIp driver tcp udp ts udpMay s dev set sent s' dev' set' finalSent went) :
    set'.tcp.host.too_big = set.tcp.host.too_big ∧ set'.udp.udp.too_big = set.udp.udp.too_big := by
  induction run with
  | stop _ step | sentIdle step _ _ _ | sentYieldWake step _ _ _ _ | sentYield step _ _ =>
    simpa only using tcp_step_keeps_too_big isIp driver tcp udp step
  | sentMoreWake step _ _ _ _ _ ih | sentMore step _ _ _ ih =>
    obtain ⟨ht1, hu1⟩ := tcp_step_keeps_too_big isIp driver tcp udp step
    obtain ⟨ht2, hu2⟩ := ih
    exact ⟨ht2.trans ht1, hu2.trans hu1⟩

/-- Every returned `UdpTurnRun` preserves both `tcp.host.too_big` and
`udp.udp.too_big` unconditionally. -/
theorem udp_turn_run_keeps_too_big {isIp tcpDue : Bool}
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ts : time.Instant} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Sockets} {sent finalSent : Bool} {went : iface.Went}
    (run : UdpTurnRun isIp driver tcp udp ts tcpDue s dev set sent s' dev' set' finalSent went) :
    set'.tcp.host.too_big = set.tcp.host.too_big ∧ set'.udp.udp.too_big = set.udp.udp.too_big := by
  induction run with
  | stop _ step | sentYield step _ =>
    exact udp_step_keeps_too_big isIp driver tcp udp step
  | sentMore step _ _ ih =>
    obtain ⟨ht1, hu1⟩ := udp_step_keeps_too_big isIp driver tcp udp step
    obtain ⟨ht2, hu2⟩ := ih
    exact ⟨ht2.trans ht1, hu2.trans hu1⟩

/-- Every returned `InterfaceOf.turn` preserves both `tcp.host.too_big` and
`udp.udp.too_big` unconditionally. -/
theorem turn_keeps_too_big {isIp : Bool}
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ts : time.Instant} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Sockets} {tcpDue udpMay changed marked : Bool} {went : iface.Went}
    (hTurn : iface.egress.InterfaceOf.turn isIp driver tcp udp s ts dev set (tcpDue, udpMay) changed =
      ok (went, s', dev', set', marked)) :
    set'.tcp.host.too_big = set.tcp.host.too_big ∧ set'.udp.udp.too_big = set.udp.udp.too_big := by
  unfold iface.egress.InterfaceOf.turn at hTurn
  obtain ⟨firstTcp, _, hTurn⟩ := Library.bind_ok_inv hTurn
  cases firstTcp with
  | true =>
    simp only [↓reduceIte] at hTurn
    obtain ⟨⟨s1, dev1, set1, _, w1⟩, hFirst, hTurn⟩ := Library.bind_ok_inv hTurn
    simp only [Std.uncurry_apply_pair] at hTurn
    have h1 : set1.tcp.host.too_big = set.tcp.host.too_big ∧
        set1.udp.udp.too_big = set.udp.udp.too_big := by
      cases tcpDue with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨-, -, rfl, -⟩ := hFirst
        exact ⟨rfl, rfl⟩
      | true =>
        simp only [↓reduceIte] at hFirst
        obtain ⟨⟨_, _, _, set2, _⟩, hTcp, hFirst⟩ := Library.bind_ok_inv hFirst
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨-, -, rfl, -⟩ := hFirst
        obtain ⟨setMid, _, tcpDone, hRun, hDone, rfl, -⟩ := tcp_turn_to_run hTcp
        have hHost := tcp_egress_done_keeps_host hDone
        obtain ⟨ht, hu⟩ := tcp_turn_run_keeps_too_big hRun
        exact ⟨by dsimp only; rw [hHost]; exact ht, hu⟩
    cases w1 with
    | Sent | Retry | Full =>
      simp only [ok.injEq, Prod.mk.injEq] at hTurn
      obtain ⟨-, -, -, rfl, -⟩ := hTurn
      exact h1
    | Nothing =>
      cases udpMay with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hTurn
        obtain ⟨-, -, -, rfl, -⟩ := hTurn
        exact h1
      | true =>
        simp only [↓reduceIte] at hTurn
        obtain ⟨_, hRun, _⟩ := udp_turn_to_run hTurn
        obtain ⟨ht2, hu2⟩ := udp_turn_run_keeps_too_big hRun
        exact ⟨ht2.trans h1.1, hu2.trans h1.2⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hTurn
    obtain ⟨⟨s1, dev1, set1, _, w1⟩, hFirst, hTurn⟩ := Library.bind_ok_inv hTurn
    simp only [Std.uncurry_apply_pair] at hTurn
    have h1 : set1.tcp.host.too_big = set.tcp.host.too_big ∧
        set1.udp.udp.too_big = set.udp.udp.too_big := by
      cases udpMay with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨-, -, rfl, -⟩ := hFirst
        exact ⟨rfl, rfl⟩
      | true =>
        simp only [↓reduceIte] at hFirst
        obtain ⟨⟨_, _, _, set2, _⟩, hUdp, hFirst⟩ := Library.bind_ok_inv hFirst
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨-, -, rfl, -⟩ := hFirst
        obtain ⟨_, hRun, _⟩ := udp_turn_to_run hUdp
        exact udp_turn_run_keeps_too_big hRun
    cases w1 with
    | Sent | Retry | Full =>
      simp only [ok.injEq, Prod.mk.injEq] at hTurn
      obtain ⟨-, -, -, rfl, -⟩ := hTurn
      exact h1
    | Nothing =>
      cases tcpDue with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hTurn
        obtain ⟨-, -, -, rfl, -⟩ := hTurn
        exact h1
      | true =>
        simp only [↓reduceIte] at hTurn
        obtain ⟨setMid, _, tcpDone, hRun, hDone, rfl, -⟩ := tcp_turn_to_run hTurn
        have hHost := tcp_egress_done_keeps_host hDone
        obtain ⟨ht2, hu2⟩ := tcp_turn_run_keeps_too_big hRun
        exact ⟨by dsimp only; rw [hHost]; exact ht2.trans h1.1, hu2.trans h1.2⟩

/-- Every returned `egressRound` preserves both `tcp.host.too_big` and
`udp.udp.too_big` unconditionally. -/
theorem egress_round_keeps_too_big {isIp udpEmpty tcpIdle : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : State} {changed : Bool} {adv : EgressAdvance State}
    (hRound : egressRound isIp udpEmpty tcpIdle driver now tcp udp s changed = ok adv) :
    match adv with
    | .next out _ =>
      out.sockets.tcp.host.too_big = s.sockets.tcp.host.too_big ∧
      out.sockets.udp.udp.too_big = s.sockets.udp.udp.too_big
    | .stop out _ _ =>
      out.sockets.tcp.host.too_big = s.sockets.tcp.host.too_big ∧
      out.sockets.udp.udp.too_big = s.sockets.udp.udp.too_big := by
  unfold egressRound egressRoundBody at hRound
  obtain ⟨_, _, hRound⟩ := Library.bind_ok_inv hRound
  obtain ⟨due, _, hRound⟩ := Library.bind_ok_inv hRound
  obtain ⟨⟨udpState, waits⟩, hWait, hRound⟩ := Library.bind_ok_inv hRound
  simp only [Std.uncurry_apply_pair] at hRound
  have hUdpEq : udpState = s.sockets.udp := by
    cases udpEmpty with
    | true =>
      simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at hWait
      exact hWait.1.symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hWait
      obtain ⟨_, _, hWait⟩ := Library.bind_ok_inv hWait
      simp only [ok.injEq, Prod.mk.injEq] at hWait
      exact hWait.1.symm
  subst hUdpEq
  by_cases hAct : (due || waits) = true
  · rw [ite_eq_left hAct] at hRound
    obtain ⟨⟨went, iface1, dev1, ss1, marked1⟩, hTurn, hRound⟩ := Library.bind_ok_inv hRound
    simp only [Std.uncurry_apply_pair] at hRound
    obtain ⟨ht1, hu1⟩ := turn_keeps_too_big hTurn
    cases went with
    | Sent | Full | Nothing =>
      cases Library.ok_inj hRound
      exact ⟨ht1, hu1⟩
    | Retry =>
      obtain ⟨⟨lower, st2, dev2⟩, _, hRound⟩ := Library.bind_ok_inv hRound
      simp only [Std.uncurry_apply_pair] at hRound
      cases lower with
      | Retry | Nothing =>
        cases Library.ok_inj hRound
        exact ⟨ht1, hu1⟩
      | Full =>
        obtain ⟨_, pulled, hRound⟩ := Library.bind_ok_inv hRound
        rcases pullAfterRetry_cases pulled with ⟨_, rfl⟩ | ⟨_, _, _, _, _, pull, rfl⟩
        · (cases Library.ok_inj hRound; exact ⟨ht1, hu1⟩)
        · (cases Library.ok_inj hRound; exact ⟨ht1, (udp_pull_all_keeps_too_big udp pull).trans hu1⟩)
      | Sent =>
        obtain ⟨⟨continues, iface3, dev3, marked3⟩, _, hRound⟩ := Library.bind_ok_inv hRound
        simp only [Std.uncurry_apply_pair] at hRound
        obtain ⟨_, pulled, hRound⟩ := Library.bind_ok_inv hRound
        rcases pullAfterRetry_cases pulled with ⟨_, rfl⟩ | ⟨_, _, _, _, _, pull, rfl⟩
        · cases continues <;> (cases Library.ok_inj hRound; exact ⟨ht1, hu1⟩)
        · cases continues <;> (cases Library.ok_inj hRound; exact ⟨ht1, (udp_pull_all_keeps_too_big udp pull).trans hu1⟩)
  · rw [ite_eq_right hAct] at hRound
    cases Library.ok_inj hRound
    exact ⟨rfl, rfl⟩

/-- Every finite round run preserves both `tcp.host.too_big` and
`udp.udp.too_big` unconditionally. -/
theorem until_run_keeps_too_big {isIp udpEmpty tcpIdle : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : State} {before changed : Bool} {ended : EgressEnd}
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) start before out changed ended) :
    out.sockets.tcp.host.too_big = start.sockets.tcp.host.too_big ∧
    out.sockets.udp.udp.too_big = start.sockets.udp.udp.too_big := by
  induction run with
  | stop ran => exact egress_round_keeps_too_big ran
  | next ran _ ih =>
    obtain ⟨ht1, hu1⟩ := egress_round_keeps_too_big ran
    obtain ⟨ht2, hu2⟩ := ih
    exact ⟨ht2.trans ht1, hu2.trans hu1⟩

/-- Every returned `UntilBlockedRun` preserves both `tcp.host.too_big` and
`udp.udp.too_big` unconditionally. -/
theorem until_blocked_keeps_too_big {isIp udpEmpty tcpIdle : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : State} {before changed resume : Bool}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume) :
    out.sockets.tcp.host.too_big = start.sockets.tcp.host.too_big ∧
    out.sockets.udp.udp.too_big = start.sockets.udp.udp.too_big := by
  refine run.keeps {
    lookups := fun turn kept => ?_
    textWaits := fun called kept => ⟨((TcpEffect.held_text_waits_effect _).mp called).too_big.trans kept.1, kept.2⟩
    runTimers := fun called kept => ⟨(TcpTop.run_timers_lesson called).trans kept.1, kept.2⟩ } fun run => ?_
  · cases turn with
    | turn => exact kept
    | told _ _ above =>
      obtain ⟨_, tcpKept, udpKept⟩ := pair_unblocked_socket_eq tcp udp .First .First above
      exact ⟨tcpKept.trans kept.1, udpKept.trans kept.2⟩
  cases run with
  | full _ => exact ⟨rfl, rfl⟩
  | ready _ turns => simpa only using until_run_keeps_too_big turns

/-- A pull phase leaves both path notices alone: Link's notices, the reports and a sync of the sockets do. -/
theorem pull_phase_keeps_too_big {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s final : iface.InterfaceOf R MB} {before after : Sockets} {quiet : Bool}
    (run : iface.InterfaceOf.pull_phase tcp udp s before = ok (quiet, final, after)) :
    after.tcp.host.too_big = before.tcp.host.too_big ∧ after.udp.udp.too_big = before.udp.udp.too_big := by
  obtain ⟨drained, _, heard, pulled, _, calls⟩ := pull_phase_calls run
  have told : heard.tcp.host.too_big = before.tcp.host.too_big ∧ heard.udp.udp.too_big = before.udp.udp.too_big := by
    cases calls.notices with
    | idle _ => exact ⟨rfl, rfl⟩
    | drained _ loop deadline =>
      have ran : Stack.drain_link_up (socketUpper tcp udp) s.stack before = ok (drained, heard) := by
        unfold Stack.drain_link_up
        rw [(StackEffect.drain_link_up_loop_iff ..).2 loop, Std.bind_ok]
        simp only [Std.uncurry_apply_pair, deadline, Std.bind_ok]
      obtain ⟨_, _, _, _, _, _, same⟩ := drain_link_up_replays tcp udp (Inv := fun _ _ _ => True)
        (control := ⟨.First, .Nothing, .Nothing⟩) (by intros; trivial) trivial ran (by intro; intros; trivial)
      exact same
  obtain ⟨_, tcpPulled, udpPulled, _⟩ := pull_transports_facts tcp udp calls.reports
  have synced : after.tcp.host.too_big = pulled.tcp.host.too_big ∧ after.udp.udp.too_big = pulled.udp.udp.too_big := by
    cases calls.sync with
    | same | current _ => exact ⟨rfl, rfl⟩
    | synced _ sync =>
      obtain ⟨_, _, _, _, parts⟩ := sync_sockets_slow_iff.1 sync
      obtain ⟨_, tcpKept, udpKept⟩ := pair_unblocked_socket_eq tcp udp .First .First parts.unblocked
      have checked := UdpLayerTop.check_sources_keeps_too_big _ parts.checks
      exact ⟨tcpKept, udpKept.trans checked⟩
  exact ⟨synced.1.trans (tcpPulled.trans told.1), synced.2.trans (udpPulled.trans told.2)⟩

/-- Every returned `EgressLoopRun` preserves both `tcp.host.too_big` and
`udp.udp.too_big` unconditionally from actual egress entry to the pre-closing
state. -/
theorem egress_loop_keeps_too_big {isIp udpEmpty : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed) :
    out.sockets.tcp.host.too_big = start.sockets.tcp.host.too_big ∧
    out.sockets.udp.udp.too_big = start.sockets.udp.udp.too_big :=
  run.keeps (Rel := fun a b : State => b.sockets.tcp.host.too_big = a.sockets.tcp.host.too_big ∧
      b.sockets.udp.udp.too_big = a.sockets.udp.udp.too_big)
    (fun first next => ⟨next.1.trans first.1, next.2.trans first.2⟩) pull_phase_keeps_too_big until_blocked_keeps_too_big

/-- Empty TCP and UDP `too_big` notices at egress entry remain empty at the
pre-closing state after any successful native egress loop. -/
theorem egress_loop_keeps_empty_notices {isIp udpEmpty : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed)
    (quiet : start.sockets.tcp.host.too_big = none ∧ start.sockets.udp.udp.too_big = none) :
    out.sockets.tcp.host.too_big = none ∧ out.sockets.udp.udp.too_big = none := by
  obtain ⟨ht, hu⟩ := egress_loop_keeps_too_big run
  exact ⟨ht.trans quiet.1, hu.trans quiet.2⟩

/-- Composing any returned `EgressLoopRun` with the actual closing sweep
(`finish_egress_poll`) preserves both `tcp.host.too_big` and `udp.udp.too_big`
under `RowsLawful`. -/
theorem egress_and_closing_keep_too_big {isIp udpEmpty : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start mid : State} {after : Sockets} {before changed swept : Bool}
    (rowsLaw : RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start mid before changed)
    (sweep : sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, after)) :
    after.tcp.host.too_big = start.sockets.tcp.host.too_big ∧
    after.udp.udp.too_big = start.sockets.udp.udp.too_big := by
  obtain ⟨ht1, hu1⟩ := egress_loop_keeps_too_big run
  obtain ⟨ht2, hUdpEq⟩ := finish_egress_poll_keeps_too_big rowsLaw sweep
  exact ⟨ht2.trans ht1, (congrArg (fun u => u.udp.too_big) hUdpEq).trans hu1⟩

/-- Empty TCP and UDP `too_big` notices at egress entry remain empty after the
closing sweep under `RowsLawful`. -/
theorem egress_and_closing_keep_empty_notices {isIp udpEmpty : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start mid : State} {after : Sockets} {before changed swept : Bool}
    (rowsLaw : RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start mid before changed)
    (sweep : sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, after))
    (quiet : start.sockets.tcp.host.too_big = none ∧ start.sockets.udp.udp.too_big = none) :
    after.tcp.host.too_big = none ∧ after.udp.udp.too_big = none := by
  obtain ⟨ht, hu⟩ := egress_and_closing_keep_too_big rowsLaw run sweep
  exact ⟨ht.trans quiet.1, hu.trans quiet.2⟩

#print axioms tcp_turn_run_keeps_too_big
#print axioms udp_turn_run_keeps_too_big
#print axioms turn_keeps_too_big
#print axioms egress_round_keeps_too_big
#print axioms until_run_keeps_too_big
#print axioms until_blocked_keeps_too_big
#print axioms pull_phase_keeps_too_big
#print axioms egress_loop_keeps_too_big
#print axioms egress_loop_keeps_empty_notices
#print axioms egress_and_closing_keep_too_big
#print axioms egress_and_closing_keep_empty_notices

end StackGlue.Poll
