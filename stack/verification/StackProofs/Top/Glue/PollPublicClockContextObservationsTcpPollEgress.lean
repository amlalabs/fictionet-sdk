import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpPollPull
import StackProofs.Top.Glue.PollEgressFrame
import StackProofs.Top.Glue.PollUdpRetryClock
import StackProofs.Top.Glue.PollRankComposeCore
import StackProofs.Top.Glue.PollRankTcp
import StackProofs.Top.Glue.PollRankUdpFrame

/-! # The TCP half of the socket set through egress -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- A step of egress keeps the TCP sockets as a poll does, and the stack's clock. -/
structure EgressTcpPolled (tcp : sockets.TcpMemory TM TE B G C O) (before : iface.InterfaceOf R MB) (socks : Socks)
    (after : iface.InterfaceOf R MB) (out : Socks) : Prop where
  clock : after.stack.last_now = before.stack.last_now
  tcp : before.stack.last_now ≤ facade.MAX_INSTANT_MS → TcpSocketsPolled tcp socks.tcp out.tcp

theorem EgressTcpPolled.trans {a b c : iface.InterfaceOf R MB} {x y z : Socks}
    (first : EgressTcpPolled tcp a x b y) (second : EgressTcpPolled tcp b y c z) : EgressTcpPolled tcp a x c z :=
  ⟨second.clock.trans first.clock, fun bound =>
    (first.tcp bound).trans (second.tcp (by rw [first.clock]; exact bound))⟩

theorem EgressTcpPolled.of_tcp {a b : iface.InterfaceOf R MB} {x y : Socks}
    (clock : b.stack.last_now = a.stack.last_now) (same : y.tcp = x.tcp) : EgressTcpPolled tcp a x b y :=
  ⟨clock, fun _ => .of_eq same⟩

/-- A change of the TCP marks and times alone. -/
theorem EgressTcpPolled.marks {a : iface.InterfaceOf R MB} {x y : Socks}
    (host : y.tcp.host = x.tcp.host) (count : y.tcp.count = x.tcp.count) (entries : y.tcp.entries = x.tcp.entries)
    (pending : y.tcp.pending = x.tcp.pending) : EgressTcpPolled tcp a x a y :=
  ⟨rfl, fun _ => .of_host count entries pending (by rw [host]; exact id)⟩

private theorem lower_drain_polled {s out : Stack R MB} {dev outDev : D} {before continues marked : Bool}
    (run : LowerDrain driver now s dev before out outDev continues marked) : out.last_now = s.last_now :=
  lower_drain_keeps_last_now_of_step (fun _ _ _ _ _ step => (lower_step_keeps_last_now driver now step).1) run

variable (tcpRows : RowsLawful
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
include tcpRows

private theorem tcp_step_polled {isIp : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Socks}
    {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set = ok (went, s', dev', set')) :
    EgressTcpPolled tcp s set s' set' := by
  refine ⟨(tcp_step_keeps_udp isIp driver tcp udp step).2, fun bound => ?_⟩
  have low := stack_time_low bound
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨tis, _, host⟩, prepared, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    unfold tx.Stack.prepare_tcp_ip at prepared
    obtain ⟨⟨unit, mid⟩, native, prepared⟩ := Library.bind_ok_inv prepared
    have idle (start : TcpHostIdle tcp.fictionet_layer_tcpmemoryMemoryInst set.tcp.host) :=
      start.prepare tcpRows low native
    cases unit with
    | none =>
      obtain ⟨rfl, tail⟩ := Library.ok_pair_inj prepared
      obtain ⟨-, rfl⟩ := Prod.mk.inj tail
      simp only [ok.injEq, Prod.mk.injEq] at step
      obtain ⟨-, -, -, rfl⟩ := step
      exact .of_host rfl rfl rfl fun start => (idle start).2
    | some unit =>
      have fields : set'.tcp.count = set.tcp.count ∧ set'.tcp.entries = set.tcp.entries ∧
          set'.tcp.pending = set.tcp.pending := by
        cases tis with
        | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact ⟨rfl, rfl, rfl⟩
        | Emit _ =>
          obtain ⟨⟨_, _, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
          simp only [uncurry_apply_pair] at step
          unfold iface.egress.InterfaceOf.send_tcp_ip at sent
          obtain ⟨⟨lent, _⟩, -, sent⟩ := Library.bind_ok_inv sent
          simp only [uncurry_apply_pair] at sent
          cases lent with
          | none =>
            simp only [ok.injEq, Prod.mk.injEq] at sent; obtain ⟨-, -, rfl, -⟩ := sent
            split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact ⟨rfl, rfl, rfl⟩)
          | some _ =>
            obtain ⟨⟨_, _, _⟩, -, sent⟩ := Library.bind_ok_inv sent
            simp only [uncurry_apply_pair] at sent
            obtain ⟨_, -, sent⟩ := Library.bind_ok_inv sent
            simp only [ok.injEq, Prod.mk.injEq] at sent; obtain ⟨-, -, rfl, -⟩ := sent
            split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact ⟨rfl, rfl, rfl⟩)
      exact .of_host fields.1 fields.2.1 fields.2.2 fun start => by cases (idle start).1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨tis, _, host⟩, prepared, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    unfold tx.Stack.prepare_tcp_eth at prepared
    obtain ⟨⟨unit, mid⟩, native, prepared⟩ := Library.bind_ok_inv prepared
    have idle (start : TcpHostIdle tcp.fictionet_layer_tcpmemoryMemoryInst set.tcp.host) :=
      start.prepare tcpRows low native
    cases unit with
    | none =>
      obtain ⟨rfl, tail⟩ := Library.ok_pair_inj prepared
      obtain ⟨-, rfl⟩ := Prod.mk.inj tail
      simp only [ok.injEq, Prod.mk.injEq] at step
      obtain ⟨-, -, -, rfl⟩ := step
      exact .of_host rfl rfl rfl fun start => (idle start).2
    | some unit =>
      have fields : set'.tcp.count = set.tcp.count ∧ set'.tcp.entries = set.tcp.entries ∧
          set'.tcp.pending = set.tcp.pending := by
        cases tis with
        | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact ⟨rfl, rfl, rfl⟩
        | Emit _ =>
          obtain ⟨⟨_, _, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
          simp only [uncurry_apply_pair] at step
          unfold iface.egress.InterfaceOf.send_tcp_eth at sent
          obtain ⟨⟨lent, _⟩, -, sent⟩ := Library.bind_ok_inv sent
          simp only [uncurry_apply_pair] at sent
          cases lent with
          | none =>
            simp only [ok.injEq, Prod.mk.injEq] at sent; obtain ⟨-, -, rfl, -⟩ := sent
            split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact ⟨rfl, rfl, rfl⟩)
          | some _ =>
            obtain ⟨⟨_, _, _⟩, -, sent⟩ := Library.bind_ok_inv sent
            simp only [uncurry_apply_pair] at sent
            obtain ⟨_, -, sent⟩ := Library.bind_ok_inv sent
            simp only [ok.injEq, Prod.mk.injEq] at sent; obtain ⟨-, -, rfl, -⟩ := sent
            split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact ⟨rfl, rfl, rfl⟩)
      exact .of_host fields.1 fields.2.1 fields.2.2 fun start => by cases (idle start).1

private theorem tcp_turn_run_polled {isIp udpMay : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Socks} {sent finalSent : Bool} {went : iface.Went}
    (run : TcpTurnRun isIp driver tcp udp now udpMay s dev set sent s' dev' set' finalSent went) :
    EgressTcpPolled tcp s set s' set' := by
  induction run with
  | stop _ step | sentYield step _ _ => exact tcp_step_polled tcpRows step
  | sentIdle step _ _ _ | sentYieldWake step _ _ _ _ =>
    exact (tcp_step_polled tcpRows step).trans (.marks rfl rfl rfl rfl)
  | sentMore step _ _ _ ih => exact (tcp_step_polled tcpRows step).trans ih
  | sentMoreWake step _ _ _ _ _ ih =>
    exact (tcp_step_polled tcpRows step).trans (EgressTcpPolled.trans (by exact .marks rfl rfl rfl rfl) ih)

omit tcpRows in
private theorem udp_turn_run_polled {isIp tcpDue : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Socks} {sent finalSent : Bool} {went : iface.Went}
    (run : UdpTurnRun isIp driver tcp udp now tcpDue s dev set sent s' dev' set' finalSent went) :
    EgressTcpPolled tcp s set s' set' := by
  induction run with
  | stop _ step | sentYield step _ =>
    exact .of_tcp (udp_step_keeps_clock step) (udp_step_keeps_tcp isIp driver tcp udp step)
  | sentMore step _ _ ih =>
    exact (EgressTcpPolled.of_tcp (udp_step_keeps_clock step) (udp_step_keeps_tcp isIp driver tcp udp step)).trans ih

private theorem tcp_turn_polled {isIp udpMay changed changed' : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (run : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp s now dev set udpMay changed =
      ok (went, s', dev', set', changed')) : EgressTcpPolled tcp s set s' set' := by
  obtain ⟨setMid, _, tcpDone, turns, done, rfl, -⟩ := tcp_turn_to_run run
  refine (tcp_turn_run_polled tcpRows turns).trans ?_
  unfold sockets.tcp.TcpSockets.egress_done at done
  split at done
  · cases Library.ok_inj done; exact .marks rfl rfl rfl rfl
  · obtain ⟨_, _, done⟩ := Library.bind_ok_inv done
    cases Library.ok_inj done; exact .marks rfl rfl rfl rfl

private theorem turn_polled {isIp : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Socks}
    {tcpDue udpMay changed marked : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.turn isIp driver tcp udp s now dev set (tcpDue, udpMay) changed =
      ok (went, s', dev', set', marked)) : EgressTcpPolled tcp s set s' set' := by
  unfold iface.egress.InterfaceOf.turn at run
  obtain ⟨firstTcp, _, run⟩ := Library.bind_ok_inv run
  have still : EgressTcpPolled tcp s set s set := .of_tcp rfl rfl
  cases firstTcp with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨s1, dev1, set1, _, w1⟩, first, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have h1 : EgressTcpPolled tcp s set s1 set1 := by
      cases tcpDue with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨rfl, -, rfl, -⟩ := first; exact still
      | true =>
        simp only [↓reduceIte] at first
        obtain ⟨⟨_, _, _, _, _⟩, turn, first⟩ := Library.bind_ok_inv first
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨rfl, -, rfl, -⟩ := first
        exact tcp_turn_polled tcpRows turn
    cases w1 with
    | Sent | Retry | Full =>
      simp only [ok.injEq, Prod.mk.injEq] at run; obtain ⟨-, rfl, -, rfl, -⟩ := run; exact h1
    | Nothing =>
      cases udpMay with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
        obtain ⟨-, rfl, -, rfl, -⟩ := run; exact h1
      | true =>
        simp only [↓reduceIte] at run
        obtain ⟨_, turns, _⟩ := udp_turn_to_run run
        exact h1.trans (udp_turn_run_polled turns)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨⟨s1, dev1, set1, _, w1⟩, first, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have h1 : EgressTcpPolled tcp s set s1 set1 := by
      cases udpMay with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨rfl, -, rfl, -⟩ := first; exact still
      | true =>
        simp only [↓reduceIte] at first
        obtain ⟨⟨_, _, _, _, _⟩, turn, first⟩ := Library.bind_ok_inv first
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨rfl, -, rfl, -⟩ := first
        obtain ⟨_, turns, _⟩ := udp_turn_to_run turn
        exact udp_turn_run_polled turns
    cases w1 with
    | Sent | Retry | Full =>
      simp only [ok.injEq, Prod.mk.injEq] at run; obtain ⟨-, rfl, -, rfl, -⟩ := run; exact h1
    | Nothing =>
      cases tcpDue with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
        obtain ⟨-, rfl, -, rfl, -⟩ := run; exact h1
      | true =>
        simp only [↓reduceIte] at run
        exact h1.trans (tcp_turn_polled tcpRows run)

private theorem egress_round_polled {isIp udpEmpty tcpIdle : Bool} {s : State} {changed : Bool}
    {adv : EgressAdvance State}
    (round : egressRound isIp udpEmpty tcpIdle driver now tcp udp s changed = ok adv) :
    match adv with
    | .next out _ | .stop out _ _ => EgressTcpPolled tcp s.ifaceState s.sockets out.ifaceState out.sockets := by
  unfold egressRound egressRoundBody at round
  obtain ⟨_, _, round⟩ := Library.bind_ok_inv round
  obtain ⟨due, _, round⟩ := Library.bind_ok_inv round
  obtain ⟨⟨_, waits⟩, _, round⟩ := Library.bind_ok_inv round
  simp only [uncurry_apply_pair] at round
  by_cases active : (due || waits) = true
  · rw [ite_eq_left active] at round
    obtain ⟨⟨went, iface1, dev1, ss1, marked1⟩, turn, round⟩ := Library.bind_ok_inv round
    simp only [uncurry_apply_pair] at round
    have h1 : EgressTcpPolled tcp s.ifaceState s.sockets iface1 ss1 := by
      have := turn_polled tcpRows turn
      exact ⟨this.clock, fun bound => TcpSocketsPolled.trans (by exact .of_host rfl rfl rfl id) (this.tcp bound)⟩
    cases went with
    | Sent | Nothing | Full => cases Library.ok_inj round; exact h1
    | Retry =>
      obtain ⟨⟨lower, st2, dev2⟩, lowerStep, round⟩ := Library.bind_ok_inv round
      simp only [uncurry_apply_pair] at round
      have h2 : EgressTcpPolled tcp s.ifaceState s.sockets { iface1 with stack := st2 } ss1 :=
        h1.trans (.of_tcp (lower_step_keeps_last_now driver now lowerStep).1 rfl)
      cases lower with
      | Retry | Nothing | Full => cases Library.ok_inj round; exact h2
      | Sent =>
        obtain ⟨⟨continues, iface3, dev3, marked3⟩, drain, round⟩ := Library.bind_ok_inv round
        simp only [uncurry_apply_pair] at round
        have h3 : EgressTcpPolled tcp s.ifaceState s.sockets iface3 ss1 :=
          h2.trans (.of_tcp (lower_drain_polled (lower_drain_to_run drain)) rfl)
        cases continues with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at round
          cases Library.ok_inj round; exact h3
        | true =>
          simp only [↓reduceIte] at round
          obtain ⟨tcpFirst, _, round⟩ := Library.bind_ok_inv round
          cases tcpFirst with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at round
            cases Library.ok_inj round; exact h3
          | true =>
            simp only [↓reduceIte] at round
            obtain ⟨_, _, round⟩ := Library.bind_ok_inv round
            obtain ⟨_, _, round⟩ := Library.bind_ok_inv round
            cases Library.ok_inj round; exact h3.trans (.of_tcp rfl rfl)
  · rw [ite_eq_right active] at round
    cases Library.ok_inj round
    exact .marks rfl rfl rfl rfl

private theorem until_blocked_polled {isIp udpEmpty tcpIdle : Bool} {start out : State} {before changed resume : Bool}
    (run : UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume) :
    EgressTcpPolled tcp start.ifaceState start.sockets out.ifaceState out.sockets := by
  have rounds {a b : State} {x y z : Bool}
      (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) a x b y z) :
      EgressTcpPolled tcp a.ifaceState a.sockets b.ifaceState b.sockets := by
    induction run with
    | stop ran => exact egress_round_polled tcpRows ran
    | next ran _ ih => exact (egress_round_polled tcpRows ran).trans ih
  cases run with
  | full lower => exact .of_tcp (lower_drain_polled lower) rfl
  | ready lower turns =>
    exact (EgressTcpPolled.of_tcp (b := { start.ifaceState with stack := _ }) (lower_drain_polled lower) rfl).trans
      (rounds turns)

omit tcpRows in
private theorem pull_after_retry_polled {s : State} {ready : Socks} (run : pullAfterRetry udp s = ok ready) :
    EgressTcpPolled tcp s.ifaceState s.sockets s.ifaceState ready := by
  unfold pullAfterRetry at run
  obtain ⟨first, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run; exact .of_tcp rfl rfl
  · cases Library.ok_inj run; exact .of_tcp rfl rfl

/-- The whole egress loop keeps the TCP sockets as a poll does, and the stack's clock. -/
theorem egress_loop_tcp_polled {isIp udpEmpty : Bool} {start out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed) :
    EgressTcpPolled tcp start.ifaceState start.sockets out.ifaceState out.sockets := by
  obtain ⟨tcpIdle, mid, resume, _, blocking, tail⟩ := run
  have first := until_blocked_polled tcpRows blocking
  have again {a b : State} (run : ResumeRun driver now tcp udp isIp udpEmpty tcpIdle a b) :
      EgressTcpPolled tcp a.ifaceState a.sockets b.ifaceState b.sockets := by
    induction run with
    | @stop st _ ready _ pulled phase =>
      exact (pull_after_retry_polled pulled).trans
        (until_blocked_polled tcpRows (egress_phase_to_run (start := { st with sockets := ready }) phase))
    | @again st _ _ ready _ pulled phase _ ih =>
      exact ((pull_after_retry_polled pulled).trans
        (until_blocked_polled tcpRows (egress_phase_to_run (start := { st with sockets := ready }) phase))).trans ih
  cases resume with
  | false => cases tail; exact first
  | true => exact first.trans (again tail)

end

#print axioms egress_loop_tcp_polled

end StackGlue.Poll
