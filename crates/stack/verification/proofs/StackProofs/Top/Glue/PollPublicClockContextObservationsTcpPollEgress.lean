import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpPollPull
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpRestTimers
import TcpLayer.Top.Join.TimersRun
import StackProofs.Top.Glue.PollEgressPhase
import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Top.Glue.PollUdpTurn
import StackProofs.Top.Glue.PollPullDue
import StackProofs.Top.Glue.PollUdpRetryClock
import StackProofs.Top.Glue.PollRankLower
import StackProofs.Top.Glue.PollRankTcp
import StackProofs.Top.Glue.PollRankUdpFrame
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.SendTcpIp
import StackProofs.Effect.Tx.SendTcpEth
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Top.Glue.InsideSockets
import StackProofs.Top.Glue.PollTcpStepNumbers

/-! # The TCP half of the socket set through egress -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines.Storage

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- A step of egress keeps the TCP sockets as a poll at the stack's clock does, and that clock. -/
structure EgressTcpPolled (tcp : sockets.TcpMemory TM TE B G C O) (before : ifaceOn! lm im) (socks : Socks)
    (after : ifaceOn! lm im) (out : Socks) : Prop where
  clock : after.stack.last_now = before.stack.last_now
  tcp : before.stack.last_now ≤ facade.MAX_INSTANT_MS → TcpSocketsPolled tcp before.stack.last_now socks.tcp out.tcp

theorem EgressTcpPolled.trans {a b c : ifaceOn! lm im} {x y z : Socks}
    (first : EgressTcpPolled tcp a x b y) (second : EgressTcpPolled tcp b y c z) : EgressTcpPolled tcp a x c z :=
  ⟨second.clock.trans first.clock, fun bound =>
    (first.tcp bound).trans (first.clock ▸ second.tcp (by rw [first.clock]; exact bound))⟩

theorem EgressTcpPolled.of_tcp {a b : ifaceOn! lm im} {x y : Socks}
    (clock : b.stack.last_now = a.stack.last_now) (same : y.tcp = x.tcp) : EgressTcpPolled tcp a x b y :=
  ⟨clock, fun _ => .of_eq same⟩

/-- A change of the TCP marks and times alone. A new time is the stack's. -/
theorem EgressTcpPolled.marks {a : ifaceOn! lm im} {x y : Socks}
    (host : y.tcp.host = x.tcp.host) (count : y.tcp.count = x.tcp.count) (entries : y.tcp.entries = x.tcp.entries)
    (pending : y.tcp.pending = x.tcp.pending)
    (clock : x.tcp.now = a.stack.last_now → y.tcp.now = a.stack.last_now)
    (touched : y.tcp.touched = false → x.tcp.touched = false) : EgressTcpPolled tcp a x a y :=
  ⟨rfl, fun _ => .of_host count entries pending (fun _ => .of_rows (by rw [host])) (fun _ _ => by rw [host]; exact .refl _) clock
    (by rw [host]; exact id)
    fun _ same => ⟨touched same, .of_rows (by rw [host])⟩⟩

/-- The sockets as the end of the turn of TCP marks them. -/
abbrev touched (ss : Socks) : Socks := { ss with tcp := { ss.tcp with touched := true } }

private theorem EgressTcpPolled.trans_touched {a b c : ifaceOn! lm im} {x y z : Socks}
    (first : EgressTcpPolled tcp a x b (touched y)) (second : EgressTcpPolled tcp b y c (touched z)) :
    EgressTcpPolled tcp a x c (touched z) :=
  first.trans ⟨second.clock, fun bound => (second.tcp bound).of_touched⟩

private theorem lower_drain_polled {s out : stackOn! lm im} {dev outDev : D} {before continues marked : Bool}
    (run : LowerDrain driver now s dev before out outDev continues marked) : out.last_now = s.last_now :=
  lower_drain_keeps_last_now run

variable (tcpRows : RowsLawful
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
include tcpRows

/-- TCP had a segment ready, so its table was not at rest. -/
private theorem offered_polled {set : Socks} {tick : U64} {unit} {host last : fictionet_layer_tcp.Tcp TM B G C O}
    (low : tick.val < fictionet_layer_tcp.seq.FAR.val / 2)
    (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      tcp.fictionet_layer_tcpmemoryMemoryInst set.tcp.host tick = ok (some unit, host))
    {ready : Bool} (calls : TcpEgressCalls tcp.fictionet_layer_tcpmemoryMemoryInst tick set.tcp.host false last ready) :
    TcpSocketsPolled tcp tick set.tcp { set.tcp with host := last, touched := true } :=
  .of_host rfl rfl rfl calls.numbered calls.chosen id (fun start => by cases (start.prepare tcpRows low offered).1)
    fun _ same => nomatch same

/-- The segment that TCP had ready stays inside the host, where the sockets hear of it. -/
private theorem inside_polled {self self' : ifaceOn! lm im} {set set' : Socks} {tick : U64} {unit} {plan : tx.IpPlan}
    {host : fictionet_layer_tcp.Tcp TM B G C O} {went : iface.Went} (low : tick.val < fictionet_layer_tcp.seq.FAR.val / 2)
    (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      tcp.fictionet_layer_tcpmemoryMemoryInst set.tcp.host tick = ok (some unit, host))
    (back : StackEffect.Iface.TurnBackTcp tcp udp self { set with tcp := { set.tcp with host := host } } plan went self' set')
    (clock : self.stack.last_now = tick) :
    TcpSocketsPolled tcp tick set.tcp (touched set').tcp := by
  have calls := TcpEgressCalls.nil (initiallyPrepared := false) |>.prepared offered
  cases back with
  | full => exact offered_polled tcpRows low offered calls
  | sent _ _ emitted delivered rest =>
    cases emitted with
    | wrote _ _ emitted =>
      refine (offered_polled tcpRows low offered (calls.emitted (clock ▸ emitted))).trans
        (((socket_heard_tcp_polled tcpRows (Nat.le_of_eq (congrArg _ clock.symm)) (InsideRun.sockets
          ((StackEffect.Tx.deliver_local_packet_run delivered).trans rest.run))).trans ?_).of_touched)
      exact .of_host rfl rfl rfl (fun _ => .refl _) (fun _ _ => .refl _) id id fun _ same => nomatch same

theorem tcp_step_polled {isIp : Bool} {s s' : ifaceOn! lm im} {dev dev' : D} {set set' : Socks}
    {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set')) :
    EgressTcpPolled tcp s set s' (touched set') := by
  refine ⟨tcp_step_keeps_clock step, fun bound => ?_⟩
  have low := stack_time_low bound
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨_, _, _⟩, prepared, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    have calls := prepare_tcp_ip_calls prepared
    cases StackEffect.Tx.PrepareTcpIp.of_run prepared with
    | idle native =>
      cases Library.ok_inj step
      exact .of_host rfl rfl rfl calls.numbered calls.chosen id (fun start => (start.prepare tcpRows low native).2)
        fun _ same => nomatch same
    | later native | never native => cases Library.ok_inj step; exact offered_polled tcpRows low native calls
    | inside native =>
      obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step
      exact inside_polled tcpRows low native (.of_run turned) rfl
    | emit native =>
      obtain ⟨⟨_, _, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
      cases StackEffect.Tx.SendTcpIp.of_run sent with
      | refused _ => cases Library.ok_inj step; exact offered_polled tcpRows low native calls
      | sent _ emitted _ =>
        cases Library.ok_inj step
        exact offered_polled tcpRows low native (calls.trans (emit_tcp_ip_calls emitted).choose_spec)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨_, _, _⟩, prepared, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    have calls := prepare_tcp_eth_calls prepared
    cases StackEffect.Tx.PrepareTcpEth.of_run prepared with
    | idle native =>
      cases Library.ok_inj step
      exact .of_host rfl rfl rfl calls.numbered calls.chosen id (fun start => (start.prepare tcpRows low native).2)
        fun _ same => nomatch same
    | later native | never native | unresolved native | refused native =>
      cases Library.ok_inj step; exact offered_polled tcpRows low native calls
    | inside native =>
      obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step
      exact inside_polled tcpRows low native (.of_run turned) rfl
    | emit native =>
      obtain ⟨⟨_, _, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
      cases StackEffect.Tx.SendTcpEth.of_run sent with
      | refused _ => cases Library.ok_inj step; exact offered_polled tcpRows low native calls
      | sent _ emitted _ =>
        cases Library.ok_inj step
        exact offered_polled tcpRows low native (calls.trans (emit_tcp_eth_calls emitted).choose_spec)

theorem udp_step_tcp_polled {isIp : Bool} {s s' : ifaceOn! lm im} {dev dev' : D} {set set' : Socks}
    {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set')) :
    EgressTcpPolled tcp s set s' set' :=
  have ⟨_, heard⟩ := udp_step_sockets step
  have polled := socket_heard_tcp_polled (reads := s.stack.last_now) tcpRows
    (Nat.le_of_eq (congrArg _ (udp_step_keeps_clock step).symm)) heard
  ⟨udp_step_keeps_clock step, fun _ => polled⟩

private theorem tcp_turn_run_polled {isIp udpMay : Bool} {s s' : ifaceOn! lm im} {dev dev' : D}
    {set set' : Socks} {sent finalSent : Bool} {went : iface.Went}
    (run : TcpTurnRun isIp driver tcp udp now udpMay s dev set sent s' dev' set' finalSent went) :
    EgressTcpPolled tcp s set s' (touched set') := by
  induction run with
  | stop _ step | sentYield step _ _ => exact tcp_step_polled tcpRows step
  | sentIdle step _ _ _ | sentYieldWake step _ _ _ _ =>
    exact (tcp_step_polled tcpRows step).trans (.marks rfl rfl rfl rfl id id)
  | sentMore step _ _ _ ih => exact (tcp_step_polled tcpRows step).trans_touched ih
  | sentMoreWake step _ _ _ _ _ ih =>
    exact (tcp_step_polled tcpRows step).trans_touched
      (EgressTcpPolled.trans (by exact .marks rfl rfl rfl rfl id id) ih)

theorem udp_turn_run_polled {isIp tcpDue : Bool} {s s' : ifaceOn! lm im} {dev dev' : D}
    {set set' : Socks} {sent finalSent : Bool} {went : iface.Went}
    (run : UdpTurnRun isIp driver tcp udp now tcpDue s dev set sent s' dev' set' finalSent went) :
    EgressTcpPolled tcp s set s' set' := by
  induction run with
  | stop _ step | sentYield step _ => exact udp_step_tcp_polled tcpRows step
  | sentMore step _ _ ih =>
    exact (udp_step_tcp_polled tcpRows step).trans ih

theorem tcp_turn_polled {isIp udpMay changed changed' : Bool} {s s' : ifaceOn! lm im} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (run : iface.egress.InterfaceOf.tcp_turn isIp lm.mem im.mem driver tcp udp s now dev set udpMay changed =
      ok (went, s', dev', set', changed')) : EgressTcpPolled tcp s set s' set' := by
  obtain ⟨setMid, _, tcpDone, turns, done, rfl, -⟩ := tcp_turn_to_run run
  refine (tcp_turn_run_polled tcpRows turns).trans ?_
  unfold sockets.tcp.TcpSockets.egress_done at done
  split at done
  · cases Library.ok_inj done; exact .marks rfl rfl rfl rfl id id
  · obtain ⟨_, _, done⟩ := Library.bind_ok_inv done
    cases Library.ok_inj done; exact .marks rfl rfl rfl rfl id id

theorem turn_polled {isIp : Bool} {s s' : ifaceOn! lm im} {dev dev' : D} {set set' : Socks}
    {tcpDue udpMay changed marked : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.turn isIp lm.mem im.mem driver tcp udp s now dev set (tcpDue, udpMay) changed =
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
        exact h1.trans (udp_turn_run_polled tcpRows turns)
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
        exact udp_turn_run_polled tcpRows turns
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

theorem egress_round_polled {isIp udpEmpty tcpIdle : Bool} {s : State} {changed : Bool}
    {adv : EgressAdvance State}
    (round : egressRound isIp udpEmpty tcpIdle driver now tcp udp s changed = ok adv) :
    match adv with
    | .next out _ | .stop out _ _ => EgressTcpPolled tcp s.ifaceState s.sockets out.ifaceState out.sockets := by
  unfold egressRound egressRoundBody at round
  obtain ⟨_, read, round⟩ := Library.bind_ok_inv round
  obtain rfl := Library.ok_inj read
  obtain ⟨due, _, round⟩ := Library.bind_ok_inv round
  obtain ⟨⟨_, waits⟩, _, round⟩ := Library.bind_ok_inv round
  simp only [uncurry_apply_pair] at round
  by_cases active : (due || waits) = true
  · rw [ite_eq_left active] at round
    obtain ⟨⟨went, iface1, dev1, ss1, marked1⟩, turn, round⟩ := Library.bind_ok_inv round
    simp only [uncurry_apply_pair] at round
    have h1 : EgressTcpPolled tcp s.ifaceState s.sockets iface1 ss1 := by
      have := turn_polled tcpRows turn
      refine ⟨this.clock, fun bound => TcpSocketsPolled.trans ?_ (this.tcp bound)⟩
      exact .of_host rfl rfl rfl (fun _ => .refl _) (fun _ _ => .refl _) (fun _ => rfl) id fun _ same => ⟨same, .refl _⟩
    cases went with
    | Sent | Full | Nothing => cases Library.ok_inj round; exact h1
    | Retry =>
      obtain ⟨⟨lower, st2, dev2⟩, lowerStep, round⟩ := Library.bind_ok_inv round
      simp only [uncurry_apply_pair] at round
      have h2 : EgressTcpPolled tcp s.ifaceState s.sockets { iface1 with stack := st2 } ss1 :=
        h1.trans (.of_tcp (lower_step_keeps_last_now lowerStep) rfl)
      cases lower with
      | Retry | Nothing => cases Library.ok_inj round; exact h2
      | Full =>
        obtain ⟨_, pulled, round⟩ := Library.bind_ok_inv round
        rcases pullAfterRetry_cases pulled with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;>
          (cases Library.ok_inj round; exact h2.trans (.of_tcp rfl rfl))
      | Sent =>
        obtain ⟨⟨continues, iface3, dev3, marked3⟩, drain, round⟩ := Library.bind_ok_inv round
        simp only [uncurry_apply_pair] at round
        have h3 : EgressTcpPolled tcp s.ifaceState s.sockets iface3 ss1 :=
          h2.trans (.of_tcp (lower_drain_polled (lower_drain_to_run drain)) rfl)
        obtain ⟨_, pulled, round⟩ := Library.bind_ok_inv round
        rcases pullAfterRetry_cases pulled with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;>
          cases continues <;> (cases Library.ok_inj round; exact h3.trans (.of_tcp rfl rfl))
  · rw [ite_eq_right active] at round
    cases Library.ok_inj round
    exact .marks rfl rfl rfl rfl (fun _ => rfl) id

/-- So does what settles first in a phase. -/
theorem PhaseSettles.tcp_polled {start settled : State} (settles : PhaseSettles tcp udp start settled) :
    EgressTcpPolled tcp start.ifaceState start.sockets settled.ifaceState settled.sockets := by
  obtain ⟨call⟩ := settles
  have settles := StackEffect.Tx.SettlesInside.of_due call
  exact ⟨congrArg (·.last_now) settles.beside, fun _ => socket_heard_tcp_polled tcpRows le_rfl settles.heard⟩

theorem until_blocked_polled {isIp udpEmpty tcpIdle : Bool} {start out : State} {before changed resume : Bool}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume) :
    EgressTcpPolled tcp start.ifaceState start.sockets out.ifaceState out.sockets := by
  have rounds {a b : State} {x y : Bool} {z : EgressEnd}
      (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) a x b y z) :
      EgressTcpPolled tcp a.ifaceState a.sockets b.ifaceState b.sockets := by
    induction run with
    | stop ran => exact egress_round_polled tcpRows ran
    | next ran _ ih => exact (egress_round_polled tcpRows ran).trans ih
  refine run.keeps ⟨fun turn kept => kept.trans (match turn with
      | .turn _ _ => .of_tcp rfl rfl
      | .told _ _ above => ⟨rfl, fun _ => socket_unblocked_tcp_polled tcpRows above⟩),
    fun called kept => kept.trans ⟨rfl, fun bound =>
      .of_host rfl rfl rfl (.of_held_text_waits · called) (fun laws _ => .of_held_text_waits laws le_rfl called) id
        (fun idle => idle.held_text_waits tcpRows (stack_time_low bound) called)
        fun laws same => ⟨same, .of_held_text_waits laws called⟩⟩,
    fun ran kept => kept.trans ⟨rfl, fun bound =>
      .of_host rfl rfl rfl (fun laws => (TcpLayerTopJoin.RowsKept.of_run_timers laws ran).fronts)
        (.of_run_timers · · le_rfl ran) id
        (fun idle => idle.run_timers tcpRows (stack_time_low bound) ran)
        fun _ same => nomatch same⟩⟩ fun {settled _ _ _} settles run => (settles.tcp_polled tcpRows).trans ?_
  cases run with
  | full lower => exact .of_tcp (lower_drain_polled lower) rfl
  | ready lower turns =>
    exact .trans (.of_tcp (b := { settled.ifaceState with stack := _ }) (lower_drain_polled lower) rfl) (rounds turns)

/-- The resumed rounds keep the TCP sockets as a poll does, at the same stack clock. -/
theorem resume_egress_tcp_polled {isIp : Bool} {start out : State}
    (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (run : ResumeRun driver now tcp udp isIp start out) :
    EgressTcpPolled tcp start.ifaceState start.sockets out.ifaceState out.sockets :=
  run.keeps (Rel := fun a b => EgressTcpPolled tcp a.ifaceState a.sockets b.ifaceState b.sockets) .trans
    (fun pulled => ⟨(pull_phase_keeps_due pulled).2.1, fun bound => (pull_phase_tcp_polled tcpRows tcpEntries bound pulled).1⟩)
    (until_blocked_polled tcpRows)

/-- The whole egress loop keeps the TCP sockets as a poll does, and the stack's clock. -/
theorem egress_loop_tcp_polled {isIp udpEmpty : Bool} {start out : State} {before changed : Bool}
    (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed) :
    EgressTcpPolled tcp start.ifaceState start.sockets out.ifaceState out.sockets := by
  obtain ⟨_, _, resume, _, first, rest⟩ := run
  have phase := EgressTcpPolled.trans (b := start.begun.ifaceState) (y := start.begun.sockets)
    (.of_tcp (a := start.ifaceState) (x := start.sockets) rfl rfl)
    (until_blocked_polled tcpRows first)
  cases resume with
  | false =>
    cases rest
    exact phase
  | true =>
    exact phase.trans (resume_egress_tcp_polled tcpRows tcpEntries rest)

end

end StackGlue.Poll
