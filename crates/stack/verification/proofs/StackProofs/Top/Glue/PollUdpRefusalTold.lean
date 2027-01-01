import StackProofs.Top.Glue.PollUdpRefusalToldPulls
import StackProofs.Top.Glue.PollUdpSourceCacheEgress
import StackProofs.Top.Glue.PollRankUdpFrame
import StackProofs.Top.Glue.InsideTurns
import StackProofs.Top.Glue.PollEgressPhase
import StackProofs.Top.Glue.PollTurnDispatch
import StackProofs.Effect.Tx.TcpFirst
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Effect.Tx.PrepareUdpEth
import StackProofs.Effect.Tx.SendUdpIp
import StackProofs.Effect.Tx.SendUdpEth

/-! # The egress loop holds no UDP refusal back

A datagram refused while UDP prepares it notes a SEND error and gives TCP the turn. The loop
pulls that error for its socket before it sends again or ends. So a loop that starts with no
error noted ends with none, whether the device had room or not. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : fictionet_core.Time}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst

/-- No refusal is noted, or one was just noted and TCP has the next turn. -/
private def ToldOrNoted (went : iface.Went) (s : stackOn! lm im) (ss : Socks) : Prop :=
  ss.udp.udp.send_error = none ∨ (went = .Retry ∧ s.turn = .First)

private theorem ToldOrNoted.told {went : iface.Went} {s : stackOn! lm im} {ss : Socks} (h : ToldOrNoted went s ss)
    (other : went ≠ .Retry) : ss.udp.udp.send_error = none := h.resolve_right fun bad => other bad.1

/-! ### One step and one turn -/

private theorem prepare_ip_told {s s' : stackOn! lm im} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {step : tx.UdpIpStep} (run : tx.Stack.prepare_udp_ip lm.mem im.mem UdpMem s u = ok (step, s', u')) (told : u.send_error = none) :
    u'.send_error = none ∨ (step = .Retry ∧ s'.turn = .First) := by
  cases StackEffect.Tx.PrepareUdpIp.of_run run with
  | idle offered | emit offered _ _ | inside offered _ _ => exact .inl ((UdpLayerTop.prepare_keeps_send_error _ offered).trans told)
  | later offered _ _ deferred =>
    exact .inl (((UdpLayerTop.deferred_keeps_send_error _ deferred).trans
      (UdpLayerTop.prepare_keeps_send_error _ offered)).trans told)
  | never _ _ _ => exact .inr ⟨rfl, rfl⟩

private theorem prepare_eth_told {s s' : stackOn! lm im} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {step : tx.UdpEthStep} (run : tx.Stack.prepare_udp_eth lm.mem im.mem UdpMem s u = ok (step, s', u')) (told : u.send_error = none) :
    u'.send_error = none ∨ (step = .Retry ∧ s'.turn = .First) := by
  cases StackEffect.Tx.PrepareUdpEth.of_run run with
  | idle offered | emit offered _ _ _ _ | inside offered _ _ =>
    exact .inl ((UdpLayerTop.prepare_keeps_send_error _ offered).trans told)
  | unresolved offered _ _ waits =>
    cases waits with
    | @waits _ _ o _ _ _ _ _ marked _ deferred =>
      have first := (UdpLayerTop.prepare_keeps_send_error _ offered).trans told
      refine .inl ((UdpLayerTop.deferred_keeps_send_error _ deferred).trans ?_)
      cases o with
      | none => cases Library.ok_inj marked; exact first
      | some _ => exact (UdpLayerTop.waiting_for_v6_keeps_send_error _ marked).trans first
  | later offered _ _ deferred =>
    exact .inl (((UdpLayerTop.deferred_keeps_send_error _ deferred).trans
      (UdpLayerTop.prepare_keeps_send_error _ offered)).trans told)
  | refused _ _ _ _ _ | never _ _ _ => exact .inr ⟨rfl, rfl⟩

private theorem emit_ip_told {s s' : stackOn! lm im} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {plan : tx.IpPlan} {room out : Slice U8} (run : tx.Stack.emit_udp_ip lm.mem im.mem UdpMem s u plan room = ok (s', u', out)) :
    u'.send_error = u.send_error := by
  unfold tx.Stack.emit_udp_ip at run
  dsimp only at run
  split at run
  · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run; simp only [uncurry_apply_pair] at run
    obtain ⟨⟨_, _⟩, emit, run⟩ := Library.bind_ok_inv run; simp only [uncurry_apply_pair] at run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run; simp only [uncurry_apply_pair] at run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact UdpLayerTop.emit_keeps_send_error _ emit
  · cases Library.ok_inj run; rfl

private theorem emit_eth_told {s s' : stackOn! lm im} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {plan : tx.EthPlan} {room out : Slice U8} (run : tx.Stack.emit_udp_eth lm.mem im.mem UdpMem s u plan room = ok (s', u', out)) :
    u'.send_error = u.send_error := by
  unfold tx.Stack.emit_udp_eth at run
  dsimp only at run
  split at run
  · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run; simp only [uncurry_apply_pair] at run
    obtain ⟨⟨_, _⟩, emit, run⟩ := Library.bind_ok_inv run; simp only [uncurry_apply_pair] at run
    have kept := UdpLayerTop.emit_keeps_send_error _ emit
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run; simp only [uncurry_apply_pair] at run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run; simp only [uncurry_apply_pair] at run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run; simp only [uncurry_apply_pair] at run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run; simp only [uncurry_apply_pair] at run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run; simp only [uncurry_apply_pair] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run; simp only [uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run; exact kept
    · cases Library.ok_inj run; exact kept
  · cases Library.ok_inj run; rfl

private theorem udp_step_told {isIp : Bool} {s s' : ifaceOn! lm im} {dev dev' : D} {ss ss' : Socks}
    {went : iface.Went} (run : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s now dev ss = ok (went, s', dev', ss'))
    (told : ss.udp.udp.send_error = none) : ToldOrNoted went s'.stack ss' := by
  have inside {plan : tx.IpPlan} {t t' : ifaceOn! lm im} {set set' : Socks} {one : iface.Went}
      (turned : iface.egress.InterfaceOf.turn_back_udp lm.mem im.mem tcp udp t set plan = ok (one, t', set'))
      (clear : set.udp.udp.send_error = none) : set'.udp.udp.send_error = none := by
    cases StackEffect.Iface.TurnBackUdp.of_run turned with
    | full => exact clear
    | sent _ _ emitted delivered rest =>
      cases emitted with
      | wrote _ _ emit _ _ =>
        exact (heard_told (InsideRun.sockets
          ((StackEffect.Tx.deliver_local_packet_run delivered).trans rest.run))).trans
          ((UdpLayerTop.emit_keeps_send_error _ emit).trans clear)
  unfold iface.egress.InterfaceOf.udp_step at run
  cases isIp with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨⟨plan, _, _⟩, prepared, run⟩ := Library.bind_ok_inv run
    have first := prepare_eth_told prepared told
    cases plan with
    | None => cases Library.ok_inj run; exact .inl (first.resolve_right fun bad => nomatch bad.1)
    | Retry => cases Library.ok_inj run; exact first.imp id fun noted => ⟨rfl, noted.2⟩
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact .inl (inside turned (first.resolve_right fun bad => nomatch bad.1))
    | Emit _ =>
      obtain ⟨⟨sent, _, _, _⟩, send, run⟩ := Library.bind_ok_inv run
      have first := first.resolve_right fun bad => nomatch bad.1
      cases StackEffect.Tx.SendUdpEth.of_run send with
      | refused _ => cases Library.ok_inj run; exact .inl first
      | sent _ emit _ => cases Library.ok_inj run; exact .inl ((emit_eth_told emit).trans first)
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨plan, _, _⟩, prepared, run⟩ := Library.bind_ok_inv run
    have first := prepare_ip_told prepared told
    cases plan with
    | None => cases Library.ok_inj run; exact .inl (first.resolve_right fun bad => nomatch bad.1)
    | Retry => cases Library.ok_inj run; exact first.imp id fun noted => ⟨rfl, noted.2⟩
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact .inl (inside turned (first.resolve_right fun bad => nomatch bad.1))
    | Emit _ =>
      obtain ⟨⟨sent, _, _, _⟩, send, run⟩ := Library.bind_ok_inv run
      have first := first.resolve_right fun bad => nomatch bad.1
      cases StackEffect.Tx.SendUdpIp.of_run send with
      | refused _ => cases Library.ok_inj run; exact .inl first
      | sent _ emit _ => cases Library.ok_inj run; exact .inl ((emit_ip_told emit).trans first)

private theorem udp_leg_told {isIp may tcpDue before marked : Bool} {s s' : ifaceOn! lm im} {dev dev' : D}
    {ss ss' : Socks} {went : iface.Went}
    (run : (if may then iface.egress.InterfaceOf.udp_turn isIp lm.mem im.mem driver tcp udp s now dev ss tcpDue before
      else ok (.Nothing, s, dev, ss, before)) = ok (went, s', dev', ss', marked))
    (told : ss.udp.udp.send_error = none) : ToldOrNoted went s'.stack ss' := by
  cases may with
  | false => cases Library.ok_inj run; exact .inl told
  | true =>
    obtain ⟨_, steps, marks⟩ := udp_turn_to_run run
    clear run marks
    generalize false = sent at steps
    induction steps with
    | stop _ step => exact udp_step_told step told
    | sentYield step _ => exact udp_step_told step told
    | sentMore step _ _ ih => exact ih ((udp_step_told step told).told nofun)

private theorem tcp_leg_told {isIp may udpMay before marked : Bool} {s s' : ifaceOn! lm im} {dev dev' : D}
    {ss ss' : Socks} {went : iface.Went}
    (run : (if may then iface.egress.InterfaceOf.tcp_turn isIp lm.mem im.mem driver tcp udp s now dev ss udpMay before
      else ok (.Nothing, s, dev, ss, before)) = ok (went, s', dev', ss', marked))
    (told : ss.udp.udp.send_error = none) : ss'.udp.udp.send_error = none := by
  cases may with
  | false => cases Library.ok_inj run; exact told
  | true => exact tcp_turn_keeps_udp (Kept := (·.udp.send_error = none)) (fun heard clear => (heard_told heard).trans clear) run told

private theorem turn_told {isIp due waits before marked : Bool} {s s' : ifaceOn! lm im} {dev dev' : D}
    {ss ss' : Socks} {went : iface.Went}
    (run : iface.egress.InterfaceOf.turn isIp lm.mem im.mem driver tcp udp s now dev ss (due, waits) before =
      ok (went, s', dev', ss', marked)) (told : ss.udp.udp.send_error = none) : ToldOrNoted went s'.stack ss' := by
  cases first : s.stack.turn with
  | First =>
    rw [turn_tcp_first_eq _ _ _ _ _ _ _ _ _ _ _ first] at run
    obtain ⟨⟨a, _, _, _, _⟩, leg, rest⟩ := Library.bind_ok_inv run
    have one := tcp_leg_told leg told
    cases a with
    | Sent | Retry | Full => cases Library.ok_inj rest; exact .inl one
    | Nothing => exact udp_leg_told (tcpDue := false) rest one
  | Second =>
    rw [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ first] at run
    obtain ⟨⟨a, _, _, _, _⟩, leg, rest⟩ := Library.bind_ok_inv run
    have one := udp_leg_told leg told
    cases a with
    | Sent | Retry | Full => cases Library.ok_inj rest; exact one
    | Nothing => exact .inl (tcp_leg_told (udpMay := false) rest (one.told nofun))

/-! ### The pull after a retry, and the loop -/

private theorem pulled_told {s : State} {ready : Socks} (pull : udpPulled udp s = ok ready) :
    ready.udp.udp.send_error = none := by
  obtain ⟨_, _, _, _, pulled, rfl⟩ := udpPulled_ran pull
  exact pull_all_told pulled

private theorem pull_after_retry_told {s : State} {ready : Socks} (pull : pullAfterRetry udp s = ok ready)
    (start : s.sockets.udp.udp.send_error = none ∨ s.ifaceState.stack.turn = .First) :
    ready.udp.udp.send_error = none := by
  obtain ⟨goes, rfl⟩ | ⟨_, pull⟩ := pullAfterRetry_pulled pull
  · refine start.resolve_right fun first => ?_
    rw [StackEffect.Tx.tcp_first_eq, first] at goes
    cases Library.ok_inj goes
  · exact pulled_told pull

private theorem round_told {isIp udpEmpty tcpIdle : Bool} {s : State} {changed : Bool} {result : EgressAdvance State}
    (run : egressRound isIp udpEmpty tcpIdle driver now tcp udp s changed = ok result)
    (told : s.sockets.udp.udp.send_error = none) :
    match result with
    | .next out _ => out.sockets.udp.udp.send_error = none
    | .stop out _ ended => out.sockets.udp.udp.send_error = none ∨ ended = .again := by
  unfold egressRound egressRoundBody at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨due, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨us, waits⟩, asked, run⟩ := Library.bind_ok_inv run
  obtain rfl : us = s.sockets.udp := by
    split at asked
    · exact (Library.ok_pair_inj asked).1.symm
    · obtain ⟨_, _, asked⟩ := Library.bind_ok_inv asked; exact (Library.ok_pair_inj asked).1.symm
  simp only [uncurry_apply_pair] at run
  cases some_ : (due || waits) with
  | false =>
    simp only [some_, Bool.false_eq_true, ↓reduceIte] at run
    cases Library.ok_inj run; exact .inl told
  | true =>
    simp only [some_, ↓reduceIte] at run
    obtain ⟨⟨went, _, _, _, _⟩, turned, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have last := turn_told turned told
    cases went with
    | Sent => cases Library.ok_inj run; exact last.told nofun
    | Full | Nothing => cases Library.ok_inj run; exact .inl (last.told nofun)
    | Retry =>
      have last := last.imp id And.right
      obtain ⟨⟨low, _, _⟩, lower, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      have kept := lower_step_keeps_turn lower
      cases low with
      | Retry | Nothing => cases Library.ok_inj run; exact .inr rfl
      | Full =>
        obtain ⟨_, pulled, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        exact .inl (pull_after_retry_told pulled (last.imp id kept.trans))
      | Sent =>
        obtain ⟨⟨continues, _, _, _⟩, drain, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        obtain ⟨_, pulled, run⟩ := Library.bind_ok_inv run
        have clear := pull_after_retry_told pulled
          (last.imp id fun first => (lower_drain_keeps_turn (lower_drain_to_run drain)).trans (kept.trans first))
        cases continues with
        | true => cases Library.ok_inj run; exact clear
        | false => cases Library.ok_inj run; exact .inl clear

/-- Rounds that start with no refusal noted stop with none, or TCP has the next turn. -/
theorem rounds_told {isIp udpEmpty tcpIdle : Bool} {s out : State} {before changed : Bool} {ended : EgressEnd}
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) s before out changed ended)
    (told : s.sockets.udp.udp.send_error = none) : out.sockets.udp.udp.send_error = none ∨ ended = .again := by
  induction run with
  | stop done => exact round_told done told
  | next round _ ih => exact ih (round_told round told)

private theorem until_blocked_told {isIp udpEmpty tcpIdle : Bool} {s out : State} {before changed resume : Bool}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle s before out changed resume)
    (told : s.sockets.udp.udp.send_error = none) :
    out.sockets.udp.udp.send_error = none ∨ resume = true := by
  obtain ⟨_, mid, _, ended, ⟨call⟩, run, settled⟩ := run
  have told := (heard_told (StackEffect.Tx.SettlesInside.of_due call).heard).trans told
  have clear : mid.sockets.udp.udp.send_error = none ∨ ended = .again := by
    cases run with
    | full _ => exact .inl told
    | ready _ turns => exact rounds_told turns told
  obtain clear | rfl := clear
  · refine .inl (EgressEnd.settle_keeps (Holds := fun s => s.sockets.udp.udp.send_error = none) {
      lookups := fun turn kept => match turn with
        | .turn .. => kept
        | .told _ _ above => by
          obtain ⟨_, _, -, unblocks, rfl⟩ := StackEffect.socket_unblocked_ran above
          exact (udp_unblock_told unblocks).trans kept
      textWaits := fun _ kept => kept
      runTimers := fun _ kept => kept } settled clear)
  · cases Library.ok_inj settled; exact .inr rfl

/-- A returned egress loop that started with no refusal noted ends with none. -/
theorem egress_loop_told {isIp udpEmpty : Bool} {s out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty s out before changed)
    (told : s.sockets.udp.udp.send_error = none) : out.sockets.udp.udp.send_error = none := by
  obtain ⟨_, _, resume, _, phase, rest⟩ := run
  have one := until_blocked_told phase told
  cases resume with
  | false => rw [rest]; exact one.resolve_right fun bad => nomatch bad
  | true =>
    clear phase one
    induction rest with
    | stop pulled phase => exact (until_blocked_told phase (pull_phase_told pulled)).resolve_right fun bad => nomatch bad
    | again _ _ _ ih => exact ih

end StackGlue.Poll
