import StackProofs.Effect.Iface.Stayed
import StackProofs.Top.Glue.PollReportMarksFrame
import StackProofs.Top.Glue.PollEgressPhase
import StackProofs.Top.Glue.PollTurnDispatch
import StackProofs.Top.Glue.PollUdpTcpFrame
import StackProofs.Effect.Tx.SendTcpIp
import StackProofs.Effect.Tx.SendTcpEth
import StackProofs.Effect.Tx.SendUdpIp
import StackProofs.Effect.Tx.SendUdpEth

/-! # A transport's step to the link clears no mark, and the bit of the egress loop stays set

The bit says that something changed. A phase that asks for another sets it. -/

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

/-- A step of TCP leaves the marks and the entries, but for a packet that stays inside the host. -/
theorem tcp_step_kept {isIp : Bool} {s s' : ifaceOn! lm im} {dev dev' : D} {set set' : Socks}
    {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set')) :
    SocketsKept set set' ∨ went = .Sent ∧ StackEffect.Iface.TcpStayed tcp udp s set .Sent s' set' := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp <;> simp only [Bool.false_eq_true, ↓reduceIte] at step
  all_goals
    obtain ⟨⟨plan, _, _⟩, prepared, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases plan with
    | None | Retry => cases Library.ok_inj step; exact .inl ⟨⟨id, id, id⟩, rfl, rfl⟩
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step
      rcases (StackEffect.Iface.TurnBackTcp.of_run turned).counts with ⟨-, -, rfl⟩ | ⟨⟨rfl, -⟩, -⟩
      · exact .inl ⟨⟨id, id, id⟩, rfl, rfl⟩
      · exact .inr ⟨rfl, by first
          | exact .of_prepare_ip prepared turned
          | exact .of_prepare_eth prepared turned⟩
    | Emit _ =>
      obtain ⟨⟨_, _, set1, _⟩, send, step⟩ := Library.bind_ok_inv step
      simp only [uncurry_apply_pair] at step
      have first : SocketsKept set set1 := by
        first
        | cases StackEffect.Tx.SendTcpIp.of_run send <;> exact ⟨⟨id, id, id⟩, rfl, rfl⟩
        | cases StackEffect.Tx.SendTcpEth.of_run send <;> exact ⟨⟨id, id, id⟩, rfl, rfl⟩
      split at step <;> (cases Library.ok_inj step; exact .inl first)

/-- A step of UDP leaves the marks and the entries, but for a packet that stays inside the host. -/
theorem udp_step_kept {isIp : Bool} {s s' : ifaceOn! lm im} {dev dev' : D} {set set' : Socks}
    {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set')) :
    SocketsKept set set' ∨ went = .Sent ∧ StackEffect.Iface.UdpStayed tcp udp s set .Sent s' set' := by
  unfold iface.egress.InterfaceOf.udp_step at step
  cases isIp <;> simp only [Bool.false_eq_true, ↓reduceIte] at step
  all_goals
    obtain ⟨⟨plan, _, _⟩, prepared, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases plan with
    | None | Retry => cases Library.ok_inj step; exact .inl ⟨⟨id, id, id⟩, rfl, rfl⟩
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step
      rcases (StackEffect.Iface.TurnBackUdp.of_run turned).counts with ⟨-, -, rfl⟩ | ⟨⟨rfl, -⟩, -⟩
      · exact .inl ⟨⟨id, id, id⟩, rfl, rfl⟩
      · exact .inr ⟨rfl, by first
          | exact .of_prepare_ip prepared turned
          | exact .of_prepare_eth prepared turned⟩
    | Emit _ =>
      obtain ⟨⟨_, _, set1, _⟩, send, step⟩ := Library.bind_ok_inv step
      simp only [uncurry_apply_pair] at step
      have first : SocketsKept set set1 := by
        first
        | cases StackEffect.Tx.SendUdpIp.of_run send <;> exact ⟨⟨id, id, id⟩, rfl, rfl⟩
        | cases StackEffect.Tx.SendUdpEth.of_run send <;> exact ⟨⟨id, id, id⟩, rfl, rfl⟩
      split at step <;> (cases Library.ok_inj step; exact .inl first)

private theorem tcp_leg_bit {isIp may udpMay before marked : Bool} {s s' : ifaceOn! lm im} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (run : (if may then iface.egress.InterfaceOf.tcp_turn isIp lm.mem im.mem driver tcp udp s now dev set udpMay before
      else ok (.Nothing, s, dev, set, before)) = ok (went, s', dev', set', marked)) (set_ : before = true) :
    marked = true := by
  cases may with
  | false => cases Library.ok_inj run; exact set_
  | true => obtain ⟨_, _, _, _, _, _, rfl⟩ := tcp_turn_to_run run; simp [set_]

private theorem udp_leg_bit {isIp may tcpDue before marked : Bool} {s s' : ifaceOn! lm im} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (run : (if may then iface.egress.InterfaceOf.udp_turn isIp lm.mem im.mem driver tcp udp s now dev set tcpDue before
      else ok (.Nothing, s, dev, set, before)) = ok (went, s', dev', set', marked)) (set_ : before = true) :
    marked = true := by
  cases may with
  | false => cases Library.ok_inj run; exact set_
  | true => obtain ⟨_, _, rfl⟩ := udp_turn_to_run run; simp [set_]

private theorem turn_bit {isIp due waits before marked : Bool} {s s' : ifaceOn! lm im} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (run : iface.egress.InterfaceOf.turn isIp lm.mem im.mem driver tcp udp s now dev set (due, waits) before =
      ok (went, s', dev', set', marked)) (set_ : before = true) : marked = true := by
  cases first : s.stack.turn with
  | First =>
    rw [turn_tcp_first_eq _ _ _ _ _ _ _ _ _ _ _ first] at run
    obtain ⟨⟨a, _, _, _, _⟩, leg, rest⟩ := Library.bind_ok_inv run
    have one := tcp_leg_bit leg set_
    cases a with
    | Sent | Retry | Full => cases Library.ok_inj rest; exact one
    | Nothing => exact udp_leg_bit (tcpDue := false) rest one
  | Second =>
    rw [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ first] at run
    obtain ⟨⟨a, _, _, _, _⟩, leg, rest⟩ := Library.bind_ok_inv run
    have one := udp_leg_bit leg set_
    cases a with
    | Sent | Retry | Full => cases Library.ok_inj rest; exact one
    | Nothing => exact tcp_leg_bit (udpMay := false) rest one

/-- The bit of a drain stays set once it is. -/
theorem lower_drain_bit {s s' : stackOn! lm im} {dev dev' : D} {before continues marked : Bool}
    (run : LowerDrain driver now s dev before s' dev' continues marked) (set_ : before = true) : marked = true := by
  induction run with
  | idle | retry | blocked => exact set_
  | sent _ _ ih => exact ih rfl
  | dropped _ _ _ ih => exact ih set_

private theorem round_bit {isIp udpEmpty tcpIdle : Bool} {s : State} {before : Bool} {result : EgressAdvance State}
    (run : egressRound isIp udpEmpty tcpIdle driver now tcp udp s before = ok result) (set_ : before = true) :
    match result with
    | .next _ marked | .stop _ marked _ => marked = true := by
  unfold egressRound egressRoundBody at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨due, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, waits⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨⟨went, _, _, _, _⟩, turned, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have bit := turn_bit turned set_
    cases went with
    | Sent => cases Library.ok_inj run; rfl
    | Nothing | Full => cases Library.ok_inj run; simp [bit]
    | Retry =>
      obtain ⟨⟨low, _, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      cases low with
      | Retry | Nothing => cases Library.ok_inj run; rfl
      | Full =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run; rfl
      | Sent =>
        obtain ⟨⟨continues, _, _, _⟩, drain, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        cases continues <;> (cases Library.ok_inj run; exact lower_drain_bit (lower_drain_to_run drain) rfl)
  · cases Library.ok_inj run; simp [set_]

/-- The bit of a run of rounds stays set once it is. -/
theorem until_run_bit {isIp udpEmpty tcpIdle : Bool} {s out : State} {before changed : Bool} {ended : EgressEnd}
    (walk : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) s before out changed ended) :
    before = true → changed = true := by
  induction walk with
  | stop done => exact round_bit done
  | next round _ ih => exact ih ∘ round_bit round

/-- A phase that is to be resumed says something changed. -/
theorem until_blocked_resumed {isIp udpEmpty tcpIdle : Bool} {s out : State} {before changed : Bool}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle s before out changed true) : changed = true := by
  obtain ⟨_, _, _, _, _, _, settled⟩ := run
  obtain ⟨-, same⟩ | same := EgressEnd.settle_answer settled <;> cases same
  rfl

end StackGlue.Poll
