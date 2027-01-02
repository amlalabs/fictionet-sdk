import StackProofs.Top.Glue.InsideSockets
import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Top.Glue.StepsLeave
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.SendTcpIp
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Tx.DeferTcpEth
import StackProofs.Effect.Tx.SendTcpEth

/-! # What a step and a turn of TCP leave of the clocks -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {D TM UM TE UE B G C O Meta Payload UdpRows Addresses : Type}

section TcpFrame

private theorem sync_link_due_leaves {st st' : stackOn! lm im}
    (h : Stack.sync_link_due lm.mem im.mem st = ok st') :
    stepsLeave st' = stepsLeave st := by
  rw [StackEffect.sync_link_due_eq] at h
  split at h <;> obtain rfl := Library.ok_inj h <;> rfl

theorem prepare_tcp_ip_leaves
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : stackOn! lm im} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {step : tx.TcpIpStep}
    (h : tx.Stack.prepare_tcp_ip lm.mem im.mem tcpMem st t = ok (step, st', t')) :
    stepsLeave st' = stepsLeave st := by
  cases StackEffect.Tx.PrepareTcpIp.of_run h <;> rfl

private theorem defer_tcp_eth_leaves
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : stackOn! lm im} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {now : U64} {req : fictionet_interface_packets.Frame U32}
    (h : tx.Stack.defer_tcp_eth lm.mem im.mem tcpMem st t now req = ok (st', t')) :
    stepsLeave st' = stepsLeave st := by
  cases StackEffect.Tx.DeferTcpEth.of_run h with
  | waits hask _ _ hsync _ =>
    exact (sync_link_due_leaves hsync).trans (congrArg stepsLeave (StackEffect.Tx.ask_frame hask) :)

theorem prepare_tcp_eth_leaves
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : stackOn! lm im} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {step : tx.TcpEthStep}
    (h : tx.Stack.prepare_tcp_eth lm.mem im.mem tcpMem st t = ok (step, st', t')) :
    stepsLeave st' = stepsLeave st := by
  cases StackEffect.Tx.PrepareTcpEth.of_run h with
  | idle _ | emit _ _ _ _ _ | inside _ _ _ | refused _ _ _ _ _ | later _ _ _ _ | never _ _ _ => rfl
  | unresolved _ _ _ hdef => exact (defer_tcp_eth_leaves tcpMem hdef.run :)

private theorem emit_tcp_ip_leaves
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : stackOn! lm im} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.IpPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_tcp_ip lm.mem im.mem tcpMem st t plan buf = ok (st', t', out')) :
    stepsLeave st' = stepsLeave st := by
  unfold tx.Stack.emit_tcp_ip at h
  dsimp only [] at h
  split at h
  · obtain ⟨⟨pkt, b1⟩, _, rest1⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at rest1
    split at rest1
    · obtain ⟨⟨s, b2⟩, _, rest2⟩ := Library.bind_ok_inv rest1
      simp only [Std.uncurry_apply_pair] at rest2
      obtain ⟨⟨t1, s1⟩, _, rest3⟩ := Library.bind_ok_inv rest2
      simp only [Std.uncurry_apply_pair] at rest3
      obtain ⟨⟨s2, b3⟩, _, rest4⟩ := Library.bind_ok_inv rest3
      simp only [Std.uncurry_apply_pair] at rest4
      obtain ⟨⟨i2, s3⟩, _, rest5⟩ := Library.bind_ok_inv rest4
      simp only [Std.uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at rest5
      obtain ⟨rfl, -⟩ := rest5
      rfl
    · simp only [Result.ok.injEq, Prod.mk.injEq] at rest1
      obtain ⟨rfl, -⟩ := rest1
      rfl
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl

private theorem emit_tcp_eth_leaves
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : stackOn! lm im} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.EthPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_tcp_eth lm.mem im.mem tcpMem st t plan buf = ok (st', t', out')) :
    stepsLeave st' = stepsLeave st := by
  unfold tx.Stack.emit_tcp_eth at h
  dsimp only [] at h
  split at h
  · obtain ⟨⟨out1, b0⟩, _, rest1⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at rest1
    obtain ⟨⟨s, b1⟩, _, rest2⟩ := Library.bind_ok_inv rest1
    simp only [Std.uncurry_apply_pair] at rest2
    obtain ⟨⟨t1, s1⟩, _, rest3⟩ := Library.bind_ok_inv rest2
    simp only [Std.uncurry_apply_pair] at rest3
    obtain ⟨⟨s2, b2⟩, _, rest4⟩ := Library.bind_ok_inv rest3
    simp only [Std.uncurry_apply_pair] at rest4
    obtain ⟨⟨i1, s3⟩, _, rest5⟩ := Library.bind_ok_inv rest4
    simp only [Std.uncurry_apply_pair] at rest5
    obtain ⟨⟨st1, out3⟩, haddr, rest6⟩ := Library.bind_ok_inv rest5
    simp only [Std.uncurry_apply_pair] at rest6
    have kept : stepsLeave st1 = stepsLeave st := by
      cases hnh : plan.link_request.next_hop with
      | V4 _ =>
        rw [hnh] at haddr
        obtain ⟨⟨_, _⟩, _, r1⟩ := Library.bind_ok_inv haddr
        simp only [Std.uncurry_apply_pair] at r1
        obtain ⟨_, _, r2⟩ := Library.bind_ok_inv r1
        obtain ⟨_, _, r3⟩ := Library.bind_ok_inv r2
        obtain ⟨⟨_, _⟩, _, r4⟩ := Library.bind_ok_inv r3
        simp only [Std.uncurry_apply_pair] at r4
        obtain ⟨_, _, r5⟩ := Library.bind_ok_inv r4
        obtain ⟨_, _, r6⟩ := Library.bind_ok_inv r5
        obtain ⟨⟨_, _⟩, _, r7⟩ := Library.bind_ok_inv r6
        simp only [Std.uncurry_apply_pair] at r7
        obtain ⟨_, _, r8⟩ := Library.bind_ok_inv r7
        obtain ⟨_, _, r9⟩ := Library.bind_ok_inv r8
        simp only [Result.ok.injEq, Prod.mk.injEq] at r9
        obtain ⟨rfl, -⟩ := r9
        rfl
      | V6 _ =>
        rw [hnh] at haddr
        obtain ⟨⟨_, _⟩, _, r1⟩ := Library.bind_ok_inv haddr
        simp only [Std.uncurry_apply_pair] at r1
        obtain ⟨⟨_, _⟩, _, r2⟩ := Library.bind_ok_inv r1
        simp only [Std.uncurry_apply_pair] at r2
        obtain ⟨st2, hsync, r3⟩ := Library.bind_ok_inv r2
        simp only [Result.ok.injEq, Prod.mk.injEq] at r3
        obtain ⟨rfl, -⟩ := r3
        have synced := sync_link_due_leaves hsync
        exact synced
    split at rest6
    · obtain ⟨⟨_, _⟩, _, r1⟩ := Library.bind_ok_inv rest6
      simp only [Std.uncurry_apply_pair] at r1
      obtain ⟨_, _, r2⟩ := Library.bind_ok_inv r1
      simp only [Result.ok.injEq, Prod.mk.injEq] at r2
      obtain ⟨rfl, -⟩ := r2
      exact kept
    · simp only [Result.ok.injEq, Prod.mk.injEq] at rest6
      obtain ⟨rfl, -⟩ := rest6
      exact kept
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl

variable {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses} {isIp : Bool}
  {s s' : ifaceOn! lm im} {now : fictionet_core.Time} {dev dev' : D}
  {set set' : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses} {went : iface.Went}

/-- A step of TCP leaves the clock of the poll and whose frame was the last below. -/
theorem tcp_step_leaves
    (step : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set')) :
    stepsLeave s'.stack = stepsLeave s.stack := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp <;> simp only [Bool.false_eq_true, ↓reduceIte] at step
  all_goals
    obtain ⟨⟨plan, _, _⟩, prepared, step⟩ := Library.bind_ok_inv step
    have first := by first
      | exact prepare_tcp_ip_leaves _ prepared
      | exact prepare_tcp_eth_leaves _ prepared
    cases plan with
    | None | Retry => cases Library.ok_inj step; exact first
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step
      cases StackEffect.Iface.TurnBackTcp.of_run turned with
      | full => exact first
      | sent _ _ emitted _ => cases emitted; exact first
    | Emit _ =>
      obtain ⟨⟨sent, _, _, _⟩, send, step⟩ := Library.bind_ok_inv step
      first
      | cases StackEffect.Tx.SendTcpIp.of_run send with
        | refused _ => cases Library.ok_inj step; exact first
        | sent _ emit _ => cases Library.ok_inj step; exact (emit_tcp_ip_leaves _ emit).trans first
      | cases StackEffect.Tx.SendTcpEth.of_run send with
        | refused _ => cases Library.ok_inj step; exact first
        | sent _ emit _ => cases Library.ok_inj step; exact (emit_tcp_eth_leaves _ emit).trans first

/-- A step of TCP leaves the clock of the poll. -/
theorem tcp_step_keeps_clock
    (step : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set')) :
    s'.stack.last_now = s.stack.last_now := congrArg Prod.fst (tcp_step_leaves step)

/-- A step of TCP leaves both clocks. TCP's table is due when it was, or at once: a segment that stays inside is input. -/
theorem tcp_step_schedule_frame
    (step : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set')) :
    s'.stack.last_now = s.stack.last_now ∧ set'.tcp.now = set.tcp.now ∧
      (set'.tcp.due_at = set.tcp.due_at ∨ set'.tcp.due_at = 0#u64) :=
  let ⟨_, heard⟩ := tcp_step_sockets step
  ⟨tcp_step_keeps_clock step, heard.tcp_clock⟩

end TcpFrame

end StackGlue.Poll
