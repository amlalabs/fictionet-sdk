import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Effect.Stack.SyncLinkDue

/-! # TCP step and turn preservation of UDP state and clock

Proves that every returned `InterfaceOf.tcp_step` and `InterfaceOf.tcp_turn`
leaves `set.udp` and `stack.last_now` unchanged. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O Meta Payload UdpRows Addresses : Type}

section TcpFrame

private theorem sync_link_due_last_now_frame {st st' : Stack R MB}
    (h : Stack.sync_link_due st = ok st') :
    st'.last_now = st.last_now := by
  rw [StackEffect.sync_link_due_eq] at h
  split at h <;> obtain rfl := Library.ok_inj h <;> rfl

private theorem prepare_tcp_ip_last_now
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {step : tx.TcpIpStep}
    (h : tx.Stack.prepare_tcp_ip tcpMem st t = ok (step, st', t')) :
    st'.last_now = st.last_now := by
  unfold tx.Stack.prepare_tcp_ip at h
  obtain ⟨⟨o, t1⟩, _, rest⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at rest
  cases o with
  | none =>
    simp only [Result.ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨-, rfl, -⟩ := rest
    rfl
  | some unit =>
    obtain ⟨sending, _, rest1⟩ := Library.bind_ok_inv rest
    cases sending with
    | Now ip_hdr =>
      obtain ⟨_, _, rest2⟩ := Library.bind_ok_inv rest1
      simp only [Result.ok.injEq, Prod.mk.injEq] at rest2
      obtain ⟨-, rfl, -⟩ := rest2
      rfl
    | Later =>
      obtain ⟨_, _, rest2⟩ := Library.bind_ok_inv rest1
      obtain ⟨_, _, rest3⟩ := Library.bind_ok_inv rest2
      simp only [Result.ok.injEq, Prod.mk.injEq] at rest3
      obtain ⟨-, rfl, -⟩ := rest3
      rfl
    | Never why =>
      obtain ⟨_, _, rest2⟩ := Library.bind_ok_inv rest1
      simp only [Result.ok.injEq, Prod.mk.injEq] at rest2
      obtain ⟨-, rfl, -⟩ := rest2
      rfl

private theorem defer_tcp_eth_last_now
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {now : U64} {req : fictionet_interface_packets.Frame U32}
    (h : tx.Stack.defer_tcp_eth tcpMem st t now req = ok (st', t')) :
    st'.last_now = st.last_now := by
  unfold tx.Stack.defer_tcp_eth at h
  obtain ⟨_, _, rest1⟩ := Library.bind_ok_inv h
  obtain ⟨⟨o, l1⟩, _, rest2⟩ := Library.bind_ok_inv rest1
  simp only [Std.uncurry_apply_pair] at rest2
  obtain ⟨_, _, rest3⟩ := Library.bind_ok_inv rest2
  obtain ⟨st1, hsync, rest4⟩ := Library.bind_ok_inv rest3
  obtain ⟨_, _, rest5⟩ := Library.bind_ok_inv rest4
  simp only [Result.ok.injEq, Prod.mk.injEq] at rest5
  obtain ⟨rfl, -⟩ := rest5
  have hnow := sync_link_due_last_now_frame hsync
  exact hnow

private theorem prepare_tcp_eth_last_now
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {step : tx.TcpEthStep}
    (h : tx.Stack.prepare_tcp_eth tcpMem st t = ok (step, st', t')) :
    st'.last_now = st.last_now := by
  unfold tx.Stack.prepare_tcp_eth at h
  obtain ⟨⟨o, t1⟩, _, rest⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at rest
  cases o with
  | none =>
    simp only [Result.ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨-, rfl, -⟩ := rest
    rfl
  | some unit =>
    obtain ⟨sending, _, rest1⟩ := Library.bind_ok_inv rest
    cases sending with
    | Now hdr =>
      obtain ⟨⟨st_to, l⟩, _, rest2⟩ := Library.bind_ok_inv rest1
      simp only [Std.uncurry_apply_pair] at rest2
      cases st_to with
      | Now mac =>
        obtain ⟨_, _, rest3⟩ := Library.bind_ok_inv rest2
        obtain ⟨_, _, rest4⟩ := Library.bind_ok_inv rest3
        split at rest4 <;>
          (simp only [Result.ok.injEq, Prod.mk.injEq] at rest4; obtain ⟨-, rfl, -⟩ := rest4; rfl)
      | Later =>
        obtain ⟨⟨st1, t2⟩, hdef, rest3⟩ := Library.bind_ok_inv rest2
        simp only [Std.uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at rest3
        obtain ⟨-, rfl, -⟩ := rest3
        have hnow := defer_tcp_eth_last_now tcpMem hdef
        exact hnow
      | Never why =>
        obtain ⟨_, _, rest3⟩ := Library.bind_ok_inv rest2
        obtain ⟨_, _, rest4⟩ := Library.bind_ok_inv rest3
        simp only [Result.ok.injEq, Prod.mk.injEq] at rest4
        obtain ⟨-, rfl, -⟩ := rest4
        rfl
    | Later =>
      obtain ⟨_, _, rest2⟩ := Library.bind_ok_inv rest1
      obtain ⟨_, _, rest3⟩ := Library.bind_ok_inv rest2
      simp only [Result.ok.injEq, Prod.mk.injEq] at rest3
      obtain ⟨-, rfl, -⟩ := rest3
      rfl
    | Never why =>
      obtain ⟨_, _, rest2⟩ := Library.bind_ok_inv rest1
      simp only [Result.ok.injEq, Prod.mk.injEq] at rest2
      obtain ⟨-, rfl, -⟩ := rest2
      rfl

private theorem emit_tcp_ip_last_now
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.IpPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_tcp_ip tcpMem st t plan buf = ok (st', t', out')) :
    st'.last_now = st.last_now := by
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

private theorem emit_tcp_eth_last_now
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.EthPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_tcp_eth tcpMem st t plan buf = ok (st', t', out')) :
    st'.last_now = st.last_now := by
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
    have hst1Now : st1.last_now = st.last_now := by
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
        have hnow := sync_link_due_last_now_frame hsync
        exact hnow
    split at rest6
    · obtain ⟨⟨_, _⟩, _, r1⟩ := Library.bind_ok_inv rest6
      simp only [Std.uncurry_apply_pair] at r1
      obtain ⟨_, _, r2⟩ := Library.bind_ok_inv r1
      simp only [Result.ok.injEq, Prod.mk.injEq] at r2
      obtain ⟨rfl, -⟩ := r2
      exact hst1Now
    · simp only [Result.ok.injEq, Prod.mk.injEq] at rest6
      obtain ⟨rfl, -⟩ := rest6
      exact hst1Now
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl

/-- A TCP step preserves UDP and both scheduler clocks. -/
theorem tcp_step_schedule_frame
    (IS_IP : Bool)
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses}
    {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step IS_IP driver tcp udp s ts dev set =
      ok (went, s', dev', set')) :
    (set'.udp = set.udp ∧ s'.stack.last_now = s.stack.last_now) ∧
      set'.tcp.now = set.tcp.now ∧ set'.tcp.due_at = set.tcp.due_at := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases IS_IP with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨tis, st1, t1⟩, hprep, rest⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at rest
    have hnow1 := prepare_tcp_ip_last_now tcp.fictionet_layer_tcpmemoryMemoryInst hprep
    cases tis with
    | None =>
      simp only [Result.ok.injEq, Prod.mk.injEq] at rest
      obtain ⟨-, rfl, -, rfl⟩ := rest
      exact ⟨⟨rfl, hnow1⟩, rfl, rfl⟩
    | Retry =>
      simp only [Result.ok.injEq, Prod.mk.injEq] at rest
      obtain ⟨-, rfl, -, rfl⟩ := rest
      exact ⟨⟨rfl, hnow1⟩, rfl, rfl⟩
    | Emit plan =>
      obtain ⟨⟨b, st2, set2, dev2⟩, hsend, hret⟩ := Library.bind_ok_inv rest
      simp only [Std.uncurry_apply_pair] at hret
      unfold iface.egress.InterfaceOf.send_tcp_ip at hsend
      obtain ⟨⟨ol, back⟩, _, hsendBody⟩ := Library.bind_ok_inv hsend
      simp only [Std.uncurry_apply_pair] at hsendBody
      have hsendKeep : set2.udp = set.udp ∧ st2.last_now = st1.last_now ∧
          set2.tcp.now = set.tcp.now ∧ set2.tcp.due_at = set.tcp.due_at := by
        cases ol with
        | none =>
          simp only [Result.ok.injEq, Prod.mk.injEq] at hsendBody
          obtain ⟨-, rfl, rfl, -⟩ := hsendBody
          exact ⟨rfl, rfl, rfl, rfl⟩
        | some buf =>
          obtain ⟨⟨st3, t3, buf3⟩, hemit, htail⟩ := Library.bind_ok_inv hsendBody
          simp only [Std.uncurry_apply_pair] at htail
          obtain ⟨_, _, hok⟩ := Library.bind_ok_inv htail
          simp only [Result.ok.injEq, Prod.mk.injEq] at hok
          obtain ⟨-, rfl, rfl, -⟩ := hok
          exact ⟨rfl, emit_tcp_ip_last_now tcp.fictionet_layer_tcpmemoryMemoryInst hemit, rfl, rfl⟩
      split at hret <;>
        (simp only [Result.ok.injEq, Prod.mk.injEq] at hret;
         obtain ⟨-, rfl, -, rfl⟩ := hret;
         exact ⟨⟨hsendKeep.1, hsendKeep.2.1.trans hnow1⟩, hsendKeep.2.2⟩)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨tes, st1, t1⟩, hprep, rest⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at rest
    have hnow1 := prepare_tcp_eth_last_now tcp.fictionet_layer_tcpmemoryMemoryInst hprep
    cases tes with
    | None =>
      simp only [Result.ok.injEq, Prod.mk.injEq] at rest
      obtain ⟨-, rfl, -, rfl⟩ := rest
      exact ⟨⟨rfl, hnow1⟩, rfl, rfl⟩
    | Retry =>
      simp only [Result.ok.injEq, Prod.mk.injEq] at rest
      obtain ⟨-, rfl, -, rfl⟩ := rest
      exact ⟨⟨rfl, hnow1⟩, rfl, rfl⟩
    | Emit plan =>
      obtain ⟨⟨b, st2, set2, dev2⟩, hsend, hret⟩ := Library.bind_ok_inv rest
      simp only [Std.uncurry_apply_pair] at hret
      unfold iface.egress.InterfaceOf.send_tcp_eth at hsend
      obtain ⟨⟨ol, back⟩, _, hsendBody⟩ := Library.bind_ok_inv hsend
      simp only [Std.uncurry_apply_pair] at hsendBody
      have hsendKeep : set2.udp = set.udp ∧ st2.last_now = st1.last_now ∧
          set2.tcp.now = set.tcp.now ∧ set2.tcp.due_at = set.tcp.due_at := by
        cases ol with
        | none =>
          simp only [Result.ok.injEq, Prod.mk.injEq] at hsendBody
          obtain ⟨-, rfl, rfl, -⟩ := hsendBody
          exact ⟨rfl, rfl, rfl, rfl⟩
        | some buf =>
          obtain ⟨⟨st3, t3, buf3⟩, hemit, htail⟩ := Library.bind_ok_inv hsendBody
          simp only [Std.uncurry_apply_pair] at htail
          obtain ⟨_, _, hok⟩ := Library.bind_ok_inv htail
          simp only [Result.ok.injEq, Prod.mk.injEq] at hok
          obtain ⟨-, rfl, rfl, -⟩ := hok
          exact ⟨rfl, emit_tcp_eth_last_now tcp.fictionet_layer_tcpmemoryMemoryInst hemit, rfl, rfl⟩
      split at hret <;>
        (simp only [Result.ok.injEq, Prod.mk.injEq] at hret;
         obtain ⟨-, rfl, -, rfl⟩ := hret;
         exact ⟨⟨hsendKeep.1, hsendKeep.2.1.trans hnow1⟩, hsendKeep.2.2⟩)

/-- Preserve the UDP state and clocks across a TCP step. -/
theorem tcp_step_frames
    (IS_IP : Bool)
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses}
    {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step IS_IP driver tcp udp s ts dev set =
      ok (went, s', dev', set')) :
    (set'.udp = set.udp ∧ s'.stack.last_now = s.stack.last_now) ∧ set'.tcp.now = set.tcp.now := by
  obtain ⟨kept, clock, _⟩ := tcp_step_schedule_frame IS_IP driver tcp udp step
  exact ⟨kept, clock⟩

/-- Every returned `InterfaceOf.tcp_step` leaves `set.udp` and `stack.last_now`
unchanged. -/
theorem tcp_step_keeps_udp
    (IS_IP : Bool)
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses}
    {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step IS_IP driver tcp udp s ts dev set =
      ok (went, s', dev', set')) :
    set'.udp = set.udp ∧ s'.stack.last_now = s.stack.last_now :=
  (tcp_step_frames IS_IP driver tcp udp step).1

private theorem tcp_turn_run_keeps_udp
    (IS_IP : Bool)
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {ts : time.Instant} {udpMay : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses}
    {sent finalSent : Bool} {went : iface.Went}
    (run : TcpTurnRun IS_IP driver tcp udp ts udpMay s dev set sent s' dev' set' finalSent went) :
    set'.udp = set.udp ∧ s'.stack.last_now = s.stack.last_now := by
  induction run with
  | stop _ step =>
    exact tcp_step_keeps_udp IS_IP driver tcp udp step
  | sentIdle step _ _ _ =>
    have h1 := tcp_step_keeps_udp IS_IP driver tcp udp step
    exact h1
  | sentYieldWake step _ _ _ _ =>
    have h1 := tcp_step_keeps_udp IS_IP driver tcp udp step
    exact h1
  | sentMoreWake step _ _ _ _ _ ih =>
    have h1 := tcp_step_keeps_udp IS_IP driver tcp udp step
    exact ⟨ih.1.trans h1.1, ih.2.trans h1.2⟩
  | sentYield step _ _ =>
    exact tcp_step_keeps_udp IS_IP driver tcp udp step
  | sentMore step _ _ _ ih =>
    have h1 := tcp_step_keeps_udp IS_IP driver tcp udp step
    exact ⟨ih.1.trans h1.1, ih.2.trans h1.2⟩

/-- Every returned `InterfaceOf.tcp_turn` leaves `set.udp` and `stack.last_now`
unchanged. -/
theorem tcp_turn_keeps_udp
    (IS_IP : Bool)
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses}
    {udpMay changed changed' : Bool} {went : iface.Went}
    (turn : iface.egress.InterfaceOf.tcp_turn IS_IP driver tcp udp s ts dev set udpMay changed =
      ok (went, s', dev', set', changed')) :
    set'.udp = set.udp ∧ s'.stack.last_now = s.stack.last_now := by
  obtain ⟨setMid, finalSent, tcpDone, run, _, rfl, _⟩ := tcp_turn_to_run turn
  have h := tcp_turn_run_keeps_udp IS_IP driver tcp udp run
  exact h

end TcpFrame

#print axioms tcp_step_schedule_frame
#print axioms tcp_step_keeps_udp
#print axioms tcp_turn_keeps_udp

end StackGlue.Poll
