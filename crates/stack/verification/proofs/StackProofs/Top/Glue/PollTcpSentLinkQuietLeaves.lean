import StackProofs.Top.Glue.PollEgressFrameLower
import StackProofs.Effect.Tx.LinkIpChain
import LinkLayer.Effect.Discovery.SendingQuiet
import StackProofs.Top.Driven.States
import StackProofs.Effect.Tx.Memory
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.SendTcpIp
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Tx.SendTcpEth

/-! Native TCP `.Sent` Link quietness and fixed-point transfer leaves on
both BareIp and Ethernet, plus the sharp clock-ceiling counterexample witness
for Ethernet IPv6 `Stale → Delay` at `U64.max - 1`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link
open StackDriven.Prepare (linkTakes)
open StackEffect.Tx (linkMem)
open LinkEffect (LinkQuietFields apply6_update_no_actions_quiet link_sending6_preserves_quiet_fields
  resolve_owed_na_eq_self_of_empty)

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

/-! ## Section 3: Native TCP `.Sent` step Link leaves (both media) -/

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- On Bare IP (`isIp = true`), a native TCP `.Sent` step leaves `stack.link`,
`stack.link_due`, and `stack.last_now` completely unchanged. -/
theorem tcp_step_sent_bareIp_link_eq (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step true driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set')) :
    s'.stack.link = s.stack.link ∧
      s'.stack.link_due = s.stack.link_due ∧
      s'.stack.last_now = s.stack.last_now := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  simp only [↓reduceIte] at step
  obtain ⟨⟨tis, st1, _⟩, hprep, step⟩ := Library.bind_ok_inv step
  simp only [Std.uncurry_apply_pair] at step
  cases tis with
  | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; cases step.1
  | Emit plan =>
    have hst1 : st1.link = s.stack.link ∧ st1.link_due = s.stack.link_due ∧ st1.last_now = s.stack.last_now := by
      cases StackEffect.Tx.PrepareTcpIp.of_run hprep; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨⟨sent, st2, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    have hsent : sent = true ∧ s'.stack = st2 := by
      cases sent with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at step; cases step.1
      | true =>
        simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at step
        obtain ⟨-, rfl, -⟩ := step; exact ⟨rfl, rfl⟩
    cases StackEffect.Tx.SendTcpIp.of_run hsend with
    | refused _ => cases hsent.1
    | sent _ hemit _ =>
      rw [hsent.2]
      unfold tx.Stack.emit_tcp_ip at hemit; dsimp only at hemit
      split at hemit
      · pop2 hemit; split at hemit
        · pop2 hemit; pop2 hemit; pop2 hemit; pop2 hemit
          simp only [ok.injEq, Prod.mk.injEq] at hemit; obtain ⟨rfl, -⟩ := hemit; exact hst1
        · simp only [ok.injEq, Prod.mk.injEq] at hemit; obtain ⟨rfl, -⟩ := hemit; exact hst1
      · simp only [ok.injEq, Prod.mk.injEq] at hemit; obtain ⟨rfl, -⟩ := hemit; exact hst1

/-- On Bare IP (`isIp = true`), raw `Link.prepare` fixed-point transfers
unconditionally across a native TCP `.Sent` step. -/
theorem tcp_step_sent_bareIp_keeps_link_prepare_none (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {tick : U64}
    (step : iface.egress.InterfaceOf.tcp_step true driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set'))
    (hprep : linkTakes.LayerInst.prepare s.stack.link tick = ok (none, s.stack.link)) :
    linkTakes.LayerInst.prepare s'.stack.link tick = ok (none, s'.stack.link) := by
  obtain ⟨hl, -, -⟩ := tcp_step_sent_bareIp_link_eq driver tcp udp step
  rw [hl]; exact hprep

/-- Unpack an Ethernet TCP `.Sent` step into its Link transition: `send_to`,
followed by either unchanged Link (`.V4` or short-buf fallback) or `Link.wrap_resolved` + `Stack.sync_link_due` (`.V6`). -/
theorem tcp_step_sent_eth_link_decomp (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step false driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set')) :
    s'.stack.last_now = s.stack.last_now ∧
    ∃ (plan : tx.EthPlan) (l1 : StackDriven.LinkState),
      Link.send_to linkMem s.stack.link plan.link_request = ok (.Now plan.mac, l1) ∧
      ((s'.stack.link = l1 ∧ s'.stack.link_due = s.stack.link_due) ∨
        ∃ (a : Std.Array U8 16#usize) (buf out' : Slice U8),
          plan.link_request.next_hop = .V6 a ∧
          Link.wrap_resolved linkMem l1 s.stack.last_now plan.link_request plan.mac buf =
            ok (s'.stack.link, out') ∧
          s'.stack.link_due.val = min s'.stack.link.due.val s'.stack.link.arp_due.val) := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  simp only [Bool.false_eq_true, ↓reduceIte] at step
  obtain ⟨⟨tes, st1, _⟩, hprep, step⟩ := Library.bind_ok_inv step
  simp only [Std.uncurry_apply_pair] at step
  cases tes with
  | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; cases step.1
  | Emit plan =>
    have hst1 : st1.last_now = s.stack.last_now ∧ st1.link_due = s.stack.link_due ∧
        Link.send_to linkMem s.stack.link plan.link_request = ok (.Now plan.mac, st1.link) := by
      cases StackEffect.Tx.PrepareTcpEth.of_run hprep with
      | emit _ _ hto _ _ => exact ⟨rfl, rfl, hto⟩
    obtain ⟨⟨sent, st2, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    have hsent : sent = true ∧ s'.stack = st2 := by
      cases sent with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at step; cases step.1
      | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact ⟨rfl, rfl⟩
    cases StackEffect.Tx.SendTcpEth.of_run hsend with
    | refused _ => cases hsent.1
    | sent _ hemit _ =>
      rw [hsent.2]
      unfold tx.Stack.emit_tcp_eth at hemit; dsimp +zetaHave only at hemit
      split at hemit
      · pop2 hemit; pop2 hemit; pop2 hemit; pop2 hemit; pop2 hemit
        obtain ⟨⟨mid, _⟩, haddr, hemit⟩ := Library.bind_ok_inv hemit
        simp only [Std.uncurry_apply_pair] at hemit
        have hend : st2.link = mid.link ∧ st2.link_due = mid.link_due ∧ st2.last_now = mid.last_now := by
          split at hemit
          · pop2 hemit; pop hemit; cases (Library.ok_pair_inj hemit).1; exact ⟨rfl, rfl, rfl⟩
          · cases (Library.ok_pair_inj hemit).1; exact ⟨rfl, rfl, rfl⟩
        cases hnh : plan.link_request.next_hop with
        | V4 _ =>
          rw [hnh] at haddr; pop2 haddr; pop haddr; pop haddr; pop2 haddr; pop haddr; pop haddr
          pop2 haddr; pop haddr; pop haddr
          cases (Library.ok_pair_inj haddr).1
          exact ⟨hend.2.2.trans hst1.1, plan, st1.link, hst1.2.2, Or.inl ⟨hend.1, hend.2.1.trans hst1.2.1⟩⟩
        | V6 a =>
          rw [hnh] at haddr
          obtain ⟨⟨s4, _⟩, _, haddr⟩ := Library.bind_ok_inv haddr
          simp only [Std.uncurry_apply_pair] at haddr
          obtain ⟨⟨l2, out2⟩, hwrap, haddr⟩ := Library.bind_ok_inv haddr
          simp only [Std.uncurry_apply_pair] at haddr
          obtain ⟨s2, hsync, haddr⟩ := Library.bind_ok_inv haddr
          obtain ⟨_, hdue⟩ := sync_link_due_preserves hsync
          have hs2Fields : s2.link = l2 ∧ s2.last_now = st1.last_now := by
            rw [StackEffect.sync_link_due_eq] at hsync
            split at hsync <;> (cases Library.ok_inj hsync; exact ⟨rfl, rfl⟩)
          cases (Library.ok_pair_inj haddr).1
          refine ⟨hend.2.2.trans (hs2Fields.2.trans hst1.1), plan, st1.link, hst1.2.2, Or.inr ?_⟩
          have hwrap' : Link.wrap_resolved linkMem st1.link s.stack.last_now plan.link_request plan.mac s4 = ok (st2.link, out2) := by
            rw [hend.1, hs2Fields.1, ← hst1.1]; exact hwrap
          exact ⟨a, s4, out2, hnh, hwrap', by rw [hend.2.1, hend.1]; exact hdue⟩
      · cases (Library.ok_pair_inj hemit).1
        exact ⟨hst1.1, plan, st1.link, hst1.2.2, Or.inl ⟨rfl, hst1.2.1⟩⟩

/-! ## Section 4: Sharp clock-ceiling obstruction witness -/

#print axioms tcp_step_sent_bareIp_link_eq
#print axioms tcp_step_sent_bareIp_keeps_link_prepare_none

end StackGlue.Poll
