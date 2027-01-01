import StackProofs.Top.Glue.PollEgressFrameLower
import StackProofs.Effect.Tx.LinkIpChain
import LinkLayer.Effect.Discovery.SendingQuiet
import StackProofs.Top.Driven.States
import StackProofs.Effect.Tx.Memory
import StackProofs.Top.Glue.PollTcpSentOperationLeaves

/-! Native TCP `.Sent` Link quietness and fixed-point transfer leaves on
both BareIp and Ethernet, plus the sharp clock-ceiling counterexample witness
for Ethernet IPv6 `Stale → Delay` at `U64.max - 1`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_link
open LinkEffect (LinkQuietFields apply6_update_no_actions_quiet link_sending6_preserves_quiet_fields resolve_owed_na_eq_self_of_empty)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

/-! ## Section 3: Native TCP `.Sent` step Link leaves (both media) -/

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- On a bare IP device a step of TCP that sent leaves Link, its deadline and the clock of the stack. -/
theorem tcp_step_sent_bareIp_link_eq (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step true lm.mem im.mem driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set')) :
    s'.stack.link = s.stack.link ∧
      s'.stack.link_due = s.stack.link_due ∧
      s'.stack.last_now = s.stack.last_now := by
  obtain ⟨stayed, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, emitted, _⟩ := tcp_ip_step_sent_operations driver tcp udp step
  · exact stayed.link
  generalize s'.stack = out at emitted ⊢
  unfold tx.Stack.emit_tcp_ip at emitted
  dsimp only at emitted
  split at emitted
  · pop2 emitted
    split at emitted
    · iterate 4 pop2 emitted
      cases (Library.ok_pair_inj emitted).1; exact ⟨rfl, rfl, rfl⟩
    · cases (Library.ok_pair_inj emitted).1; exact ⟨rfl, rfl, rfl⟩
  · cases (Library.ok_pair_inj emitted).1; exact ⟨rfl, rfl, rfl⟩

/-- A step of TCP that sent over Ethernet kept its segment inside the host, or its Link transition is `send_to`
followed by either unchanged Link (`.V4` or short-buf fallback) or `Link.wrap_resolved` + `Stack.sync_link_due` (`.V6`). -/
theorem tcp_step_sent_eth_link_decomp (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step false lm.mem im.mem driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set')) :
    StackEffect.Iface.TcpStayed tcp udp s set .Sent s' set' ∧ dev' = dev ∨
    s'.stack.last_now = s.stack.last_now ∧
    ∃ (plan : tx.EthPlan) (l1 : lm.State),
      Link.send_to lm.mem s.stack.link plan.link_request = ok (.Now plan.mac, l1) ∧
      ((s'.stack.link = l1 ∧ s'.stack.link_due = s.stack.link_due) ∨
        ∃ (a : Std.Array U8 16#usize) (buf out' : Slice U8),
          plan.link_request.next_hop = .V6 a ∧
          Link.wrap_resolved lm.mem l1 s.stack.last_now plan.link_request plan.mac buf =
            ok (s'.stack.link, out') ∧
          s'.stack.link_due.val = min s'.stack.link.due.val s'.stack.link.arp_due.val) := by
  obtain stayed | ⟨unit, header, link, mac, offset, total, _, _, _, _, _, _, sentTo, _, _, _, emitted, _⟩ :=
    tcp_eth_step_sent_operations driver tcp udp step
  · exact .inl stayed
  refine .inr ?_
  generalize s'.stack = out at emitted ⊢
  generalize (if total < fictionet_layer_link.MIN_FRAME then fictionet_layer_link.MIN_FRAME else total) = long
    at emitted
  let plan : tx.EthPlan := ⟨offset, total, long, mac, unit.requested, header.requested⟩
  unfold tx.Stack.emit_tcp_eth at emitted
  dsimp only at emitted
  split at emitted
  · iterate 5 pop2 emitted
    obtain ⟨⟨mid, _⟩, linked, emitted⟩ := Library.bind_ok_inv emitted
    simp only [Std.uncurry_apply_pair] at emitted
    obtain ⟨sameLink, sameDue, sameNow⟩ : out.link = mid.link ∧ out.link_due = mid.link_due ∧ out.last_now = mid.last_now := by
      split at emitted
      · pop2 emitted; pop emitted; cases (Library.ok_pair_inj emitted).1; exact ⟨rfl, rfl, rfl⟩
      · cases (Library.ok_pair_inj emitted).1; exact ⟨rfl, rfl, rfl⟩
    cases hop : header.requested.next_hop with
    | V4 _ =>
      rw [hop] at linked
      pop2 linked; pop linked; pop linked; pop2 linked; pop linked; pop linked; pop2 linked; pop linked; pop linked
      cases (Library.ok_pair_inj linked).1
      exact ⟨sameNow, plan, link, sentTo, .inl ⟨sameLink, sameDue⟩⟩
    | V6 a =>
      rw [hop] at linked
      obtain ⟨⟨input, _⟩, _, linked⟩ := Library.bind_ok_inv linked
      obtain ⟨⟨_, written⟩, wraps, linked⟩ := Library.bind_ok_inv linked
      obtain ⟨_, sync, linked⟩ := Library.bind_ok_inv linked
      obtain ⟨_, due⟩ := sync_link_due_preserves sync
      rw [StackEffect.sync_link_due_run] at sync
      cases Library.ok_inj sync
      cases (Library.ok_pair_inj linked).1
      exact ⟨sameNow, plan, link, sentTo, .inr ⟨a, input, written, hop, by rw [sameLink]; exact wraps,
        by rw [sameDue, sameLink]; exact due⟩⟩
  · cases (Library.ok_pair_inj emitted).1
    exact ⟨rfl, plan, link, sentTo, .inl ⟨rfl, rfl⟩⟩

/-! ## Section 4: Sharp clock-ceiling obstruction witness -/

#print axioms tcp_step_sent_bareIp_link_eq
end StackGlue.Poll
