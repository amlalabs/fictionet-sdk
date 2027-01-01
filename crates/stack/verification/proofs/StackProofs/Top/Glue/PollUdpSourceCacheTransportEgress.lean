import StackProofs.Top.Glue.PollUdpSourceCacheEgress
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.PrepareUdpEth
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Effect.Tx.SendTcpEth
import StackProofs.Effect.Tx.SendTcpIp
import StackProofs.Effect.Tx.SendUdpEth
import StackProofs.Effect.Tx.SendUdpIp
import StackProofs.Top.Glue.PollTurnDispatch

/-! The native transport steps preserve the UDP source cache, and the turn that the lookups have. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D : Type}

local macro "popResult" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "popPairResult" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

section TransportCache

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : fictionet_core.Time}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

private theorem ask_send_kept {s asked : stackOn! lm im} {now : U64} {request : fictionet_interface_packets.Frame U32}
    (ran : StackEffect.Tx.ask s now request = ok asked) : SendKept s asked :=
  ⟨by rw [StackEffect.Tx.ask_frame ran]; exact ⟨rfl, rfl, rfl, rfl⟩, StackEffect.Tx.ask_keeps_now ran⟩

private theorem prepare_tcp_ip_send_kept (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {before out : stackOn! lm im} {transport updated : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.TcpIpStep}
    (returned : tx.Stack.prepare_tcp_ip lm.mem im.mem mem before transport = ok (plan, out, updated)) :
    SendKept before out := by
  cases StackEffect.Tx.PrepareTcpIp.of_run returned with
  | idle | inside | emit | later | never => exact ⟨⟨rfl, rfl, rfl, rfl⟩, id⟩

private theorem prepare_tcp_eth_send_kept (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {before out : stackOn! lm im} {transport updated : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.TcpEthStep}
    (returned : tx.Stack.prepare_tcp_eth lm.mem im.mem mem before transport = ok (plan, out, updated)) :
    SendKept before out := by
  cases StackEffect.Tx.PrepareTcpEth.of_run returned with
  | idle | inside | emit | refused | later | never => exact ⟨⟨rfl, rfl, rfl, rfl⟩, id⟩
  | unresolved _ _ _ waits =>
    obtain ⟨asks, _, _, sync, _⟩ := waits
    have asked := ask_send_kept asks
    exact (sync_link_due_send_kept sync).trans asked

private theorem emit_tcp_ip_send_kept (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {before out : stackOn! lm im} {transport updated : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.IpPlan} {buffer written : Slice U8}
    (returned : tx.Stack.emit_tcp_ip lm.mem im.mem mem before transport plan buffer = ok (out, updated, written)) :
    SendKept before out := by
  unfold tx.Stack.emit_tcp_ip at returned
  dsimp only at returned
  split at returned
  · popPairResult returned
    split at returned
    · iterate 4 popPairResult returned
      simp only [ok.injEq, Prod.mk.injEq] at returned
      obtain ⟨rfl, _⟩ := returned
      exact ⟨⟨rfl, rfl, rfl, rfl⟩, id⟩
    · simp only [ok.injEq, Prod.mk.injEq] at returned
      obtain ⟨rfl, _⟩ := returned
      exact ⟨⟨rfl, rfl, rfl, rfl⟩, id⟩
  · simp only [ok.injEq, Prod.mk.injEq] at returned
    obtain ⟨rfl, _⟩ := returned
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, id⟩

private theorem emit_tcp_eth_send_kept (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {before out : stackOn! lm im} {transport updated : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.EthPlan} {buffer written : Slice U8}
    (returned : tx.Stack.emit_tcp_eth lm.mem im.mem mem before transport plan buffer = ok (out, updated, written)) :
    SendKept before out := by
  unfold tx.Stack.emit_tcp_eth at returned
  dsimp only at returned
  split at returned
  · iterate 5 popPairResult returned
    obtain ⟨⟨addressed, _⟩, address, returned⟩ := Library.bind_ok_inv returned
    simp only [Std.uncurry_apply_pair] at returned
    have kept : SendKept before addressed := by
      cases hop : plan.link_request.next_hop with
      | V4 _ =>
        rw [hop] at address
        popPairResult address; popResult address; popResult address
        popPairResult address; popResult address; popResult address
        popPairResult address; popResult address; popResult address
        cases (Library.ok_pair_inj address).1
        exact ⟨⟨rfl, rfl, rfl, rfl⟩, id⟩
      | V6 _ =>
        rw [hop] at address
        iterate 2 popPairResult address
        obtain ⟨_, refresh, address⟩ := Library.bind_ok_inv address
        cases (Library.ok_pair_inj address).1
        have frames := sync_link_due_send_kept refresh
        exact frames
    split at returned
    · popPairResult returned
      popResult returned
      cases (Library.ok_pair_inj returned).1
      exact kept
    · cases (Library.ok_pair_inj returned).1
      exact kept
  · cases (Library.ok_pair_inj returned).1
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, id⟩

theorem tcp_step_send_kept {isIp : Bool} {now : fictionet_core.Time}
    {before out : ifaceOn! lm im} {dev dev' : D} {ss ss' : Sockets} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp before now dev ss =
      ok (went, out, dev', ss')) : SendKept before.stack out.stack := by
  unfold iface.egress.InterfaceOf.tcp_step at returned
  cases isIp with
  | true =>
    simp only [↓reduceIte] at returned
    obtain ⟨⟨plan, _, _⟩, prepared, returned⟩ := Library.bind_ok_inv returned
    simp only [Std.uncurry_apply_pair] at returned
    have prior := prepare_tcp_ip_send_kept _ prepared
    cases plan with
    | None | Retry => cases Library.ok_inj returned; exact prior
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, returned⟩ := Library.bind_ok_inv returned
      cases Library.ok_inj returned
      obtain ⟨_, _, _, rfl⟩ := (StackEffect.Iface.TurnBackTcp.of_run turned).beside
      exact prior
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, sent, returned⟩ := Library.bind_ok_inv returned
      simp only [Std.uncurry_apply_pair] at returned
      cases StackEffect.Tx.SendTcpIp.of_run sent with
      | refused => split at returned <;> cases Library.ok_inj returned <;> exact prior
      | sent _ emitted =>
        have next := emit_tcp_ip_send_kept _ emitted
        split at returned <;> cases Library.ok_inj returned <;> exact next.trans prior
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at returned
    obtain ⟨⟨plan, _, _⟩, prepared, returned⟩ := Library.bind_ok_inv returned
    simp only [Std.uncurry_apply_pair] at returned
    have prior := prepare_tcp_eth_send_kept _ prepared
    cases plan with
    | None | Retry => cases Library.ok_inj returned; exact prior
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, returned⟩ := Library.bind_ok_inv returned
      cases Library.ok_inj returned
      obtain ⟨_, _, _, rfl⟩ := (StackEffect.Iface.TurnBackTcp.of_run turned).beside
      exact prior
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, sent, returned⟩ := Library.bind_ok_inv returned
      simp only [Std.uncurry_apply_pair] at returned
      cases StackEffect.Tx.SendTcpEth.of_run sent with
      | refused => split at returned <;> cases Library.ok_inj returned <;> exact prior
      | sent _ emitted =>
        have next := emit_tcp_eth_send_kept _ emitted
        split at returned <;> cases Library.ok_inj returned <;> exact next.trans prior

private theorem prepare_udp_ip_send_kept (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {before out : stackOn! lm im} {transport updated : fictionet_layer_udp.Udp UM U P Rows Addr}
    {plan : tx.UdpIpStep}
    (returned : tx.Stack.prepare_udp_ip lm.mem im.mem mem before transport = ok (plan, out, updated)) :
    SendKept before out := by
  cases StackEffect.Tx.PrepareUdpIp.of_run returned with
  | idle | inside | emit | later | never => exact ⟨⟨rfl, rfl, rfl, rfl⟩, id⟩

private theorem prepare_udp_eth_send_kept (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {before out : stackOn! lm im} {transport updated : fictionet_layer_udp.Udp UM U P Rows Addr}
    {plan : tx.UdpEthStep}
    (returned : tx.Stack.prepare_udp_eth lm.mem im.mem mem before transport = ok (plan, out, updated)) :
    SendKept before out := by
  cases StackEffect.Tx.PrepareUdpEth.of_run returned with
  | idle | inside | emit | refused | later | never => exact ⟨⟨rfl, rfl, rfl, rfl⟩, id⟩
  | unresolved _ _ _ waits =>
    obtain ⟨asks, _, _, sync, _⟩ := waits
    have asked := ask_send_kept asks
    exact (sync_link_due_send_kept sync).trans asked

private theorem emit_udp_ip_send_kept (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {before out : stackOn! lm im} {transport updated : fictionet_layer_udp.Udp UM U P Rows Addr}
    {plan : tx.IpPlan} {buffer written : Slice U8}
    (returned : tx.Stack.emit_udp_ip lm.mem im.mem mem before transport plan buffer = ok (out, updated, written)) :
    SendKept before out := by
  unfold tx.Stack.emit_udp_ip at returned
  dsimp only at returned
  split at returned
  · iterate 4 popPairResult returned
    simp only [ok.injEq, Prod.mk.injEq] at returned
    obtain ⟨rfl, _⟩ := returned
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, id⟩
  · simp only [ok.injEq, Prod.mk.injEq] at returned
    obtain ⟨rfl, _⟩ := returned
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, id⟩

private theorem emit_udp_eth_send_kept (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {before out : stackOn! lm im} {transport updated : fictionet_layer_udp.Udp UM U P Rows Addr}
    {plan : tx.EthPlan} {buffer written : Slice U8}
    (returned : tx.Stack.emit_udp_eth lm.mem im.mem mem before transport plan buffer = ok (out, updated, written)) :
    SendKept before out := by
  unfold tx.Stack.emit_udp_eth at returned
  dsimp only at returned
  split at returned
  · iterate 6 popPairResult returned
    obtain ⟨⟨_, _⟩, hopResult, returned⟩ := Library.bind_ok_inv returned
    simp only [Std.uncurry_apply_pair] at returned
    obtain ⟨addressed, sync, returned⟩ := Library.bind_ok_inv returned
    have kept : SendKept before addressed := by
      cases hop : plan.link_request.next_hop with
      | V4 _ =>
        rw [hop] at hopResult
        cases (Library.ok_pair_inj hopResult).2
        simp only [Bool.false_eq_true, ↓reduceIte] at sync
        cases Library.ok_inj sync
        exact ⟨⟨rfl, rfl, rfl, rfl⟩, id⟩
      | V6 _ =>
        rw [hop] at hopResult
        cases (Library.ok_pair_inj hopResult).2
        simp only [↓reduceIte] at sync
        have frames := sync_link_due_send_kept sync
        exact frames
    split at returned
    · popPairResult returned
      popResult returned
      cases (Library.ok_pair_inj returned).1
      exact kept
    · cases (Library.ok_pair_inj returned).1
      exact kept
  · cases (Library.ok_pair_inj returned).1
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, id⟩

theorem udp_step_send_kept {isIp : Bool} {now : fictionet_core.Time}
    {before out : ifaceOn! lm im} {dev dev' : D} {ss ss' : Sockets} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp before now dev ss =
      ok (went, out, dev', ss')) : SendKept before.stack out.stack := by
  unfold iface.egress.InterfaceOf.udp_step at returned
  cases isIp with
  | true =>
    simp only [↓reduceIte] at returned
    obtain ⟨⟨plan, _, _⟩, prepared, returned⟩ := Library.bind_ok_inv returned
    simp only [Std.uncurry_apply_pair] at returned
    have prior := prepare_udp_ip_send_kept _ prepared
    cases plan with
    | None | Retry => cases Library.ok_inj returned; exact prior
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, returned⟩ := Library.bind_ok_inv returned
      cases Library.ok_inj returned
      obtain ⟨_, _, _, rfl⟩ := (StackEffect.Iface.TurnBackUdp.of_run turned).beside
      exact prior
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, sent, returned⟩ := Library.bind_ok_inv returned
      simp only [Std.uncurry_apply_pair] at returned
      cases StackEffect.Tx.SendUdpIp.of_run sent with
      | refused => split at returned <;> cases Library.ok_inj returned <;> exact prior
      | sent _ emitted =>
        have next := emit_udp_ip_send_kept _ emitted
        split at returned <;> cases Library.ok_inj returned <;> exact next.trans prior
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at returned
    obtain ⟨⟨plan, _, _⟩, prepared, returned⟩ := Library.bind_ok_inv returned
    simp only [Std.uncurry_apply_pair] at returned
    have prior := prepare_udp_eth_send_kept _ prepared
    cases plan with
    | None | Retry => cases Library.ok_inj returned; exact prior
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, returned⟩ := Library.bind_ok_inv returned
      cases Library.ok_inj returned
      obtain ⟨_, _, _, rfl⟩ := (StackEffect.Iface.TurnBackUdp.of_run turned).beside
      exact prior
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, sent, returned⟩ := Library.bind_ok_inv returned
      simp only [Std.uncurry_apply_pair] at returned
      cases StackEffect.Tx.SendUdpEth.of_run sent with
      | refused => split at returned <;> cases Library.ok_inj returned <;> exact prior
      | sent _ emitted =>
        have next := emit_udp_eth_send_kept _ emitted
        split at returned <;> cases Library.ok_inj returned <;> exact next.trans prior

end TransportCache

end StackGlue.Poll
