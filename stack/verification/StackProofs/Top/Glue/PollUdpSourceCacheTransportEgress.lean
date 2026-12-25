import StackProofs.Top.Glue.PollUdpSourceCacheEgress
import StackProofs.Top.Glue.PollTurnDispatch

/-! The native transport scheduler and closing sweep preserve the UDP source cache. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D : Type}

local macro "popResult" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "popPairResult" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

section TransportCache

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

private theorem prepare_tcp_ip_keeps_cache (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {before out : Stack R MB} {transport updated : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.TcpIpStep}
    (returned : tx.Stack.prepare_tcp_ip mem before transport = ok (plan, out, updated)) :
    UdpSourceCacheEq before out := by
  unfold tx.Stack.prepare_tcp_ip at returned
  obtain ⟨⟨next, _⟩, _, returned⟩ := Library.bind_ok_inv returned
  simp only [Std.uncurry_apply_pair] at returned
  cases next with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at returned
    obtain ⟨_, rfl, _⟩ := returned
    exact ⟨rfl, rfl, rfl, rfl⟩
  | some _ =>
    obtain ⟨sending, _, returned⟩ := Library.bind_ok_inv returned
    cases sending with
    | Now _ | Never _ =>
      popResult returned
      simp only [ok.injEq, Prod.mk.injEq] at returned
      obtain ⟨_, rfl, _⟩ := returned
      exact ⟨rfl, rfl, rfl, rfl⟩
    | Later =>
      iterate 2 popResult returned
      simp only [ok.injEq, Prod.mk.injEq] at returned
      obtain ⟨_, rfl, _⟩ := returned
      exact ⟨rfl, rfl, rfl, rfl⟩

private theorem defer_tcp_eth_keeps_cache (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {before out : Stack R MB} {transport updated : fictionet_layer_tcp.Tcp TM B G C O}
    {now : U64} {req : fictionet_interface_packets.Frame U32}
    (returned : tx.Stack.defer_tcp_eth mem before transport now req = ok (out, updated)) :
    UdpSourceCacheEq before out := by
  unfold tx.Stack.defer_tcp_eth at returned
  popResult returned
  popPairResult returned
  popResult returned
  obtain ⟨_, sync, returned⟩ := Library.bind_ok_inv returned
  popResult returned
  cases (Library.ok_pair_inj returned).1
  have kept := sync_link_due_keeps_udp_source_fields sync
  exact kept

private theorem prepare_tcp_eth_keeps_cache (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {before out : Stack R MB} {transport updated : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.TcpEthStep}
    (returned : tx.Stack.prepare_tcp_eth mem before transport = ok (plan, out, updated)) :
    UdpSourceCacheEq before out := by
  unfold tx.Stack.prepare_tcp_eth at returned
  obtain ⟨⟨next, _⟩, _, returned⟩ := Library.bind_ok_inv returned
  simp only [Std.uncurry_apply_pair] at returned
  cases next with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at returned
    obtain ⟨_, rfl, _⟩ := returned
    exact ⟨rfl, rfl, rfl, rfl⟩
  | some _ =>
    obtain ⟨sending, _, returned⟩ := Library.bind_ok_inv returned
    cases sending with
    | Now _ =>
      obtain ⟨⟨destination, _⟩, _, returned⟩ := Library.bind_ok_inv returned
      simp only [Std.uncurry_apply_pair] at returned
      cases destination with
      | Now _ =>
        iterate 2 popResult returned
        split at returned <;>
          (simp only [ok.injEq, Prod.mk.injEq] at returned
           obtain ⟨_, rfl, _⟩ := returned
           exact ⟨rfl, rfl, rfl, rfl⟩)
      | Later =>
        obtain ⟨⟨_, _⟩, deferred, returned⟩ := Library.bind_ok_inv returned
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at returned
        obtain ⟨_, rfl, _⟩ := returned
        have kept := defer_tcp_eth_keeps_cache mem deferred
        exact kept
      | Never _ =>
        iterate 2 popResult returned
        simp only [ok.injEq, Prod.mk.injEq] at returned
        obtain ⟨_, rfl, _⟩ := returned
        exact ⟨rfl, rfl, rfl, rfl⟩
    | Later =>
      iterate 2 popResult returned
      simp only [ok.injEq, Prod.mk.injEq] at returned
      obtain ⟨_, rfl, _⟩ := returned
      exact ⟨rfl, rfl, rfl, rfl⟩
    | Never _ =>
      popResult returned
      simp only [ok.injEq, Prod.mk.injEq] at returned
      obtain ⟨_, rfl, _⟩ := returned
      exact ⟨rfl, rfl, rfl, rfl⟩

private theorem emit_tcp_ip_keeps_cache (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {before out : Stack R MB} {transport updated : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.IpPlan} {buffer written : Slice U8}
    (returned : tx.Stack.emit_tcp_ip mem before transport plan buffer = ok (out, updated, written)) :
    UdpSourceCacheEq before out := by
  unfold tx.Stack.emit_tcp_ip at returned
  dsimp only at returned
  split at returned
  · popPairResult returned
    split at returned
    · iterate 4 popPairResult returned
      simp only [ok.injEq, Prod.mk.injEq] at returned
      obtain ⟨rfl, _⟩ := returned
      exact ⟨rfl, rfl, rfl, rfl⟩
    · simp only [ok.injEq, Prod.mk.injEq] at returned
      obtain ⟨rfl, _⟩ := returned
      exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [ok.injEq, Prod.mk.injEq] at returned
    obtain ⟨rfl, _⟩ := returned
    exact ⟨rfl, rfl, rfl, rfl⟩

private theorem emit_tcp_eth_keeps_cache (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {before out : Stack R MB} {transport updated : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.EthPlan} {buffer written : Slice U8}
    (returned : tx.Stack.emit_tcp_eth mem before transport plan buffer = ok (out, updated, written)) :
    UdpSourceCacheEq before out := by
  unfold tx.Stack.emit_tcp_eth at returned
  dsimp only at returned
  split at returned
  · iterate 5 popPairResult returned
    obtain ⟨⟨addressed, _⟩, address, returned⟩ := Library.bind_ok_inv returned
    simp only [Std.uncurry_apply_pair] at returned
    have kept : UdpSourceCacheEq before addressed := by
      cases hop : plan.link_request.next_hop with
      | V4 _ =>
        rw [hop] at address
        popPairResult address; popResult address; popResult address
        popPairResult address; popResult address; popResult address
        popPairResult address; popResult address; popResult address
        cases (Library.ok_pair_inj address).1
        exact ⟨rfl, rfl, rfl, rfl⟩
      | V6 _ =>
        rw [hop] at address
        iterate 2 popPairResult address
        obtain ⟨_, refresh, address⟩ := Library.bind_ok_inv address
        cases (Library.ok_pair_inj address).1
        have frames := sync_link_due_keeps_udp_source_fields refresh
        exact frames
    split at returned
    · popPairResult returned
      popResult returned
      cases (Library.ok_pair_inj returned).1
      exact kept
    · cases (Library.ok_pair_inj returned).1
      exact kept
  · cases (Library.ok_pair_inj returned).1
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem tcp_step_keeps_cache {isIp : Bool} {now : time.Instant}
    {before out : iface.InterfaceOf R MB} {dev dev' : D} {ss ss' : Sockets} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp before now dev ss =
      ok (went, out, dev', ss')) : UdpSourceCacheEq before.stack out.stack := by
  unfold iface.egress.InterfaceOf.tcp_step at returned
  cases isIp with
  | true =>
    simp only [↓reduceIte] at returned
    obtain ⟨⟨plan, _, _⟩, prepared, returned⟩ := Library.bind_ok_inv returned
    simp only [Std.uncurry_apply_pair] at returned
    have prior := prepare_tcp_ip_keeps_cache tcp.fictionet_layer_tcpmemoryMemoryInst prepared
    cases plan with
    | None | Retry =>
      simp only [ok.injEq, Prod.mk.injEq] at returned
      obtain ⟨_, rfl, _⟩ := returned
      exact prior
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, sent, returned⟩ := Library.bind_ok_inv returned
      simp only [Std.uncurry_apply_pair] at returned
      unfold iface.egress.InterfaceOf.send_tcp_ip at sent
      obtain ⟨⟨lent, _⟩, _, sent⟩ := Library.bind_ok_inv sent
      simp only [Std.uncurry_apply_pair] at sent
      cases lent with
      | none =>
        simp only [ok.injEq, Prod.mk.injEq] at sent
        obtain ⟨_, rfl, _⟩ := sent
        split at returned <;>
          (simp only [ok.injEq, Prod.mk.injEq] at returned
           obtain ⟨_, rfl, _⟩ := returned
           exact prior)
      | some _ =>
        obtain ⟨⟨_, _, _⟩, emitted, sent⟩ := Library.bind_ok_inv sent
        simp only [Std.uncurry_apply_pair] at sent
        popResult sent
        simp only [ok.injEq, Prod.mk.injEq] at sent
        obtain ⟨_, rfl, _⟩ := sent
        have next := emit_tcp_ip_keeps_cache tcp.fictionet_layer_tcpmemoryMemoryInst emitted
        split at returned <;>
          (simp only [ok.injEq, Prod.mk.injEq] at returned
           obtain ⟨_, rfl, _⟩ := returned
           exact next.trans prior)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at returned
    obtain ⟨⟨plan, _, _⟩, prepared, returned⟩ := Library.bind_ok_inv returned
    simp only [Std.uncurry_apply_pair] at returned
    have prior := prepare_tcp_eth_keeps_cache tcp.fictionet_layer_tcpmemoryMemoryInst prepared
    cases plan with
    | None | Retry =>
      simp only [ok.injEq, Prod.mk.injEq] at returned
      obtain ⟨_, rfl, _⟩ := returned
      exact prior
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, sent, returned⟩ := Library.bind_ok_inv returned
      simp only [Std.uncurry_apply_pair] at returned
      unfold iface.egress.InterfaceOf.send_tcp_eth at sent
      obtain ⟨⟨lent, _⟩, _, sent⟩ := Library.bind_ok_inv sent
      simp only [Std.uncurry_apply_pair] at sent
      cases lent with
      | none =>
        simp only [ok.injEq, Prod.mk.injEq] at sent
        obtain ⟨_, rfl, _⟩ := sent
        split at returned <;>
          (simp only [ok.injEq, Prod.mk.injEq] at returned
           obtain ⟨_, rfl, _⟩ := returned
           exact prior)
      | some _ =>
        obtain ⟨⟨_, _, _⟩, emitted, sent⟩ := Library.bind_ok_inv sent
        simp only [Std.uncurry_apply_pair] at sent
        popResult sent
        simp only [ok.injEq, Prod.mk.injEq] at sent
        obtain ⟨_, rfl, _⟩ := sent
        have next := emit_tcp_eth_keeps_cache tcp.fictionet_layer_tcpmemoryMemoryInst emitted
        split at returned <;>
          (simp only [ok.injEq, Prod.mk.injEq] at returned
           obtain ⟨_, rfl, _⟩ := returned
           exact next.trans prior)

private theorem prepare_udp_ip_keeps_cache (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {before out : Stack R MB} {transport updated : fictionet_layer_udp.Udp UM U P Rows Addr}
    {plan : tx.UdpIpStep}
    (returned : tx.Stack.prepare_udp_ip mem before transport = ok (plan, out, updated)) :
    UdpSourceCacheEq before out := by
  unfold tx.Stack.prepare_udp_ip at returned
  obtain ⟨⟨next, _⟩, _, returned⟩ := Library.bind_ok_inv returned
  simp only [Std.uncurry_apply_pair] at returned
  cases next with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at returned
    obtain ⟨_, rfl, _⟩ := returned
    exact ⟨rfl, rfl, rfl, rfl⟩
  | some _ =>
    obtain ⟨sending, _, returned⟩ := Library.bind_ok_inv returned
    cases sending with
    | Now _ | Never _ =>
      popResult returned
      simp only [ok.injEq, Prod.mk.injEq] at returned
      obtain ⟨_, rfl, _⟩ := returned
      exact ⟨rfl, rfl, rfl, rfl⟩
    | Later =>
      iterate 2 popResult returned
      simp only [ok.injEq, Prod.mk.injEq] at returned
      obtain ⟨_, rfl, _⟩ := returned
      exact ⟨rfl, rfl, rfl, rfl⟩

private theorem prepare_udp_unresolved_eth_keeps_cache (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {before out : Stack R MB} {transport updated : fictionet_layer_udp.Udp UM U P Rows Addr}
    {now : U64} {req : fictionet_interface_packets.Frame U32}
    (returned : tx.Stack.prepare_udp_unresolved_eth mem before transport now req = ok (out, updated)) :
    UdpSourceCacheEq before out := by
  unfold tx.Stack.prepare_udp_unresolved_eth at returned
  popResult returned
  popPairResult returned
  popResult returned
  obtain ⟨_, sync, returned⟩ := Library.bind_ok_inv returned
  popResult returned
  cases (Library.ok_pair_inj returned).1
  have kept := sync_link_due_keeps_udp_source_fields sync
  exact kept

private theorem prepare_udp_eth_keeps_cache (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {before out : Stack R MB} {transport updated : fictionet_layer_udp.Udp UM U P Rows Addr}
    {plan : tx.UdpEthStep}
    (returned : tx.Stack.prepare_udp_eth mem before transport = ok (plan, out, updated)) :
    UdpSourceCacheEq before out := by
  unfold tx.Stack.prepare_udp_eth at returned
  obtain ⟨⟨next, _⟩, _, returned⟩ := Library.bind_ok_inv returned
  simp only [Std.uncurry_apply_pair] at returned
  cases next with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at returned
    obtain ⟨_, rfl, _⟩ := returned
    exact ⟨rfl, rfl, rfl, rfl⟩
  | some _ =>
    unfold tx.Stack.prepare_udp_eth_unit at returned
    obtain ⟨⟨sending, _⟩, _, returned⟩ := Library.bind_ok_inv returned
    simp only [Std.uncurry_apply_pair] at returned
    cases sending with
    | Now _ =>
      obtain ⟨⟨destination, _⟩, _, returned⟩ := Library.bind_ok_inv returned
      simp only [Std.uncurry_apply_pair] at returned
      cases destination with
      | Now _ =>
        iterate 2 popResult returned
        split at returned <;>
          (simp only [ok.injEq, Prod.mk.injEq] at returned
           obtain ⟨_, rfl, _⟩ := returned
           exact ⟨rfl, rfl, rfl, rfl⟩)
      | Later =>
        obtain ⟨⟨_, _⟩, deferred, returned⟩ := Library.bind_ok_inv returned
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at returned
        obtain ⟨_, rfl, _⟩ := returned
        have kept := prepare_udp_unresolved_eth_keeps_cache mem deferred
        exact kept
      | Never _ =>
        iterate 2 popResult returned
        simp only [ok.injEq, Prod.mk.injEq] at returned
        obtain ⟨_, rfl, _⟩ := returned
        exact ⟨rfl, rfl, rfl, rfl⟩
    | Later =>
      iterate 2 popResult returned
      simp only [ok.injEq, Prod.mk.injEq] at returned
      obtain ⟨_, rfl, _⟩ := returned
      exact ⟨rfl, rfl, rfl, rfl⟩
    | Never _ =>
      popResult returned
      simp only [ok.injEq, Prod.mk.injEq] at returned
      obtain ⟨_, rfl, _⟩ := returned
      exact ⟨rfl, rfl, rfl, rfl⟩

private theorem emit_udp_ip_keeps_cache (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {before out : Stack R MB} {transport updated : fictionet_layer_udp.Udp UM U P Rows Addr}
    {plan : tx.IpPlan} {buffer written : Slice U8}
    (returned : tx.Stack.emit_udp_ip mem before transport plan buffer = ok (out, updated, written)) :
    UdpSourceCacheEq before out := by
  unfold tx.Stack.emit_udp_ip at returned
  dsimp only at returned
  split at returned
  · iterate 4 popPairResult returned
    simp only [ok.injEq, Prod.mk.injEq] at returned
    obtain ⟨rfl, _⟩ := returned
    exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [ok.injEq, Prod.mk.injEq] at returned
    obtain ⟨rfl, _⟩ := returned
    exact ⟨rfl, rfl, rfl, rfl⟩

private theorem emit_udp_eth_keeps_cache (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {before out : Stack R MB} {transport updated : fictionet_layer_udp.Udp UM U P Rows Addr}
    {plan : tx.EthPlan} {buffer written : Slice U8}
    (returned : tx.Stack.emit_udp_eth mem before transport plan buffer = ok (out, updated, written)) :
    UdpSourceCacheEq before out := by
  unfold tx.Stack.emit_udp_eth at returned
  dsimp only at returned
  split at returned
  · iterate 6 popPairResult returned
    obtain ⟨⟨_, _⟩, hopResult, returned⟩ := Library.bind_ok_inv returned
    simp only [Std.uncurry_apply_pair] at returned
    obtain ⟨addressed, sync, returned⟩ := Library.bind_ok_inv returned
    have kept : UdpSourceCacheEq before addressed := by
      cases hop : plan.link_request.next_hop with
      | V4 _ =>
        rw [hop] at hopResult
        cases (Library.ok_pair_inj hopResult).2
        simp only [Bool.false_eq_true, ↓reduceIte] at sync
        cases Library.ok_inj sync
        exact ⟨rfl, rfl, rfl, rfl⟩
      | V6 _ =>
        rw [hop] at hopResult
        cases (Library.ok_pair_inj hopResult).2
        simp only [↓reduceIte] at sync
        have frames := sync_link_due_keeps_udp_source_fields sync
        exact frames
    split at returned
    · popPairResult returned
      popResult returned
      cases (Library.ok_pair_inj returned).1
      exact kept
    · cases (Library.ok_pair_inj returned).1
      exact kept
  · cases (Library.ok_pair_inj returned).1
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem udp_step_keeps_cache {isIp : Bool} {now : time.Instant}
    {before out : iface.InterfaceOf R MB} {dev dev' : D} {ss ss' : Sockets} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.udp_step isIp driver tcp udp before now dev ss =
      ok (went, out, dev', ss')) : UdpSourceCacheEq before.stack out.stack := by
  unfold iface.egress.InterfaceOf.udp_step at returned
  cases isIp with
  | true =>
    simp only [↓reduceIte] at returned
    obtain ⟨⟨plan, _, _⟩, prepared, returned⟩ := Library.bind_ok_inv returned
    simp only [Std.uncurry_apply_pair] at returned
    have prior := prepare_udp_ip_keeps_cache udp.fictionet_layer_udpmemoryMemoryInst prepared
    cases plan with
    | None | Retry =>
      simp only [ok.injEq, Prod.mk.injEq] at returned
      obtain ⟨_, rfl, _⟩ := returned
      exact prior
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, sent, returned⟩ := Library.bind_ok_inv returned
      simp only [Std.uncurry_apply_pair] at returned
      unfold iface.egress.InterfaceOf.send_udp_ip at sent
      obtain ⟨⟨lent, _⟩, _, sent⟩ := Library.bind_ok_inv sent
      simp only [Std.uncurry_apply_pair] at sent
      cases lent with
      | none =>
        simp only [ok.injEq, Prod.mk.injEq] at sent
        obtain ⟨_, rfl, _⟩ := sent
        split at returned <;>
          (simp only [ok.injEq, Prod.mk.injEq] at returned
           obtain ⟨_, rfl, _⟩ := returned
           exact prior)
      | some _ =>
        obtain ⟨⟨_, _, _⟩, emitted, sent⟩ := Library.bind_ok_inv sent
        simp only [Std.uncurry_apply_pair] at sent
        popResult sent
        simp only [ok.injEq, Prod.mk.injEq] at sent
        obtain ⟨_, rfl, _⟩ := sent
        have next := emit_udp_ip_keeps_cache udp.fictionet_layer_udpmemoryMemoryInst emitted
        split at returned <;>
          (simp only [ok.injEq, Prod.mk.injEq] at returned
           obtain ⟨_, rfl, _⟩ := returned
           exact next.trans prior)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at returned
    obtain ⟨⟨plan, _, _⟩, prepared, returned⟩ := Library.bind_ok_inv returned
    simp only [Std.uncurry_apply_pair] at returned
    have prior := prepare_udp_eth_keeps_cache udp.fictionet_layer_udpmemoryMemoryInst prepared
    cases plan with
    | None | Retry =>
      simp only [ok.injEq, Prod.mk.injEq] at returned
      obtain ⟨_, rfl, _⟩ := returned
      exact prior
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, sent, returned⟩ := Library.bind_ok_inv returned
      simp only [Std.uncurry_apply_pair] at returned
      unfold iface.egress.InterfaceOf.send_udp_eth at sent
      obtain ⟨⟨lent, _⟩, _, sent⟩ := Library.bind_ok_inv sent
      simp only [Std.uncurry_apply_pair] at sent
      cases lent with
      | none =>
        simp only [ok.injEq, Prod.mk.injEq] at sent
        obtain ⟨_, rfl, _⟩ := sent
        split at returned <;>
          (simp only [ok.injEq, Prod.mk.injEq] at returned
           obtain ⟨_, rfl, _⟩ := returned
           exact prior)
      | some _ =>
        obtain ⟨⟨_, _, _⟩, emitted, sent⟩ := Library.bind_ok_inv sent
        simp only [Std.uncurry_apply_pair] at sent
        popResult sent
        simp only [ok.injEq, Prod.mk.injEq] at sent
        obtain ⟨_, rfl, _⟩ := sent
        have next := emit_udp_eth_keeps_cache udp.fictionet_layer_udpmemoryMemoryInst emitted
        split at returned <;>
          (simp only [ok.injEq, Prod.mk.injEq] at returned
           obtain ⟨_, rfl, _⟩ := returned
           exact next.trans prior)

private theorem tcp_turn_run_keeps_cache {before after : iface.InterfaceOf R MB}
    {sockets written : Sockets} {dev dev' : D} {isIp waits sent finalSent : Bool} {went : iface.Went}
    (run : TcpTurnRun isIp driver tcp udp now waits before dev sockets sent after dev' written finalSent went) :
    UdpSourceCacheEq before.stack after.stack := by
  induction run with
  | stop _ step | sentIdle step _ _ _ | sentYieldWake step _ _ _ _ | sentYield step _ _ =>
    exact tcp_step_keeps_cache step
  | sentMoreWake step _ _ _ _ _ ih | sentMore step _ _ _ ih =>
    exact ih.trans (tcp_step_keeps_cache step)

private theorem udp_turn_run_keeps_cache {before after : iface.InterfaceOf R MB}
    {sockets written : Sockets} {dev dev' : D} {isIp due sent finalSent : Bool} {went : iface.Went}
    (run : UdpTurnRun isIp driver tcp udp now due before dev sockets sent after dev' written finalSent went) :
    UdpSourceCacheEq before.stack after.stack := by
  induction run with
  | stop _ step | sentYield step _ => exact udp_step_keeps_cache step
  | sentMore step _ _ ih => exact ih.trans (udp_step_keeps_cache step)

private theorem tcp_leg_keeps_cache {before after : iface.InterfaceOf R MB}
    {sockets written : Sockets} {dev dev' : D} {isIp due waits prior marked : Bool} {went : iface.Went}
    (run : (if due then iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp before now dev sockets waits prior
      else ok (.Nothing, before, dev, sockets, prior)) = ok (went, after, dev', written, marked)) :
    UdpSourceCacheEq before.stack after.stack := by
  cases due with
  | false =>
    cases (Prod.mk.inj (Library.ok_pair_inj run).2).1
    exact ⟨rfl, rfl, rfl, rfl⟩
  | true =>
    obtain ⟨_, _, _, steps, _, _, _⟩ := tcp_turn_to_run run
    exact tcp_turn_run_keeps_cache steps

private theorem udp_leg_keeps_cache {before after : iface.InterfaceOf R MB}
    {sockets written : Sockets} {dev dev' : D} {isIp due waits prior marked : Bool} {went : iface.Went}
    (run : (if waits then iface.egress.InterfaceOf.udp_turn isIp driver tcp udp before now dev sockets due prior
      else ok (.Nothing, before, dev, sockets, prior)) = ok (went, after, dev', written, marked)) :
    UdpSourceCacheEq before.stack after.stack := by
  cases waits with
  | false =>
    cases (Prod.mk.inj (Library.ok_pair_inj run).2).1
    exact ⟨rfl, rfl, rfl, rfl⟩
  | true =>
    obtain ⟨_, steps, _⟩ := udp_turn_to_run run
    exact udp_turn_run_keeps_cache steps

private theorem turn_keeps_cache {before after : iface.InterfaceOf R MB}
    {sockets written : Sockets} {dev dev' : D} {isIp due waits prior marked : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.turn isIp driver tcp udp before now dev sockets (due, waits) prior =
      ok (went, after, dev', written, marked)) :
    UdpSourceCacheEq before.stack after.stack := by
  cases turn : before.stack.turn with
  | First =>
    rw [turn_tcp_first_eq _ _ _ _ _ _ _ _ _ _ _ turn] at run
    obtain ⟨⟨first, _, _, _, _⟩, ran, rest⟩ := Library.bind_ok_inv run
    have kept := tcp_leg_keeps_cache ran
    cases first with
    | Nothing => exact (udp_leg_keeps_cache (due := false) rest).trans kept
    | Sent | Retry | Full =>
      cases Library.ok_inj rest
      exact kept
  | Second =>
    rw [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ turn] at run
    obtain ⟨⟨first, _, _, _, _⟩, ran, rest⟩ := Library.bind_ok_inv run
    have kept := udp_leg_keeps_cache ran
    cases first with
    | Nothing => exact (tcp_leg_keeps_cache (waits := false) rest).trans kept
    | Sent | Retry | Full =>
      cases Library.ok_inj rest
      exact kept

private theorem lower_drain_keeps_cache {before after : iface.InterfaceOf R MB}
    {dev dev' : D} {prior continues marked : Bool}
    (run : iface.egress.InterfaceOf.lower_drain driver before now dev prior = ok (continues, after, dev', marked)) :
    UdpSourceCacheEq before.stack after.stack := by
  exact lower_drain_keeps_udp_source_fields (lower_drain_to_run run)

private theorem round_keeps_cache {before : State} {advance : EgressAdvance State}
    {isIp udpEmpty tcpIdle prior : Bool}
    (run : egressRound isIp udpEmpty tcpIdle driver now tcp udp before prior = ok advance) :
    match advance with
    | .next after _ | .stop after _ _ => UdpSourceCacheEq before.ifaceState.stack after.ifaceState.stack := by
  unfold egressRound egressRoundBody at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨due, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, waits⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  by_cases enabled : (due || waits) = true
  · simp only [enabled, ↓reduceIte] at run
    obtain ⟨⟨went, turned, _, _, _⟩, turn, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have kept := turn_keeps_cache turn
    cases went with
    | Sent | Full =>
      cases Library.ok_inj run
      exact kept
    | Nothing =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact kept
    | Retry =>
      obtain ⟨⟨lower, lowered, _⟩, retry, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      have lowerCache : UdpSourceCacheEq turned.stack lowered := lower_step_keeps_udp_source_fields retry
      have lowerKept := lowerCache.trans kept
      cases lower with
      | Nothing | Retry =>
        cases Library.ok_inj run
        exact lowerKept
      | Full =>
        obtain ⟨_, pulled, run⟩ := Library.bind_ok_inv run
        rcases pullAfterRetry_cases pulled with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;>
          (cases Library.ok_inj run; exact lowerKept)
      | Sent =>
        obtain ⟨⟨continues, _, _, _⟩, drain, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        have drained := (lower_drain_keeps_cache drain).trans lowerKept
        obtain ⟨_, pulled, run⟩ := Library.bind_ok_inv run
        rcases pullAfterRetry_cases pulled with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;>
          cases continues <;> (cases Library.ok_inj run; exact drained)
  · simp only [enabled] at run
    cases Library.ok_inj run
    exact ⟨rfl, rfl, rfl, rfl⟩

private theorem until_keeps_cache {before after : State}
    {isIp udpEmpty tcpIdle prior marked resume : Bool}
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) before prior after marked resume) :
    UdpSourceCacheEq before.ifaceState.stack after.ifaceState.stack := by
  induction run with
  | stop ran => exact round_keeps_cache ran
  | next ran _ ih => exact ih.trans (round_keeps_cache ran)

private theorem blocking_keeps_cache {before after : State}
    {isIp udpEmpty tcpIdle prior marked resume : Bool}
    (run : UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle before prior after marked resume) :
    UdpSourceCacheEq before.ifaceState.stack after.ifaceState.stack := by
  cases run with
  | full lower => exact lower_drain_keeps_udp_source_fields lower
  | ready lower rounds =>
    exact (until_keeps_cache rounds).trans (lower_drain_keeps_udp_source_fields lower)

private theorem resume_keeps_cache {before after : State} {isIp udpEmpty tcpIdle : Bool}
    (run : ResumeRun driver now tcp udp isIp udpEmpty tcpIdle before after) :
    UdpSourceCacheEq before.ifaceState.stack after.ifaceState.stack := by
  induction run with
  | @stop before _ ready _ _ phase =>
    have kept := blocking_keeps_cache (egress_phase_to_run (start := { before with sockets := ready }) phase)
    exact kept
  | @again before _ _ ready _ _ phase _ ih =>
    have kept := blocking_keeps_cache (egress_phase_to_run (start := { before with sockets := ready }) phase)
    exact ih.trans kept

variable {isIp udpEmpty received changed : Bool}

/-- The exact native egress loop retains the address cache established by its
pre-egress prefix, including the resume after a blocking send. -/
theorem egress_loop_keeps_udp_source_fields {before out : State}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty before out received changed) :
    UdpSourceCacheEq before.ifaceState.stack out.ifaceState.stack := by
  obtain ⟨_, mid, resume, _, blocking, tail⟩ := run
  have initial := blocking_keeps_cache blocking
  cases resume with
  | false => exact tail ▸ initial
  | true => exact (resume_keeps_cache tail).trans initial

/-- The actual public poll writeback preserves the prefix cache through all
egress rounds and its final socket sweep. -/
theorem public_poll_preserves_prefix_udp_sources {before out : State}
    {timestamp : time.Instant} {answer : iface.PollResult}
    {input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr}
    (entered : pollBeforeEgress driver tcp udp before timestamp = ok input)
    (valid : StackUdpSourcesValid input.state.ifaceState.stack)
    (returned : iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, out.toTuple)) :
    StackUdpSourcesValid out.ifaceState.stack := by
  obtain ⟨actual, mid, _, _, prepared, loop, _, _, final, _⟩ :=
    (public_poll_run_iff driver tcp udp before out timestamp answer).1 returned
  have same := Library.ok_inj (prepared.symm.trans entered)
  subst actual
  obtain ⟨primary, addresses, _⟩ := egress_loop_keeps_udp_source_fields loop
  rw [← final]
  exact valid.of_cache_eq primary addresses

#print axioms tcp_step_keeps_cache
#print axioms udp_step_keeps_cache
#print axioms egress_loop_keeps_udp_source_fields
#print axioms public_poll_preserves_prefix_udp_sources

end TransportCache

end StackGlue.Poll
