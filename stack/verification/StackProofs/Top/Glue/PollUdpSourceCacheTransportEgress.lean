import StackProofs.Top.Glue.PollUdpSourceCacheEgress
import StackProofs.Top.Glue.PollTurnDispatch

/-! The native transport steps preserve the UDP source cache. -/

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

#print axioms tcp_step_keeps_cache
#print axioms udp_step_keeps_cache

end TransportCache

end StackGlue.Poll
