import Library
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Top.Glue.PollUdpTurn

/-! Retrying UDP retains the poll clock even when it starts neighbour discovery. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

private theorem udp_unresolved_clock
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {before after : Stack R MB} {host host' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {tick : U64} {request : fictionet_interface_packets.Frame U32}
    (returned : tx.Stack.prepare_udp_unresolved_eth mem before host tick request = ok (after, host')) :
    after.last_now = before.last_now := by
  unfold tx.Stack.prepare_udp_unresolved_eth at returned
  obtain ⟨_, _, tail⟩ := Library.bind_ok_inv returned
  obtain ⟨⟨_, _⟩, _, tail⟩ := Library.bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  obtain ⟨_, _, tail⟩ := Library.bind_ok_inv tail
  obtain ⟨synced, sync, tail⟩ := Library.bind_ok_inv tail
  obtain ⟨_, _, tail⟩ := Library.bind_ok_inv tail
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj tail)
  rw [StackEffect.sync_link_due_eq] at sync
  split at sync <;> obtain rfl := Library.ok_inj sync <;> rfl

private theorem udp_bare_retry_clock
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {before after : Stack R MB} {host host' : fictionet_layer_udp.Udp UM U P Rows Addr}
    (returned : tx.Stack.prepare_udp_ip mem before host = ok (.Retry, after, host')) :
    after.last_now = before.last_now := by
  unfold tx.Stack.prepare_udp_ip at returned
  obtain ⟨⟨offer, _⟩, _, tail⟩ := Library.bind_ok_inv returned
  simp only [uncurry_apply_pair] at tail
  cases offer with
  | none => cases congrArg Prod.fst (Library.ok_inj tail)
  | some _ =>
    obtain ⟨answer, _, tail⟩ := Library.bind_ok_inv tail
    cases answer with
    | Now _ =>
      obtain ⟨_, _, tail⟩ := Library.bind_ok_inv tail
      cases congrArg Prod.fst (Library.ok_inj tail)
    | Later =>
      obtain ⟨_, _, tail⟩ := Library.bind_ok_inv tail
      obtain ⟨_, _, tail⟩ := Library.bind_ok_inv tail
      obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj tail)
      rfl
    | Never _ =>
      obtain ⟨_, _, tail⟩ := Library.bind_ok_inv tail
      obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj tail)
      rfl

private theorem udp_ethernet_retry_clock
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {before after : Stack R MB} {host host' : fictionet_layer_udp.Udp UM U P Rows Addr}
    (returned : tx.Stack.prepare_udp_eth mem before host = ok (.Retry, after, host')) :
    after.last_now = before.last_now := by
  unfold tx.Stack.prepare_udp_eth at returned
  obtain ⟨⟨offer, _⟩, _, tail⟩ := Library.bind_ok_inv returned
  simp only [uncurry_apply_pair] at tail
  cases offer with
  | none => cases congrArg Prod.fst (Library.ok_inj tail)
  | some _ =>
    unfold tx.Stack.prepare_udp_eth_unit at tail
    obtain ⟨⟨answer, _⟩, _, tail⟩ := Library.bind_ok_inv tail
    simp only [uncurry_apply_pair] at tail
    cases answer with
    | Now _ =>
      obtain ⟨⟨linkAnswer, _⟩, _, tail⟩ := Library.bind_ok_inv tail
      simp only [uncurry_apply_pair] at tail
      cases linkAnswer with
      | Now _ =>
        obtain ⟨_, _, tail⟩ := Library.bind_ok_inv tail
        obtain ⟨_, _, tail⟩ := Library.bind_ok_inv tail
        split at tail <;> cases congrArg Prod.fst (Library.ok_inj tail)
      | Later =>
        obtain ⟨⟨_, _⟩, unresolved, tail⟩ := Library.bind_ok_inv tail
        obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj tail)
        have kept := udp_unresolved_clock mem unresolved
        exact kept
      | Never _ =>
        obtain ⟨_, _, tail⟩ := Library.bind_ok_inv tail
        obtain ⟨_, _, tail⟩ := Library.bind_ok_inv tail
        obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj tail)
        rfl
    | Later =>
      obtain ⟨_, _, tail⟩ := Library.bind_ok_inv tail
      obtain ⟨_, _, tail⟩ := Library.bind_ok_inv tail
      obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj tail)
      rfl
    | Never _ =>
      obtain ⟨_, _, tail⟩ := Library.bind_ok_inv tail
      obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj tail)
      rfl

/-- All translated UDP retries preserve the native poll clock. -/
theorem udp_step_retry_keeps_clock
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (returned : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set =
      ok (.Retry, s', dev', set')) :
    s'.stack.last_now = s.stack.last_now := by
  unfold iface.egress.InterfaceOf.udp_step at returned
  cases isIp with
  | true =>
    simp only [↓reduceIte] at returned
    obtain ⟨⟨step, _, _⟩, prepare, tail⟩ := Library.bind_ok_inv returned
    simp only [uncurry_apply_pair] at tail
    cases step with
    | None => cases congrArg Prod.fst (Library.ok_inj tail)
    | Retry =>
      obtain ⟨_, rfl, _, _⟩ := Prod.mk.inj (Library.ok_inj tail)
      exact udp_bare_retry_clock _ prepare
    | Emit plan =>
      obtain ⟨⟨sent, _, _, _⟩, _, tail⟩ := Library.bind_ok_inv tail
      cases sent <;> cases congrArg Prod.fst (Library.ok_inj tail)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at returned
    obtain ⟨⟨step, _, _⟩, prepare, tail⟩ := Library.bind_ok_inv returned
    simp only [uncurry_apply_pair] at tail
    cases step with
    | None => cases congrArg Prod.fst (Library.ok_inj tail)
    | Retry =>
      obtain ⟨_, rfl, _, _⟩ := Prod.mk.inj (Library.ok_inj tail)
      exact udp_ethernet_retry_clock _ prepare
    | Emit plan =>
      obtain ⟨⟨sent, _, _, _⟩, _, tail⟩ := Library.bind_ok_inv tail
      cases sent <;> cases congrArg Prod.fst (Library.ok_inj tail)

#print axioms udp_step_retry_keeps_clock

end StackGlue.Poll
