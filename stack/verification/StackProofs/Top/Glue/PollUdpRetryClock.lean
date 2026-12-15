import Library
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Top.Glue.PollUdpTurn

/-! UDP scheduling preserves the poll clock through sends, device
denials and neighbour discovery. -/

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

private theorem udp_bare_prepare_clock
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {before after : Stack R MB} {host host' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {step : tx.UdpIpStep}
    (returned : tx.Stack.prepare_udp_ip mem before host = ok (step, after, host')) :
    after.last_now = before.last_now := by
  unfold tx.Stack.prepare_udp_ip at returned
  obtain ⟨⟨offer, _⟩, _, tail⟩ := Library.bind_ok_inv returned
  simp only [uncurry_apply_pair] at tail
  cases offer with
  | none =>
    obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj tail)
    rfl
  | some _ =>
    obtain ⟨answer, _, tail⟩ := Library.bind_ok_inv tail
    cases answer with
    | Now _ =>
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

private theorem udp_ethernet_prepare_clock
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {before after : Stack R MB} {host host' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {step : tx.UdpEthStep}
    (returned : tx.Stack.prepare_udp_eth mem before host = ok (step, after, host')) :
    after.last_now = before.last_now := by
  unfold tx.Stack.prepare_udp_eth at returned
  obtain ⟨⟨offer, _⟩, _, tail⟩ := Library.bind_ok_inv returned
  simp only [uncurry_apply_pair] at tail
  cases offer with
  | none =>
    obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj tail)
    rfl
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
        split at tail <;> obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj tail) <;> rfl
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

private theorem udp_bare_emit_clock
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {before after : Stack R MB} {host host' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {plan : tx.IpPlan} {buf out : Slice U8}
    (returned : tx.Stack.emit_udp_ip mem before host plan buf = ok (after, host', out)) :
    after.last_now = before.last_now := by
  unfold tx.Stack.emit_udp_ip at returned
  dsimp only at returned
  split at returned
  · obtain ⟨⟨_, _⟩, _, tail⟩ := Library.bind_ok_inv returned
    simp only [uncurry_apply_pair] at tail
    obtain ⟨⟨_, _⟩, _, tail⟩ := Library.bind_ok_inv tail
    simp only [uncurry_apply_pair] at tail
    obtain ⟨⟨_, _⟩, _, tail⟩ := Library.bind_ok_inv tail
    simp only [uncurry_apply_pair] at tail
    obtain ⟨⟨_, _⟩, _, tail⟩ := Library.bind_ok_inv tail
    simp only [uncurry_apply_pair] at tail
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj tail
    rfl
  · obtain ⟨rfl, _⟩ := Library.ok_pair_inj returned
    rfl

private theorem udp_ethernet_emit_clock
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {before after : Stack R MB} {host host' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {plan : tx.EthPlan} {buf out : Slice U8}
    (returned : tx.Stack.emit_udp_eth mem before host plan buf = ok (after, host', out)) :
    after.last_now = before.last_now := by
  unfold tx.Stack.emit_udp_eth at returned
  dsimp only at returned
  split at returned
  · obtain ⟨⟨_, _⟩, _, tail⟩ := Library.bind_ok_inv returned
    simp only [uncurry_apply_pair] at tail
    obtain ⟨⟨_, _⟩, _, tail⟩ := Library.bind_ok_inv tail
    simp only [uncurry_apply_pair] at tail
    obtain ⟨⟨_, _⟩, _, tail⟩ := Library.bind_ok_inv tail
    simp only [uncurry_apply_pair] at tail
    obtain ⟨⟨_, _⟩, _, tail⟩ := Library.bind_ok_inv tail
    simp only [uncurry_apply_pair] at tail
    obtain ⟨⟨_, _⟩, _, tail⟩ := Library.bind_ok_inv tail
    simp only [uncurry_apply_pair] at tail
    obtain ⟨⟨_, _⟩, _, tail⟩ := Library.bind_ok_inv tail
    simp only [uncurry_apply_pair] at tail
    obtain ⟨⟨_, syncNeeded⟩, _, tail⟩ := Library.bind_ok_inv tail
    simp only [uncurry_apply_pair] at tail
    obtain ⟨updated, sync, tail⟩ := Library.bind_ok_inv tail
    have preserved : updated.last_now = before.last_now := by
      cases syncNeeded
      · simp only [Bool.false_eq_true, ↓reduceIte] at sync
        obtain rfl := Library.ok_inj sync
        rfl
      · simp only [↓reduceIte] at sync
        rw [StackEffect.sync_link_due_eq] at sync
        split at sync <;> obtain rfl := Library.ok_inj sync <;> rfl
    split at tail
    · obtain ⟨⟨_, _⟩, _, tail⟩ := Library.bind_ok_inv tail
      simp only [uncurry_apply_pair] at tail
      obtain ⟨_, _, tail⟩ := Library.bind_ok_inv tail
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj tail
      exact preserved
    · obtain ⟨rfl, _⟩ := Library.ok_pair_inj tail
      exact preserved
  · obtain ⟨rfl, _⟩ := Library.ok_pair_inj returned
    rfl

/-- UDP's native step keeps the poll's last clock on either medium. -/
theorem udp_step_schedule_frame
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set =
      ok (went, s', dev', set')) :
    s'.stack.last_now = s.stack.last_now ∧ set'.udp.count = set.udp.count := by
  unfold iface.egress.InterfaceOf.udp_step at returned
  cases isIp with
  | true =>
    simp only [↓reduceIte] at returned
    obtain ⟨⟨step, stack, _⟩, prepare, tail⟩ := Library.bind_ok_inv returned
    simp only [uncurry_apply_pair] at tail
    have clock := udp_bare_prepare_clock _ prepare
    cases step with
    | None | Retry =>
      obtain ⟨_, rfl, _, rfl⟩ := Prod.mk.inj (Library.ok_inj tail)
      exact ⟨clock, rfl⟩
    | Emit plan =>
      obtain ⟨⟨sent, after, written, _⟩, run, tail⟩ := Library.bind_ok_inv tail
      simp only [uncurry_apply_pair] at tail
      have sentFrame : after.last_now = stack.last_now ∧ written.udp.count = set.udp.count := by
        unfold iface.egress.InterfaceOf.send_udp_ip at run
        obtain ⟨⟨loan, _⟩, _, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        cases loan with
        | none =>
          obtain ⟨_, rfl, rfl, _⟩ := Prod.mk.inj (Library.ok_inj run)
          exact ⟨rfl, rfl⟩
        | some _ =>
          obtain ⟨⟨_, _, _⟩, emitted, run⟩ := Library.bind_ok_inv run
          simp only [uncurry_apply_pair] at run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, rfl, rfl, _⟩ := Prod.mk.inj (Library.ok_inj run)
          exact ⟨udp_bare_emit_clock _ emitted, rfl⟩
      split at tail <;> obtain ⟨_, rfl, _, rfl⟩ := Prod.mk.inj (Library.ok_inj tail) <;>
        exact ⟨sentFrame.1.trans clock, sentFrame.2⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at returned
    obtain ⟨⟨step, stack, _⟩, prepare, tail⟩ := Library.bind_ok_inv returned
    simp only [uncurry_apply_pair] at tail
    have clock := udp_ethernet_prepare_clock _ prepare
    cases step with
    | None | Retry =>
      obtain ⟨_, rfl, _, rfl⟩ := Prod.mk.inj (Library.ok_inj tail)
      exact ⟨clock, rfl⟩
    | Emit plan =>
      obtain ⟨⟨sent, after, written, _⟩, run, tail⟩ := Library.bind_ok_inv tail
      simp only [uncurry_apply_pair] at tail
      have sentFrame : after.last_now = stack.last_now ∧ written.udp.count = set.udp.count := by
        unfold iface.egress.InterfaceOf.send_udp_eth at run
        obtain ⟨⟨loan, _⟩, _, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        cases loan with
        | none =>
          obtain ⟨_, rfl, rfl, _⟩ := Prod.mk.inj (Library.ok_inj run)
          exact ⟨rfl, rfl⟩
        | some _ =>
          obtain ⟨⟨_, _, _⟩, emitted, run⟩ := Library.bind_ok_inv run
          simp only [uncurry_apply_pair] at run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, rfl, rfl, _⟩ := Prod.mk.inj (Library.ok_inj run)
          exact ⟨udp_ethernet_emit_clock _ emitted, rfl⟩
      split at tail <;> obtain ⟨_, rfl, _, rfl⟩ := Prod.mk.inj (Library.ok_inj tail) <;>
        exact ⟨sentFrame.1.trans clock, sentFrame.2⟩

/-- UDP prepares, retries and sends use the current poll clock. -/
theorem udp_step_keeps_clock
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set =
      ok (went, s', dev', set')) :
    s'.stack.last_now = s.stack.last_now :=
  (udp_step_schedule_frame returned).1

/-- A retry preserves the native poll clock before the lower handoff. -/
theorem udp_step_retry_keeps_clock
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (returned : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set =
      ok (.Retry, s', dev', set')) :
    s'.stack.last_now = s.stack.last_now :=
  udp_step_keeps_clock returned

#print axioms udp_step_schedule_frame
#print axioms udp_step_keeps_clock
#print axioms udp_step_retry_keeps_clock

end StackGlue.Poll
