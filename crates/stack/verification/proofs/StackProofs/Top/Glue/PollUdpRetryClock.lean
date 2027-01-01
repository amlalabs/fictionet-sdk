import StackProofs.Acceptance.OnMemory
import Library
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Effect.Iface.TurnBack
import StackProofs.Effect.Tx.DeferUdpEth
import StackProofs.Effect.Tx.PrepareUdpEth
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Effect.Tx.SendUdpEth
import StackProofs.Effect.Tx.SendUdpIp
import StackProofs.Top.Glue.PollUdpTurn

/-! UDP scheduling preserves the poll clock through sends, device
denials and neighbour discovery. -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}

private theorem udp_unresolved_clock
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {before after : stackOn! lm im} {host host' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {tick : U64} {request : fictionet_interface_packets.Frame U32}
    (returned : tx.Stack.prepare_udp_unresolved_eth lm.mem im.mem mem before host tick request = ok (after, host')) :
    after.last_now = before.last_now := by
  cases StackEffect.Tx.DeferUdpEth.of_run returned with
  | waits asks _ _ sync _ =>
    rw [StackEffect.sync_link_due_eq] at sync
    split at sync <;> (obtain rfl := Library.ok_inj sync; dsimp only; rw [StackEffect.Tx.ask_frame asks])

private theorem udp_bare_prepare_clock
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {before after : stackOn! lm im} {host host' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {step : tx.UdpIpStep}
    (returned : tx.Stack.prepare_udp_ip lm.mem im.mem mem before host = ok (step, after, host')) :
    after.last_now = before.last_now := by
  cases StackEffect.Tx.PrepareUdpIp.of_run returned <;> rfl

private theorem udp_ethernet_prepare_clock
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {before after : stackOn! lm im} {host host' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {step : tx.UdpEthStep}
    (returned : tx.Stack.prepare_udp_eth lm.mem im.mem mem before host = ok (step, after, host')) :
    after.last_now = before.last_now := by
  cases StackEffect.Tx.PrepareUdpEth.of_run returned with
  | unresolved _ _ _ waits => exact (udp_unresolved_clock mem waits.run :)
  | _ => rfl

private theorem udp_bare_emit_clock
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {before after : stackOn! lm im} {host host' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {plan : tx.IpPlan} {buf out : Slice U8}
    (returned : tx.Stack.emit_udp_ip lm.mem im.mem mem before host plan buf = ok (after, host', out)) :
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
    {before after : stackOn! lm im} {host host' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {plan : tx.EthPlan} {buf out : Slice U8}
    (returned : tx.Stack.emit_udp_eth lm.mem im.mem mem before host plan buf = ok (after, host', out)) :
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

/-- UDP's step keeps the clock of the poll on either medium. -/
theorem udp_step_keeps_clock
    {driver : device.Device D} {now : fictionet_core.Time}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp : Bool} {s s' : ifaceOn! lm im} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s now dev set =
      ok (went, s', dev', set')) :
    s'.stack.last_now = s.stack.last_now := by
  unfold iface.egress.InterfaceOf.udp_step at returned
  cases isIp <;> simp only [Bool.false_eq_true, ↓reduceIte] at returned
  all_goals
    obtain ⟨⟨plan, _, _⟩, prepared, step⟩ := Library.bind_ok_inv returned
    have first := by first
      | exact udp_bare_prepare_clock _ prepared
      | exact udp_ethernet_prepare_clock _ prepared
    cases plan with
    | None | Retry => cases Library.ok_inj step; exact first
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step
      cases StackEffect.Iface.TurnBackUdp.of_run turned with
      | full => exact first
      | sent _ _ emitted _ => cases emitted; exact first
    | Emit _ =>
      obtain ⟨⟨sent, _, _, _⟩, send, step⟩ := Library.bind_ok_inv step
      first
      | cases StackEffect.Tx.SendUdpIp.of_run send with
        | refused _ => cases Library.ok_inj step; exact first
        | sent _ emit _ => cases Library.ok_inj step; exact (udp_bare_emit_clock _ emit).trans first
      | cases StackEffect.Tx.SendUdpEth.of_run send with
        | refused _ => cases Library.ok_inj step; exact first
        | sent _ emit _ => cases Library.ok_inj step; exact (udp_ethernet_emit_clock _ emit).trans first

/-- A retry preserves the native poll clock before the lower handoff. -/
theorem udp_step_retry_keeps_clock
    {driver : device.Device D} {now : fictionet_core.Time}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp : Bool} {s s' : ifaceOn! lm im} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (returned : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s now dev set =
      ok (.Retry, s', dev', set')) :
    s'.stack.last_now = s.stack.last_now :=
  udp_step_keeps_clock returned

#print axioms udp_step_keeps_clock
#print axioms udp_step_retry_keeps_clock

end StackGlue.Poll
