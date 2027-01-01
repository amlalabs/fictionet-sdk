import IpLayer.Top.HostWrap
import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollNetTraceIpTransport
import StackProofs.Top.Glue.PollNetTraceIpFollow
import StackProofs.Top.Glue.PollNetTraceIpRoom

/-! # What a transport's write asked of IP

The transport writes its octets in the room, and IP wraps them: one call, on the octets the
native write gives it. A plan that does not fit the room writes nothing and calls nothing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackDriven.Prepare (ipTakes)
open StackHeadlineJoin (tcpTakes udpTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {TM UM TE UE B G C O P Q Rows Addr : Type}

local notation "openRange" => core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
local notation "openTo" => core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)

/-- The one call of IP of a write that fits its room. -/
private theorem wrap_ran {s : stackOn! lm im} {write : UnitWriter} {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    {start header total : Usize} {out body wrote packet written : Slice U8} {back put : Slice U8 → Slice U8}
    {after : StackEffect.StackIp im}
    (opened : openRange out { start := header, «end» := total } = ok (body, back)) (writes : write body = ok wrote)
    (again : openRange (back wrote) { start := start, «end» := total } = ok (packet, put))
    (wraps : (ipTakes im).LayerInst.wrap s.ip s.last_now request packet = ok (after, written)) :
    ∃ calls, wrapCalls s write request start header total out = ok calls ∧ IpCallsRan calls s.ip after := by
  refine ⟨_, ?_, .one (.wrap (request := request) (room := packet) (written := written) wraps)⟩
  unfold wrapCalls
  follow opened
  follow writes
  follow again
  follow wraps

private theorem tcp_writes {tcp : sockets.TcpMemory TM TE B G C O} {host next : fictionet_layer_tcp.Tcp TM B G C O}
    {now : U64} {body wrote : Slice U8}
    (run : (tcpTakes tcp.fictionet_layer_tcpmemoryMemoryInst).LayerInst.emit host now body = ok (next, wrote)) :
    tcpWriter tcp host now body = ok wrote := by
  unfold tcpWriter
  follow run

private theorem udp_writes {udp : sockets.UdpMemory UM UE P Q Rows Addr} {host next : fictionet_layer_udp.Udp UM P Q Rows Addr}
    {now : U64} {body wrote : Slice U8}
    (run : (udpTakes udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.emit host now body = ok (next, wrote)) :
    udpWriter udp host now body = ok wrote := by
  unfold udpWriter
  follow run

theorem emit_udp_ip_wrote {udp : sockets.UdpMemory UM UE P Q Rows Addr} {s after : stackOn! lm im}
    {host next : fictionet_layer_udp.Udp UM P Q Rows Addr} {plan : tx.IpPlan} {out written : Slice U8}
    (run : tx.Stack.emit_udp_ip lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst s host plan out = ok (after, next, written)) :
    ∃ calls, bareEmitCalls s (udpWriter udp host s.last_now) plan (some out) = ok calls ∧
      IpCallsRan calls s.ip after.ip := by
  unfold tx.Stack.emit_udp_ip at run
  unfold bareEmitCalls
  dsimp only at run ⊢
  split at run
  · rename_i room
    rw [ite_eq_left room]
    obtain ⟨⟨_, _⟩, opened, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, writes, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, again, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, wraps, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    obtain ⟨_, again⟩ := open_range_of_to again
    exact wrap_ran opened (udp_writes writes) again wraps
  · rename_i room
    rw [ite_eq_right room]
    cases Library.ok_inj run
    exact ⟨[], rfl, .none _⟩

theorem emit_udp_eth_wrote {udp : sockets.UdpMemory UM UE P Q Rows Addr} {s after : stackOn! lm im}
    {host next : fictionet_layer_udp.Udp UM P Q Rows Addr} {plan : tx.EthPlan} {out written : Slice U8}
    (run : tx.Stack.emit_udp_eth lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst s host plan out = ok (after, next, written)) :
    ∃ calls, etherEmitCalls s (udpWriter udp host s.last_now) plan (some out) = ok calls ∧
      IpCallsRan calls s.ip after.ip := by
  unfold tx.Stack.emit_udp_eth at run
  unfold etherEmitCalls
  dsimp only at run ⊢
  split at run
  · rename_i room
    rw [ite_eq_left room]
    obtain ⟨⟨_, _⟩, opened, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, writes, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, again, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨ip, _⟩, wraps, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, marks⟩, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨last, synced, run⟩ := Library.bind_ok_inv run
    have kept : last.ip = ip := by
      cases marks with
      | true => have kept := (stack_sync_link_due_keeps synced).1; exact kept
      | false => cases Library.ok_inj synced; rfl
    have same : after.ip = last.ip := by
      split at run
      · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run; rfl
      · cases Library.ok_inj run; rfl
    rw [same, kept]
    exact wrap_ran opened (udp_writes writes) again wraps
  · rename_i room
    rw [ite_eq_right room]
    cases Library.ok_inj run
    exact ⟨[], rfl, .none _⟩

theorem emit_tcp_ip_wrote {tcp : sockets.TcpMemory TM TE B G C O} {s after : stackOn! lm im}
    {host next : fictionet_layer_tcp.Tcp TM B G C O} {plan : tx.IpPlan} {out written : Slice U8}
    (bare : plan.request.options.len = 0#u8) (run : tx.Stack.emit_tcp_ip lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst s host plan out = ok (after, next, written)) :
    ∃ room calls, prefixRoom plan.total (some out) = ok room ∧
      bareEmitCalls s (tcpWriter tcp host s.last_now) plan room = ok calls ∧ IpCallsRan calls s.ip after.ip := by
  unfold tx.Stack.emit_tcp_ip at run
  unfold prefixRoom
  dsimp only at run ⊢
  split at run
  · rename_i fits
    rw [ite_eq_left fits]
    obtain ⟨⟨part, _⟩, first, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨enough, value, _⟩ := open_to_read first
    have size : (Slice.len part).val = plan.total.val := by
      change part.val.length = _
      rw [value, List.length_take]; exact Nat.min_eq_left enough
    follow first
    refine ⟨some part, ?_⟩
    unfold bareEmitCalls
    dsimp only
    split at run
    · rename_i header
      have header : plan.hdr_len.val ≤ (Slice.len part).val := header
      have room : (decide (plan.hdr_len ≤ plan.total) && decide (plan.total ≤ Slice.len part)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨show plan.hdr_len.val ≤ plan.total.val by omega, show plan.total.val ≤ (Slice.len part).val by omega⟩
      rw [ite_eq_left room]
      obtain ⟨⟨_, inside⟩, opened, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, wrote⟩, writes, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨packet, _⟩, again, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _⟩, wraps, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      have length := open_range_back_length opened wrote
      obtain rfl := open_to_again first length again
      obtain ⟨part', put, whole, value', _⟩ := Machines.Calls.index_to_mut (inside wrote) plan.total
        (show plan.total.val ≤ _ by rw [length]; change _ ≤ (Slice.len part).val; omega)
      rw [← Slice.index_mut_SliceIndexRangeToUsizeSliceInst] at whole
      have all : part' = inside wrote := Slice.ext _ _ (by
        rw [value', List.slice, List.drop_zero, List.take_of_length_le]
        change (Slice.length _) ≤ _; rw [length]; change (Slice.len part).val ≤ _; omega)
      rw [all] at whole
      obtain ⟨_, whole⟩ := open_range_of_to whole
      obtain ⟨calls, listed, ran⟩ := wrap_ran (s := s) (request := plan.request) opened (tcp_writes writes) whole
        (IpLayerTop.wrap_iff.mpr ⟨_, rfl, (IpLayerTop.host_wrap_bare_iff bare).mpr wraps⟩)
      exact ⟨calls, rfl, listed, ran⟩
    · rename_i header
      have room : ¬ (decide (plan.hdr_len ≤ plan.total) && decide (plan.total ≤ Slice.len part)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        rintro ⟨small, _⟩
        refine header (show plan.hdr_len.val ≤ (Slice.len part).val from ?_)
        have small : plan.hdr_len.val ≤ plan.total.val := small
        omega
      rw [ite_eq_right room]
      cases Library.ok_inj run
      exact ⟨[], rfl, rfl, .none _⟩
  · rename_i fits
    rw [ite_eq_right fits]
    cases Library.ok_inj run
    exact ⟨none, [], rfl, rfl, .none _⟩

theorem emit_tcp_eth_wrote {tcp : sockets.TcpMemory TM TE B G C O} {s after : stackOn! lm im}
    {host next : fictionet_layer_tcp.Tcp TM B G C O} {plan : tx.EthPlan} {out written : Slice U8}
    (bare : plan.ip_request.options.len = 0#u8) (run : tx.Stack.emit_tcp_eth lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst s host plan out = ok (after, next, written)) :
    ∃ room calls, prefixRoom plan.frame_len (some out) = ok room ∧
      etherEmitCalls s (tcpWriter tcp host s.last_now) plan room = ok calls ∧ IpCallsRan calls s.ip after.ip := by
  unfold tx.Stack.emit_tcp_eth at run
  unfold prefixRoom
  dsimp only at run ⊢
  split at run
  · rename_i room
    have parts := room
    simp only [Bool.and_eq_true, decide_eq_true_eq] at parts
    obtain ⟨⟨⟨a, b⟩, c⟩, fits⟩ := parts
    rw [ite_eq_left fits]
    obtain ⟨⟨part, _⟩, first, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, opened, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, writes, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, again, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨host, _⟩, wraps, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨last, _⟩, linked, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run linked
    obtain ⟨enough, value, _⟩ := open_to_read first
    have size : plan.frame_len ≤ Slice.len part := by
      change plan.frame_len.val ≤ part.val.length
      rw [value, List.length_take]; exact le_of_eq (Nat.min_eq_left enough).symm
    follow first
    refine ⟨some part, ?_⟩
    unfold etherEmitCalls
    dsimp only
    rw [ite_eq_left (by simp only [a, b, c, size, decide_true, Bool.and_self])]
    have kept : last.ip = { s.ip with host := host } := by
      cases hop : plan.link_request.next_hop with
      | V4 =>
        rw [hop] at linked
        obtain ⟨⟨_, _⟩, _, linked⟩ := Library.bind_ok_inv linked
        obtain ⟨_, _, linked⟩ := Library.bind_ok_inv linked
        obtain ⟨_, _, linked⟩ := Library.bind_ok_inv linked
        obtain ⟨⟨_, _⟩, _, linked⟩ := Library.bind_ok_inv linked
        obtain ⟨_, _, linked⟩ := Library.bind_ok_inv linked
        obtain ⟨_, _, linked⟩ := Library.bind_ok_inv linked
        obtain ⟨⟨_, _⟩, _, linked⟩ := Library.bind_ok_inv linked
        obtain ⟨_, _, linked⟩ := Library.bind_ok_inv linked
        obtain ⟨_, _, linked⟩ := Library.bind_ok_inv linked
        cases Library.ok_inj linked; rfl
      | V6 =>
        rw [hop] at linked
        obtain ⟨⟨_, _⟩, _, linked⟩ := Library.bind_ok_inv linked
        obtain ⟨⟨_, _⟩, _, linked⟩ := Library.bind_ok_inv linked
        obtain ⟨_, sync, linked⟩ := Library.bind_ok_inv linked
        cases Library.ok_inj linked
        have kept := (stack_sync_link_due_keeps sync).1
        exact kept
    have same : after.ip = last.ip := by
      split at run
      · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run; rfl
      · cases Library.ok_inj run; rfl
    rw [same, kept]
    obtain ⟨calls, listed, ran⟩ := wrap_ran opened (tcp_writes writes) again
      (IpLayerTop.wrap_iff.mpr ⟨_, rfl, (IpLayerTop.host_wrap_bare_iff bare).mpr wraps⟩)
    exact ⟨calls, rfl, listed, ran⟩
  · rename_i room
    cases Library.ok_inj run
    by_cases fits : plan.frame_len ≤ Slice.len out
    · rw [ite_eq_left fits]
      obtain ⟨part, back, first, value, _⟩ := Machines.Calls.index_to_mut out plan.frame_len fits
      rw [← Slice.index_mut_SliceIndexRangeToUsizeSliceInst] at first
      follow first
      refine ⟨some part, [], rfl, ?_, .none _⟩
      unfold etherEmitCalls
      dsimp only
      rw [ite_eq_right]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at room ⊢
      exact fun ⟨rest, _⟩ => room ⟨rest, fits⟩
    · rw [ite_eq_right fits]
      exact ⟨none, [], rfl, rfl, .none _⟩

#print axioms emit_udp_ip_wrote
#print axioms emit_udp_eth_wrote
#print axioms emit_tcp_ip_wrote
#print axioms emit_tcp_eth_wrote

end StackGlue.Poll
