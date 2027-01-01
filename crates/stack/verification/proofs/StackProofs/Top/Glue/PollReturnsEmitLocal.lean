import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Tx.EmitLocal
import StackProofs.Top.Glue.PollReturnsRoom

/-! # A transport's packet to the host itself is written, and that returns

There is room for it behind the reassemblies, the transport writes its unit and IP the header. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

variable {im : IpMemory} {s : stackOn! lm im} {plan : tx.IpPlan} {len place stop : Usize}

/-- The packet that `plan` says fits in IP's memory from `place` to `stop`, and IP can write its header there. -/
structure InsideRoom (s : stackOn! lm im) (plan : tx.IpPlan) (len place stop : Usize) : Prop where
  size : plan.hdr_len + len = ok plan.total
  fits : tx.can_wrap_local_len plan.request plan.total = ok true
  gives : fictionet_layer_ip.reasm.Reassembly.local_scratch (ipMem im) s.ip.reasm plan.total = ok (some place)
  reach : place + plan.total = ok stop
  inside : ∀ octets, im.reassemblyRef.as_ref s.ip.reasm.memory = ok octets → stop.val ≤ octets.length
  wraps : ∀ packet : Slice U8, packet.length = plan.total.val →
    ∃ r, fictionet_layer_ip.Host.wrap_inside (ipMem im) s.ip.host s.last_now plan.request packet = ok r

private theorem InsideRoom.header (room : InsideRoom s plan len place stop) : plan.total.val = plan.hdr_len.val + len.val := by
  have sum := UScalar.add_equiv plan.hdr_len len
  rw [room.size] at sum
  exact sum.2.1

/-- The room is lent for the packet, and behind the header for the transport's unit. -/
private theorem InsideRoom.opened (room : InsideRoom s plan len place stop) : ∃ octets out part, ∃ putBack : Slice U8 →
    im.Reassembly, ∃ back put,
    im.reassemblyMut.as_mut s.ip.reasm.memory = ok (octets, putBack) ∧
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) octets
      { start := place, «end» := stop } = ok (out, back) ∧
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) out
      { start := plan.hdr_len, «end» := plan.total } = ok (part, put) ∧
    part.length = len.val ∧ ∀ written, (put written).length = plan.total.val := by
  have header := room.header
  have order := UScalar.add_equiv place plan.total
  rw [room.reach] at order
  obtain ⟨octets, putBack, reads, lends, -⟩ := im.reassemblyLaw s.ip.reasm.memory
  obtain ⟨out, back, opened, -⟩ := room_between octets place stop (by have := order.2.1; omega) (room.inside _ reads)
  have whole := slice_range_length opened room.reach
  obtain ⟨part, put, cut, window⟩ := room_between out plan.hdr_len plan.total (by omega) whole.ge
  exact ⟨octets, out, part, putBack, back, put, lends, opened, cut, by rw [window.size]; omega, fun written =>
      (window.put written).trans whole⟩

/-- **`emit_local_tcp_into` returns**, with the packet written. -/
theorem emit_local_tcp_returns {M Buffer Runs Rows Owed : Type} {mem : fictionet_layer_tcp.memory.Memory M Buffer Runs Rows Owed}
    {host : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed} (room : InsideRoom s plan len place stop)
    (emits : ∀ out : Slice U8, out.length = len.val → ∃ host' out',
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem host s.last_now out = ok (host', out') ∧ out'.length = out.length) :
    ∃ wrote host', tx.Stack.emit_local_tcp_into lm.mem im.mem mem s host plan = ok (some place, wrote, host') := by
  obtain ⟨octets, out, part, putBack, back, put, lends, opened, cut, size, long⟩ := room.opened
  obtain ⟨_, written, emitted, -⟩ := emits part size
  obtain ⟨⟨_, _⟩, wrapped⟩ := room.wraps (put written) (long written)
  have header : ¬ plan.hdr_len > plan.total := by have := room.header; scalar_tac
  unfold tx.Stack.emit_local_tcp_into
  rw [ite_eq_right header, room.fits, bind_ok, ite_eq_left rfl, room.gives, bind_ok]
  dsimp only
  rw [show (ipMem im).coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut _ = _ from lends, bind_ok, uncurry_apply_pair,
    room.reach, bind_ok, opened, bind_ok, uncurry_apply_pair, cut, bind_ok, uncurry_apply_pair, emitted, bind_ok,
    uncurry_apply_pair, wrapped, bind_ok]
  exact ⟨_, _, rfl⟩

/-- **`emit_local_udp_into` returns**, with the packet written. -/
theorem emit_local_udp_returns {M Meta Payload Rows Addresses : Type}
    {mem : fictionet_layer_udp.memory.Memory M Meta Payload Rows Addresses}
    {udp : fictionet_layer_udp.Udp M Meta Payload Rows Addresses} (room : InsideRoom s plan len place stop)
    (emits : ∀ out : Slice U8, out.length = len.val → ∃ udp' out',
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem udp s.last_now out = ok (udp', out') ∧ out'.length = out.length) :
    ∃ wrote udp', tx.Stack.emit_local_udp_into lm.mem im.mem mem s udp plan = ok (some place, wrote, udp') := by
  obtain ⟨octets, out, part, putBack, back, put, lends, opened, cut, size, long⟩ := room.opened
  obtain ⟨_, written, emitted, -⟩ := emits part size
  obtain ⟨⟨_, _⟩, wrapped⟩ := room.wraps (put written) (long written)
  have header : ¬ plan.hdr_len > plan.total := by have := room.header; scalar_tac
  unfold tx.Stack.emit_local_udp_into
  rw [ite_eq_right header, room.fits, bind_ok, ite_eq_left rfl, room.gives, bind_ok]
  dsimp only
  rw [show (ipMem im).coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut _ = _ from lends, bind_ok, uncurry_apply_pair,
    room.reach, bind_ok, opened, bind_ok, uncurry_apply_pair, cut, bind_ok, uncurry_apply_pair, emitted, bind_ok,
    uncurry_apply_pair, wrapped, bind_ok]
  exact ⟨_, _, rfl⟩

#print axioms emit_local_tcp_returns
#print axioms emit_local_udp_returns

end StackGlue.Poll
