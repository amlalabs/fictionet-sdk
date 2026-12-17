import StackProofs.Top.Glue.PollReturnsLowerPrepare

/-! # A lower frame is written into any room that is long enough

The room may be longer than the frame. What is written back has the length of the room. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackDriven.Prepare (linkTakes ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- A range opened, and the length kept by any write of its own length. -/
private theorem opens (out : Slice U8) {start stop : Usize} (ordered : start.val ≤ stop.val) (fits : stop.val ≤ out.length) :
    ∃ (sub : Slice U8) (back : Slice U8 → Slice U8),
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) out
        { start, «end» := stop } = ok (sub, back) ∧ sub.length = stop.val - start.val ∧
      ∀ v : Slice U8, (back v).length = out.length := by
  obtain ⟨sub, back, run, read, write⟩ := index_range_mut out start stop ⟨ordered, fits⟩
  change stop.val ≤ out.val.length at fits
  refine ⟨sub, back, by rwa [Slice.index_mut_SliceIndexRangeUsizeSliceInst], ?_, fun v => ?_⟩
  · rw [Slice.length, read, List.slice, List.length_take, List.length_drop]; omega
  · change (back v).val.length = out.val.length
    rw [write, List.length_setSlice!]

private theorem opens_front (out : Slice U8) {stop : Usize} (fits : stop.val ≤ out.length) :
    ∃ (sub : Slice U8) (back : Slice U8 → Slice U8),
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) out
        { «end» := stop } = ok (sub, back) ∧ sub.length = stop.val ∧ ∀ v : Slice U8, (back v).length = out.length := by
  obtain ⟨sub, back, run, read, write⟩ := index_to_mut out stop fits
  change stop.val ≤ out.val.length at fits
  refine ⟨sub, back, by rwa [Slice.index_mut_SliceIndexRangeToUsizeSliceInst], ?_, fun v => ?_⟩
  · rw [Slice.length, read, List.slice, List.length_take, List.length_drop]; omega
  · change (back v).val.length = out.val.length
    rw [write, List.length_setSlice!]

/-- Zeros behind the frame, when it is shorter than the least. -/
private theorem pads (out : Slice U8) {total least : Usize} (ordered : total.val ≤ least.val) (fits : least.val ≤ out.length) :
    ∃ padded : Slice U8, (if total < least then do
        let (s, back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) out
          { start := total, «end» := least }
        let z ← core.slice.Slice.fill core.clone.CloneU8 s 0#u8
        ok (back z)
      else ok out) = ok padded ∧ padded.length = out.length := by
  split
  · obtain ⟨sub, back, run, _, keeps⟩ := opens out ordered fits
    obtain ⟨z, filled, _⟩ := fill_zero sub
    exact ⟨back z, by simp only [run, Std.bind_ok, uncurry_apply_pair, filled], keeps z⟩
  · exact ⟨out, rfl, rfl⟩

private theorem due_run (s : Stack R MB) : ∃ s', Stack.sync_link_due s = ok s' := by
  rw [StackEffect.sync_link_due_eq]; split <;> exact ⟨_, rfl⟩

private theorem progress_run (ip : StackDriven.IpState R MB) : ∃ ip',
    fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
      (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
      ip = ok ip' := by
  rcases IpEffect.ip_lower_progress_effect (StackEffect.Tx.ipMem R MB) ip with same | cleared
  · exact ⟨_, same⟩
  · exact ⟨_, cleared⟩

/-- Link's own frame. -/
theorem emit_link_returns {s : Stack R MB} {len : Usize} {room : Slice U8} (enough : len.val ≤ room.length)
    (writes : ∀ out : Slice U8, out.length = len.val → ∃ link wire,
      linkTakes.LayerInst.emit s.link s.last_now out = ok (link, wire)) :
    ∃ out bytes, tx.Stack.emit_lower s (.Link { len, frame_len := len }) room = ok (out, bytes) ∧
      bytes.length = room.length := by
  have fits : len ≤ room.len := enough
  obtain ⟨body, back, opened, size, keeps⟩ := opens_front room enough
  obtain ⟨link, wire, emitted⟩ := writes body size
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
    fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
    s.link s.last_now body = _ at emitted
  obtain ⟨ip, progress⟩ := progress_run s.ip
  obtain ⟨out, due⟩ := due_run { s with link, ip }
  refine ⟨out, back wire, ?_, keeps wire⟩
  unfold tx.Stack.emit_lower tx.Stack.emit_link
  simp only [le_refl, fits, decide_true, Bool.and_self, ↓reduceIte, lt_self_iff_false, opened, Std.bind_ok,
    uncurry_apply_pair, emitted, progress, due]

/-- IP's packet with Link's header, and zeros behind a short frame. -/
theorem emit_ip_returns {s : Stack R MB} {plan : tx.IpOnlyPlan} {room : Slice U8}
    (ordered : plan.link_len.val ≤ plan.total.val) (fits : plan.total.val ≤ plan.frame_len.val)
    (enough : plan.frame_len.val ≤ room.length)
    (writes : ∀ out : Slice U8, out.length = plan.total.val - plan.link_len.val → ∃ ip packet,
      (ipTakes R MB).LayerInst.emit s.ip s.last_now out = ok (ip, packet))
    (wraps : ∀ out : Slice U8, out.length = plan.total.val → ∃ link wire,
      linkTakes.LayerInst.wrap s.link s.last_now plan.request out = ok (link, wire)) :
    ∃ out bytes, tx.Stack.emit_lower s (.Ip plan) room = ok (out, bytes) ∧ bytes.length = room.length := by
  have g₁ : plan.link_len ≤ plan.total := ordered
  have g₂ : plan.total ≤ plan.frame_len := fits
  have g₃ : plan.frame_len ≤ room.len := enough
  obtain ⟨body, back₁, open₁, size₁, keeps₁⟩ := opens room ordered (fits.trans enough)
  obtain ⟨ip, packet, emitted⟩ := writes body size₁
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
    (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
    s.ip s.last_now body = _ at emitted
  obtain ⟨framed, back₂, open₂, size₂, keeps₂⟩ := opens_front (back₁ packet) (stop := plan.total)
    (by rw [keeps₁]; exact fits.trans enough)
  obtain ⟨link, wire, wrapped⟩ := wraps framed size₂
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
    fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
    s.link s.last_now plan.request framed = _ at wrapped
  have kept : (back₂ wire).length = room.length := (keeps₂ wire).trans (keeps₁ packet)
  obtain ⟨bytes, padded, size⟩ := pads (back₂ wire) fits (by rw [kept]; exact enough)
  obtain ⟨out, due⟩ := due_run { s with link, ip }
  refine ⟨out, bytes, ?_, size.trans kept⟩
  unfold tx.Stack.emit_lower tx.Stack.emit_ip
  simp only [g₁, g₂, g₃, decide_true, Bool.and_self, ↓reduceIte, open₁, Std.bind_ok, uncurry_apply_pair, emitted,
    open₂, wrapped]
  erw [padded]
  simp only [Std.bind_ok, due]

#print axioms emit_link_returns
#print axioms emit_ip_returns

end StackGlue.Poll
