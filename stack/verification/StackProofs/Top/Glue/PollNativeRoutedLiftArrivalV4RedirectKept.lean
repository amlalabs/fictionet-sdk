import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4WholeLocal
import IpLayer.Top.Join.RefusedOwedOnly

/-! Native IPv4 delivery changes the installed Redirect only when it runs the
Redirect handler on a valid Redirect message. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private abbrev keepRedirect (h r : StackHost R MB) : StackHost R MB :=
  { r with
    redirect4_src := h.redirect4_src, redirect4_dst := h.redirect4_dst, redirect4_tos := h.redirect4_tos
    redirect4_set := h.redirect4_set, redirect4_gw := h.redirect4_gw }

private theorem kept_of_frame {h h' : StackHost R MB} {x : Result (StackHost R MB)}
    (frame : x = Std.bind x (fun r => ok (keepRedirect h r))) (run : x = ok h') : redirOf h' = redirOf h := by
  rw [run, Std.bind_ok, ok.injEq] at frame
  rw [frame]
  rfl

private theorem kept_of_owed {h h' : StackHost R MB} {x : Result (StackHost R MB)}
    (frame : x = Std.bind x (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r)))) (run : x = ok h') :
    redirOf h' = redirOf h := by
  rw [run, Std.bind_ok, ok.injEq] at frame
  rw [frame]
  rfl

private theorem tick_keeps {h h' : StackHost R MB} {now n : U64} (run : Host.tick (ipMem R MB) h now = ok (n, h')) :
    redirOf h' = redirOf h := by
  obtain ⟨eff, other, post⟩ := host_tick_val (ipMem R MB) h now
  have same := Prod.mk.inj (Result.ok_injective (run.symm.trans post.run))
  rw [same.2, post.host_eq]
  rfl

private theorem set_now_keeps {h h' : StackHost R MB} {now : U64} (run : Host.set_now (ipMem R MB) h now = ok h') :
    redirOf h' = redirOf h := by
  refine kept_of_frame ?_ run
  unfold Host.set_now
  frame_steps

private theorem settle_keeps {h h' : StackHost R MB} {now : U64} (run : Host.settle_owed (ipMem R MB) h now = ok h') :
    redirOf h' = redirOf h := by
  unfold Host.settle_owed at run
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  iterate 3 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  split at run
  · obtain ⟨⟨_, h1⟩, tick, run⟩ := Library.bind_ok_inv run
    rw [← Result.ok_injective run]
    exact (tick_keeps tick).trans rfl
  · rw [← Result.ok_injective run]
    rfl

private theorem echo_keeps {h h' : StackHost R MB} {header : fictionet_proto_ip.ipv4.Header}
    {req : fictionet_proto_ip.icmp.Echo} {p : Slice U8} (run : v4.echo (ipMem R MB) h header req p = ok h') :
    redirOf h' = redirOf h := by
  refine kept_of_owed ?_ run
  unfold v4.echo
  frame_steps closing (IpLayerTop.v4_send_owed _ _ _ _ _)

private theorem maybe_set_now_keeps {h h' : StackHost R MB} {now : U64} {c : Prop} [Decidable c]
    (run : (if c then Host.set_now (ipMem R MB) h now else ok h) = ok h') : redirOf h' = redirOf h := by
  split at run
  · exact set_now_keeps run
  · rw [Result.ok_injective run]

/-- Outside the Redirect handler, native delivery keeps the Redirect. -/
theorem v4_deliver_keeps_redirect {h h' : StackHost R MB} {now : U64} {header : fictionet_proto_ip.ipv4.Header}
    {arrived : v4.Arrived} {p : Slice U8} {a : layer.Arrival V4Up fictionet_interface_packets.Taken}
    (taken : v4.taken_ingress p = ok (some header)) (info : TakenPost p header)
    (other : ChecksumVerifies (payload4 (wire p.val)) → 8 ≤ (payload4 (wire p.val)).length →
      byteAt (payload4 (wire p.val)) 0 ≠ 5)
    (run : v4.deliver (ipMem R MB) h now header arrived p = ok (a, h')) : redirOf h' = redirOf h := by
  unfold v4.deliver at run
  split at run
  swap
  · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    rw [(Library.ok_pair_inj run).2]
  unfold v4.icmp at run
  rw [taken, bind_ok] at run
  dsimp only at run
  obtain ⟨message, sliceRun, run⟩ := Library.bind_ok_inv run
  have wellFormed := info.well_formed
  have le1 : header.header_len.val ≤ header.total_len.val := by
    rw [info.header_len_eq, info.total_len_eq]; exact wellFormed.fields.header_le_total
  have le2 : header.total_len.val ≤ p.length := by
    have := wellFormed.fields.total_le_len
    rw [wire_length] at this
    rw [info.total_len_eq]; exact this
  obtain ⟨message', sliceRun', messageVal, messageLen⟩ := ok_of_spec (show
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
        { start := header.header_len, «end» := header.total_len } ⦃ sl =>
        sl.val = p.val.slice header.header_len.val header.total_len.val ∧
        sl.length = header.total_len.val - header.header_len.val ⦄ by
    step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
  obtain rfl : message = message' := Result.ok_injective (sliceRun.symm.trans sliceRun')
  have messageWire : wire message.val = payload4 (wire p.val) := by
    rw [messageVal, info.header_len_eq, info.total_len_eq]
    unfold payload4 slice v4HeaderLen
    simp only [List.slice, wire_take, wire_drop]
  have wireLen : (payload4 (wire p.val)).length = message.length := by rw [← messageWire, wire_length]
  obtain ⟨sum, sumRun, run⟩ := Library.bind_ok_inv run
  obtain ⟨sum', sumRun', sumIff⟩ := ok_of_spec (IpCodecWire.checksum_verifies message)
  obtain rfl : sum = sum' := Result.ok_injective (sumRun.symm.trans sumRun')
  have clockOnly {h0 h1 : StackHost R MB} {n : U64} {b : layer.Arrival V4Up fictionet_interface_packets.Taken}
      (run : (if h0.routes4_len != 0#usize then do
          let host2 ← Host.set_now (ipMem R MB) h0 n
          ok (b, host2) else ok (b, h0)) = ok (a, h1)) : redirOf h1 = redirOf h0 := by
    split at run
    · obtain ⟨_, set, run⟩ := Library.bind_ok_inv run
      rw [← (Library.ok_pair_inj run).2]; exact set_now_keeps set
    · rw [(Library.ok_pair_inj run).2]
  split at run
  · obtain ⟨⟨_, h1⟩, tick, run⟩ := Library.bind_ok_inv run
    exact (clockOnly run).trans (tick_keeps tick)
  rename_i valid
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, not_not] at valid
  have long : 8 ≤ message.length := by have := valid.1; change ¬ message.length < 8 at this; omega
  have checksum : ChecksumVerifies (payload4 (wire p.val)) := by
    rw [← messageWire]; exact sumIff.mp (by rw [valid.2]; rfl)
  obtain ⟨kind, kindRun, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  have notRedirect : kind ≠ 5#u8 := by
    intro same
    obtain ⟨kind', kindRun', kindVal⟩ := slice_idx_ok message 0#usize 0 rfl (by omega)
    obtain rfl : kind = kind' := Result.ok_injective (kindRun.symm.trans kindRun')
    refine other checksum (by omega) ?_
    rw [← messageWire, byteAt_wire message.val 0 (by simpa [Slice.length] using (show 0 < message.length by omega)),
      ← kindVal, same]
    rfl
  have echoTail {h0 : StackHost R MB}
      (run : (do
        let (now1, host1) ← Host.tick (ipMem R MB) h0 now
        let host2 ← if host1.routes4_len != 0#usize then Host.set_now (ipMem R MB) host1 now1 else ok host1
        let i2 ← Slice.index_usize message 4#usize
        let i3 ← Slice.index_usize message 5#usize
        let i4 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i2, i3]))
        let i5 ← Slice.index_usize message 6#usize
        let i6 ← Slice.index_usize message 7#usize
        let i7 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i5, i6]))
        let host3 ← v4.echo (ipMem R MB) host2 header { identifier := i4, sequence := i7 } p
        ok ((layer.Arrival.Done : layer.Arrival V4Up fictionet_interface_packets.Taken), host3)) = ok (a, h')) :
      redirOf h' = redirOf h0 := by
    obtain ⟨⟨_, h1⟩, tick, run⟩ := Library.bind_ok_inv run
    obtain ⟨h2, set, run⟩ := Library.bind_ok_inv run
    iterate 6 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨h3, echo, run⟩ := Library.bind_ok_inv run
    rw [← (Library.ok_pair_inj run).2]
    exact (echo_keeps echo).trans ((maybe_set_now_keeps set).trans (tick_keeps tick))
  split at run
  · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    split at run
    · split at run
      · obtain ⟨h1, settle, run⟩ := Library.bind_ok_inv run
        split at run
        · rw [← (Library.ok_pair_inj run).2]; exact settle_keeps settle
        · exact (echoTail run).trans (settle_keeps settle)
      · exact echoTail run
    · obtain ⟨⟨_, h1⟩, tick, run⟩ := Library.bind_ok_inv run
      exact (clockOnly run).trans (tick_keeps tick)
  · obtain ⟨⟨_, h1⟩, tick, run⟩ := Library.bind_ok_inv run
    obtain ⟨h2, set, run⟩ := Library.bind_ok_inv run
    have before := (maybe_set_now_keeps set).trans (tick_keeps tick)
    split at run
    · rw [← (Library.ok_pair_inj run).2]; exact before
    · obtain ⟨o, -, run⟩ := Library.bind_ok_inv run
      cases o <;> (rw [← (Library.ok_pair_inj run).2]; exact before)

#print axioms v4_deliver_keeps_redirect

end StackGlue.Poll
