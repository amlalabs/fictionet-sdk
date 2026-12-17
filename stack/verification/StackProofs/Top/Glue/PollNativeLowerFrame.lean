import Library
import StackProofs.Lemmas.StackMemory
import StackProofs.Effect.Tx.LinkIpChain
import StackProofs.Effect.Stack.SyncLinkDue
import FictionetStack.Groups.tx_Stack_emit_ip
import FictionetStack.Groups.tx_Stack_emit_link
import CoreProofs.Lemmas.CountedLength
import LayerJoin.ChainIngress
import LinkLayer.Inv.State.Memory

/-! # The octets native `emit_link` and `emit_ip` write -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackDriven.Prepare (linkTakes ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- `Ip.emit` preserves slice length unconditionally. -/
theorem ip_emit_length {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {ip ip' : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {now : U64} {out out' : Slice U8}
    (h : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
      mem ip now out = ok (ip', out')) :
    out'.length = out.length := by
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit at h
  obtain ⟨⟨_, host⟩, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, hPop, h⟩ := Library.bind_ok_inv h
  cases (Library.ok_pair_inj h).2
  unfold fictionet_layer_ip.icmp.Icmp.pop_into at hPop
  by_cases hZero : host.icmp.len = 0#usize
  · simp only [hZero, ↓reduceIte] at hPop
    exact congrArg Slice.length (Library.ok_pair_inj hPop).2.symm
  · simp only [hZero, ↓reduceIte] at hPop
    obtain ⟨_, _, hPop⟩ := Library.bind_ok_inv hPop
    obtain ⟨m, _, hPop⟩ := Library.bind_ok_inv hPop
    obtain ⟨_, _, hPop⟩ := Library.bind_ok_inv hPop
    obtain ⟨_, hCopy, hPop⟩ := Library.bind_ok_inv hPop
    obtain ⟨_, _, hPop⟩ := Library.bind_ok_inv hPop
    cases (Library.ok_pair_inj hPop).2
    by_cases hEq : out.len = m.len
    · simp only [hEq, ↓reduceIte] at hCopy
      iterate 3 obtain ⟨_, _, hCopy⟩ := Library.bind_ok_inv hCopy
      exact (Counted.len_copy_from_slice hCopy).1
    · simp only [hEq, ↓reduceIte] at hCopy
      exact congrArg Slice.length (Library.ok_inj hCopy).symm

/-- Opening `start..stop` of a buffer and writing as many octets back. -/
private theorem open_range (out : Slice U8) {start stop : Usize}
    (ordered : start.val ≤ stop.val) (fits : stop.val ≤ out.length) :
    ∃ (sub : Slice U8) (back : Slice U8 → Slice U8),
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) out
        { start, «end» := stop } = ok (sub, back) ∧ sub.val = (out.val.take stop.val).drop start.val ∧
      ∀ v : Slice U8, v.length = stop.val - start.val →
        (back v).val = out.val.take start.val ++ v.val ++ out.val.drop stop.val := by
  obtain ⟨sub, back, run, read, write⟩ := Machines.Calls.index_range_mut out start stop ⟨ordered, fits⟩
  refine ⟨sub, back, by rwa [Slice.index_mut_SliceIndexRangeUsizeSliceInst], ?_, fun v same => ?_⟩
  · rw [read, List.slice, List.drop_take]
  · change v.val.length = _ at same
    change stop.val ≤ out.val.length at fits
    rw [write, Machines.Calls.setSlice_eq (by omega), same, Nat.add_sub_cancel' ordered]

/-- The same for a prefix. -/
private theorem open_prefix (out : Slice U8) {stop : Usize} (fits : stop.val ≤ out.length) :
    ∃ (sub : Slice U8) (back : Slice U8 → Slice U8),
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) out
        { «end» := stop } = ok (sub, back) ∧ sub.val = out.val.take stop.val ∧
      ∀ v : Slice U8, v.length = stop.val → (back v).val = v.val ++ out.val.drop stop.val := by
  obtain ⟨sub, back, run, read, write⟩ := Machines.Calls.index_to_mut out stop fits
  refine ⟨sub, back, by rwa [Slice.index_mut_SliceIndexRangeToUsizeSliceInst], ?_, fun v same => ?_⟩
  · rw [read, List.slice, List.drop_zero, Nat.sub_zero]
  · change v.val.length = _ at same
    change stop.val ≤ out.val.length at fits
    rw [write, Machines.Calls.setSlice_eq (by omega), same, Nat.zero_add, List.take_zero, List.nil_append]

/-- `sync_link_due` writes only the cached Link deadline. -/
private theorem settled_stack {s out : Stack R MB} {link : LinkLayerState.ArrayLink} {ip : StackEffect.StackIp R MB}
    (run : Stack.sync_link_due { s with link, ip } = ok out) :
    out.link = link ∧ out.ip = ip ∧ out = { s with link := out.link, ip := out.ip, link_due := out.link_due } := by
  rw [StackEffect.sync_link_due_eq] at run
  split at run <;> (cases Library.ok_inj run; exact ⟨rfl, rfl, rfl⟩)

/-- Link writes its frame at the front of the buffer. -/
theorem emit_link_written {s out : Stack R MB} {len : Usize} {buf bytes : Slice U8}
    (enough : len.val ≤ buf.length)
    (run : tx.Stack.emit_link s { len, frame_len := len } buf = ok (out, bytes)) :
    ∃ body wire : Slice U8, body.val = buf.val.take len.val ∧
      linkTakes.LayerInst.emit s.link s.last_now body = ok (out.link, wire) ∧
      (ipTakes R MB).LayerInst.lower_progress s.ip = ok out.ip ∧
      (wire.length = len.val → bytes.val = wire.val ++ buf.val.drop len.val) ∧
      out = { s with link := out.link, ip := out.ip, link_due := out.link_due } := by
  have fits : len ≤ buf.len := enough
  unfold tx.Stack.emit_link at run
  simp only [le_refl, fits, decide_true, Bool.and_self, ↓reduceIte, lt_self_iff_false] at run
  obtain ⟨body, back, opened, bodyVal, wrote⟩ := open_prefix buf enough
  rw [opened, bind_ok, uncurry_apply_pair] at run
  obtain ⟨⟨link, wire⟩, emitted, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨ip, progress, run⟩ := Library.bind_ok_inv run
  simp only [bind_ok] at run
  obtain ⟨_, settled, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  obtain ⟨linkEq, ipEq, frame⟩ := settled_stack settled
  exact ⟨body, wire, bodyVal, by rw [linkEq]; exact emitted, by rw [ipEq]; exact progress, wrote wire, frame⟩

/-- IP writes the packet, and Link wraps everything before the padding. -/
theorem emit_ip_written {s out : Stack R MB} {plan : tx.IpOnlyPlan} {buf bytes : Slice U8}
    (ordered : plan.link_len.val ≤ plan.total.val) (fits : plan.total.val ≤ plan.frame_len.val)
    (enough : plan.frame_len.val ≤ buf.length)
    (run : tx.Stack.emit_ip s plan buf = ok (out, bytes)) :
    ∃ body packet framed wire : Slice U8,
      body.val = (buf.val.take plan.total.val).drop plan.link_len.val ∧
      (ipTakes R MB).LayerInst.emit s.ip s.last_now body = ok (out.ip, packet) ∧
      packet.length = plan.total.val - plan.link_len.val ∧
      framed.val = buf.val.take plan.link_len.val ++ packet.val ∧
      linkTakes.LayerInst.wrap s.link s.last_now plan.request framed = ok (out.link, wire) ∧
      (wire.length = framed.length →
        bytes.val = wire.val ++ List.replicate (plan.frame_len.val - plan.total.val) 0#u8 ++
          buf.val.drop plan.frame_len.val) ∧
      out = { s with link := out.link, ip := out.ip, link_due := out.link_due } := by
  have g₁ : plan.link_len ≤ plan.total := ordered
  have g₂ : plan.total ≤ plan.frame_len := fits
  have g₃ : plan.frame_len ≤ buf.len := enough
  have whole : buf.val.length = buf.length := rfl
  unfold tx.Stack.emit_ip at run
  simp only [g₁, g₂, g₃, decide_true, Bool.and_self, ↓reduceIte] at run
  obtain ⟨body, put₁, open₁, bodyVal, back₁⟩ := open_range buf ordered (fits.trans enough)
  rw [open₁, bind_ok, uncurry_apply_pair] at run
  obtain ⟨⟨ip, packet⟩, emitted, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  have packetLen : packet.length = plan.total.val - plan.link_len.val := by
    rw [ip_emit_length emitted, Slice.length, bodyVal, List.length_drop, List.length_take]
    omega
  have wrote₁ := back₁ packet packetLen
  have len₁ : (put₁ packet).length = buf.length := by
    change packet.val.length = _ at packetLen
    rw [Slice.length, wrote₁, List.length_append, List.length_append, List.length_take, List.length_drop]
    omega
  obtain ⟨framed, put₂, open₂, framedVal, back₂⟩ := open_prefix (put₁ packet) (stop := plan.total) (by omega)
  rw [open₂, bind_ok, uncurry_apply_pair] at run
  obtain ⟨⟨link, wire⟩, wrapped, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  have headLen : (buf.val.take plan.link_len.val ++ packet.val).length = plan.total.val := by
    change packet.val.length = _ at packetLen
    rw [List.length_append, List.length_take]; omega
  have framedIs : framed.val = buf.val.take plan.link_len.val ++ packet.val := by
    rw [framedVal, wrote₁, List.take_left' headLen]
  obtain ⟨out₂, padded, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, settled, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  obtain ⟨linkEq, ipEq, frame⟩ := settled_stack settled
  refine ⟨body, packet, framed, wire, bodyVal, by rw [ipEq]; exact emitted, packetLen, framedIs,
    by rw [linkEq]; exact wrapped, fun same => ?_, frame⟩
  have wireLen : wire.length = plan.total.val := by rw [same, Slice.length, framedIs]; exact headLen
  have wrote₂ : (put₂ wire).val = wire.val ++ buf.val.drop plan.total.val := by
    rw [back₂ wire wireLen, wrote₁, List.drop_left' headLen]
  by_cases short : plan.total < plan.frame_len
  · have len₂ : (put₂ wire).length = buf.length := by
      change wire.val.length = _ at wireLen
      rw [Slice.length, wrote₂, List.length_append, List.length_drop]; omega
    obtain ⟨tail, put₃, open₃, tailVal, back₃⟩ := open_range (put₂ wire) fits (by omega)
    obtain ⟨zeros, filled, zerosVal⟩ := Machines.Calls.fill_zero tail
    simp only [short, ↓reduceIte, open₃, bind_ok, uncurry_apply_pair, filled, ok.injEq] at padded
    subst padded
    have tailLen : tail.length = plan.frame_len.val - plan.total.val := by
      rw [Slice.length, tailVal, List.length_drop, List.length_take]
      change (put₂ wire).val.length = _ at len₂
      omega
    have behind : (wire.val ++ buf.val.drop plan.total.val).drop plan.frame_len.val =
        buf.val.drop plan.frame_len.val := by
      change wire.val.length = _ at wireLen
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop]
      congr 1
      omega
    rw [back₃ zeros (by rw [Slice.length, zerosVal, List.length_replicate]; exact tailLen), zerosVal, tailLen,
      wrote₂, List.take_left' wireLen, behind]
  · simp only [short, ↓reduceIte, ok.injEq] at padded
    subst padded
    have equal : plan.frame_len.val = plan.total.val := by
      have : ¬ plan.total.val < plan.frame_len.val := short
      omega
    rw [wrote₂, equal, Nat.sub_self, List.replicate_zero, List.append_nil]

#print axioms emit_link_written
#print axioms emit_ip_written

end StackGlue.Poll
