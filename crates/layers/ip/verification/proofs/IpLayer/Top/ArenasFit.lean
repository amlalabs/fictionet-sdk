import FictionetLayerIp.Groups.memory_Arenas

/-! # `memory::Arenas::fit`: which arenas hold a layout -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

/-- `fit` always answers on arenas that can be read: whether each is as long as `layout` asks for. -/
theorem arenas_fit_answers
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (layout : memory.Layout)
    {s4 s6 r4 r6 sl re ms mb p4 p6} {grows : Bool}
    (addresses4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref arenas.addresses4 = ok s4)
    (addresses6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref arenas.addresses6 = ok s6)
    (routes4 : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref arenas.routes4 = ok r4)
    (routes6 : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref arenas.routes6 = ok r6)
    (slots : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref arenas.slots = ok sl)
    (reassembly : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref arenas.reassembly = ok re)
    (messages : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref arenas.messages = ok ms)
    (grow : mem.MESSAGE_BYTES_GROW = ok grows)
    (messageBytes : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref arenas.message_bytes = ok mb)
    (pathMtu4 : mem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst.as_ref arenas.path_mtu4 = ok p4)
    (pathMtu6 : mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref arenas.path_mtu6 = ok p6) :
    ∃ fits, memory.Arenas.fit mem arenas layout = ok fits ∧ (fits = true ↔
      (layout.addresses4.val ≤ s4.length ∧ layout.addresses6.val ≤ s6.length ∧ layout.routes4.val ≤ r4.length ∧
        layout.routes6.val ≤ r6.length ∧ layout.slots.val ≤ sl.length ∧ layout.path_mtu_entries.1.val ≤ p4.length ∧
        layout.path_mtu_entries.2.val ≤ p6.length) ∧
      (layout.reassembly_bytes.val ≠ Usize.max ∧ layout.reassembly_bytes.val ≤ re.length) ∧
      layout.messages.val ≤ ms.length ∧
      (layout.messages_bytes.val ≠ Usize.max ∧ 
        (if grows then layout.first_messages_bytes else layout.messages_bytes).val ≤ mb.length)) := by
  have most : ∀ size : Usize, size = core.num.Usize.MAX ↔ size.val = Usize.max := fun size =>
    ⟨by rintro rfl; simp [core.num.Usize.MAX], fun is => UScalar.eq_of_val_eq (by simp [is, core.num.Usize.MAX])⟩
  have short : ∀ {T : Type} (s : Slice T) (size : Usize), Slice.len s < size ↔ s.length < size.val := fun _ _ => Iff.rfl
  have long : ∀ {T : Type} (s : Slice T) (size : Usize), Slice.len s ≥ size ↔ size.val ≤ s.length := fun _ _ => Iff.rfl
  rcases layout with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩
  unfold memory.Arenas.fit
  cases grows <;>
  simp only [ite_true, Bool.false_eq_true, ite_false, addresses4, addresses6, routes4, routes6, slots, reassembly, messages, grow, messageBytes, pathMtu4, pathMtu6,
    Std.bind_ok, Bool.or_eq_true, decide_eq_true_eq, most, short,
    Std.uncurry_apply_pair] <;>
    split_ifs <;> refine ⟨_, rfl, ?_⟩ <;> simp only [long, Bool.false_eq_true, false_iff, decide_eq_true_eq] <;> omega

end IpLayerTop
