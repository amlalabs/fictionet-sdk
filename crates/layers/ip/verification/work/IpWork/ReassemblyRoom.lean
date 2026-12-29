import FictionetLayerIpCounted.Ip_end_slot
import IpLayer.Lemmas.Reassemble.AnyMarkedLoop

/-! # Ending a slot leaves as many reassembly octets as there were -/

open Aeneas Aeneas.Std Result Counted
open IpLayerReassemble

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

private theorem free_octets
    (law : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      mem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    {r out : fictionet_layer_ip.reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {i : Usize} {octets : Slice U8}
    (held : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok octets)
    (run : fictionet_layer_ip.reasm.Reassembly.free mem r i = ok out) :
    ∃ left, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref out.memory = ok left ∧ left.length = octets.length := by
  unfold fictionet_layer_ip.reasm.Reassembly.free at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨memory, wiped, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  have same : out.memory = memory := by
    unfold fictionet_layer_ip.reasm.Reassembly.recount at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    rfl
  rw [same]
  split at wiped
  · iterate 5 obtain ⟨_, _, wiped⟩ := Library.bind_ok_inv wiped
    obtain ⟨⟨whole, back⟩, lend, wiped⟩ := Library.bind_ok_inv wiped
    obtain ⟨⟨part, put⟩, cut, wiped⟩ := Library.bind_ok_inv wiped
    obtain ⟨_, _, wiped⟩ := Library.bind_ok_inv wiped
    cases Library.ok_inj wiped
    obtain ⟨_, _, read, lent, readBack⟩ := law r.memory
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (lent.symm.trans lend)
    obtain rfl := Library.ok_inj (held.symm.trans read)
    have length : ∀ s, (put s).length = octets.length := by
      rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst] at cut
      unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut at cut
      split at cut
      · cases Library.ok_inj cut
        clear run read lent held law
        simp
      · simp at cut
    exact ⟨_, readBack _ (length _), length _⟩
  · cases Library.ok_inj wiped
    exact ⟨_, held, rfl⟩

/-- `Ip::end_slot` leaves as many reassembly octets as there were. -/
theorem Ip.end_slot_octets
    (law : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      mem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    {ip out : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {i : Usize} {now : U64} {cost : Nat} {octets : Slice U8}
    (held : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref ip.reasm.memory = ok octets)
    (run : (Ip.end_slot mem ip i now).run = ok (out, cost)) :
    ∃ left, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref out.reasm.memory = ok left ∧
      left.length = octets.length := by
  replace run := (Ip.end_slot.erase _ _ _ _ _).mpr ⟨cost, run⟩
  unfold fictionet_layer_ip.Ip.end_slot at run
  iterate 5 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, freed, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  exact free_octets law held freed

end fictionet_layer_ip.Counted
