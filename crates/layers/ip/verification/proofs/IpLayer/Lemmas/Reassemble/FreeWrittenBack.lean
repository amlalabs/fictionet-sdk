import IpLayer.Lemmas.Reassemble.ReasmUnitMut

/-! # Freeing a slot whose unit was written back

`v4.reassembled` opens the unit of a gathering slot, writes a unit of the same length back, and may then free the
slot. `free_written_back`: the table then matches the other reassemblies. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerReassemble

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The unit `u'` written back into the gathering slot `at_` of `r`, which holds the reassembly `k`, and the slot
freed: the table matches every reassembly but `k`. -/
theorem free_written_back {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cfg : HostConfig}
    {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {entries : List (Key × Reassembly)}
    (table : ReasmInv mem cfg r entries) {at_ : Usize} (below : at_.val < r.count.val)
    {slots : Slice reasm.Slot} {bs : Slice U8}
    (read : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok slots)
    (octets : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs)
    (inside : at_.val < slots.val.length) (gathering : (slots.val[at_.val]'inside).phase = .Gathering)
    {k : Key} {entry : Reassembly}
    (matches_ : SlotMatches cfg r.data_max.val bs at_.val (slots.val[at_.val]'inside) k entry)
    {u' : Slice U8} (written : UnitWrittenBack mem r at_ bs u' r') :
    ∃ r1, FreeOtherPost mem cfg r' (entries.filter fun e => decide (e.1 ≠ k)) at_ r1 := by
  obtain ⟨wf', slots', count', dataMax', holding', _, _, bs', octets', length', _, others⟩ := written
  obtain ⟨slots0, bs0, slices⟩ := table.wf.memSlices
  obtain rfl := Library.ok_inj (read.symm.trans slices.slots_ref)
  obtain rfl := Library.ok_inj (octets.symm.trans slices.memory_ref)
  have fits := slices.memory_fit
  simp only [Slice.length] at fits
  have notHeld : r.holding.val ≠ at_.val := fun same => by
    have held : (slots.val[at_.val]'inside).phase = .Held := (slices.held_iff at_.val below).mpr same.symm
    rw [gathering] at held
    cases held
  obtain ⟨_, ofSlot, ofEntry⟩ := table.matchSlices slots bs read octets
  obtain ⟨slots1, bs1, slices'⟩ := wf'.memSlices
  obtain rfl := Library.ok_inj ((slots' ▸ read).symm.trans slices'.slots_ref)
  obtain rfl := Library.ok_inj (octets'.symm.trans slices'.memory_ref)
  refine reasm_free_other_spec mem cfg r' _ at_ wf'.laws wf'.dataMaxBound wf'.dataMaxAligned wf'.holdingBound
    (count' ▸ below) (holding' ▸ notHeld) (table.pairwise.filter _)
    ⟨slots, bs', slots' ▸ read, octets', slices'.count_le, slices'.memory_fit, slices'.slot_wf,
      fun i low _ => slices'.held_iff i low, slices'.keys_distinct, slices'.turns_valid, ?_, ?_,
      count' ▸ (table.turnOrder slots read).of_filter _⟩
  · intro i low within other active
    rw [count'] at low
    obtain ⟨found, listed, fitted⟩ := ofSlot i low within active
    have another : keyOf (slots.val[i]'within).key ≠ k := fun same =>
      slices.keys_distinct i at_.val low below other active
        (by show (slots.val[at_.val]'inside).phase.isActive = true; rw [gathering]; rfl)
        (keyOf_inj fitted.keyCanon matches_.keyCanon (same.trans matches_.keyEq))
    refine ⟨found, List.mem_filter.mpr ⟨listed, decide_eq_true another⟩, ?_⟩
    rw [dataMax']
    exact slotMatches_of_mem_eq table.wf.dataMaxAligned (Nat.le_trans (Nat.mul_le_mul_right _ low) (Nat.le_of_add_right_le fits))
        length'
      (others i other) fitted
  · intro k0 found listed
    simp only [List.mem_filter, decide_eq_true_eq] at listed
    obtain ⟨i, low, within, active, fitted⟩ := ofEntry k0 found listed.1
    have other : i ≠ at_.val := by
      rintro rfl
      exact listed.2 (fitted.keyEq.trans matches_.keyEq.symm)
    refine ⟨i, count' ▸ low, within, other, active, ?_⟩
    rw [dataMax']
    exact slotMatches_of_mem_eq table.wf.dataMaxAligned (Nat.le_trans (Nat.mul_le_mul_right _ low) (Nat.le_of_add_right_le fits))
        length'
      (others i other) fitted

end IpLayerReassemble
