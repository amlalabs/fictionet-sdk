import IpLayer.Effect.V4.Reassembled
import IpLayer.Lemmas.Reassemble.FreeWrittenBack
import IpLayer.Lemmas.V4.Base.Taken

/-! # A completed IPv4 reassembly longer than Total Length can say

A slot holds up to 65,536 octets of data, and a datagram has 65,535 octets at most with its header (RFC 791
section 3.1). `v4_reassembled_long`: `v4.reassembled` frees the slot of a longer one and hands nothing up. IP's own
proof of the call and the stack's read it here. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem v4_reassembled_long {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cfg : HostConfig}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {entries : List (Key × Reassembly)}
    (table : ReasmInv mem cfg s.reasm entries) (now : U64) {atIdx : Usize} (below : atIdx.val < s.reasm.count.val)
    {slots : Slice reasm.Slot} {bs : Slice U8}
    (read : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok slots)
    (octets : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (inside : atIdx.val < slots.val.length) (gathering : (slots.val[atIdx.val]'inside).phase = .Gathering)
    {k : Key} {entry : Reassembly}
    (matches_ : SlotMatches cfg s.reasm.data_max.val bs atIdx.val (slots.val[atIdx.val]'inside) k entry)
    (known : (slots.val[atIdx.val]'inside).total ≠ reasm.UNKNOWN)
    (long : 65535 < (slots.val[atIdx.val]'inside).head.val + (slots.val[atIdx.val]'inside).total.val) :
    ∃ r1, v4.reassembled mem s now atIdx = ok (.Done, { s with reasm := r1 }) ∧
      ReasmInv mem cfg r1 (entries.filter fun e => decide (e.1 ≠ k)) ∧
      r1.count = s.reasm.count ∧ r1.data_max = s.reasm.data_max ∧ r1.holding = s.reasm.holding := by
  obtain ⟨_, slotRun⟩ := reasm_slot_spec mem s.reasm atIdx table.wf below slots read
  obtain ⟨_, unit, back, opened⟩ := reasm_unit_mut_spec mem s.reasm atIdx table.wf below
    (fun slots0 read0 inside0 free_ => by
      obtain rfl := Library.ok_inj (read.symm.trans read0)
      rw [show (slots.val[atIdx.val]'inside0).phase = .Gathering from gathering] at free_
      cases free_) slots bs read octets
  have length := opened.len_eq
  simp only [known, ↓reduceIte] at length
  obtain ⟨first, firstRun, -⟩ := slice_idx_ok unit 1#usize 1 rfl (by omega)
  have written : UnitWrittenBack mem s.reasm atIdx bs unit (back unit) := opened.write_back unit rfl
  obtain ⟨r1, freed⟩ := free_written_back table below read octets inside gathering matches_ written
  exact ⟨r1,
    IpEffect.reassembled_long mem s now atIdx slotRun opened.ok_eq firstRun (ecn_of_eq _ _) (by omega) freed.ok_eq,
    freed.inv, freed.count_eq.trans written.count_eq, freed.data_max_eq.trans written.data_max_eq,
    freed.holding_eq.trans written.holding_eq⟩

end IpLayerTop
