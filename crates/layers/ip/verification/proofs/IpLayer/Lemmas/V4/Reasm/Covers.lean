import IpLayer.Effect.Reasm.Covers
import IpLayer.Lemmas.Reassemble.AllMarkedLoop

/-! The fragment coverage query reads only the occupied blocks of the selected slot. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerReassemble

set_option autoImplicit false

namespace IpLayerV4

open IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The coverage result is true exactly when every block in the range is marked. -/
structure CoversPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (idx start stop : Usize) (bs : Slice U8) (covered : Bool) : Prop where
  run : reasm.Reassembly.covers mem r idx start stop = ok covered
  marked : covered = true ↔ ∀ block, start.val / 8 ≤ block → block < ceilDiv8 stop.val →
    bs.val[slotBlocksOff r.data_max.val idx.val + block]? = some 1#u8

theorem covers_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (idx start stop : Usize) (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val)
    (hstart : start.val ≤ stop.val) (hstop : stop.val ≤ r.data_max.val)
    (bs : Slice U8) (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs) :
    ∃ covered, CoversPost mem r idx start stop bs covered := by
  obtain ⟨ss, backing, slices⟩ := hwf.memSlices
  have hbacking := slices.memory_ref
  rw [hbs, Result.ok.injEq] at hbacking
  subst backing
  have fit := slices.memory_fit
  have aligned := hwf.dataMaxAligned
  have capacity := hwf.dataMaxBound
  have usizeBound := usize_max_ge
  have endSlot : (idx.val + 1) * slotBytesNat r.data_max.val ≤ bs.length :=
    Nat.le_trans (Nat.mul_le_mul_right _ hidx) (Nat.le_of_add_right_le fit)
  have maxSlice : bs.length ≤ Usize.max := bs.property
  have endBlocks : slotBlocksOff r.data_max.val idx.val + r.data_max.val / 8 ≤ bs.length := by
    simp only [slotBlocksOff, slotBase, slotBytesNat, ceilDiv8] at endSlot ⊢
    rw [Nat.add_mul, Nat.one_mul] at endSlot
    omega
  have endRange : ceilDiv8 stop.val ≤ r.data_max.val / 8 := by
    unfold ceilDiv8
    omega
  have startRange : start.val / 8 ≤ ceilDiv8 stop.val := by
    unfold ceilDiv8
    omega
  obtain ⟨base, hbase, baseValue⟩ := base_spec mem r idx capacity (by
    unfold slotBlocksOff slotBase at endBlocks
    omega)
  obtain ⟨afterHead, hhead, headValue⟩ := usize_add_ok base reasm.HEAD (by
    rw [baseValue, head_val]
    unfold slotBlocksOff at endBlocks
    omega)
  obtain ⟨blocks, hblocks, blocksValue⟩ := usize_add_ok afterHead r.data_max (by
    rw [headValue, baseValue, head_val]
    unfold slotBlocksOff at endBlocks
    omega)
  have blocksOffset : blocks.val = slotBlocksOff r.data_max.val idx.val := by
    rw [blocksValue, headValue, baseValue, head_val, slotBlocksOff]
  obtain ⟨first, hfirst, firstValue⟩ := usize_div8_ok start
  obtain ⟨last, hlast, lastValue⟩ := ceilDiv8_spec stop
  obtain ⟨lo, hlo, loValue⟩ := usize_add_ok blocks first (by
    rw [blocksOffset, firstValue]
    omega)
  obtain ⟨hi, hhi, hiValue⟩ := usize_add_ok blocks last (by
    rw [blocksOffset, lastValue]
    omega)
  have hiBound : hi.val ≤ bs.length := by
    rw [hiValue, blocksOffset, lastValue]
    omega
  obtain ⟨range, hrange, rangeValue, rangeLength⟩ :=
    slice_range_index_ok bs lo hi (by rw [loValue, hiValue, firstValue, lastValue]; omega) hiBound
  have len : range.length = ceilDiv8 stop.val - start.val / 8 := by
    rw [rangeLength, loValue, hiValue, firstValue, lastValue]
    omega
  have rangeByte : ∀ j < range.length,
      range.val[j]? = bs.val[slotBlocksOff r.data_max.val idx.val + (start.val / 8 + j)]? := by
    intro j hj
    rw [rangeValue, List.getElem?_slice lo.val hi.val j bs.val
      ⟨by simpa only [Slice.length] using hiBound, by omega⟩]
    rw [loValue, blocksOffset, firstValue, Nat.add_assoc]
  have rangeBits : ∀ j < range.length,
      range.val[j]? = some 0#u8 ∨ range.val[j]? = some 1#u8 := by
    intro j hj
    rw [rangeByte j hj]
    exact (slices.slot_wf idx.val hidx).blocks01 (start.val / 8 + j) (by omega)
  obtain ⟨covered, hall, allMarked⟩ := all_marked_spec range (by omega) rangeBits
  refine ⟨covered, { run := ?_, marked := ?_ }⟩
  · rw [covers_eq]
    unfold coversQuery
    simp only [hbase, hhead, hblocks, hbs, hfirst, hlast, hlo, hhi, hrange, hall, bind_ok]
  · rw [allMarked]
    constructor
    · intro marked block lower upper
      have inRange : block - start.val / 8 < range.length := by omega
      have value := marked _ inRange
      rw [rangeByte _ inRange, Nat.add_sub_of_le lower] at value
      exact value
    · intro marked j hj
      rw [rangeByte j hj]
      exact marked _ (by omega) (by omega)

end IpLayerV4
