import IpLayer.Inv.Reasm.FrameTactic

/-! # Builders for `ReasmWf` and `ReasmWfExc`

Steps that write the reassembly table's slot slice, its octet slice, or both,
and re-prove only the `ReasmSlices` fields that read what they wrote. Each
builder takes the old invariant, its `ReasmSlices` (or `ReasmSlicesExc`)
witness, the new slices, and the touched fields' statements as named
hypotheses (named as the frame's fields: `slotsRef`, `memoryRef`, `countLe`,
`memoryFit`, `slotWf`, `heldIff`, `keysDistinct`, and `holdingBound` of
`ReasmWf`). Each goes through `ReasmWf.frame` and then `ReasmSlices.frame`
once. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerReassemble

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ss : Slice reasm.Slot} {bs : Slice U8}

/-- Writing the slot slice keeps `ReasmWf` once the slot fields hold for the new slots `ss'`. -/
theorem ReasmWf.with_slots {slots' : Sl}
    (hwf : ReasmWf mem r) (hsl : ReasmSlices mem r ss bs) (ss' : Slice reasm.Slot)
    (slotsRef : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref slots' = ok ss')
    (countLe : r.count.val ≤ ss'.length)
    (slotWf : ∀ (i : Nat) (_ : i < r.count.val) (hl : i < ss'.val.length),
      SlotWf r.data_max.val bs i (ss'.val[i]'hl))
    (heldIff : ∀ (i : Nat) (_ : i < r.count.val) (hl : i < ss'.val.length),
      (ss'.val[i]'hl).phase = .Held ↔ i = r.holding.val)
    (keysDistinct : ∀ (i j : Nat) (_ : i < r.count.val) (_ : j < r.count.val)
      (hli : i < ss'.val.length) (hlj : j < ss'.val.length), i ≠ j →
      (ss'.val[i]'hli).phase.isActive = true → (ss'.val[j]'hlj).phase.isActive = true →
      (ss'.val[i]'hli).key ≠ (ss'.val[j]'hlj).key)
    (turnsValid : TurnsValid r.count.val ss') :
    ReasmWf mem { r with slots := slots' } :=
  hwf.frame [.slots] (by reasm_same) (by
    reasm_rest
    case memSlices =>
      exact ⟨ss', bs, hsl.frame [.part .slots, .slotList] (by reasm_same) (by
        reasm_rest
        case slotsRef => exact slotsRef
        case countLe => exact countLe
        case slotWf => exact slotWf
        case heldIff => exact heldIff
        case keysDistinct => exact keysDistinct
        case turnsValid => exact turnsValid)⟩)

/-- Writing the slot slice keeps `ReasmWfExc` once the slot fields hold for the new slots `ss'`. -/
theorem ReasmWfExc.with_slots {x : Nat} {slots' : Sl}
    (hwf : ReasmWfExc mem r x) (hsl : ReasmSlicesExc mem r x ss bs) (ss' : Slice reasm.Slot)
    (slotsRef : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref slots' = ok ss')
    (countLe : r.count.val ≤ ss'.length)
    (slotWf : ∀ (i : Nat) (_ : i < r.count.val) (hl : i < ss'.val.length),
      SlotWfExc x r.data_max.val bs i (ss'.val[i]'hl))
    (heldIff : ∀ (i : Nat) (_ : i < r.count.val) (hl : i < ss'.val.length),
      (ss'.val[i]'hl).phase = .Held ↔ i = r.holding.val)
    (keysDistinct : ∀ (i j : Nat) (_ : i < r.count.val) (_ : j < r.count.val)
      (hli : i < ss'.val.length) (hlj : j < ss'.val.length), i ≠ j →
      (ss'.val[i]'hli).phase.isActive = true → (ss'.val[j]'hlj).phase.isActive = true →
      (ss'.val[i]'hli).key ≠ (ss'.val[j]'hlj).key)
    (turnsValid : TurnsValid r.count.val ss') :
    ReasmWfExc mem { r with slots := slots' } x :=
  hwf.frame [.slots] (by reasm_same) (by
    reasm_rest
    case memSlices =>
      exact ⟨ss', bs, hsl.frame [.part .slots, .slotList] (by reasm_same) (by
        reasm_rest
        case slotsRef => exact slotsRef
        case countLe => exact countLe
        case slotWf => exact slotWf
        case heldIff => exact heldIff
        case keysDistinct => exact keysDistinct
        case turnsValid => exact turnsValid)⟩)

/-- Writing the slot slice and the holding index keeps `ReasmWf` once the holding bound
and the slot fields hold for the new slots `ss'` and index `holding'`. -/
theorem ReasmWf.with_slots_holding {slots' : Sl} {holding' : Usize}
    (hwf : ReasmWf mem r) (hsl : ReasmSlices mem r ss bs) (ss' : Slice reasm.Slot)
    (holdingBound : holding'.val ≤ r.count.val)
    (slotsRef : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref slots' = ok ss')
    (countLe : r.count.val ≤ ss'.length)
    (slotWf : ∀ (i : Nat) (_ : i < r.count.val) (hl : i < ss'.val.length),
      SlotWf r.data_max.val bs i (ss'.val[i]'hl))
    (heldIff : ∀ (i : Nat) (_ : i < r.count.val) (hl : i < ss'.val.length),
      (ss'.val[i]'hl).phase = .Held ↔ i = holding'.val)
    (keysDistinct : ∀ (i j : Nat) (_ : i < r.count.val) (_ : j < r.count.val)
      (hli : i < ss'.val.length) (hlj : j < ss'.val.length), i ≠ j →
      (ss'.val[i]'hli).phase.isActive = true → (ss'.val[j]'hlj).phase.isActive = true →
      (ss'.val[i]'hli).key ≠ (ss'.val[j]'hlj).key)
    (turnsValid : TurnsValid r.count.val ss') :
    ReasmWf mem { r with slots := slots', holding := holding' } :=
  hwf.frame [.slots, .holding] (by reasm_same) (by
    reasm_rest
    case holdingBound => exact holdingBound
    case memSlices =>
      exact ⟨ss', bs, hsl.frame [.part .slots, .part .holding, .slotList] (by reasm_same) (by
        reasm_rest
        case slotsRef => exact slotsRef
        case countLe => exact countLe
        case slotWf => exact slotWf
        case heldIff => exact heldIff
        case keysDistinct => exact keysDistinct
        case turnsValid => exact turnsValid)⟩)

/-- Writing the octet slice keeps `ReasmWf` once the octet fields hold for the new octets `bs'`. -/
theorem ReasmWf.with_memory {memory' : Re}
    (hwf : ReasmWf mem r) (hsl : ReasmSlices mem r ss bs) (bs' : Slice U8)
    (memoryRef : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref memory' = ok bs')
    (memoryFit : r.count.val * slotBytesNat r.data_max.val + slotBytesNat r.data_max.val ≤ bs'.length)
    (slotWf : ∀ (i : Nat) (_ : i < r.count.val) (hl : i < ss.val.length),
      SlotWf r.data_max.val bs' i (ss.val[i]'hl)) :
    ReasmWf mem { r with memory := memory' } :=
  hwf.frame [.memory] (by reasm_same) (by
    reasm_rest
    case memSlices =>
      exact ⟨ss, bs', hsl.frame [.part .memory, .byteList] (by reasm_same) (by
        reasm_rest
        case memoryRef => exact memoryRef
        case memoryFit => exact memoryFit
        case slotWf => exact slotWf)⟩)

/-- Writing the octet slice and the slot slice keeps `ReasmWf` once every `ReasmSlices`
field holds for the new slices `ss'` and `bs'`. -/
theorem ReasmWf.with_memory_slots {memory' : Re} {slots' : Sl}
    (hwf : ReasmWf mem r) (hsl : ReasmSlices mem r ss bs) (ss' : Slice reasm.Slot)
    (bs' : Slice U8)
    (slotsRef : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref slots' = ok ss')
    (memoryRef : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref memory' = ok bs')
    (countLe : r.count.val ≤ ss'.length)
    (memoryFit : r.count.val * slotBytesNat r.data_max.val + slotBytesNat r.data_max.val ≤ bs'.length)
    (slotWf : ∀ (i : Nat) (_ : i < r.count.val) (hl : i < ss'.val.length),
      SlotWf r.data_max.val bs' i (ss'.val[i]'hl))
    (heldIff : ∀ (i : Nat) (_ : i < r.count.val) (hl : i < ss'.val.length),
      (ss'.val[i]'hl).phase = .Held ↔ i = r.holding.val)
    (keysDistinct : ∀ (i j : Nat) (_ : i < r.count.val) (_ : j < r.count.val)
      (hli : i < ss'.val.length) (hlj : j < ss'.val.length), i ≠ j →
      (ss'.val[i]'hli).phase.isActive = true → (ss'.val[j]'hlj).phase.isActive = true →
      (ss'.val[i]'hli).key ≠ (ss'.val[j]'hlj).key)
    (turnsValid : TurnsValid r.count.val ss') :
    ReasmWf mem { r with memory := memory', slots := slots' } :=
  hwf.frame [.memory, .slots] (by reasm_same) (by
    reasm_rest
    case memSlices =>
      exact ⟨ss', bs', hsl.frame [.part .memory, .part .slots, .slotList, .byteList]
        (by reasm_same) (by
          reasm_rest
          case slotsRef => exact slotsRef
          case memoryRef => exact memoryRef
          case countLe => exact countLe
          case memoryFit => exact memoryFit
          case slotWf => exact slotWf
          case heldIff => exact heldIff
          case keysDistinct => exact keysDistinct
          case turnsValid => exact turnsValid)⟩)

/-- Writing the octet slice and the slot slice keeps `ReasmWfExc` once every
`ReasmSlicesExc` field holds for the new slices `ss'` and `bs'`. -/
theorem ReasmWfExc.with_memory_slots {x : Nat} {memory' : Re} {slots' : Sl}
    (hwf : ReasmWfExc mem r x) (hsl : ReasmSlicesExc mem r x ss bs) (ss' : Slice reasm.Slot)
    (bs' : Slice U8)
    (slotsRef : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref slots' = ok ss')
    (memoryRef : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref memory' = ok bs')
    (countLe : r.count.val ≤ ss'.length)
    (memoryFit : r.count.val * slotBytesNat r.data_max.val + slotBytesNat r.data_max.val ≤ bs'.length)
    (slotWf : ∀ (i : Nat) (_ : i < r.count.val) (hl : i < ss'.val.length),
      SlotWfExc x r.data_max.val bs' i (ss'.val[i]'hl))
    (heldIff : ∀ (i : Nat) (_ : i < r.count.val) (hl : i < ss'.val.length),
      (ss'.val[i]'hl).phase = .Held ↔ i = r.holding.val)
    (keysDistinct : ∀ (i j : Nat) (_ : i < r.count.val) (_ : j < r.count.val)
      (hli : i < ss'.val.length) (hlj : j < ss'.val.length), i ≠ j →
      (ss'.val[i]'hli).phase.isActive = true → (ss'.val[j]'hlj).phase.isActive = true →
      (ss'.val[i]'hli).key ≠ (ss'.val[j]'hlj).key)
    (turnsValid : TurnsValid r.count.val ss') :
    ReasmWfExc mem { r with memory := memory', slots := slots' } x :=
  hwf.frame [.memory, .slots] (by reasm_same) (by
    reasm_rest
    case memSlices =>
      exact ⟨ss', bs', hsl.frame [.part .memory, .part .slots, .slotList, .byteList]
        (by reasm_same) (by
          reasm_rest
          case slotsRef => exact slotsRef
          case memoryRef => exact memoryRef
          case countLe => exact countLe
          case memoryFit => exact memoryFit
          case slotWf => exact slotWf
          case heldIff => exact heldIff
          case keysDistinct => exact keysDistinct
          case turnsValid => exact turnsValid)⟩)

end IpLayerReassemble
