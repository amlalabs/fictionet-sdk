import IpLayer.Lemmas.Reassemble.AllMarkedLoop

/-! # Named views of what `free` and `hold` read of the reassembly slices

The `free` and `hold` lemmas take the slot and octet slices of a reassembly in a
long premise: slot `idx` may be `SlotWfExc`, only the slots other than `idx` are
tied to `r.holding`, and (for the `_other` lemmas) every active slot other than
`idx` matches an entry of `qrRest` and back. Each view is a structure with one
named field per conjunct of the premise, in its order and with its text, and the
two theorems between them; proofs read the facts by name. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerReassemble

section Engine

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

open IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

/-- Slot `i` of `ss`, other than slot `idx`, is an active slot below `r.count` that matches the entry
`(k, q)`. -/
structure OtherSlotFor (cfg : HostConfig) (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ss : Slice reasm.Slot) (bs : Slice U8) (idx : Usize) (k : FictionetSpec.Ip.Host.Key)
    (q : FictionetSpec.Ip.Host.Reassembly) (i : Nat) : Prop where
  lt_count : i < r.count.val
  lt_len : i < ss.val.length
  ne_idx : i ≠ idx.val
  active : (ss.val[i]'lt_len).phase.isActive = true
  slot_matches : SlotMatches cfg r.data_max.val bs i (ss.val[i]'lt_len) k q

/-- An active slot other than `idx` for the entry `(k, q)`, read by name. -/
theorem other_slot_for {cfg : HostConfig} {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {ss : Slice reasm.Slot} {bs : Slice U8} {idx : Usize} {k : FictionetSpec.Ip.Host.Key}
    {q : FictionetSpec.Ip.Host.Reassembly}
    (hview : ∃ (i : Nat), i < r.count.val ∧ ∃ (hilen : i < ss.val.length), i ≠ idx.val ∧
      (ss.val[i]'hilen).phase.isActive = true ∧
      SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) k q) :
    ∃ i, OtherSlotFor cfg r ss bs idx k q i := by
  obtain ⟨i, x_lt_count, x_lt_len, x_ne_idx, x_active, x_slot_matches⟩ := hview
  exact ⟨i, x_lt_count, x_lt_len, x_ne_idx, x_active, x_slot_matches⟩

/-- An active slot other than `idx` for the entry `(k, q)`, from its named facts. -/
theorem OtherSlotFor.slot {cfg : HostConfig} {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {ss : Slice reasm.Slot} {bs : Slice U8} {idx : Usize} {k : FictionetSpec.Ip.Host.Key}
    {q : FictionetSpec.Ip.Host.Reassembly} {i : Nat} (hview : OtherSlotFor cfg r ss bs idx k q i) :
    ∃ (i : Nat), i < r.count.val ∧ ∃ (hilen : i < ss.val.length), i ≠ idx.val ∧
      (ss.val[i]'hilen).phase.isActive = true ∧
      SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) k q := by
  obtain ⟨x_lt_count, x_lt_len, x_ne_idx, x_active, x_slot_matches⟩ := hview
  exact ⟨i, x_lt_count, x_lt_len, x_ne_idx, x_active, x_slot_matches⟩

/-- The slot slice `ss` and octet slice `bs` that `free` reads of `r`, with slot `idx` allowed `SlotWfExc`. -/
structure FreeSlicesExc (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (idx : Usize) (ss : Slice reasm.Slot) (bs : Slice U8) : Prop where
  slots_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss
  memory_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs
  count_le : r.count.val ≤ ss.length
  memory_fit : r.count.val * slotBytesNat r.data_max.val + slotBytesNat r.data_max.val ≤ bs.length
  slot_wf : ∀ (i : Nat) (hi : i < r.count.val),
      SlotWfExc idx.val r.data_max.val bs i (ss.val[i]'(by simp only [Slice.length] at count_le; omega))
  held_iff_other : ∀ (i : Nat) (hi : i < r.count.val), i ≠ idx.val →
      ((ss.val[i]'(by simp only [Slice.length] at count_le; omega)).phase = .Held ↔ i = r.holding.val)
  keys_distinct : ∀ (i j : Nat) (hi : i < r.count.val) (hj : j < r.count.val),
      i ≠ j →
      (ss.val[i]'(by simp only [Slice.length] at count_le; omega)).phase.isActive = true →
      (ss.val[j]'(by simp only [Slice.length] at count_le; omega)).phase.isActive = true →
      (ss.val[i]'(by simp only [Slice.length] at count_le; omega)).key ≠
        (ss.val[j]'(by simp only [Slice.length] at count_le; omega)).key
  turns_valid : TurnsValid r.count.val ss

/-- The premise of the `free` lemmas, read by name. -/
theorem FreeSlicesExc.of {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {idx : Usize}
    (hview : ∃ (ss : Slice reasm.Slot) (bs : Slice U8),
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs ∧
      ∃ (hcnt : r.count.val ≤ ss.length),
        r.count.val * slotBytesNat r.data_max.val + slotBytesNat r.data_max.val ≤ bs.length ∧
        (∀ (i : Nat) (hi : i < r.count.val),
          SlotWfExc idx.val r.data_max.val bs i (ss.val[i]'(by simp only [Slice.length] at hcnt; omega))) ∧
        (∀ (i : Nat) (hi : i < r.count.val), i ≠ idx.val →
          ((ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase = .Held ↔ i = r.holding.val)) ∧
        (∀ (i j : Nat) (hi : i < r.count.val) (hj : j < r.count.val),
          i ≠ j →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).key ≠
            (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).key) ∧
        TurnsValid r.count.val ss) :
    ∃ ss bs, FreeSlicesExc mem r idx ss bs := by
  obtain ⟨ss, bs, x_slots_ref, x_memory_ref, x_count_le, x_memory_fit, x_slot_wf, x_held_iff_other, x_keys_distinct, x_turns_valid⟩ := hview
  exact ⟨ss, bs, x_slots_ref, x_memory_ref, x_count_le, x_memory_fit, x_slot_wf, x_held_iff_other, x_keys_distinct, x_turns_valid⟩

/-- The premise of the `free` lemmas, from its named facts. -/
theorem FreeSlicesExc.slices {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {idx : Usize}
    {ss : Slice reasm.Slot} {bs : Slice U8} (hview : FreeSlicesExc mem r idx ss bs) :
    ∃ (ss : Slice reasm.Slot) (bs : Slice U8),
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs ∧
      ∃ (hcnt : r.count.val ≤ ss.length),
        r.count.val * slotBytesNat r.data_max.val + slotBytesNat r.data_max.val ≤ bs.length ∧
        (∀ (i : Nat) (hi : i < r.count.val),
          SlotWfExc idx.val r.data_max.val bs i (ss.val[i]'(by simp only [Slice.length] at hcnt; omega))) ∧
        (∀ (i : Nat) (hi : i < r.count.val), i ≠ idx.val →
          ((ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase = .Held ↔ i = r.holding.val)) ∧
        (∀ (i j : Nat) (hi : i < r.count.val) (hj : j < r.count.val),
          i ≠ j →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).key ≠
            (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).key) ∧
        TurnsValid r.count.val ss := by
  obtain ⟨x_slots_ref, x_memory_ref, x_count_le, x_memory_fit, x_slot_wf, x_held_iff_other, x_keys_distinct, x_turns_valid⟩ := hview
  exact ⟨ss, bs, x_slots_ref, x_memory_ref, x_count_le, x_memory_fit, x_slot_wf, x_held_iff_other, x_keys_distinct, x_turns_valid⟩

/-- The slot slice `ss` and octet slice `bs` that `free` reads of `r`, every slot `SlotWf`. -/
structure FreeSlices (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (idx : Usize) (ss : Slice reasm.Slot) (bs : Slice U8) : Prop where
  slots_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss
  memory_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs
  count_le : r.count.val ≤ ss.length
  memory_fit : r.count.val * slotBytesNat r.data_max.val + slotBytesNat r.data_max.val ≤ bs.length
  slot_wf : ∀ (i : Nat) (hi : i < r.count.val),
      SlotWf r.data_max.val bs i (ss.val[i]'(by simp only [Slice.length] at count_le; omega))
  held_iff_other : ∀ (i : Nat) (hi : i < r.count.val), i ≠ idx.val →
      ((ss.val[i]'(by simp only [Slice.length] at count_le; omega)).phase = .Held ↔ i = r.holding.val)
  keys_distinct : ∀ (i j : Nat) (hi : i < r.count.val) (hj : j < r.count.val),
      i ≠ j →
      (ss.val[i]'(by simp only [Slice.length] at count_le; omega)).phase.isActive = true →
      (ss.val[j]'(by simp only [Slice.length] at count_le; omega)).phase.isActive = true →
      (ss.val[i]'(by simp only [Slice.length] at count_le; omega)).key ≠
        (ss.val[j]'(by simp only [Slice.length] at count_le; omega)).key
  turns_valid : TurnsValid r.count.val ss

/-- The premise of the `free` lemmas, read by name. -/
theorem FreeSlices.of {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {idx : Usize}
    (hview : ∃ (ss : Slice reasm.Slot) (bs : Slice U8),
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs ∧
      ∃ (hcnt : r.count.val ≤ ss.length),
        r.count.val * slotBytesNat r.data_max.val + slotBytesNat r.data_max.val ≤ bs.length ∧
        (∀ (i : Nat) (hi : i < r.count.val),
          SlotWf r.data_max.val bs i (ss.val[i]'(by simp only [Slice.length] at hcnt; omega))) ∧
        (∀ (i : Nat) (hi : i < r.count.val), i ≠ idx.val →
          ((ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase = .Held ↔ i = r.holding.val)) ∧
        (∀ (i j : Nat) (hi : i < r.count.val) (hj : j < r.count.val),
          i ≠ j →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).key ≠
            (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).key) ∧
        TurnsValid r.count.val ss) :
    ∃ ss bs, FreeSlices mem r idx ss bs := by
  obtain ⟨ss, bs, x_slots_ref, x_memory_ref, x_count_le, x_memory_fit, x_slot_wf, x_held_iff_other, x_keys_distinct, x_turns_valid⟩ := hview
  exact ⟨ss, bs, x_slots_ref, x_memory_ref, x_count_le, x_memory_fit, x_slot_wf, x_held_iff_other, x_keys_distinct, x_turns_valid⟩

/-- The premise of the `free` lemmas, from its named facts. -/
theorem FreeSlices.slices {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {idx : Usize}
    {ss : Slice reasm.Slot} {bs : Slice U8} (hview : FreeSlices mem r idx ss bs) :
    ∃ (ss : Slice reasm.Slot) (bs : Slice U8),
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs ∧
      ∃ (hcnt : r.count.val ≤ ss.length),
        r.count.val * slotBytesNat r.data_max.val + slotBytesNat r.data_max.val ≤ bs.length ∧
        (∀ (i : Nat) (hi : i < r.count.val),
          SlotWf r.data_max.val bs i (ss.val[i]'(by simp only [Slice.length] at hcnt; omega))) ∧
        (∀ (i : Nat) (hi : i < r.count.val), i ≠ idx.val →
          ((ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase = .Held ↔ i = r.holding.val)) ∧
        (∀ (i j : Nat) (hi : i < r.count.val) (hj : j < r.count.val),
          i ≠ j →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).key ≠
            (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).key) ∧
        TurnsValid r.count.val ss := by
  obtain ⟨x_slots_ref, x_memory_ref, x_count_le, x_memory_fit, x_slot_wf, x_held_iff_other, x_keys_distinct, x_turns_valid⟩ := hview
  exact ⟨ss, bs, x_slots_ref, x_memory_ref, x_count_le, x_memory_fit, x_slot_wf, x_held_iff_other, x_keys_distinct, x_turns_valid⟩

/-- The slot slice `ss` and octet slice `bs` that `free` reads of `r`, with slot `idx` allowed `SlotWfExc`, and the active slots other than `idx` matching `qrRest`. -/
structure FreeOtherSlicesExc (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (qrRest : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize) (ss : Slice reasm.Slot) (bs : Slice U8) : Prop where
  slots_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss
  memory_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs
  count_le : r.count.val ≤ ss.length
  memory_fit : r.count.val * slotBytesNat r.data_max.val + slotBytesNat r.data_max.val ≤ bs.length
  slot_wf : ∀ (i : Nat) (hi : i < r.count.val),
      SlotWfExc idx.val r.data_max.val bs i (ss.val[i]'(by simp only [Slice.length] at count_le; omega))
  held_iff_other : ∀ (i : Nat) (hi : i < r.count.val), i ≠ idx.val →
      ((ss.val[i]'(by simp only [Slice.length] at count_le; omega)).phase = .Held ↔ i = r.holding.val)
  keys_distinct : ∀ (i j : Nat) (hi : i < r.count.val) (hj : j < r.count.val),
      i ≠ j →
      (ss.val[i]'(by simp only [Slice.length] at count_le; omega)).phase.isActive = true →
      (ss.val[j]'(by simp only [Slice.length] at count_le; omega)).phase.isActive = true →
      (ss.val[i]'(by simp only [Slice.length] at count_le; omega)).key ≠
        (ss.val[j]'(by simp only [Slice.length] at count_le; omega)).key
  turns_valid : TurnsValid r.count.val ss
  active_matches : ∀ (i : Nat), i < r.count.val → ∀ (hilen : i < ss.val.length), i ≠ idx.val →
      (ss.val[i]'hilen).phase.isActive = true →
        ∃ q, (keyOf (ss.val[i]'hilen).key, q) ∈ qrRest ∧
          SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) (keyOf (ss.val[i]'hilen).key) q
  entry_slot : ∀ k q, (k, q) ∈ qrRest →
      ∃ (i : Nat), i < r.count.val ∧ ∃ (hilen : i < ss.val.length), i ≠ idx.val ∧
        (ss.val[i]'hilen).phase.isActive = true ∧
        SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) k q
  turn_order : TurnsOrdered r.count.val ss qrRest

/-- The premise of the `free` lemmas, read by name. -/
theorem FreeOtherSlicesExc.of {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cfg : HostConfig}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {qrRest : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    {idx : Usize}
    (hview : ∃ (ss : Slice reasm.Slot) (bs : Slice U8),
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs ∧
      ∃ (hcnt : r.count.val ≤ ss.length),
        r.count.val * slotBytesNat r.data_max.val + slotBytesNat r.data_max.val ≤ bs.length ∧
        (∀ (i : Nat) (hi : i < r.count.val),
          SlotWfExc idx.val r.data_max.val bs i (ss.val[i]'(by simp only [Slice.length] at hcnt; omega))) ∧
        (∀ (i : Nat) (hi : i < r.count.val), i ≠ idx.val →
          ((ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase = .Held ↔ i = r.holding.val)) ∧
        (∀ (i j : Nat) (hi : i < r.count.val) (hj : j < r.count.val),
          i ≠ j →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).key ≠
            (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).key) ∧
        TurnsValid r.count.val ss ∧
        (∀ (i : Nat), i < r.count.val → ∀ (hilen : i < ss.val.length), i ≠ idx.val →
          (ss.val[i]'hilen).phase.isActive = true →
            ∃ q, (keyOf (ss.val[i]'hilen).key, q) ∈ qrRest ∧
              SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) (keyOf (ss.val[i]'hilen).key) q) ∧
        (∀ k q, (k, q) ∈ qrRest →
          ∃ (i : Nat), i < r.count.val ∧ ∃ (hilen : i < ss.val.length), i ≠ idx.val ∧
            (ss.val[i]'hilen).phase.isActive = true ∧
            SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) k q) ∧
        TurnsOrdered r.count.val ss qrRest) :
    ∃ ss bs, FreeOtherSlicesExc mem cfg r qrRest idx ss bs := by
  obtain ⟨ss, bs, x_slots_ref, x_memory_ref, x_count_le, x_memory_fit, x_slot_wf, x_held_iff_other, x_keys_distinct, x_turns_valid, x_active_matches, x_entry_slot, x_turn_order⟩ := hview
  exact ⟨ss, bs, x_slots_ref, x_memory_ref, x_count_le, x_memory_fit, x_slot_wf, x_held_iff_other, x_keys_distinct, x_turns_valid, x_active_matches, x_entry_slot, x_turn_order⟩

/-- The premise of the `free` lemmas, from its named facts. -/
theorem FreeOtherSlicesExc.slices {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cfg : HostConfig}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {qrRest : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    {idx : Usize}
    {ss : Slice reasm.Slot} {bs : Slice U8} (hview : FreeOtherSlicesExc mem cfg r qrRest idx ss bs) :
    ∃ (ss : Slice reasm.Slot) (bs : Slice U8),
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs ∧
      ∃ (hcnt : r.count.val ≤ ss.length),
        r.count.val * slotBytesNat r.data_max.val + slotBytesNat r.data_max.val ≤ bs.length ∧
        (∀ (i : Nat) (hi : i < r.count.val),
          SlotWfExc idx.val r.data_max.val bs i (ss.val[i]'(by simp only [Slice.length] at hcnt; omega))) ∧
        (∀ (i : Nat) (hi : i < r.count.val), i ≠ idx.val →
          ((ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase = .Held ↔ i = r.holding.val)) ∧
        (∀ (i j : Nat) (hi : i < r.count.val) (hj : j < r.count.val),
          i ≠ j →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).key ≠
            (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).key) ∧
        TurnsValid r.count.val ss ∧
        (∀ (i : Nat), i < r.count.val → ∀ (hilen : i < ss.val.length), i ≠ idx.val →
          (ss.val[i]'hilen).phase.isActive = true →
            ∃ q, (keyOf (ss.val[i]'hilen).key, q) ∈ qrRest ∧
              SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) (keyOf (ss.val[i]'hilen).key) q) ∧
        (∀ k q, (k, q) ∈ qrRest →
          ∃ (i : Nat), i < r.count.val ∧ ∃ (hilen : i < ss.val.length), i ≠ idx.val ∧
            (ss.val[i]'hilen).phase.isActive = true ∧
            SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) k q) ∧
        TurnsOrdered r.count.val ss qrRest := by
  obtain ⟨x_slots_ref, x_memory_ref, x_count_le, x_memory_fit, x_slot_wf, x_held_iff_other, x_keys_distinct, x_turns_valid, x_active_matches, x_entry_slot, x_turn_order⟩ := hview
  exact ⟨ss, bs, x_slots_ref, x_memory_ref, x_count_le, x_memory_fit, x_slot_wf, x_held_iff_other, x_keys_distinct, x_turns_valid, x_active_matches, x_entry_slot, x_turn_order⟩

/-- The slot slice `ss` and octet slice `bs` that `free` reads of `r`, every slot `SlotWf`, and the active slots other than `idx` matching `qrRest`. -/
structure FreeOtherSlices (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (qrRest : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize) (ss : Slice reasm.Slot) (bs : Slice U8) : Prop where
  slots_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss
  memory_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs
  count_le : r.count.val ≤ ss.length
  memory_fit : r.count.val * slotBytesNat r.data_max.val + slotBytesNat r.data_max.val ≤ bs.length
  slot_wf : ∀ (i : Nat) (hi : i < r.count.val),
      SlotWf r.data_max.val bs i (ss.val[i]'(by simp only [Slice.length] at count_le; omega))
  held_iff_other : ∀ (i : Nat) (hi : i < r.count.val), i ≠ idx.val →
      ((ss.val[i]'(by simp only [Slice.length] at count_le; omega)).phase = .Held ↔ i = r.holding.val)
  keys_distinct : ∀ (i j : Nat) (hi : i < r.count.val) (hj : j < r.count.val),
      i ≠ j →
      (ss.val[i]'(by simp only [Slice.length] at count_le; omega)).phase.isActive = true →
      (ss.val[j]'(by simp only [Slice.length] at count_le; omega)).phase.isActive = true →
      (ss.val[i]'(by simp only [Slice.length] at count_le; omega)).key ≠
        (ss.val[j]'(by simp only [Slice.length] at count_le; omega)).key
  turns_valid : TurnsValid r.count.val ss
  active_matches : ∀ (i : Nat), i < r.count.val → ∀ (hilen : i < ss.val.length), i ≠ idx.val →
      (ss.val[i]'hilen).phase.isActive = true →
        ∃ q, (keyOf (ss.val[i]'hilen).key, q) ∈ qrRest ∧
          SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) (keyOf (ss.val[i]'hilen).key) q
  entry_slot : ∀ k q, (k, q) ∈ qrRest →
      ∃ (i : Nat), i < r.count.val ∧ ∃ (hilen : i < ss.val.length), i ≠ idx.val ∧
        (ss.val[i]'hilen).phase.isActive = true ∧
        SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) k q
  turn_order : TurnsOrdered r.count.val ss qrRest

/-- The premise of the `free` lemmas, read by name. -/
theorem FreeOtherSlices.of {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cfg : HostConfig}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {qrRest : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    {idx : Usize}
    (hview : ∃ (ss : Slice reasm.Slot) (bs : Slice U8),
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs ∧
      ∃ (hcnt : r.count.val ≤ ss.length),
        r.count.val * slotBytesNat r.data_max.val + slotBytesNat r.data_max.val ≤ bs.length ∧
        (∀ (i : Nat) (hi : i < r.count.val),
          SlotWf r.data_max.val bs i (ss.val[i]'(by simp only [Slice.length] at hcnt; omega))) ∧
        (∀ (i : Nat) (hi : i < r.count.val), i ≠ idx.val →
          ((ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase = .Held ↔ i = r.holding.val)) ∧
        (∀ (i j : Nat) (hi : i < r.count.val) (hj : j < r.count.val),
          i ≠ j →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).key ≠
            (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).key) ∧
        TurnsValid r.count.val ss ∧
        (∀ (i : Nat), i < r.count.val → ∀ (hilen : i < ss.val.length), i ≠ idx.val →
          (ss.val[i]'hilen).phase.isActive = true →
            ∃ q, (keyOf (ss.val[i]'hilen).key, q) ∈ qrRest ∧
              SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) (keyOf (ss.val[i]'hilen).key) q) ∧
        (∀ k q, (k, q) ∈ qrRest →
          ∃ (i : Nat), i < r.count.val ∧ ∃ (hilen : i < ss.val.length), i ≠ idx.val ∧
            (ss.val[i]'hilen).phase.isActive = true ∧
            SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) k q) ∧
        TurnsOrdered r.count.val ss qrRest) :
    ∃ ss bs, FreeOtherSlices mem cfg r qrRest idx ss bs := by
  obtain ⟨ss, bs, x_slots_ref, x_memory_ref, x_count_le, x_memory_fit, x_slot_wf, x_held_iff_other, x_keys_distinct, x_turns_valid, x_active_matches, x_entry_slot, x_turn_order⟩ := hview
  exact ⟨ss, bs, x_slots_ref, x_memory_ref, x_count_le, x_memory_fit, x_slot_wf, x_held_iff_other, x_keys_distinct, x_turns_valid, x_active_matches, x_entry_slot, x_turn_order⟩

/-- The premise of the `free` lemmas, from its named facts. -/
theorem FreeOtherSlices.slices {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cfg : HostConfig}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {qrRest : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    {idx : Usize}
    {ss : Slice reasm.Slot} {bs : Slice U8} (hview : FreeOtherSlices mem cfg r qrRest idx ss bs) :
    ∃ (ss : Slice reasm.Slot) (bs : Slice U8),
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs ∧
      ∃ (hcnt : r.count.val ≤ ss.length),
        r.count.val * slotBytesNat r.data_max.val + slotBytesNat r.data_max.val ≤ bs.length ∧
        (∀ (i : Nat) (hi : i < r.count.val),
          SlotWf r.data_max.val bs i (ss.val[i]'(by simp only [Slice.length] at hcnt; omega))) ∧
        (∀ (i : Nat) (hi : i < r.count.val), i ≠ idx.val →
          ((ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase = .Held ↔ i = r.holding.val)) ∧
        (∀ (i j : Nat) (hi : i < r.count.val) (hj : j < r.count.val),
          i ≠ j →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).key ≠
            (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).key) ∧
        TurnsValid r.count.val ss ∧
        (∀ (i : Nat), i < r.count.val → ∀ (hilen : i < ss.val.length), i ≠ idx.val →
          (ss.val[i]'hilen).phase.isActive = true →
            ∃ q, (keyOf (ss.val[i]'hilen).key, q) ∈ qrRest ∧
              SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) (keyOf (ss.val[i]'hilen).key) q) ∧
        (∀ k q, (k, q) ∈ qrRest →
          ∃ (i : Nat), i < r.count.val ∧ ∃ (hilen : i < ss.val.length), i ≠ idx.val ∧
            (ss.val[i]'hilen).phase.isActive = true ∧
            SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) k q) ∧
        TurnsOrdered r.count.val ss qrRest := by
  obtain ⟨x_slots_ref, x_memory_ref, x_count_le, x_memory_fit, x_slot_wf, x_held_iff_other, x_keys_distinct, x_turns_valid, x_active_matches, x_entry_slot, x_turn_order⟩ := hview
  exact ⟨ss, bs, x_slots_ref, x_memory_ref, x_count_le, x_memory_fit, x_slot_wf, x_held_iff_other, x_keys_distinct, x_turns_valid, x_active_matches, x_entry_slot, x_turn_order⟩

end Engine

end IpLayerReassemble
