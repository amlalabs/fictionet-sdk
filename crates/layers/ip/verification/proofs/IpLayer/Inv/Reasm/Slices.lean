import PartFrame
import IpLayer.Inv.Reasm
import IpLayer.Record.Reassembly

/-! # Frame lemma for `ReasmSlices` and `ReasmSlicesExc`

`ReasmSlices mem r ss bs` reads fields of the reassembly table `r`, the slot
slice `ss` and the octet slice `bs`. `SlicesRead` names what a field reads: a
`Part` of `r`, the slot slice, or the octet slice.

`Fld` names the seven fields, shared by `ReasmSlices` and `ReasmSlicesExc`
(which differ only in `slot_wf`). `holds` and `holdsExc` are the fields'
statements; `reads` what each reads; `slices_iff` and `slicesExc_iff` check
both in both directions. In `ReasmSlices` the slot index bounds in `slot_wf`,
`held_iff` and `keys_distinct` are proofs built from `count_le`; here each of
those fields takes the bound `i < ss.val.length` as a hypothesis instead, so
it reads no other field (the `_iff` theorems check that this is the same
statement). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open ReasmRecord

set_option autoImplicit false
open PartFrame

namespace IpLayerReassemble

namespace SlicesFrame

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What a `ReasmSlices` field reads: a part of the table, the slot slice, or the octet slice. -/
inductive SlicesRead where
  | part (p : Part)
  | slotList
  | byteList
  deriving DecidableEq, Repr

/-- `r'`, `ss'` and `bs'` keep what `p` reads of `r`, `ss` and `bs`. -/
def SlicesRead.Same : SlicesRead →
    reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Slice reasm.Slot → Slice U8 →
    reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Slice reasm.Slot → Slice U8 → Prop
  | .part p, r, _, _, r', _, _ => p.Same r r'
  | .slotList, _, ss, _, _, ss', _ => ss' = ss
  | .byteList, _, _, bs, _, _, bs' => bs' = bs

/-- One field of `ReasmSlices` (and of `ReasmSlicesExc`). -/
inductive Fld where
  | slotsRef | memoryRef | countLe | memoryFit | slotWf | heldIff | keysDistinct | turnsValid
  deriving DecidableEq, Repr

/-- Each field's statement in `ReasmSlices`, with the slot index bound as a hypothesis. -/
def Fld.holds (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Fld → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Slice reasm.Slot → Slice U8 → Prop
  | .slotsRef, r, ss, _ => mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss
  | .memoryRef, r, _, bs => mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs
  | .countLe, r, ss, _ => r.count.val ≤ ss.length
  | .memoryFit, r, _, bs => r.count.val * slotBytesNat r.data_max.val + slotBytesNat r.data_max.val ≤ bs.length
  | .slotWf, r, ss, bs => ∀ (i : Nat) (_ : i < r.count.val) (hl : i < ss.val.length),
      SlotWf r.data_max.val bs i (ss.val[i]'hl)
  | .heldIff, r, ss, _ => ∀ (i : Nat) (_ : i < r.count.val) (hl : i < ss.val.length),
      (ss.val[i]'hl).phase = .Held ↔ i = r.holding.val
  | .keysDistinct, r, ss, _ => ∀ (i j : Nat) (_ : i < r.count.val) (_ : j < r.count.val)
      (hli : i < ss.val.length) (hlj : j < ss.val.length),
      i ≠ j →
      (ss.val[i]'hli).phase.isActive = true →
      (ss.val[j]'hlj).phase.isActive = true →
      (ss.val[i]'hli).key ≠ (ss.val[j]'hlj).key
  | .turnsValid, r, ss, _ => TurnsValid r.count.val ss

/-- Each field's statement in `ReasmSlicesExc mem r x`: `slot_wf` reads `SlotWfExc x`. -/
def Fld.holdsExc (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (x : Nat) :
    Fld → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Slice reasm.Slot → Slice U8 → Prop
  | .slotWf, r, ss, bs => ∀ (i : Nat) (_ : i < r.count.val) (hl : i < ss.val.length),
      SlotWfExc x r.data_max.val bs i (ss.val[i]'hl)
  | f, r, ss, bs => f.holds mem r ss bs

/-- What each field reads. -/
def Fld.reads : Fld → List SlicesRead
  | .slotsRef => [.part .slots, .slotList]
  | .memoryRef => [.part .memory, .byteList]
  | .countLe => [.part .count, .slotList]
  | .memoryFit => [.part .count, .part .dataMax, .byteList]
  | .slotWf => [.part .count, .part .dataMax, .slotList, .byteList]
  | .heldIff => [.part .count, .part .holding, .slotList]
  | .keysDistinct => [.part .count, .slotList]
  | .turnsValid => [.part .count, .slotList]

/-- Whether `f` reads something in `changed`. -/
def Fld.Touched (f : Fld) (changed : List SlicesRead) : Bool := touches f.reads changed


theorem slices_iff (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ss : Slice reasm.Slot) (bs : Slice U8) :
    ReasmSlices mem r ss bs ↔ ∀ f : Fld, f.holds mem r ss bs := by
  constructor
  · intro h f
    cases f
    · exact h.slots_ref
    · exact h.memory_ref
    · exact h.count_le
    · exact h.memory_fit
    · exact fun i hi _ => h.slot_wf i hi
    · exact fun i hi _ => h.held_iff i hi
    · exact fun i j hi hj _ _ => h.keys_distinct i j hi hj
    · exact h.turns_valid
  · intro h
    have hc : r.count.val ≤ ss.length := h .countLe
    exact
      { slots_ref := h .slotsRef
        memory_ref := h .memoryRef
        count_le := hc
        memory_fit := h .memoryFit
        slot_wf := fun i hi => h .slotWf i hi _
        held_iff := fun i hi => h .heldIff i hi _
        keys_distinct := fun i j hi hj => h .keysDistinct i j hi hj _ _
        turns_valid := h .turnsValid }

theorem slicesExc_iff (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (x : Nat) (ss : Slice reasm.Slot)
    (bs : Slice U8) :
    ReasmSlicesExc mem r x ss bs ↔ ∀ f : Fld, f.holdsExc mem x r ss bs := by
  constructor
  · intro h f
    cases f
    · exact h.slots_ref
    · exact h.memory_ref
    · exact h.count_le
    · exact h.memory_fit
    · exact fun i hi _ => h.slot_wf i hi
    · exact fun i hi _ => h.held_iff i hi
    · exact fun i j hi hj _ _ => h.keys_distinct i j hi hj
    · exact h.turns_valid
  · intro h
    have hc : r.count.val ≤ ss.length := h .countLe
    exact
      { slots_ref := h .slotsRef
        memory_ref := h .memoryRef
        count_le := hc
        memory_fit := h .memoryFit
        slot_wf := fun i hi => h .slotWf i hi _
        held_iff := fun i hi => h .heldIff i hi _
        keys_distinct := fun i j hi hj => h .keysDistinct i j hi hj _ _
        turns_valid := h .turnsValid }

section FieldFrame

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {ss ss' : Slice reasm.Slot} {bs bs' : Slice U8}

/-- A field holds after a step that keeps everything it reads. Its statement in
`ReasmSlices` and in `ReasmSlicesExc` differ only in `slot_wf`, so one proof
carries both: `P` is either statement. -/
private theorem frame_core (f : Fld) (ha : ∀ p ∈ f.reads, p.Same r ss bs r' ss' bs')
    (P : Fld → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Slice reasm.Slot → Slice U8 → Prop)
    (hP : ∀ g, g ≠ .slotWf → P g = g.holds mem)
    (hslot : r'.count = r.count → r'.data_max = r.data_max → ss' = ss → bs' = bs →
      P .slotWf r ss bs → P .slotWf r' ss' bs')
    (h : P f r ss bs) : P f r' ss' bs' := by
  cases f with
  | slotWf =>
    exact hslot (ha (.part .count) (by simp [Fld.reads]))
      (ha (.part .dataMax) (by simp [Fld.reads]))
      (ha .slotList (by simp [Fld.reads])) (ha .byteList (by simp [Fld.reads])) h
  | slotsRef =>
    rw [hP _ (by decide)] at h ⊢
    have h1 : r'.slots = r.slots := ha (.part .slots) (by simp [Fld.reads])
    have h2 : ss' = ss := ha .slotList (by simp [Fld.reads])
    simp only [Fld.holds] at h ⊢; rw [h1, h2]; exact h
  | memoryRef =>
    rw [hP _ (by decide)] at h ⊢
    have h1 : r'.memory = r.memory := ha (.part .memory) (by simp [Fld.reads])
    have h2 : bs' = bs := ha .byteList (by simp [Fld.reads])
    simp only [Fld.holds] at h ⊢; rw [h1, h2]; exact h
  | countLe =>
    rw [hP _ (by decide)] at h ⊢
    have h1 : r'.count = r.count := ha (.part .count) (by simp [Fld.reads])
    have h2 : ss' = ss := ha .slotList (by simp [Fld.reads])
    simp only [Fld.holds] at h ⊢; rw [h1, h2]; exact h
  | memoryFit =>
    rw [hP _ (by decide)] at h ⊢
    have h1 : r'.count = r.count := ha (.part .count) (by simp [Fld.reads])
    have h2 : r'.data_max = r.data_max := ha (.part .dataMax) (by simp [Fld.reads])
    have h3 : bs' = bs := ha .byteList (by simp [Fld.reads])
    simp only [Fld.holds] at h ⊢; rw [h1, h2, h3]; exact h
  | heldIff =>
    rw [hP _ (by decide)] at h ⊢
    have h1 : r'.count = r.count := ha (.part .count) (by simp [Fld.reads])
    have h2 : r'.holding = r.holding := ha (.part .holding) (by simp [Fld.reads])
    have h3 : ss' = ss := ha .slotList (by simp [Fld.reads])
    subst h3
    simp only [Fld.holds] at h ⊢; rw [h1, h2]; exact h
  | keysDistinct =>
    rw [hP _ (by decide)] at h ⊢
    have h1 : r'.count = r.count := ha (.part .count) (by simp [Fld.reads])
    have h2 : ss' = ss := ha .slotList (by simp [Fld.reads])
    subst h2
    simp only [Fld.holds] at h ⊢; rw [h1]; exact h
  | turnsValid =>
    rw [hP _ (by decide)] at h ⊢
    have h1 : r'.count = r.count := ha (.part .count) (by simp [Fld.reads])
    have h2 : ss' = ss := ha .slotList (by simp [Fld.reads])
    subst h2
    simp only [Fld.holds] at h ⊢; rw [h1]; exact h

/-- A `ReasmSlices` field holds after a step that keeps everything it reads. -/
theorem Fld.frame (f : Fld) (ha : ∀ p ∈ f.reads, p.Same r ss bs r' ss' bs')
    (h : f.holds mem r ss bs) : f.holds mem r' ss' bs' :=
  frame_core f ha (fun g => g.holds mem) (fun _ _ => rfl)
    (fun hc hd hs hb h => by subst hs hb; simp only [Fld.holds] at h ⊢; rw [hc, hd]; exact h) h

/-- A `ReasmSlicesExc` field holds after a step that keeps everything it reads. -/
theorem Fld.frameExc (f : Fld) (x : Nat) (ha : ∀ p ∈ f.reads, p.Same r ss bs r' ss' bs')
    (h : f.holdsExc mem x r ss bs) : f.holdsExc mem x r' ss' bs' :=
  frame_core f ha (fun g => g.holdsExc mem x)
    (fun g hg => by cases g <;> first | rfl | exact absurd rfl hg)
    (fun hc hd hs hb h => by subst hs hb; simp only [Fld.holdsExc] at h ⊢; rw [hc, hd]; exact h) h

end FieldFrame

end SlicesFrame

open SlicesFrame

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Frame theorem for `ReasmSlices`: a step that changes only what is in
`changed` keeps every field that reads none of it. -/
theorem ReasmSlices.frame {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {ss ss' : Slice reasm.Slot} {bs bs' : Slice U8}
    (h : ReasmSlices mem r ss bs) (changed : List SlicesRead)
    (same : ∀ p, p ∉ changed → p.Same r ss bs r' ss' bs')
    (rest : ∀ f : Fld, f.Touched changed = true → f.holds mem r' ss' bs') :
    ReasmSlices mem r' ss' bs' := by
  refine (slices_iff mem r' ss' bs').2 fun f => ?_
  cases ht : f.Touched changed with
  | true => exact rest f ht
  | false =>
    exact f.frame (fun p hp => same p (untouched ht p hp)) ((slices_iff mem r ss bs).1 h f)

/-- Frame theorem for `ReasmSlicesExc`. -/
theorem ReasmSlicesExc.frame {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {x : Nat}
    {ss ss' : Slice reasm.Slot} {bs bs' : Slice U8}
    (h : ReasmSlicesExc mem r x ss bs) (changed : List SlicesRead)
    (same : ∀ p, p ∉ changed → p.Same r ss bs r' ss' bs')
    (rest : ∀ f : Fld, f.Touched changed = true → f.holdsExc mem x r' ss' bs') :
    ReasmSlicesExc mem r' x ss' bs' := by
  refine (slicesExc_iff mem r' x ss' bs').2 fun f => ?_
  cases ht : f.Touched changed with
  | true => exact rest f ht
  | false =>
    exact f.frameExc x (fun p hp => same p (untouched ht p hp))
      ((slicesExc_iff mem r x ss bs).1 h f)

end IpLayerReassemble
