import PartFrame
import IpLayer.Inv.Reasm.Slices

/-! # Frame lemma for `ReasmWf` and `ReasmWfExc`

`Fld` names the five fields, shared by `ReasmWf` and `ReasmWfExc` (which
differ only in `memSlices`). `holds` and `holdsExc` are the fields'
statements, word for word; `reads` the `Part`s of the reassembly table each
reads; `wf_iff` and `wfExc_iff` check both in both directions. `frame`: a step
names the `Part`s it changes and proves only the fields that read one. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip
open ReasmRecord

set_option autoImplicit false
open PartFrame

namespace IpLayerReassemble

namespace WfFrame

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- One field of `ReasmWf` (and of `ReasmWfExc`). -/
inductive Fld where
  | laws | dataMaxBound | dataMaxAligned | countPos | holdingBound | memSlices
  deriving DecidableEq, Repr

/-- Each field's exact statement in `ReasmWf`. -/
def Fld.holds (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Fld → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Prop
  | .laws, _ => ReasmSliceLaws mem
  | .dataMaxBound, r => r.data_max.val ≤ 65536
  | .dataMaxAligned, r => r.data_max.val % 8 = 0
  | .countPos, r => 0 < r.count.val
  | .holdingBound, r => r.holding.val ≤ r.count.val
  | .memSlices, r => ∃ (ss : Slice reasm.Slot) (bs : Slice U8), ReasmSlices mem r ss bs

/-- Each field's exact statement in `ReasmWfExc mem r x`. -/
def Fld.holdsExc (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (x : Nat) :
    Fld → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Prop
  | .memSlices, r => ∃ (ss : Slice reasm.Slot) (bs : Slice U8), ReasmSlicesExc mem r x ss bs
  | f, r => f.holds mem r

/-- The `Part`s of the reassembly table each field reads. -/
def Fld.reads : Fld → List Part
  | .laws => []
  | .dataMaxBound => [.dataMax]
  | .dataMaxAligned => [.dataMax]
  | .countPos => [.count]
  | .holdingBound => [.holding, .count]
  | .memSlices => [.memory, .slots, .count, .dataMax, .holding]

/-- Whether `f` reads a part in `changed`. -/
def Fld.Touched (f : Fld) (changed : List Part) : Bool := touches f.reads changed


theorem wf_iff (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    ReasmWf mem r ↔ ∀ f : Fld, f.holds mem r := by
  constructor
  · intro h f
    cases f
    · exact h.laws
    · exact h.dataMaxBound
    · exact h.dataMaxAligned
    · exact h.countPos
    · exact h.holdingBound
    · exact h.memSlices
  · intro h
    exact
      { laws := h .laws
        dataMaxBound := h .dataMaxBound
        dataMaxAligned := h .dataMaxAligned
        countPos := h .countPos
        holdingBound := h .holdingBound
        memSlices := h .memSlices }

theorem wfExc_iff (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (x : Nat) :
    ReasmWfExc mem r x ↔ ∀ f : Fld, f.holdsExc mem x r := by
  constructor
  · intro h f
    cases f
    · exact h.laws
    · exact h.dataMaxBound
    · exact h.dataMaxAligned
    · exact h.countPos
    · exact h.holdingBound
    · exact h.memSlices
  · intro h
    exact
      { laws := h .laws
        dataMaxBound := h .dataMaxBound
        dataMaxAligned := h .dataMaxAligned
        countPos := h .countPos
        holdingBound := h .holdingBound
        memSlices := h .memSlices }

/-- `ReasmSlices` reads the table's memory, slots, count, data size and holding
index, not its `earliest`. -/
theorem slices_congr {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ss : Slice reasm.Slot} {bs : Slice U8}
    (h0 : r'.memory = r.memory) (h1 : r'.slots = r.slots) (h2 : r'.count = r.count)
    (h3 : r'.data_max = r.data_max) (h4 : r'.holding = r.holding)
    (h : ReasmSlices mem r ss bs) : ReasmSlices mem r' ss bs :=
  h.frame [.part .earliest] (fun p hp => by
      cases p with
      | part p => cases p <;> first | assumption | (exfalso; revert hp; decide)
      | slotList => rfl
      | byteList => rfl)
    (fun f hf => by cases f <;> (exfalso; revert hf; decide))

/-- `ReasmSlicesExc` reads the table's memory, slots, count, data size and holding
index, not its `earliest`. -/
theorem slicesExc_congr {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {x : Nat} {ss : Slice reasm.Slot}
    {bs : Slice U8}
    (h0 : r'.memory = r.memory) (h1 : r'.slots = r.slots) (h2 : r'.count = r.count)
    (h3 : r'.data_max = r.data_max) (h4 : r'.holding = r.holding)
    (h : ReasmSlicesExc mem r x ss bs) : ReasmSlicesExc mem r' x ss bs :=
  h.frame [.part .earliest] (fun p hp => by
      cases p with
      | part p => cases p <;> first | assumption | (exfalso; revert hp; decide)
      | slotList => rfl
      | byteList => rfl)
    (fun f hf => by cases f <;> (exfalso; revert hf; decide))

section FieldFrame

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- A `ReasmWf` field holds after a step that keeps every part it reads. -/
theorem Fld.frame (f : Fld) (ha : ∀ p ∈ f.reads, p.Same r r') (h : f.holds mem r) :
    f.holds mem r' := by
  cases f with
  | laws => exact h
  | dataMaxBound =>
    have hd : r'.data_max = r.data_max := ha .dataMax (by simp [Fld.reads])
    show r'.data_max.val ≤ 65536; rw [hd]; exact h
  | dataMaxAligned =>
    have hd : r'.data_max = r.data_max := ha .dataMax (by simp [Fld.reads])
    show r'.data_max.val % 8 = 0; rw [hd]; exact h
  | countPos =>
    have hc : r'.count = r.count := ha .count (by simp [Fld.reads])
    show 0 < r'.count.val; rw [hc]; exact h
  | holdingBound =>
    have hh : r'.holding = r.holding := ha .holding (by simp [Fld.reads])
    have hc : r'.count = r.count := ha .count (by simp [Fld.reads])
    show r'.holding.val ≤ r'.count.val; rw [hh, hc]; exact h
  | memSlices =>
    obtain ⟨ss, bs, hsl⟩ := h
    exact ⟨ss, bs, slices_congr (ha .memory (by simp [Fld.reads])) (ha .slots (by simp [Fld.reads]))
      (ha .count (by simp [Fld.reads])) (ha .dataMax (by simp [Fld.reads]))
      (ha .holding (by simp [Fld.reads])) hsl⟩

/-- A `ReasmWfExc` field holds after a step that keeps every part it reads. -/
theorem Fld.frameExc (f : Fld) (x : Nat) (ha : ∀ p ∈ f.reads, p.Same r r')
    (h : f.holdsExc mem x r) : f.holdsExc mem x r' := by
  cases f with
  | memSlices =>
    obtain ⟨ss, bs, hsl⟩ := h
    exact ⟨ss, bs, slicesExc_congr (ha .memory (by simp [Fld.reads]))
      (ha .slots (by simp [Fld.reads])) (ha .count (by simp [Fld.reads]))
      (ha .dataMax (by simp [Fld.reads])) (ha .holding (by simp [Fld.reads])) hsl⟩
  | laws => exact Fld.frame (mem := mem) .laws ha h
  | dataMaxBound => exact Fld.frame (mem := mem) .dataMaxBound ha h
  | dataMaxAligned => exact Fld.frame (mem := mem) .dataMaxAligned ha h
  | countPos => exact Fld.frame (mem := mem) .countPos ha h
  | holdingBound => exact Fld.frame (mem := mem) .holdingBound ha h

end FieldFrame

end WfFrame

open WfFrame

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Frame theorem for `ReasmWf`: a step that changes only the parts `changed`
keeps every field that reads none of them. -/
theorem ReasmWf.frame {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (h : ReasmWf mem r) (changed : List Part)
    (same : ∀ p, p ∉ changed → p.Same r r')
    (rest : ∀ f : Fld, f.Touched changed = true → f.holds mem r') :
    ReasmWf mem r' := by
  refine (wf_iff mem r').2 fun f => ?_
  cases ht : f.Touched changed with
  | true => exact rest f ht
  | false => exact f.frame (fun p hp => same p (untouched ht p hp)) ((wf_iff mem r).1 h f)

/-- Frame theorem for `ReasmWfExc`. -/
theorem ReasmWfExc.frame {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {x : Nat}
    (h : ReasmWfExc mem r x) (changed : List Part)
    (same : ∀ p, p ∉ changed → p.Same r r')
    (rest : ∀ f : Fld, f.Touched changed = true → f.holdsExc mem x r') :
    ReasmWfExc mem r' x := by
  refine (wfExc_iff mem r' x).2 fun f => ?_
  cases ht : f.Touched changed with
  | true => exact rest f ht
  | false => exact f.frameExc x (fun p hp => same p (untouched ht p hp)) ((wfExc_iff mem r x).1 h f)

/-- `ReasmWf` does not read the table's `earliest`. -/
theorem ReasmWf.congr {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (h0 : r'.memory = r.memory) (h1 : r'.slots = r.slots) (h2 : r'.count = r.count)
    (h3 : r'.data_max = r.data_max) (h4 : r'.holding = r.holding)
    (h : ReasmWf mem r) : ReasmWf mem r' :=
  h.frame [.earliest] (fun p hp => by cases p <;> first | assumption | (exfalso; revert hp; decide))
    (fun f hf => by cases f <;> (exfalso; revert hf; decide))

end IpLayerReassemble
