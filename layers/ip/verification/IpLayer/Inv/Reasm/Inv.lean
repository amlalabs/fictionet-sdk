import PartFrame
import IpLayer.Inv.Reasm.Wf

/-! # Frame lemma for `ReasmInv` and `ReasmHeldInv`

Both invariants read the reassembly table `r` and the RFC host's table of
reassemblies `qr`. `InvRead` names what a field reads: a `Part` of `r`, or
`qr` (`table`).

`Fld` names the fields of `ReasmInv` and `HeldFld` those of `ReasmHeldInv`.
Each has `holds` (the field's statement, word for word), `reads`, and `_iff`
checked in both directions. `frame`: a step names what it changes and proves
only the fields that read it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open ReasmRecord
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false
open PartFrame

namespace IpLayerReassemble

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}

/-- `ActiveSlotFor` reads only the table's count and data size. -/
theorem ActiveSlotFor.congr {cfg : HostConfig}
    {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb} {ss : Slice reasm.Slot} {bs : Slice U8}
    {k : FictionetSpec.Ip.Host.Key} {q : FictionetSpec.Ip.Host.Reassembly} {i : Nat}
    (hc : r'.count = r.count) (hd : r'.data_max = r.data_max)
    (h : ActiveSlotFor cfg r ss bs k q i) : ActiveSlotFor cfg r' ss bs k q i :=
  { lt_count := by rw [hc]; exact h.lt_count
    lt_len := h.lt_len
    active := h.active
    slot_matches := by rw [hd]; exact h.slot_matches }

namespace InvFrame

/-- The RFC host's table of reassemblies. -/
abbrev Table := List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)

/-- What a `ReasmInv` or `ReasmHeldInv` field reads: a part of the table `r`, or the RFC
table `qr`. -/
inductive InvRead where
  | part (p : Part)
  | table
  deriving DecidableEq, Repr

/-- `r'` and `qr'` keep what `p` reads of `r` and `qr`. -/
def InvRead.Same : InvRead → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb → Table →
    reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb → Table → Prop
  | .part p, r, _, r', _ => p.Same r r'
  | .table, _, qr, _, qr' => qr' = qr

/-- The parts of `r` that `ReasmWf` reads. -/
def wfReads : List InvRead :=
  [.part .memory, .part .slots, .part .count, .part .dataMax, .part .holding]

/-- What the slot-matching field of both invariants reads. -/
def matchReads : List InvRead :=
  [.part .memory, .part .slots, .part .count, .part .dataMax, .part .earliest, .table]

/-- One field of `ReasmInv`. -/
inductive Fld where
  | wf | pairwise | matchSlices
  deriving DecidableEq, Repr

/-- Each field's exact statement in `ReasmInv`. -/
def Fld.holds (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (cfg : HostConfig) :
    Fld → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb → Table → Prop
  | .wf, r, _ => ReasmWf mem r
  | .pairwise, _, qr => qr.Pairwise (fun a b => a.1 ≠ b.1)
  | .matchSlices, r, qr => ∀ (ss : Slice reasm.Slot) (bs : Slice U8),
    mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
    mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
    r.earliest.val = minWake (ss.val.take r.count.val) ∧
    (∀ (i : Nat), i < r.count.val → ∀ (hilen : i < ss.val.length),
      (ss.val[i]'hilen).phase.isActive = true →
        ∃ q, (keyOf (ss.val[i]'hilen).key, q) ∈ qr ∧
          SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) (keyOf (ss.val[i]'hilen).key) q) ∧
    (∀ k q, (k, q) ∈ qr → ∃ (i : Nat), ActiveSlotFor cfg r ss bs k q i)

/-- What each `ReasmInv` field reads. -/
def Fld.reads : Fld → List InvRead
  | .wf => wfReads
  | .pairwise => [.table]
  | .matchSlices => matchReads

/-- Whether `f` reads something in `changed`. -/
def Fld.Touched (f : Fld) (changed : List InvRead) : Bool := touches f.reads changed


/-- One field of `ReasmHeldInv`. -/
inductive HeldFld where
  | wf | holdingEq | heldLt | notInQr | pairwise | matchSlices
  deriving DecidableEq, Repr

/-- Each field's exact statement in `ReasmHeldInv mem cfg r qr heldAt heldKey`. -/
def HeldFld.holds (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (cfg : HostConfig)
    (heldAt : Usize) (heldKey : FictionetSpec.Ip.Host.Key) :
    HeldFld → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb → Table → Prop
  | .wf, r, _ => ReasmWf mem r
  | .holdingEq, r, _ => r.holding = heldAt
  | .heldLt, r, _ => heldAt.val < r.count.val
  | .notInQr, _, qr => ∀ q, (heldKey, q) ∉ qr
  | .pairwise, _, qr => qr.Pairwise (fun a b => a.1 ≠ b.1)
  | .matchSlices, r, qr => ∀ (ss : Slice reasm.Slot) (bs : Slice U8),
    mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
    mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
    r.earliest.val = minWake (ss.val.take r.count.val) ∧
    (∀ (hh : heldAt.val < ss.val.length), keyOf (ss.val[heldAt.val]'hh).key = heldKey) ∧
    (∀ (i : Nat), i < r.count.val → ∀ (hilen : i < ss.val.length),
      (ss.val[i]'hilen).phase.isActive = true →
        ∃ q, (keyOf (ss.val[i]'hilen).key, q) ∈ qr ∧
          SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) (keyOf (ss.val[i]'hilen).key) q) ∧
    (∀ k q, (k, q) ∈ qr → ∃ (i : Nat), ActiveSlotFor cfg r ss bs k q i)

/-- What each `ReasmHeldInv` field reads. -/
def HeldFld.reads : HeldFld → List InvRead
  | .wf => wfReads
  | .holdingEq => [.part .holding]
  | .heldLt => [.part .count]
  | .notInQr => [.table]
  | .pairwise => [.table]
  | .matchSlices => matchReads

/-- Whether `f` reads something in `changed`. -/
def HeldFld.Touched (f : HeldFld) (changed : List InvRead) : Bool := touches f.reads changed


theorem inv_iff (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) (qr : Table) :
    ReasmInv mem cfg r qr ↔ ∀ f : Fld, f.holds mem cfg r qr := by
  constructor
  · intro h f
    cases f
    · exact h.wf
    · exact h.pairwise
    · exact h.matchSlices
  · intro h
    exact { wf := h .wf, pairwise := h .pairwise, matchSlices := h .matchSlices }

theorem held_iff (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) (qr : Table)
    (heldAt : Usize) (heldKey : FictionetSpec.Ip.Host.Key) :
    ReasmHeldInv mem cfg r qr heldAt heldKey ↔
      ∀ f : HeldFld, f.holds mem cfg heldAt heldKey r qr := by
  constructor
  · intro h f
    cases f
    · exact h.wf
    · exact h.holdingEq
    · exact h.heldLt
    · exact h.notInQr
    · exact h.pairwise
    · exact h.matchSlices
  · intro h
    exact
      { wf := h .wf
        holdingEq := h .holdingEq
        heldLt := h .heldLt
        notInQr := h .notInQr
        pairwise := h .pairwise
        matchSlices := h .matchSlices }

section FieldFrame

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb} {cfg : HostConfig}
    {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb} {qr qr' : Table}

/-- `ReasmWf` holds after a step that keeps every part it reads. -/
private theorem wf_frame (ha : ∀ p ∈ wfReads, p.Same r qr r' qr')
    (h : ReasmWf mem r) : ReasmWf mem r' :=
  ReasmWf.congr (ha (.part .memory) (by simp [wfReads])) (ha (.part .slots) (by simp [wfReads]))
    (ha (.part .count) (by simp [wfReads])) (ha (.part .dataMax) (by simp [wfReads]))
    (ha (.part .holding) (by simp [wfReads])) h

/-- A `ReasmInv` field holds after a step that keeps everything it reads. -/
theorem Fld.frame (f : Fld) (ha : ∀ p ∈ f.reads, p.Same r qr r' qr')
    (h : f.holds mem cfg r qr) : f.holds mem cfg r' qr' := by
  cases f with
  | wf => exact wf_frame ha h
  | pairwise =>
    have ht : qr' = qr := ha .table (by simp [Fld.reads])
    subst ht; exact h
  | matchSlices =>
    have h0 : r'.memory = r.memory := ha (.part .memory) (by simp [Fld.reads, matchReads])
    have h1 : r'.slots = r.slots := ha (.part .slots) (by simp [Fld.reads, matchReads])
    have h2 : r'.count = r.count := ha (.part .count) (by simp [Fld.reads, matchReads])
    have h3 : r'.data_max = r.data_max := ha (.part .dataMax) (by simp [Fld.reads, matchReads])
    have h5 : r'.earliest = r.earliest := ha (.part .earliest) (by simp [Fld.reads, matchReads])
    have ht : qr' = qr := ha .table (by simp [Fld.reads, matchReads])
    subst ht
    intro ss bs hss hbs
    obtain ⟨he, hact, hqr⟩ := h ss bs (by rw [← h1]; exact hss) (by rw [← h0]; exact hbs)
    refine ⟨by rw [h5, h2]; exact he, fun i hi hl hai => ?_, fun k q hm => ?_⟩
    · rw [h3]; exact hact i (by rw [← h2]; exact hi) hl hai
    · obtain ⟨i, hi⟩ := hqr k q hm
      exact ⟨i, hi.congr h2 h3⟩

/-- A `ReasmHeldInv` field holds after a step that keeps everything it reads. -/
theorem HeldFld.frame {heldAt : Usize} {heldKey : FictionetSpec.Ip.Host.Key} (f : HeldFld)
    (ha : ∀ p ∈ f.reads, p.Same r qr r' qr')
    (h : f.holds mem cfg heldAt heldKey r qr) : f.holds mem cfg heldAt heldKey r' qr' := by
  cases f with
  | wf => exact wf_frame ha h
  | holdingEq =>
    have hh : r'.holding = r.holding := ha (.part .holding) (by simp [HeldFld.reads])
    show r'.holding = heldAt; rw [hh]; exact h
  | heldLt =>
    have hc : r'.count = r.count := ha (.part .count) (by simp [HeldFld.reads])
    show heldAt.val < r'.count.val; rw [hc]; exact h
  | notInQr =>
    have ht : qr' = qr := ha .table (by simp [HeldFld.reads])
    subst ht; exact h
  | pairwise =>
    have ht : qr' = qr := ha .table (by simp [HeldFld.reads])
    subst ht; exact h
  | matchSlices =>
    have h0 : r'.memory = r.memory := ha (.part .memory) (by simp [HeldFld.reads, matchReads])
    have h1 : r'.slots = r.slots := ha (.part .slots) (by simp [HeldFld.reads, matchReads])
    have h2 : r'.count = r.count := ha (.part .count) (by simp [HeldFld.reads, matchReads])
    have h3 : r'.data_max = r.data_max := ha (.part .dataMax) (by simp [HeldFld.reads, matchReads])
    have h5 : r'.earliest = r.earliest := ha (.part .earliest) (by simp [HeldFld.reads, matchReads])
    have ht : qr' = qr := ha .table (by simp [HeldFld.reads, matchReads])
    subst ht
    intro ss bs hss hbs
    obtain ⟨he, hkey, hact, hqr⟩ := h ss bs (by rw [← h1]; exact hss) (by rw [← h0]; exact hbs)
    refine ⟨by rw [h5, h2]; exact he, hkey, fun i hi hl hai => ?_, fun k q hm => ?_⟩
    · rw [h3]; exact hact i (by rw [← h2]; exact hi) hl hai
    · obtain ⟨i, hi⟩ := hqr k q hm
      exact ⟨i, hi.congr h2 h3⟩

end FieldFrame

end InvFrame

open InvFrame

/-- Frame theorem for `ReasmInv`: a step that changes only what is in `changed`
keeps every field that reads none of it. -/
theorem ReasmInv.frame {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb} {cfg : HostConfig}
    {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb} {qr qr' : Table}
    (h : ReasmInv mem cfg r qr) (changed : List InvRead)
    (same : ∀ p, p ∉ changed → p.Same r qr r' qr')
    (rest : ∀ f : Fld, f.Touched changed = true → f.holds mem cfg r' qr') :
    ReasmInv mem cfg r' qr' := by
  refine (inv_iff mem cfg r' qr').2 fun f => ?_
  cases ht : f.Touched changed with
  | true => exact rest f ht
  | false =>
    exact f.frame (fun p hp => same p (untouched ht p hp)) ((inv_iff mem cfg r qr).1 h f)

/-- Frame theorem for `ReasmHeldInv`: a step that changes only what is in
`changed` keeps every field that reads none of it. -/
theorem ReasmHeldInv.frame {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb} {cfg : HostConfig}
    {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb} {qr qr' : Table}
    {heldAt : Usize} {heldKey : FictionetSpec.Ip.Host.Key}
    (h : ReasmHeldInv mem cfg r qr heldAt heldKey) (changed : List InvRead)
    (same : ∀ p, p ∉ changed → p.Same r qr r' qr')
    (rest : ∀ f : HeldFld, f.Touched changed = true → f.holds mem cfg heldAt heldKey r' qr') :
    ReasmHeldInv mem cfg r' qr' heldAt heldKey := by
  refine (held_iff mem cfg r' qr' heldAt heldKey).2 fun f => ?_
  cases ht : f.Touched changed with
  | true => exact rest f ht
  | false =>
    exact f.frame (fun p hp => same p (untouched ht p hp))
      ((held_iff mem cfg r qr heldAt heldKey).1 h f)

end IpLayerReassemble
