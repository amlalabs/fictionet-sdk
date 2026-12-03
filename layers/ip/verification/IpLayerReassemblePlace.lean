import IpLayerReassembleFrame
import IpLayerReassembleClear
import IpLayerReassembleMarks
import IpLayerReassembleSlotOps

/-! # Reassembly: `place`

`place` puts a fragment's data into slot `idx`'s pages: refused when some
block of it is marked already (an overlap), dropped when it needs more pages
than are free, else written, a free page taken for each data page it reaches
that the slot has none for, and its blocks marked. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerReassemble

open FictionetSpec.Ip FictionetSpec.Ip.Host

/-- The data pages `start / 512` to `(end - 1) / 512` the slot has no page for. -/
def missing (bs : List U8) (dm : Nat) (sl : reasm.Slot) (start end_ : Nat) : Nat :=
  ((List.range' (start / 512) ((end_ - 1) / 512 + 1 - start / 512)).filter
    (fun i => (findPage bs dm (pagesOf bs dm sl) i).isNone)).length

theorem reasm_place_exc_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (idx start : Usize) (data : Slice U8)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val)
    (hfit : start.val + data.length ≤ r.data_max.val)
    (hgath : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase = .Gathering) :
    ∃ (placed : reasm.Placed) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
      reasm.Reassembly.place mem r idx start data = ok (placed, r') ∧
      ReasmWfExc mem r' idx.val ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding ∧
      r'.earliest = r.earliest ∧ r'.pages = r.pages ∧ r'.assembled = r.assembled ∧
      (data.length = 0 → placed = .In ∧ r'.memory = r.memory ∧
        ∀ ss ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
          mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
          ss'.length = ss.length ∧
          ∀ (h : idx.val < ss.val.length),
            let sl := ss.val[idx.val]'h
            ∃ newReach : Usize, newReach.val = max sl.reach.val start.val ∧
              ss'.val = ss.val.set idx.val { sl with reach := newReach }) ∧
      (0 < data.length →
        ∀ ss bs ss' bs',
          mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
          mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
          mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
          mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs' →
          ∀ (h : idx.val < ss.val.length),
          let sl := ss.val[idx.val]'h
          (placed = .Overlap ↔
            ∃ b, start.val / 8 ≤ b ∧ b < ceilDiv8 (start.val + data.length) ∧
              slotMark bs.val r.data_max.val sl b = true) ∧
          (placed = .Full ↔ (¬ ∃ b, start.val / 8 ≤ b ∧ b < ceilDiv8 (start.val + data.length) ∧
              slotMark bs.val r.data_max.val sl b = true) ∧
            r.free_pages.val < missing bs.val r.data_max.val sl start.val (start.val + data.length)) ∧
          (placed ≠ .In → r' = r) ∧
          (placed = .In →
            ss'.length = ss.length ∧ bs'.length = bs.length ∧
            ∃ (newReach : Usize) (pg : U16),
              newReach.val = max sl.reach.val (start.val + data.length) ∧
              ss'.val = ss.val.set idx.val { sl with reach := newReach, pages := pg } ∧
              (∀ b, slotMark bs'.val r.data_max.val { sl with reach := newReach, pages := pg } b =
                (if start.val / 8 ≤ b ∧ b < ceilDiv8 (start.val + data.length) then true
                 else slotMark bs.val r.data_max.val sl b)) ∧
              (∀ pos, start.val ≤ pos → pos < start.val + data.length →
                some (slotByte bs'.val r.data_max.val { sl with reach := newReach, pages := pg } pos) =
                  data.val[pos - start.val]?) ∧
              (∀ pos, ¬ (start.val ≤ pos ∧ pos < start.val + data.length) →
                slotMark bs.val r.data_max.val sl (pos / 8) = true →
                slotByte bs'.val r.data_max.val { sl with reach := newReach, pages := pg } pos =
                  slotByte bs.val r.data_max.val sl pos) ∧
              (∀ k < 128 + r.data_max.val, bs'.val[k]? = bs.val[k]?) ∧
              (∀ j (hj : j < ss.val.length), j < r.count.val → j ≠ idx.val →
                PagesAgree bs.val bs'.val r.data_max.val (ss.val[j]'hj)))) := by
  sorry

theorem place_overlap_rfc {cfg : HostConfig} {dataMax : Nat} {bs : Slice U8}
    {sl : reasm.Slot} {k : FictionetSpec.Ip.Host.Key} {q : FictionetSpec.Ip.Host.Reassembly}
    (hm : SlotMatches cfg dataMax bs sl k q) (hg : sl.phase = .Gathering)
    (g : Fragment) (hstart8 : g.start % 8 = 0) (hpos : g.start < g.finish)
    (hblk : ∃ b, g.start / 8 ≤ b ∧ b < ceilDiv8 g.finish ∧ slotMark bs.val dataMax sl b = true) :
    ∃ f ∈ q.fragments, Overlap g f := by
  obtain ⟨_, _, hfrags, hblks, _⟩ := hm.gathering hg
  obtain ⟨b, hb1, hb2, hmarked⟩ := hblk
  obtain ⟨f, hf, hfpos, hfb1, hfb2⟩ := (hblks b).mp hmarked
  have hf8 := (hfrags f hf).2.1
  have hg_lo : g.start ≤ 8 * b := by omega
  have hg_hi : 8 * b < g.finish := by unfold ceilDiv8 at hb2; omega
  have hf_lo : f.start ≤ 8 * b := by omega
  have hf_hi : 8 * b < f.finish := by unfold ceilDiv8 at hfb2; omega
  exact ⟨f, hf, Or.inl ⟨hpos, hfpos, by omega, by omega⟩⟩

/-- No marked block in `[g.start / 8, ceilDiv8 g.finish)`: `g` overlaps no non-empty fragment. -/
theorem place_no_overlap_rfc {cfg : HostConfig} {dataMax : Nat} {bs : Slice U8}
    {sl : reasm.Slot} {k : FictionetSpec.Ip.Host.Key} {q : FictionetSpec.Ip.Host.Reassembly}
    (hm : SlotMatches cfg dataMax bs sl k q) (hg : sl.phase = .Gathering)
    (g : Fragment) (hstart8 : g.start % 8 = 0) (hpos : g.start < g.finish)
    (hnone : ∀ b, g.start / 8 ≤ b → b < ceilDiv8 g.finish → slotMark bs.val dataMax sl b ≠ true) :
    ∀ f ∈ q.fragments, f.start < f.finish → ¬ (g.start < f.finish ∧ f.start < g.finish) := by
  obtain ⟨_, _, hfrags, hblks, _⟩ := hm.gathering hg
  intro f hf hfpos ⟨h1, h2⟩
  have hf8 := (hfrags f hf).2.1
  let pos := max g.start f.start
  have hpos8 : pos % 8 = 0 := by
    dsimp only [pos]; rw [Nat.max_def]; split_ifs <;> omega
  let b := pos / 8
  have hb_g1 : g.start / 8 ≤ b := by dsimp only [b, pos]; omega
  have hb_g2 : b < ceilDiv8 g.finish := by unfold ceilDiv8; dsimp only [b, pos]; omega
  have hb_f1 : f.start / 8 ≤ b := by dsimp only [b, pos]; omega
  have hb_f2 : b < ceilDiv8 f.finish := by unfold ceilDiv8; dsimp only [b, pos]; omega
  exact hnone b hb_g1 hb_g2 ((hblks b).mpr ⟨f, hf, hfpos, hb_f1, hb_f2⟩)

end IpLayerReassemble
