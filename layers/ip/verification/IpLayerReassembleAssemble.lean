import IpLayerReassembleHold

/-! # Reassembly: `assemble`

`assemble` lets a datagram handed up before go (`release`), then copies slot
`idx`'s kept headers and its data, up to its end (or the furthest end held),
into the assembly area as one run; octets no page holds are zero. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerReassemble

open FictionetSpec.Ip FictionetSpec.Ip.Host

theorem reasm_assemble_wf_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (idx : Usize)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val) (hhc : r.holding = r.count)
    (hact : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase.isActive = true) :
    ∃ r', reasm.Reassembly.assemble mem r idx = ok r' ∧
      ReasmWf mem r' ∧ r'.slots = r.slots ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding ∧
      r'.earliest = r.earliest ∧ r'.pages = r.pages ∧ r'.free_pages = r.free_pages ∧
      r'.assembled = idx ∧
      ∀ ss bs bs',
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs' →
        bs'.length = bs.length ∧
        (∀ k, 128 + r.data_max.val ≤ k → bs'.val[k]? = bs.val[k]?) ∧
        ∀ (h : idx.val < ss.val.length),
          areaBytes bs'.val (ss.val[idx.val]'h).head.val (unitLen (ss.val[idx.val]'h)) =
            headBytes (ss.val[idx.val]'h) ++
              slotData bs.val r.data_max.val (ss.val[idx.val]'h) (unitLen (ss.val[idx.val]'h)) := by
  -- NO RULING NEEDED (calls.md, 2026-12-03): proof work only; Fable found no native-vs-spec call here.
  sorry

/-- `assemble` under `ReasmInv`, nothing held: the table is kept. -/
theorem reasm_assemble_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)) (idx : Usize)
    (hinv : ReasmInv mem cfg r qr) (hidx : idx.val < r.count.val) (hhc : r.holding = r.count)
    (hact : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase.isActive = true) :
    ∃ r', reasm.Reassembly.assemble mem r idx = ok r' ∧
      ReasmInv mem cfg r' qr ∧ r'.slots = r.slots ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding ∧
      r'.assembled = idx ∧
      ∀ ss bs bs',
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs' →
        ∀ (h : idx.val < ss.val.length),
          areaBytes bs'.val (ss.val[idx.val]'h).head.val (unitLen (ss.val[idx.val]'h)) =
            headBytes (ss.val[idx.val]'h) ++
              slotData bs.val r.data_max.val (ss.val[idx.val]'h) (unitLen (ss.val[idx.val]'h)) := by
  obtain ⟨r', hok, hwf', hsl', hcnt', hdm', hhold', hearl', _, _, hasm', hrel⟩ :=
    reasm_assemble_wf_spec mem r idx hinv.wf hidx hhc hact
  refine ⟨r', hok, ?_, hsl', hcnt', hdm', hhold', hasm', fun ss bs bs' hss hbs hbs' =>
    (hrel ss bs bs' hss hbs hbs').2.2⟩
  obtain ⟨ss, bs, hss, hbs, hm⟩ := hinv.wf.memSlices
  refine
    { wf := hwf'
      pairwise := hinv.pairwise
      matchSlices := fun ss1 bs1 hss1 hbs1 => ?_ }
  rw [hsl', hss, Result.ok.injEq] at hss1; subst hss1
  obtain ⟨hlen, hfr, _⟩ := hrel ss bs bs1 hss hbs hbs1
  obtain ⟨hearl, hact_qr, hqr_act⟩ := hinv.matchSlices ss bs hss hbs
  have hsa : ∀ i (hi : i < r.count.val) (hil : i < ss.val.length),
      SlotAgree bs.val bs1.val r.data_max.val (ss.val[i]'hil) := fun i hi hil =>
    (hm.slots i hi).1.slotAgree fun p _ k _ => hfr _ (by unfold pageBase; omega)
  refine ⟨by rw [hearl', hcnt']; exact hearl, fun i hi hil hacti => ?_, fun k q hmem => ?_⟩
  · rw [hcnt'] at hi
    obtain ⟨q, hmem, hmq⟩ := hact_qr i hi hil hacti
    exact ⟨q, hmem, by rw [hdm']; exact hmq.of_agree (hsa i hi hil)⟩
  · obtain ⟨i, hi, hil, hacti, hmq⟩ := hqr_act k q hmem
    exact ⟨i, by rw [hcnt']; exact hi, hil, hacti, by rw [hdm']; exact hmq.of_agree (hsa i hi hil)⟩

theorem assemble_release_eq {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (idx : Usize)
    (hlt : r.holding.val < r.count.val) (hne : r.holding ≠ idx)
    (hrel : reasm.Reassembly.release mem r = ok r1) (h1 : r1.holding = r1.count) :
    reasm.Reassembly.assemble mem r idx = reasm.Reassembly.assemble mem r1 idx := by
  have hc : ((r.holding < r.count) && (r.holding != idx)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
    exact ⟨hlt, hne⟩
  have hc1 : ((r1.holding < r1.count) && (r1.holding != idx)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    left; rw [h1]; exact lt_irrefl _
  unfold reasm.Reassembly.assemble
  simp only [hc, hc1, ↓reduceIte, hrel, bind_ok, Bool.false_eq_true]

/-- `assemble` under `ReasmHeldInv` of another slot: the datagram handed up is let go,
then as `reasm_assemble_spec`. -/
theorem reasm_assemble_held_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)) (idx : Usize)
    (heldAt : Usize) (heldKey : FictionetSpec.Ip.Host.Key)
    (hheld : ReasmHeldInv mem cfg r qr heldAt heldKey) (hidx : idx.val < r.count.val)
    (hact : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase.isActive = true) :
    ∃ r1 r', reasm.Reassembly.release mem r = ok r1 ∧
      reasm.Reassembly.assemble mem r idx = ok r' ∧
      ReasmInv mem cfg r1 qr ∧ ReasmInv mem cfg r' qr ∧ r'.slots = r1.slots ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r'.count ∧
      r'.assembled = idx ∧
      ∀ ss bs bs',
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss →
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r1.memory = ok bs →
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs' →
        ∀ (h : idx.val < ss.val.length),
          areaBytes bs'.val (ss.val[idx.val]'h).head.val (unitLen (ss.val[idx.val]'h)) =
            headBytes (ss.val[idx.val]'h) ++
              slotData bs.val r.data_max.val (ss.val[idx.val]'h) (unitLen (ss.val[idx.val]'h)) := by
  obtain ⟨r1, hrel, hinv1, hcnt1, hdm1, hhold1, hsl1, _⟩ :=
    reasm_release_spec mem cfg r qr heldAt heldKey hheld
  have hne : r.holding ≠ idx := by
    intro e
    obtain ⟨ss, bs, hss, hbs, hm⟩ := hheld.wf.memSlices
    have hil := Nat.lt_of_lt_of_le hidx hm.countLe
    have hh := (hm.heldIff idx.val hidx (by omega)).mpr (by rw [e])
    have ha := hact ss hss hil
    rw [hh] at ha; cases ha
  have hact1 : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase.isActive = true := by
    intro ss1 h1 h
    obtain ⟨ss, bs, hss, hbs, hm⟩ := hheld.wf.memSlices
    have hil := Nat.lt_of_lt_of_le hidx hm.countLe
    have hhl := Nat.lt_of_lt_of_le hheld.heldLt hm.countLe
    have hv := hsl1 ss ss1 hss h1 hhl
    have hne' : heldAt.val ≠ idx.val := by
      intro e; apply hne; rw [hheld.holdingEq]; exact UScalar.eq_of_val_eq e
    simp only [hv, List.getElem_set_ne hne']
    exact hact ss hss hil
  obtain ⟨r', hok, hinv', hsl', hcnt', hdm', hhold', hasm', hrel'⟩ :=
    reasm_assemble_spec mem cfg r1 qr idx hinv1 (by rw [hcnt1]; exact hidx) hhold1 hact1
  refine ⟨r1, r', hrel, ?_, hinv1, hinv', hsl', by rw [hcnt', hcnt1], by rw [hdm', hdm1],
    by rw [hhold', hcnt', hhold1], hasm', fun ss bs bs' h1 hb hb' h => by
      rw [← hdm1]; exact hrel' ss bs bs' h1 hb hb' h⟩
  rw [assemble_release_eq mem r r1 idx (by rw [hheld.holdingEq]; exact hheld.heldLt) hne hrel hhold1]
  exact hok

end IpLayerReassemble
