import IpLayer.Lemmas.Sound
import IpLayer.Lemmas.V4.Reasm.FragmentCoverage
import IpLayer.Lemmas.V4.Reasm.PlaceIpv4

/-! Accepted IPv4 placement either writes disjoint octets or uses the saved range. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerReassemble FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

theorem fragment_placement_in
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {r2 r3 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {atIdx startU endU capacity : Usize}
    {data bs0 bs3 : Slice U8} {ss2 ss3 : Slice reasm.Slot}
    {placed : reasm.Placed} {q_base : Reassembly} {g : Fragment}
    {destined : List UInt8 → Bool} {slot : reasm.Slot}
    (hbranch : PlaceIpv4Branch mem r2 atIdx startU endU data bs0 placed r3)
    (hp : placed = .In)
    (hdm : r2.data_max = capacity)
    (hend_eq : endU.val = startU.val + data.length)
    (hg_start : g.start = startU.val) (hg_finish : g.finish = endU.val)
    (hfit0 : g.finish ≤ capacity.val) (halign0 : capacity.val % 8 = 0)
    (hstart8 : startU.val % 8 = 0)
    (hwithin : ∀ n, q_base.last = some n → g.finish ≤ n)
    (hG0 : SlotGathering destined capacity.val bs0 atIdx.val slot q_base)
    (hreach2 : ∀ h : atIdx.val < ss2.val.length, (ss2.val[atIdx.val]'h).reach.val = q_base.reach)
    (hss2 : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r2.slots = ok ss2)
    (hbs2_read : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r2.memory = ok bs0)
    (hss3 : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r3.slots = ok ss3)
    (hbs3 : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r3.memory = ok bs3) :
    ∃ writes : Bool, ¬ g.PartialOverlap q_base.fragments ∧
    (∀ pos, startU.val ≤ pos → pos < endU.val →
      (writes = false ↔ ∃ f ∈ q_base.fragments, f.start ≤ pos ∧ pos < f.finish)) ∧
    ss3.length = ss2.length ∧ bs3.length = bs0.length ∧
    (∀ (h : atIdx.val < ss2.val.length), ∃ newReach : Usize,
      newReach.val = max (ss2.val[atIdx.val]'h).reach.val (startU.val + data.length) ∧
      ss3.val = ss2.val.set atIdx.val { ss2.val[atIdx.val]'h with reach := newReach }) ∧
    (∀ p, slotBase r2.data_max.val atIdx.val ≤ p → p < slotBase r2.data_max.val atIdx.val + 128 →
      bs3.val[p]? = bs0.val[p]?) ∧
    (∀ pos < r2.data_max.val,
      bs3.val[slotBase r2.data_max.val atIdx.val + 128 + pos]? =
        if writes = true ∧ startU.val ≤ pos ∧ pos < startU.val + data.length then data.val[pos - startU.val]?
        else bs0.val[slotBase r2.data_max.val atIdx.val + 128 + pos]?) ∧
    (∀ b < r2.data_max.val / 8,
      bs3.val[slotBlocksOff r2.data_max.val atIdx.val + b]? =
        if startU.val / 8 ≤ b ∧ b < ceilDiv8 (startU.val + data.length) then some 1#u8
        else bs0.val[slotBlocksOff r2.data_max.val atIdx.val + b]?) ∧
    (∀ j, j ≠ atIdx.val → ∀ p, slotBase r2.data_max.val j ≤ p →
      p < slotBase r2.data_max.val (j + 1) → bs3.val[p]? = bs0.val[p]?) := by
  cases hbranch with
  | repeated positive coverage =>
    have marked := coverage.marked.mp rfl
    have covered : ∀ pos, startU.val ≤ pos → pos < endU.val →
        ∃ f ∈ q_base.fragments, f.start ≤ pos ∧ pos < f.finish := by
      intro pos lo hi
      apply marked_fragment_octet hG0 halign0 hfit0 hwithin
      · rw [← hdm]
        exact marked (pos / 8) (by omega) (by unfold ceilDiv8; omega)
      · rwa [hg_finish]
    have hss3_eq : ss3 = ss2 := by rw [hss2, Result.ok.injEq] at hss3; exact hss3.symm
    have hbs3_eq : bs3 = bs0 := by rw [hbs2_read, Result.ok.injEq] at hbs3; exact hbs3.symm
    refine ⟨false, ?_, fun pos lo hi => iff_of_true rfl (covered pos lo hi), congrArg Slice.length hss3_eq, congrArg Slice.length hbs3_eq,
      ?_, fun p _ _ => by rw [hbs3_eq], fun pos _ => by simp [hbs3_eq],
      ?_, fun j _ p _ _ => by rw [hbs3_eq]⟩
    · rintro ⟨_, pos, lo, hi, missing⟩
      exact missing (covered pos (by rwa [hg_start] at lo) (by rwa [hg_finish] at hi))
    · intro h
      have reach : endU.val ≤ (ss2.val[atIdx.val]'h).reach.val := by
        obtain ⟨f, present, _, hi⟩ := covered (endU.val - 1) (by omega) (by omega)
        have bound : f.finish ≤ q_base.reach := IpLayerSound.le_foldr_max _ _ present
        rw [hreach2 h]
        omega
      refine ⟨(ss2.val[atIdx.val]'h).reach, ?_, ?_⟩
      · rw [← hend_eq, max_eq_left reach]
      · rw [hss3_eq, List.set_getElem_self]
    · intro b _
      rw [hbs3_eq]
      split
      · rename_i inside
        exact marked b inside.1 (by rw [hend_eq]; exact inside.2)
      · rfl
  | tried _ post =>
    by_cases hdl0 : data.length = 0
    · obtain ⟨_, hmem_eq, hss_rel⟩ := post.on_empty hdl0
      have hbs3_eq : bs3 = bs0 := by rw [hmem_eq, hbs2_read, Result.ok.injEq] at hbs3; exact hbs3.symm
      obtain ⟨hlen_ss, hss_rel2⟩ := hss_rel ss2 ss3 hss2 hss3
      refine ⟨true, ?_, fun pos lo hi => by omega, hlen_ss, by rw [hbs3_eq], fun h => ?_,
        fun p _ _ => by rw [hbs3_eq], fun pos _ => ?_, fun b _ => ?_, fun j _ p _ _ => by rw [hbs3_eq]⟩
      · rintro ⟨⟨pos, lo, hi, _⟩, _⟩
        rw [hg_start] at lo; rw [hg_finish] at hi; omega
      · obtain ⟨nr, hnr, hset⟩ := hss_rel2 h
        exact ⟨nr, by rw [hdl0, Nat.add_zero]; exact hnr, hset⟩
      · simp only [hbs3_eq, true_and, show ¬ (startU.val ≤ pos ∧ pos < startU.val + data.length) by omega, ↓reduceIte]
      · simp only [hbs3_eq, show ¬ (startU.val / 8 ≤ b ∧ b < ceilDiv8 (startU.val + data.length)) by unfold ceilDiv8; omega, ↓reduceIte]
    · obtain ⟨overlap, _, inside⟩ := post.on_data (by omega) ss2 bs0 ss3 bs3 hss2 hbs2_read hss3 hbs3
      have free : ∀ pos, startU.val ≤ pos → pos < endU.val →
          ¬ ∃ f ∈ q_base.fragments, f.start ≤ pos ∧ pos < f.finish := by
        rintro pos lo hi ⟨f, present, flo, fhi⟩
        have blockFit : pos / 8 < capacity.val / 8 := by omega
        have marked := (hG0.blocks_marked _ blockFit).mpr ⟨f, present, by omega, by omega, by unfold ceilDiv8; omega⟩
        have refused := overlap.mpr ⟨rfl, pos / 8, by omega, by unfold ceilDiv8; omega,
          by simpa only [hdm] using marked⟩
        exact reasm.Placed.noConfusion (hp.symm.trans refused)
      refine ⟨true, ?_, fun pos lo hi => iff_of_false (by simp) (free pos lo hi), ?_⟩
      · rintro ⟨⟨pos, lo, hi, covers⟩, _⟩
        exact free pos (by rwa [hg_start] at lo) (by rwa [hg_finish] at hi) covers
      · simpa only [eq_self, true_and] using inside hp

theorem fragment_placement_overlap
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {r2 r3 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {atIdx startU endU capacity : Usize}
    {data bs0 : Slice U8} {ss2 : Slice reasm.Slot}
    {q_base : Reassembly} {g : Fragment}
    {destined : List UInt8 → Bool} {slot : reasm.Slot}
    (branch : PlaceIpv4Branch mem r2 atIdx startU endU data bs0 .Overlap r3)
    (hdm : r2.data_max = capacity)
    (hend_eq : endU.val = startU.val + data.length)
    (hg_start : g.start = startU.val) (hg_finish : g.finish = endU.val)
    (hfit0 : g.finish ≤ capacity.val) (halign0 : capacity.val % 8 = 0)
    (hstart8 : startU.val % 8 = 0)
    (hwithin : ∀ n, q_base.last = some n → g.finish ≤ n)
    (hG0 : SlotGathering destined capacity.val bs0 atIdx.val slot q_base)
    (hss2 : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r2.slots = ok ss2)
    (hbs2_read : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r2.memory = ok bs0) :
    g.PartialOverlap q_base.fragments ∧ r3 = r2 := by
  cases branch with
  | tried notCovered placement =>
    have positive : 0 < data.length := by
      by_contra hn
      cases (placement.on_empty (by omega)).1
    obtain ⟨slots, bytes, views⟩ := placement.wf.memSlices
    have effect := placement.on_data positive ss2 bs0 slots bytes hss2 hbs2_read
      views.slots_ref views.memory_ref
    have marked := (effect.1.mp rfl).2
    have missing : ∃ b, startU.val / 8 ≤ b ∧ b < ceilDiv8 endU.val ∧
        bs0.val[slotBlocksOff r2.data_max.val atIdx.val + b]? ≠ some 1#u8 := by
      by_contra h
      apply notCovered positive
      intro b hb hbe
      by_contra hu
      exact h ⟨b, hb, hbe, hu⟩
    have overlap : g.PartialOverlap q_base.fragments := by
      apply partial_overlap_of_blocks hG0 halign0 (by rw [hg_start]; exact hstart8) hfit0 hwithin
      · simpa only [hg_start, hg_finish, hend_eq, hdm] using marked
      · simpa only [hg_start, hg_finish, hdm] using missing
    exact ⟨overlap, effect.right.left rfl⟩

end IpLayerV4
