import IpLayer.Inv.Reasm.FrameTactic
import IpLayer.Inv.IpInv.FrameTactic
import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.Reassemble.AllMarkedLoop
import IpLayer.Lemmas.Reassemble.AnyMarkedLoop
import IpLayer.Lemmas.Reassemble.ReasmFreeWfExc

/-! The reassembly and IP invariants after gathering or dropping an IPv6 fragment. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

section

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cfg : HostConfig} {key : reasm.Key} {k : Key}
  {i : Usize} {r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {before rest : List (Key × Reassembly)}
  {slots0 : Slice reasm.Slot} {octets0 : Slice U8}

/-- The slot `i` of the table `r0` gathers the fragments of the datagram `k`, and `rest` are the other reassemblies. -/
structure Gathering6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig) (key : reasm.Key) (k : Key)
    (i : Usize) (r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (before rest : List (Key × Reassembly))
    (slots0 : Slice reasm.Slot) (octets0 : Slice U8) : Prop where
  canonical : KeyCanonical key
  key_eq : keyOf key = k
  inv : ReasmInv mem cfg r0 before
  slices : ReasmSlices mem r0 slots0 octets0
  inside : i.val < r0.count.val
  gathers : ∀ h : i.val < slots0.val.length, (slots0.val[i.val]'h).phase = .Gathering ∧ (slots0.val[i.val]'h).key = key
  others : ∀ k' e, k' ≠ k → ((k', e) ∈ before ↔ (k', e) ∈ rest)
  apart : ∀ e ∈ rest, e.1 ≠ k
  distinct : rest.Pairwise fun a b => a.1 ≠ b.1

/-- Freeing its slot leaves the others, whatever was written in it. -/
theorem Gathering6.freed (gathers : Gathering6 mem cfg key k i r0 before rest slots0 octets0)
    (hhold_ne0 : r0.holding.val ≠ i.val) (r_x : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hwfx : ReasmWfExc mem r_x i.val) (hcntx : r_x.count = r0.count) (hdmx : r_x.data_max = r0.data_max)
    (hholdx : r_x.holding = r0.holding)
    (hbsrel : ∀ bsx, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_x.memory = ok bsx →
      bsx.length = octets0.length ∧ ∀ j, j ≠ i.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
        pos < slotBase r0.data_max.val (j + 1) → bsx.val[pos]? = octets0.val[pos]?)
    (hssx_eq : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_x.slots = ok ssx →
      ∃ hssx_len : ssx.length = slots0.length, ∀ j (hi : j < ssx.val.length), j ≠ i.val →
        ssx.val[j]'hi = slots0.val[j]'(Nat.lt_of_lt_of_eq hi hssx_len)) :
    ∃ r, reasm.Reassembly.free mem r_x i = ok r ∧ ReasmInv mem cfg r rest ∧ r.count = r0.count ∧
      r.data_max = r0.data_max ∧ r.holding = r0.holding := by
  obtain ⟨hcanon, hkey_eq, hrinv0, hsl0, hat_lt0, gathering, hmem_rest_iff, hkr, hpw_rest⟩ := gathers
  have hcnt0_le := hsl0.count_le
  have hvl0 : i.val < slots0.val.length := by simp only [Slice.length] at hcnt0_le; omega
  obtain ⟨hgath0, hkey0⟩ := gathering hvl0
  have hblen0 := hsl0.memory_fit
  obtain ⟨-, hact_qr0, hqr_act0⟩ := hrinv0.matchSlices slots0 octets0 hsl0.slots_ref hsl0.memory_ref
  have huniq0 := hsl0.keys_distinct
  obtain ⟨ssx, bsx, hslx⟩ := hwfx.memSlices
  have hssx := hslx.slots_ref
  have hbsx := hslx.memory_ref
  have hcntx_le := hslx.count_le
  have hblenx := hslx.memory_fit
  have hswfsx := hslx.slot_wf
  have hheldx := hslx.held_iff
  have huniqx := hslx.keys_distinct
  obtain ⟨hbsx_len, hbsx_ot⟩ := hbsrel bsx hbsx
  obtain ⟨hssx_len, hssx_ne⟩ := hssx_eq ssx hssx
  have hslices : ∃ (ss1 : Slice reasm.Slot) (bs1 : Slice U8),
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_x.slots = ok ss1 ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_x.memory = ok bs1 ∧
      ∃ (hcnt1 : r_x.count.val ≤ ss1.length),
        r_x.count.val * slotBytesNat r_x.data_max.val ≤ bs1.length ∧
        (∀ (j : Nat) (hi : j < r_x.count.val),
          SlotWfExc i.val r_x.data_max.val bs1 j
            (ss1.val[j]'(by simp only [Slice.length] at hcnt1; omega))) ∧
        (∀ (j : Nat) (hi : j < r_x.count.val), j ≠ i.val →
          ((ss1.val[j]'(by simp only [Slice.length] at hcnt1; omega)).phase = .Held ↔ j = r_x.holding.val)) ∧
        (∀ (j j2 : Nat) (hi : j < r_x.count.val) (hj : j2 < r_x.count.val),
          j ≠ j2 →
          (ss1.val[j]'(by simp only [Slice.length] at hcnt1; omega)).phase.isActive = true →
          (ss1.val[j2]'(by simp only [Slice.length] at hcnt1; omega)).phase.isActive = true →
          (ss1.val[j]'(by simp only [Slice.length] at hcnt1; omega)).key ≠
            (ss1.val[j2]'(by simp only [Slice.length] at hcnt1; omega)).key) ∧
        (∀ (j : Nat), j < r_x.count.val → ∀ (hilen : j < ss1.val.length), j ≠ i.val →
          (ss1.val[j]'hilen).phase.isActive = true →
            ∃ q0, (keyOf (ss1.val[j]'hilen).key, q0) ∈ rest ∧
              SlotMatches cfg r_x.data_max.val bs1 j (ss1.val[j]'hilen)
                (keyOf (ss1.val[j]'hilen).key) q0) ∧
        (∀ k0 q0, (k0, q0) ∈ rest →
          ∃ (j : Nat), j < r_x.count.val ∧ ∃ (hilen : j < ss1.val.length), j ≠ i.val ∧
            (ss1.val[j]'hilen).phase.isActive = true ∧
            SlotMatches cfg r_x.data_max.val bs1 j (ss1.val[j]'hilen) k0 q0) := by
    refine ⟨ssx, bsx, hssx, hbsx, hcntx_le, hblenx, hswfsx, fun j hi _ => hheldx j hi, huniqx, ?_, ?_⟩
    · intro j hi hilen hne hact
      have hi0 : j < r0.count.val := by rw [← hcntx]; exact hi
      have hilen0 : j < slots0.val.length := by simp only [Slice.length] at hssx_len; omega
      rw [hssx_ne j hilen hne] at hact ⊢
      obtain ⟨q0, hm0, hmt0⟩ := hact_qr0 j hi0 hilen0 hact
      have hkne : keyOf (slots0.val[j]'hilen0).key ≠ k := by
        intro heq
        have hk_eq := keyOf_inj hmt0.keyCanon hcanon (heq.trans hkey_eq.symm)
        exact huniq0 j i.val hi0 hat_lt0 hne hact (by rw [hgath0]; rfl) (hk_eq.trans hkey0.symm)
      have hblen_i : slotBase r0.data_max.val (j + 1) ≤ octets0.val.length := by
        simp only [Slice.length] at hblen0; exact Nat.le_trans (Nat.mul_le_mul_right _ hi0) hblen0
      exact ⟨q0, (hmem_rest_iff _ _ hkne).mp hm0, by
        rw [hdmx]; exact slotMatches_of_mem_eq hrinv0.wf.dataMaxAligned hblen_i hbsx_len (hbsx_ot j hne) hmt0⟩
    · intro k0 q0 hm0
      have hkne : k0 ≠ k := hkr _ hm0
      obtain ⟨j, hi, hilen0, hact, hmt0⟩ := hqr_act0 k0 q0 ((hmem_rest_iff k0 q0 hkne).mpr hm0)
      have hne : j ≠ i.val := by intro heq; subst heq; exact hkne (hmt0.keyEq.trans (by rw [hkey0, hkey_eq]))
      have hilenx : j < ssx.val.length := by simp only [Slice.length] at hssx_len; omega
      have hblen_i : slotBase r0.data_max.val (j + 1) ≤ octets0.val.length := by
        simp only [Slice.length] at hblen0; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen0
      refine ⟨j, by rw [hcntx]; exact hi, hilenx, hne, by rw [hssx_ne j hilenx hne]; exact hact, ?_⟩
      rw [hssx_ne j hilenx hne, hdmx]
      exact slotMatches_of_mem_eq hrinv0.wf.dataMaxAligned hblen_i hbsx_len (hbsx_ot j hne) hmt0
  obtain ⟨r_f, hfree_post⟩ :=
    reasm_free_other_exc_spec mem cfg r_x rest i hwfx.laws hwfx.dataMaxBound
      hwfx.dataMaxAligned hwfx.holdingBound (by rw [hcntx]; exact hat_lt0) (by rw [hholdx]; exact hhold_ne0)
      hpw_rest hslices
  exact ⟨r_f, hfree_post.ok_eq, hfree_post.inv, hfree_post.count_eq.trans hcntx, hfree_post.data_max_eq.trans hdmx,
    hfree_post.holding_eq.trans hholdx⟩

/-- When the slot is written and stays in use with its deadline, the table holds the entry that the slot now matches. -/
theorem Gathering6.written (gathers : Gathering6 mem cfg key k i r0 before rest slots0 octets0) (r_next : Reassembly)
    (r_cur : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ssc : Slice reasm.Slot) (bsc : Slice U8)
    (hwfc : ReasmWf mem r_cur) (hcntc : r_cur.count = r0.count) (hdmc : r_cur.data_max = r0.data_max)
    (hearlc : r_cur.earliest = r0.earliest)
    (hssc : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssc)
    (hbsc : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_cur.memory = ok bsc)
    (hsscl : ssc.length = slots0.length) (hbscl : bsc.length = octets0.length)
    (hss_ne : ∀ j (hi : j < ssc.val.length), j ≠ i.val →
      ssc.val[j]'hi = slots0.val[j]'(Nat.lt_of_lt_of_eq hi hsscl))
    (hat_p : ∀ (h : i.val < ssc.val.length) (h0 : i.val < slots0.val.length),
      (ssc.val[i.val]'h).phase.isActive = true ∧ (ssc.val[i.val]'h).deadline = (slots0.val[i.val]'h0).deadline ∧
        (ssc.val[i.val]'h).key = key ∧ SlotMatches cfg r0.data_max.val bsc i.val (ssc.val[i.val]'h) k r_next)
    (hbs_ot : ∀ j, j ≠ i.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
      pos < slotBase r0.data_max.val (j + 1) → bsc.val[pos]? = octets0.val[pos]?) :
    ReasmInv mem cfg r_cur (rest ++ [(k, r_next)]) := by
  obtain ⟨hcanon, hkey_eq, hrinv0, hsl0, hat_lt0, gathering, hmem_rest_iff, hkr, hpw_rest⟩ := gathers
  have hcnt0_le := hsl0.count_le
  have hvl0 : i.val < slots0.val.length := by simp only [Slice.length] at hcnt0_le; omega
  obtain ⟨hgath0, hkey0⟩ := gathering hvl0
  have hblen0 := hsl0.memory_fit
  obtain ⟨hearl0, hact_qr0, hqr_act0⟩ := hrinv0.matchSlices slots0 octets0 hsl0.slots_ref hsl0.memory_ref
  have hqr1_pw := pairwise_append_fresh hpw_rest k r_next fun _ member => hkr _ member rfl
  have huniq0 := hsl0.keys_distinct
  have hvlc : i.val < ssc.val.length := by simp only [Slice.length] at hsscl; omega
  obtain ⟨hact_c, hdl_c, hkey_c, hmatch_c⟩ := hat_p hvlc hvl0
  refine hrinv0.frame [.part .memory, .part .slots, .part .holding, .table]
    (by reasm_same [hcntc, hdmc, hearlc]) ?_
  reasm_rest
  case wf => exact hwfc
  case pairwise => exact hqr1_pw
  intro ss' bs' hss' hbs'
  rw [hssc, Result.ok.injEq] at hss'; subst hss'
  rw [hbsc, Result.ok.injEq] at hbs'; subst hbs'
  have htake_eq : ssc.val.take r0.count.val = (slots0.val.take r0.count.val).set i.val (ssc.val[i.val]'hvlc) := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_set]; simp only [Slice.length] at hsscl; omega
    · intro j hi1 hi2
      rw [List.getElem_take]
      by_cases hieq : j = i.val
      · subst hieq; rw [List.getElem_set_self]
      · rw [List.getElem_set_ne (Ne.symm hieq), List.getElem_take, hss_ne j _ hieq]
  have hearl_eq : r_cur.earliest.val = minWake (ssc.val.take r_cur.count.val) := by
    rw [hearlc, hcntc, hearl0, htake_eq]
    symm
    apply minWake_set_same_wake _ i.val (ssc.val[i.val]'hvlc)
      (by rw [List.length_take]; simp only [Slice.length] at hcnt0_le; omega)
    rw [List.getElem_take]; unfold slotWakeOpt
    cases hp : (ssc.val[i.val]'hvlc).phase <;> rw [hp] at hact_c <;> simp [hgath0, hdl_c, reasm.Phase.isActive] at hact_c ⊢
  refine ⟨hearl_eq, ?_, ?_⟩
  · intro j hi hilen hact
    rw [hcntc] at hi
    by_cases hieq : j = i.val
    · subst hieq
      exact ⟨r_next, by rw [hkey_c, hkey_eq]; exact List.mem_append_right _ List.mem_cons_self,
        by rw [hdmc, hkey_c, hkey_eq]; exact hmatch_c⟩
    · have hilen0 : j < slots0.val.length := by simp only [Slice.length] at hsscl; omega
      rw [hss_ne j hilen hieq] at hact ⊢
      obtain ⟨q0, hm0, hmt0⟩ := hact_qr0 j hi hilen0 hact
      have hkne : keyOf (slots0.val[j]'hilen0).key ≠ k := by
        intro heq
        have hk_eq := keyOf_inj hmt0.keyCanon hcanon (heq.trans hkey_eq.symm)
        exact huniq0 j i.val hi hat_lt0 hieq hact (by rw [hgath0]; rfl) (hk_eq.trans hkey0.symm)
      have hblen_i : slotBase r0.data_max.val (j + 1) ≤ octets0.val.length := by
        simp only [Slice.length] at hblen0; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen0
      refine ⟨q0, List.mem_append_left _ ((hmem_rest_iff _ _ hkne).mp hm0), ?_⟩
      rw [hdmc]
      exact slotMatches_of_mem_eq hrinv0.wf.dataMaxAligned hblen_i hbscl (hbs_ot j hieq) hmt0
  · intro k0 q0 hm0
    simp only [List.mem_append, List.mem_singleton] at hm0
    rcases hm0 with hm_r | hpair
    · have hkne : k0 ≠ k := hkr _ hm_r
      obtain ⟨j, hi, hilen0, hact, hmt0⟩ := hqr_act0 k0 q0 ((hmem_rest_iff k0 q0 hkne).mpr hm_r)
      have hine : j ≠ i.val := by intro heq; subst heq; exact hkne (hmt0.keyEq.trans (by rw [hkey0, hkey_eq]))
      have hilenc : j < ssc.val.length := by simp only [Slice.length] at hsscl; omega
      have hblen_i : slotBase r0.data_max.val (j + 1) ≤ octets0.val.length := by
        simp only [Slice.length] at hblen0; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen0
      refine ⟨j, by rw [hcntc]; exact hi, hilenc, by rw [hss_ne j hilenc hine]; exact hact, ?_⟩
      rw [hss_ne j hilenc hine, hdmc]
      exact slotMatches_of_mem_eq hrinv0.wf.dataMaxAligned hblen_i hbscl (hbs_ot j hine) hmt0
    · rw [(Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2]
      exact ⟨i.val, by rw [hcntc]; exact hat_lt0, hvlc, hact_c, by rw [hdmc]; exact hmatch_c⟩

end

end IpLayerV6
