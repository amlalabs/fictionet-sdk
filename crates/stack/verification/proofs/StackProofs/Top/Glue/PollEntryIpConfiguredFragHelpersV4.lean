import StackProofs.Top.Glue.PollEntryIpConfiguredInv
import IpLayer.Lemmas.V4.Arrive.V4Fragment

/-! The reassembly table after one gathering slot changed (`reasm_inv_update_at`). -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section V4FragHelpers

variable {im : IpMemory}

abbrev IpReasmF4 (im : IpMemory) :=
  reasm.Reassembly im.M (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) im.Reassembly im.Messages im.MessageBytes
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

/-- Build `ReasmInv mem cfg` when only slot `atIdx` changed (same phase/deadline/key/turn)
and memory outside slot `atIdx` is unchanged. -/
theorem reasm_inv_update_at
    (cfg : HostConfig) (atIdx : Usize) (r0 r_cur : IpReasmF4 im)
    (qr0 : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (key : reasm.Key) (k : FictionetSpec.Ip.Host.Key) (q_base r_new : FictionetSpec.Ip.Host.Reassembly)
    (ss0 ssc : Slice reasm.Slot) (bs0 bsc : Slice U8)
    (hat_lt0 : atIdx.val < r0.count.val)
    (hrinv0 : ReasmInv (StackEffect.Tx.ipMem im) cfg r0 qr0)
    (hss0 : (StackEffect.Tx.ipMem im).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r0.slots = ok ss0)
    (hbs0 : (StackEffect.Tx.ipMem im).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r0.memory = ok bs0)
    (hvl0 : atIdx.val < ss0.val.length)
    (hgath0 : (ss0.val[atIdx.val]'hvl0).phase = .Gathering)
    (hkey0 : (ss0.val[atIdx.val]'hvl0).key = key)
    (hkey_eq : keyOf key = k)
    (hmem0' : (k, q_base) ∈ qr0)
    (hpw1 : (qr0.map fun e => if e.1 = k then (k, r_new) else e).Pairwise (fun a b => a.1 ≠ b.1))
    (hwf_c : ReasmWf (StackEffect.Tx.ipMem im) r_cur)
    (hcnt_c : r_cur.count = r0.count) (hdm_c : r_cur.data_max = r0.data_max)
    (hearl_c : r_cur.earliest = r0.earliest)
    (hssc : (StackEffect.Tx.ipMem im).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssc)
    (hbsc : (StackEffect.Tx.ipMem im).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_cur.memory = ok bsc)
    (hsscl : ssc.length = ss0.length) (hbscl : bsc.length = bs0.length)
    (hother_s : ∀ i (hi : i < ssc.val.length), i ≠ atIdx.val →
      ssc.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hsscl; omega))
    (hat_c : ∀ (h : atIdx.val < ssc.val.length),
      (ssc.val[atIdx.val]'h).phase = .Gathering ∧
      (ssc.val[atIdx.val]'h).deadline = (ss0.val[atIdx.val]'hvl0).deadline ∧
      (ssc.val[atIdx.val]'h).key = key ∧
      (ssc.val[atIdx.val]'h).turn = (ss0.val[atIdx.val]'hvl0).turn ∧
      SlotMatches cfg r0.data_max.val bsc atIdx.val (ssc.val[atIdx.val]'h) k r_new)
    (hother_b : ∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
      pos < slotBase r0.data_max.val (j + 1) → bsc.val[pos]? = bs0.val[pos]?) :
    ReasmInv (StackEffect.Tx.ipMem im) cfg r_cur (qr0.map fun e => if e.1 = k then (k, r_new) else e) := by
  let mem := StackEffect.Tx.ipMem im
  obtain ⟨ss0', bs0', hsl0⟩ := hrinv0.wf.memSlices
  have hs0' := hsl0.slots_ref; rw [hss0, Result.ok.injEq] at hs0'; subst ss0'
  have hb0' := hsl0.memory_ref; rw [hbs0, Result.ok.injEq] at hb0'; subst bs0'
  obtain ⟨hearl0, hact_qr0, hqr_act0⟩ := hrinv0.matchSlices ss0 bs0 hss0 hbs0
  have hvl_c : atIdx.val < ssc.val.length := by simp only [Slice.length] at hsscl; omega
  have hcnt0_le := hsl0.count_le
  refine ⟨hwf_c, hpw1, fun ss1 bs1 hss1 hbs1 => ?_, fun ss1 hss1 => ?_⟩
  · rw [hssc, Result.ok.injEq] at hss1; subst hss1
    rw [hbsc, Result.ok.injEq] at hbs1; subst hbs1
    have hearl_eq : r_cur.earliest.val = minWake (ssc.val.take r_cur.count.val) := by
      rw [hearl_c, hcnt_c, hearl0]
      have htake_eq : ssc.val.take r0.count.val =
          (ss0.val.take r0.count.val).set atIdx.val (ssc.val[atIdx.val]'hvl_c) := by
        refine List.ext_getElem (by
          simp only [List.length_take, List.length_set]
          have hl : ssc.val.length = ss0.val.length := by simpa [Slice.length] using hsscl
          rw [hl]) fun i hi1 hi2 => ?_
        have hi_lt : i < r0.count.val := by rw [List.length_take] at hi1; omega
        have hi_ssc : i < ssc.val.length := by simp only [Slice.length] at hsscl hcnt0_le; omega
        simp only [List.getElem_take, List.getElem_set]
        by_cases heq : atIdx.val = i
        · subst heq; simp only [↓reduceIte]
        · simp only [heq, ↓reduceIte]; exact hother_s i hi_ssc (Ne.symm heq)
      have hlt_take : atIdx.val < (ss0.val.take r0.count.val).length := by
        rw [List.length_take]; simp only [Slice.length] at hcnt0_le; omega
      obtain ⟨hp, hd, _, _, _⟩ := hat_c hvl_c
      rw [htake_eq]
      exact (minWake_set_same_wake (ss0.val.take r0.count.val) atIdx.val (ssc.val[atIdx.val]'hvl_c) hlt_take
        (by simp only [List.getElem_take, slotWakeOpt, hp, hgath0, hd])).symm
    refine ⟨hearl_eq, ?_, ?_⟩
    · intro i hi hilen hact
      rw [hcnt_c] at hi
      by_cases heq : i = atIdx.val
      · subst heq
        obtain ⟨_, _, hk_c, _, hmt_c⟩ := hat_c hilen
        refine ⟨r_new, ?_, ?_⟩
        · rw [hk_c, hkey_eq]
          exact List.mem_map.mpr ⟨(k, q_base), hmem0', by simp⟩
        · rw [hdm_c, hk_c, hkey_eq]; exact hmt_c
      · have hi0 : i < ss0.val.length := by simp only [Slice.length] at hsscl; omega
        have hs_eq := hother_s i hilen heq
        rw [hs_eq] at hact ⊢
        obtain ⟨q0, hm0, hmt0⟩ := hact_qr0 i hi hi0 hact
        have hkne : keyOf (ss0.val[i]'hi0).key ≠ k := fun heqk =>
          hsl0.keys_distinct i atIdx.val hi hat_lt0 heq hact (by rw [hgath0]; rfl)
            (keyOf_inj hmt0.keyCanon (by
              have h0 := (hact_qr0 atIdx.val hat_lt0 hvl0 (by rw [hgath0]; rfl)).choose_spec.2
              exact h0.keyCanon) (heqk.trans (by rw [hkey0, hkey_eq])))
        refine ⟨q0, List.mem_map.mpr ⟨(keyOf (ss0.val[i]'hi0).key, q0), hm0, ?_⟩, ?_⟩
        · dsimp only; split_ifs with h1; exact absurd h1 hkne; rfl
        · rw [hdm_c]
          have hblen_i : slotBase r0.data_max.val (i + 1) ≤ bs0.val.length := by
            have := hsl0.memory_fit; simp only [Slice.length] at this; exact Nat.le_trans (Nat.mul_le_mul_right _ hi)
                (Nat.le_of_add_right_le this)
          exact slotMatches_of_mem_eq hrinv0.wf.dataMaxAligned hblen_i hbscl (hother_b i heq) hmt0
    · intro k0 q0 hm0
      obtain ⟨⟨k', q'⟩, hmem_qr0, hmap⟩ := List.mem_map.mp hm0
      dsimp only at hmap
      split_ifs at hmap with hkeq
      · cases hmap
        obtain ⟨hp_c, _, _, _, hmt_c⟩ := hat_c hvl_c
        exact ⟨atIdx.val, by rw [hcnt_c]; exact hat_lt0, hvl_c, by rw [hp_c]; rfl, by rw [hdm_c]; exact hmt_c⟩
      · cases hmap
        obtain ⟨i, hi, hi0, hact, hmt0⟩ := hqr_act0 k0 q0 hmem_qr0
        have hne : i ≠ atIdx.val := fun heq => by
          subst heq; exact hkeq (hmt0.keyEq.trans (by rw [hkey0, hkey_eq]))
        have hic : i < ssc.val.length := by simp only [Slice.length] at hsscl; omega
        refine ⟨i, by rw [hcnt_c]; exact hi, hic, by rw [hother_s i hic hne]; exact hact, ?_⟩
        rw [hdm_c, hother_s i hic hne]
        have hblen_i : slotBase r0.data_max.val (i + 1) ≤ bs0.val.length := by
          have := hsl0.memory_fit; simp only [Slice.length] at this; exact Nat.le_trans (Nat.mul_le_mul_right _ hi)
              (Nat.le_of_add_right_le this)
        exact slotMatches_of_mem_eq hrinv0.wf.dataMaxAligned hblen_i hbscl (hother_b i hne) hmt0
  · rw [hssc, Result.ok.injEq] at hss1; subst hss1
    rw [hcnt_c]
    obtain ⟨_, _, hk_c, ht_c, _⟩ := hat_c hvl_c
    exact ((hrinv0.turnOrder ss0 hss0).of_map_same_key k r_new).of_same
      (by simp only [Slice.length] at hcnt0_le; omega) fun i hi hl hl' hact => by
        by_cases heq : i = atIdx.val
        · subst heq; exact ⟨by rw [hgath0]; rfl, hk_c.trans hkey0.symm, ht_c⟩
        · rw [hother_s i hl' heq] at hact ⊢; exact ⟨hact, rfl, rfl⟩

end V4FragHelpers


end StackGlue.Poll
