import DhcpEncodeWitness.Greedy

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind

namespace DhcpEncode

open DhcpEncodeWitnessInternal

/-- Main combinatorial witness theorem: if the per-code savings across `(os, fs, ss)` cover
`need` and `(fs, ss)` fit in `(f_cap, s_cap)`, then `pack_overload_complete`'s witness
condition holds! -/
theorem dp_witness_of_areas (options : Slice dhcp.OptionEntry)
    (f_cap s_cap need : Nat)
    (os fs ss : List (UInt8 × Dhcp.Bytes))
    (hf_cap : f_cap ≤ 127) (hs_cap : s_cap ≤ 63)
    (hnodup : (options.val.map (·.code)).Nodup)
    (hos255 : ∀ p ∈ os, p.2.length ≤ 255)
    (hfs255 : ∀ p ∈ fs, p.2.length ≤ 255)
    (hss255 : ∀ p ∈ ss, p.2.length ≤ 255)
    (hfs_sum : (fs.map (fun p => p.2.length + 2)).sum ≤ f_cap)
    (hss_sum : (ss.map (fun p => p.2.length + 2)).sum ≤ s_cap)
    (hmatch : ∀ j (hj : j < options.val.length), (options.val[j]'hj).code ≠ 52#u8 →
      ∃ v, Dhcp.collect (os ++ fs ++ ss) (ofW (options.val[j]'hj).code) = some v ∧
        v.length = (options.val[j]'hj).len.val)
    (hneed : need ≤ natSum (fun j =>
      if h : j < options.val.length then
        if (options.val[j]'h).code ≠ 52#u8 then
          minTlvCost (options.val[j]'h).len.val - codeCost os (ofW (options.val[j]'h).code)
        else 0
      else 0) options.val.length) :
    (∃ ef es f s,
      DpReach options options.val.length f_cap s_cap options.val.length ef es f s ∧
      need ≤ stateTotalGain (f + s) ef es (f_cap - f) (s_cap - s) none) ∨
    (2 ≤ f_cap ∧ 2 ≤ s_cap ∧
     ∃ (k : Nat) (hk : k < options.val.length) (ef es f s : Nat),
      (options.val[k]'hk).code ≠ 52#u8 ∧
      chunkRem (options.val[k]'hk).len.val ≤ f_cap + s_cap - 4 ∧
      DpReach options k f_cap s_cap options.val.length ef es f s ∧
      need ≤ stateTotalGain (f + s) ef es (f_cap - f) (s_cap - s)
        (some (options.val[k]'hk).len.val)) := by
  set n := options.val.length
  -- Per-index functions
  let cOf (j : Nat) : UInt8 := if h : j < n then ofW (options.val[j]'h).code else 0
  let lenOf (j : Nat) : Nat := if h : j < n then (options.val[j]'h).len.val else 0
  let isNon52 (j : Nat) : Prop := ∃ h : j < n, (options.val[j]'h).code ≠ 52#u8
  let savOf (j : Nat) : Nat :=
    if h : j < n then
      if (options.val[j]'h).code ≠ 52#u8 then
        minTlvCost (options.val[j]'h).len.val - codeCost os (ofW (options.val[j]'h).code)
      else 0
    else 0
  let ufOf (j : Nat) : Nat := if h : j < n then if (options.val[j]'h).code ≠ 52#u8 then codeCost fs (ofW (options.val[j]'h).code) else 0 else 0
  let usOf (j : Nat) : Nat := if h : j < n then if (options.val[j]'h).code ≠ 52#u8 then codeCost ss (ofW (options.val[j]'h).code) else 0 else 0
  -- Sum of ufOf ≤ f_cap, sum of usOf ≤ s_cap
  have hcodes_nd : ((List.range n).map (fun j => if h : j < n then ofW (options.val[j]'h).code else 0)).Nodup := by
    have hmap : (List.range n).map (fun j => if h : j < n then ofW (options.val[j]'h).code else 0) =
        (options.val.map (·.code)).map ofW := by
      apply List.ext_getElem
      · simp [n]
      · intro j hj1 hj2
        simp only [List.length_map, List.length_range] at hj1
        simp [hj1]
    rw [hmap]
    exact hnodup.map (fun _ _ h => (ofW_eq _ _).mp h)
  have huf_sum : natSum ufOf n ≤ f_cap := by
    have hle1 : natSum ufOf n ≤ ((List.range n).map (fun j => codeCost fs (if h : j < n then ofW (options.val[j]'h).code else 0))).sum := by
      apply natSum_le
      intro j hj
      dsimp only [ufOf]
      simp only [hj, ↓reduceDIte]
      split <;> omega
    have hle2 := sum_codeCost_le_total _ hcodes_nd fs
    rw [List.map_map] at hle2
    exact le_trans hle1 (le_trans hle2 hfs_sum)
  have hus_sum : natSum usOf n ≤ s_cap := by
    have hle1 : natSum usOf n ≤ ((List.range n).map (fun j => codeCost ss (if h : j < n then ofW (options.val[j]'h).code else 0))).sum := by
      apply natSum_le
      intro j hj
      dsimp only [usOf]
      simp only [hj, ↓reduceDIte]
      split <;> omega
    have hle2 := sum_codeCost_le_total _ hcodes_nd ss
    rw [List.map_map] at hle2
    exact le_trans hle1 (le_trans hle2 hss_sum)
  -- Helper: single index upper bound from natSum
  have hnat_mem_le : ∀ (f : Nat → Nat) (j : Nat), j < n → f j ≤ natSum f n := by
    intro f j hj
    have : f j ∈ (List.range n).map f := List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    exact List.le_sum_of_mem this
  -- Per-index item_saving_bounds for every non-52 index j < n
  have hitem : ∀ j (hj : j < n), (options.val[j]'hj).code ≠ 52#u8 →
      let c := ofW (options.val[j]'hj).code
      let L := (options.val[j]'hj).len.val
      let no := codeCount os c; let lo := codeLen os c; let uo := codeCost os c
      let nf := codeCount fs c; let lf := codeLen fs c; let uf := codeCost fs c
      let ns := codeCount ss c; let ls := codeLen ss c; let us := codeCost ss c
      savOf j ≤ lf + ls + 2 ∧
      (L = 0 → no > 0 → savOf j = 0) ∧
      (L = 0 → no = 0 → savOf j = 2 ∧ 1 ≤ nf + ns) ∧
      (L > 0 → lf + ls < chunkRem L → savOf j ≤ lf + ls) ∧
      (L ≤ 255 → savOf j ≤ chunkRem L + 2) ∧
      (L > 0 → chunkRem L ≤ lf + ls → 1 ≤ nf + ns) ∧
      (nf = 0 → lf = 0 ∧ uf = 0) ∧
      (nf > 0 → lf + 2 ≤ uf) ∧
      (ns = 0 → ls = 0 ∧ us = 0) ∧
      (ns > 0 → ls + 2 ≤ us) := by
    intro j hj h52
    obtain ⟨v, hv, hvlen⟩ := hmatch j hj h52
    have ⟨hcnt, hlen⟩ := collect_some_stats (os ++ fs ++ ss) (ofW (options.val[j]'hj).code) v hv
    rw [codeCount_append, codeCount_append] at hcnt
    rw [codeLen_append, codeLen_append, hvlen] at hlen
    have huf_j : codeCost fs (ofW (options.val[j]'hj).code) ≤ 127 := by
      have h1 := le_trans (hnat_mem_le ufOf j hj) huf_sum
      simp only [ufOf, hj, ↓reduceDIte, h52, ne_eq, not_false_eq_true, ↓reduceIte] at h1; omega
    have hus_j : codeCost ss (ofW (options.val[j]'hj).code) ≤ 63 := by
      have h1 := le_trans (hnat_mem_le usOf j hj) hus_sum
      simp only [usOf, hj, ↓reduceDIte, h52, ne_eq, not_false_eq_true, ↓reduceIte] at h1; omega
    have huf_eq := codeCost_eq fs (ofW (options.val[j]'hj).code)
    have hus_eq := codeCost_eq ss (ofW (options.val[j]'hj).code)
    have hsmall : codeLen fs (ofW (options.val[j]'hj).code) + codeLen ss (ofW (options.val[j]'hj).code) ≤ 186 := by
      have hfm := codeLen_le_mul fs (ofW (options.val[j]'hj).code) hfs255
      have hsm := codeLen_le_mul ss (ofW (options.val[j]'hj).code) hss255
      omega
    have hb := item_saving_bounds hlen hcnt
      (codeLen_le_mul os _ hos255) (codeLen_le_mul fs _ hfs255) (codeLen_le_mul ss _ hss255)
      (codeCost_eq os _) huf_eq hus_eq hsmall
    simpa only [savOf, hj, ↓reduceDIte, h52, ne_eq, not_false_eq_true, ↓reduceIte] using hb
  -- Helper characterization of isBonus
  have hisBonus_iff : ∀ j (hj : j < n),
      isBonus options os fs ss j = true ↔
        (options.val[j]'hj).code ≠ 52#u8 ∧
        (((options.val[j]'hj).len.val = 0 ∧ codeCount os (ofW (options.val[j]'hj).code) = 0) ∨
         ((options.val[j]'hj).len.val > 0 ∧ chunkRem (options.val[j]'hj).len.val ≤
            codeLen fs (ofW (options.val[j]'hj).code) + codeLen ss (ofW (options.val[j]'hj).code))) := by
    intro j hj
    unfold isBonus
    have hj' : j < options.val.length := hj
    simp only [hj', ↓reduceDIte, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq]
  -- Basic per-item slack bounds
  have hsav_le_tot : ∀ j < n, savOf j ≤ ufOf j + usOf j := by
    intro j hj
    by_cases h52 : (options.val[j]'hj).code = 52#u8
    · simp [savOf, ufOf, usOf, hj, h52]
    · have hb := hitem j hj h52
      simp only [ufOf, usOf, hj, ↓reduceDIte, h52, ne_eq, not_false_eq_true, ↓reduceIte]
      by_cases hnf : codeCount fs (ofW (options.val[j]'hj).code) = 0 <;>
      by_cases hns : codeCount ss (ofW (options.val[j]'hj).code) = 0
      · have hlf0 := hb.2.2.2.2.2.2.1 hnf
        have hls0 := hb.2.2.2.2.2.2.2.2.1 hns
        by_cases hL0 : (options.val[j]'hj).len.val = 0
        · by_cases hno : codeCount os (ofW (options.val[j]'hj).code) = 0
          · have := hb.2.2.1 hL0 hno; omega
          · have := hb.2.1 hL0 (by omega); omega
        · have hcr := chunkRem_pos (by omega : 0 < (options.val[j]'hj).len.val)
          have := hb.2.2.2.1 (by omega) (by omega); omega
      · have hlf0 := hb.2.2.2.2.2.2.1 hnf
        have hls2 := hb.2.2.2.2.2.2.2.2.2 (by omega)
        omega
      · have hlf2 := hb.2.2.2.2.2.2.2.1 (by omega)
        have hls0 := hb.2.2.2.2.2.2.2.2.1 hns
        omega
      · have hlf2 := hb.2.2.2.2.2.2.2.1 (by omega)
        have hls2 := hb.2.2.2.2.2.2.2.2.2 (by omega)
        omega
  -- Initial assignment fits in f_cap and s_cap!
  set a0 := initAssign options os fs ss
  set ks := initSplit options os fs ss
  have hf0_le : assignSum options a0 1 n ≤ f_cap := by
    rw [assignSum_eq_natSum _ _ _ _ (le_refl _)]
    refine le_trans (natSum_le _ ufOf n ?_) huf_sum
    intro j hj
    have hj' : j < options.val.length := hj
    simp only [hj', ↓reduceDIte]
    by_cases ha1 : a0 j = 1
    · simp only [ha1, ↓reduceIte]
      simp only [a0, initAssign, hj', ↓reduceDIte] at ha1
      by_cases hbon : isBonus options os fs ss j = true
      · simp only [hbon, ↓reduceIte] at ha1
        have ⟨h52, hcond⟩ := (hisBonus_iff j hj).mp hbon
        have hb := hitem j hj h52
        simp only [ufOf, hj, ↓reduceDIte, h52, ne_eq, not_false_eq_true, ↓reduceIte]
        by_cases hc : codeCount fs (ofW (options.val[j]'hj).code) > 0 ∧ codeCount ss (ofW (options.val[j]'hj).code) = 0
        · have hls0 := (hb.2.2.2.2.2.2.2.2.1 hc.2).1
          have hlf2 := hb.2.2.2.2.2.2.2.1 hc.1
          rcases hcond with ⟨hL0, _⟩ | ⟨_, hge⟩
          · rw [hL0]; simp [chunkRem]; omega
          · omega
        · simp only [hc, ↓reduceIte] at ha1
          split at ha1 <;> omega
      · simp [hbon] at ha1
    · simp only [ha1, ↓reduceIte]; exact Nat.zero_le _
  have hs0_le : assignSum options a0 2 n ≤ s_cap := by
    rw [assignSum_eq_natSum _ _ _ _ (le_refl _)]
    refine le_trans (natSum_le _ usOf n ?_) hus_sum
    intro j hj
    have hj' : j < options.val.length := hj
    simp only [hj', ↓reduceDIte]
    by_cases ha2 : a0 j = 2
    · simp only [ha2, ↓reduceIte]
      simp only [a0, initAssign, hj', ↓reduceDIte] at ha2
      by_cases hbon : isBonus options os fs ss j = true
      · simp only [hbon, ↓reduceIte] at ha2
        have ⟨h52, hcond⟩ := (hisBonus_iff j hj).mp hbon
        have hb := hitem j hj h52
        simp only [usOf, hj, ↓reduceDIte, h52, ne_eq, not_false_eq_true, ↓reduceIte]
        by_cases hc1 : codeCount fs (ofW (options.val[j]'hj).code) > 0 ∧ codeCount ss (ofW (options.val[j]'hj).code) = 0
        · simp [hc1] at ha2
        · simp only [hc1, ↓reduceIte] at ha2
          by_cases hc2 : codeCount fs (ofW (options.val[j]'hj).code) = 0 ∧ codeCount ss (ofW (options.val[j]'hj).code) > 0
          · have hlf0 := (hb.2.2.2.2.2.2.1 hc2.1).1
            have hls2 := hb.2.2.2.2.2.2.2.2.2 hc2.2
            rcases hcond with ⟨hL0, _⟩ | ⟨_, hge⟩
            · rw [hL0]; simp [chunkRem]; omega
            · omega
          · simp [hc2] at ha2
      · simp [hbon] at ha2
    · simp only [ha2, ↓reduceIte]; exact Nat.zero_le _
  have hks_nd : ks.Nodup := List.Nodup.filter _ List.nodup_range
  have hks_mem_iff : ∀ k, k ∈ ks ↔ ∃ (hk : k < n),
      isBonus options os fs ss k = true ∧
      codeCount fs (ofW (options.val[k]'hk).code) > 0 ∧
      codeCount ss (ofW (options.val[k]'hk).code) > 0 := by
    intro k
    simp only [ks, initSplit, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hk, hb⟩
      have hk' : k < options.val.length := hk
      simp only [hk', ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hb
      exact ⟨hk, hb.1.1, hb.1.2, hb.2⟩
    · rintro ⟨hk, h1, h2, h3⟩
      have hk' : k < options.val.length := hk
      refine ⟨hk', ?_⟩
      simp only [hk', ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨h1, h2⟩, h3⟩
  have hks_lt : ∀ k ∈ ks, k < n := fun k hk => ((hks_mem_iff k).mp hk).1
  have hks_z : ∀ k ∈ ks, a0 k = 0 := by
    intro k hk
    obtain ⟨hko, hbon, hfpos, hspos⟩ := (hks_mem_iff k).mp hk
    have hko' : k < options.val.length := hko
    simp only [a0, initAssign, hko', ↓reduceDIte, hbon, ↓reduceIte]
    have h1 : ¬ (codeCount fs (ofW (options.val[k]'hko).code) > 0 ∧ codeCount ss (ofW (options.val[k]'hko).code) = 0) := by omega
    have h2 : ¬ (codeCount fs (ofW (options.val[k]'hko).code) = 0 ∧ codeCount ss (ofW (options.val[k]'hko).code) > 0) := by omega
    simp [h1, h2]
  have ha0_val : ∀ j < n, a0 j = 0 ∨ a0 j = 1 ∨ a0 j = 2 := by
    intro j hj
    have hj' : j < options.val.length := hj
    simp only [a0, initAssign, hj', ↓reduceDIte]
    by_cases hbon : isBonus options os fs ss j = true
    · simp only [hbon, ↓reduceIte]
      by_cases hc1 : codeCount fs (ofW (options.val[j]'hj).code) > 0 ∧ codeCount ss (ofW (options.val[j]'hj).code) = 0
      · simp [hc1]
      · simp only [hc1, ↓reduceIte]
        by_cases hc2 : codeCount fs (ofW (options.val[j]'hj).code) = 0 ∧ codeCount ss (ofW (options.val[j]'hj).code) > 0
        · simp [hc2]
        · simp [hc2]
    · simp [hbon]
  -- Run greedyMove!
  set res := greedyMove options f_cap s_cap ks a0 (assignSum options a0 1 n) (assignSum options a0 2 n)
  set a' := res.1
  set f' := res.2.1
  set s' := res.2.2.1
  set rem := res.2.2.2
  have hgm := greedyMove_spec options f_cap s_cap ks hks_nd hks_lt a0
    (assignSum options a0 1 n) (assignSum options a0 2 n) rfl rfl hf0_le hs0_le hks_z ha0_val
  change f' = assignSum options a' 1 options.val.length ∧
    s' = assignSum options a' 2 options.val.length ∧
    f' ≤ f_cap ∧ s' ≤ s_cap ∧
    (∀ j < options.val.length, a' j = 0 ∨ a' j = 1 ∨ a' j = 2) ∧
    (∀ j, j ∉ ks → a' j = a0 j) ∧
    (∀ k ∈ rem, k ∈ ks ∧ a' k = 0 ∧
      ∀ (hk : k < options.val.length),
        f_cap - f' < chunkRem (options.val[k]'hk).len.val + 2 ∧
        s_cap - s' < chunkRem (options.val[k]'hk).len.val + 2) ∧
    (∀ k ∈ ks, k ∉ rem → a' k = 1 ∨ a' k = 2) at hgm
  obtain ⟨hf'_eq, hs'_eq, hf'_le, hs'_le, ha'_val, ha'_oth, hrem_spec, hmov_spec⟩ := hgm
  have ha'_52 : ∀ j (hj : j < n), (options.val[j]'hj).code = 52#u8 → a' j = 0 := by
    intro j hj hc52
    have hnk : j ∉ ks := by
      intro hm
      obtain ⟨_, hbon, _, _⟩ := (hks_mem_iff j).mp hm
      exact ((hisBonus_iff j hj).mp hbon).1 hc52
    rw [ha'_oth j hnk]
    have hnb : isBonus options os fs ss j = false := by
      rw [Bool.eq_false_iff]; intro ht; exact ((hisBonus_iff j hj).mp ht).1 hc52
    simp [a0, initAssign, hnb]
  -- Helper: any k ∈ ks gives ≥ 2 slack (savOf k + 2 ≤ ufOf k + usOf k)
  have hsplit_slack : ∀ k ∈ ks, savOf k + 2 ≤ ufOf k + usOf k := by
    intro k hk
    obtain ⟨hko, hbon, hfpos, hspos⟩ := (hks_mem_iff k).mp hk
    have h52 := ((hisBonus_iff k hko).mp hbon).1
    have hb := hitem k hko h52
    simp only [ufOf, usOf, hko, ↓reduceDIte, h52, ne_eq, not_false_eq_true, ↓reduceIte]
    have h1 := hb.2.2.2.2.2.2.2.1 hfpos
    have h2 := hb.2.2.2.2.2.2.2.2.2 hspos
    omega
  -- Helper: any non-bonus j touching file/sname gives ≥ 2 slack
  have hnonbon_slack : ∀ j (hj : j < n), isBonus options os fs ss j = false →
      (options.val[j]'hj).code ≠ 52#u8 →
      (codeLen fs (ofW (options.val[j]'hj).code) > 0 ∨ codeLen ss (ofW (options.val[j]'hj).code) > 0) →
      savOf j + 2 ≤ ufOf j + usOf j := by
    intro j hj hnb h52 htouch
    have hb := hitem j hj h52
    have hnot : ¬ (((options.val[j]'hj).len.val = 0 ∧ codeCount os (ofW (options.val[j]'hj).code) = 0) ∨
        ((options.val[j]'hj).len.val > 0 ∧ chunkRem (options.val[j]'hj).len.val ≤
          codeLen fs (ofW (options.val[j]'hj).code) + codeLen ss (ofW (options.val[j]'hj).code))) := by
      intro h; have := (hisBonus_iff j hj).mpr ⟨h52, h⟩; rw [hnb] at this; cases this
    simp only [ufOf, usOf, hj, ↓reduceDIte, h52, ne_eq, not_false_eq_true, ↓reduceIte]
    have hsav_le : savOf j ≤ codeLen fs (ofW (options.val[j]'hj).code) + codeLen ss (ofW (options.val[j]'hj).code) := by
      by_cases hL0 : (options.val[j]'hj).len.val = 0
      · have hno : codeCount os (ofW (options.val[j]'hj).code) > 0 := by
          by_contra h0; exact hnot (Or.inl ⟨hL0, by omega⟩)
        have := hb.2.1 hL0 hno; omega
      · have hlt : codeLen fs (ofW (options.val[j]'hj).code) + codeLen ss (ofW (options.val[j]'hj).code) <
            chunkRem (options.val[j]'hj).len.val := by
          by_contra hge; exact hnot (Or.inr ⟨by omega, by omega⟩)
        exact hb.2.2.2.1 (by omega) hlt
    have hfm := codeLen_le_mul fs (ofW (options.val[j]'hj).code) hfs255
    have hsm := codeLen_le_mul ss (ofW (options.val[j]'hj).code) hss255
    rcases htouch with hlf | hls
    · have hnf : codeCount fs (ofW (options.val[j]'hj).code) > 0 := by omega
      have h1 := hb.2.2.2.2.2.2.2.1 hnf
      have h2 : codeLen ss (ofW (options.val[j]'hj).code) ≤ codeCost ss (ofW (options.val[j]'hj).code) := by
        rw [codeCost_eq]; omega
      omega
    · have hns : codeCount ss (ofW (options.val[j]'hj).code) > 0 := by omega
      have h1 : codeLen fs (ofW (options.val[j]'hj).code) ≤ codeCost fs (ofW (options.val[j]'hj).code) := by
        rw [codeCost_eq]; omega
      have h2 := hb.2.2.2.2.2.2.2.2.2 hns
      omega
  -- Helper: if j is bonus with a' j ∈ {1, 2}, and len ≤ 255, then savOf j ≤ chunkRem len + 2
  have hbon_short_le : ∀ j (hj : j < n), (options.val[j]'hj).code ≠ 52#u8 →
      (options.val[j]'hj).len.val ≤ 255 →
      savOf j ≤ chunkRem (options.val[j]'hj).len.val + 2 :=
    fun j hj h52 hle => (hitem j hj h52).2.2.2.2.1 hle
  -- Helper: every bonus item j ∉ rem has a' j = 1 ∨ a' j = 2!
  have hbon_assigned : ∀ j (hj : j < n), isBonus options os fs ss j = true → j ∉ rem →
      a' j = 1 ∨ a' j = 2 := by
    intro j hj hbon hnr
    by_cases hjk : j ∈ ks
    · exact hmov_spec j hjk hnr
    · rw [ha'_oth j hjk]
      have ⟨h52, hcond⟩ := (hisBonus_iff j hj).mp hbon
      have hb := hitem j hj h52
      have hpos_sum : 1 ≤ codeCount fs (ofW (options.val[j]'hj).code) + codeCount ss (ofW (options.val[j]'hj).code) := by
        rcases hcond with ⟨hL0, hno⟩ | ⟨hLp, hge⟩
        · exact (hb.2.2.1 hL0 hno).2
        · exact hb.2.2.2.2.2.1 hLp hge
      have hnot_both : ¬ (codeCount fs (ofW (options.val[j]'hj).code) > 0 ∧ codeCount ss (ofW (options.val[j]'hj).code) > 0) := by
        intro hb2; exact hjk ((hks_mem_iff j).mpr ⟨hj, hbon, hb2.1, hb2.2⟩)
      have hj' : j < options.val.length := hj
      simp only [a0, initAssign, hj', ↓reduceDIte, hbon, ↓reduceIte]
      by_cases hf0 : codeCount fs (ofW (options.val[j]'hj).code) > 0 ∧ codeCount ss (ofW (options.val[j]'hj).code) = 0
      · simp [hf0]
      · have hs0 : codeCount fs (ofW (options.val[j]'hj).code) = 0 ∧ codeCount ss (ofW (options.val[j]'hj).code) > 0 := by omega
        simp [hs0]
  set ef := assignHasLong options a' 1 n
  set es := assignHasLong options a' 2 n
  have hef_lt : ef < 2 := assignHasLong_lt2 options a' 1 n (le_refl _)
  have hes_lt : es < 2 := assignHasLong_lt2 options a' 2 n (le_refl _)
  -- Split on whether rem is empty or non-empty!
  cases hrem_eq : rem with
  | nil =>
    -- Case 1: rem = [] -> no-split witness (skip = n)!
    left
    have hreach : DpReach options n f_cap s_cap n ef es f' s' := by
      rw [hf'_eq, hs'_eq]
      exact dpReach_of_assign options n f_cap s_cap a'
        (by
          have hnk : n ∉ ks := fun hm => by have := hks_lt n hm; omega
          rw [ha'_oth n hnk]
          have hnotlt : ¬ (n < options.val.length) := by omega
          simp [a0, initAssign, hnotlt])
        ha'_52 ha'_val (by omega) (by omega)
    refine ⟨ef, es, f', s', hreach, le_trans hneed ?_⟩
    change natSum savOf n ≤ _
    simp only [stateTotalGain]
    -- Show natSum savOf n ≤ (f' + s') + (if ef = 1 then f_cap - f' else f_cap - f' - 2) + (if es = 1 then s_cap - s' else s_cap - s' - 2)
    have htot_sav : natSum savOf n ≤ natSum ufOf n + natSum usOf n := by
      rw [← natSum_add]; exact natSum_le _ _ n hsav_le_tot
    cases hks_cases : ks with
    | nil =>
      -- Subcase 1a: ks = [] -> a' = a0, file and sname are completely decoupled!
      have ha'_eq : ∀ j, a' j = a0 j := fun j => ha'_oth j (by rw [hks_cases]; simp)
      -- Split savOf into file-side and sname-side
      let savF (j : Nat) : Nat :=
        if h : j < n then
          if a0 j = 1 then savOf j
          else if isBonus options os fs ss j = false ∧ (options.val[j]'h).code ≠ 52#u8 then
            codeLen fs (ofW (options.val[j]'h).code)
          else 0
        else 0
      let savS (j : Nat) : Nat :=
        if h : j < n then
          if a0 j = 2 then savOf j
          else if isBonus options os fs ss j = false ∧ (options.val[j]'h).code ≠ 52#u8 then
            codeLen ss (ofW (options.val[j]'h).code)
          else 0
        else 0
      have hsav_split : natSum savOf n ≤ natSum savF n + natSum savS n := by
        rw [← natSum_add]
        apply natSum_le; intro j hj
        dsimp only [savF, savS]
        simp only [hj, ↓reduceDIte]
        by_cases h52 : (options.val[j]'hj).code = 52#u8
        · simp [savOf, hj, h52]
        · by_cases hbon : isBonus options os fs ss j = true
          · have ha12 := hbon_assigned j hj hbon (by rw [hrem_eq]; simp)
            rw [ha'_eq j] at ha12
            rcases ha12 with h1 | h2
            · simp [h1]
            · simp [h2]
          · have hnb : isBonus options os fs ss j = false := Bool.eq_false_iff.mpr hbon
            have ha0z : a0 j = 0 := by simp [a0, initAssign, hnb]
            simp only [ha0z, Nat.zero_ne_one, OfNat.zero_ne_ofNat, ↓reduceIte, hnb, h52, ne_eq, not_false_eq_true, and_self]
            have hb := hitem j hj h52
            have hnot : ¬ (((options.val[j]'hj).len.val = 0 ∧ codeCount os (ofW (options.val[j]'hj).code) = 0) ∨
                ((options.val[j]'hj).len.val > 0 ∧ chunkRem (options.val[j]'hj).len.val ≤
                  codeLen fs (ofW (options.val[j]'hj).code) + codeLen ss (ofW (options.val[j]'hj).code))) := by
              intro h; exact hbon ((hisBonus_iff j hj).mpr ⟨h52, h⟩)
            by_cases hL0 : (options.val[j]'hj).len.val = 0
            · have hno : codeCount os (ofW (options.val[j]'hj).code) > 0 := by
                by_contra h0; exact hnot (Or.inl ⟨hL0, by omega⟩)
              have := hb.2.1 hL0 hno; omega
            · have hlt : codeLen fs (ofW (options.val[j]'hj).code) + codeLen ss (ofW (options.val[j]'hj).code) <
                  chunkRem (options.val[j]'hj).len.val := by
                by_contra hge; exact hnot (Or.inr ⟨by omega, by omega⟩)
              exact hb.2.2.2.1 (by omega) hlt
      have hsf_le_uf : ∀ j < n, savF j ≤ ufOf j := by
        intro j hj
        dsimp only [savF, ufOf]
        simp only [hj, ↓reduceDIte]
        by_cases h52 : (options.val[j]'hj).code = 52#u8
        · have hnb : isBonus options os fs ss j = false := by
            rw [Bool.eq_false_iff]; intro ht; exact ((hisBonus_iff j hj).mp ht).1 h52
          have ha0z : a0 j = 0 := by simp [a0, initAssign, hnb]
          simp [h52, ha0z]
        · simp only [h52, ne_eq, not_false_eq_true, ↓reduceIte]
          have hb := hitem j hj h52
          split
          · rename_i ha1
            have hbon : isBonus options os fs ss j = true := by
              by_contra hnb; simp [a0, initAssign, Bool.eq_false_iff.mpr hnb] at ha1
            have hfs : codeCount fs (ofW (options.val[j]'hj).code) > 0 ∧ codeCount ss (ofW (options.val[j]'hj).code) = 0 := by
              have hj' : j < options.val.length := hj
              simp only [a0, initAssign, hj', ↓reduceDIte, hbon, ↓reduceIte] at ha1
              by_cases hc1 : codeCount fs (ofW (options.val[j]'hj).code) > 0 ∧ codeCount ss (ofW (options.val[j]'hj).code) = 0
              · exact hc1
              · simp only [hc1, ↓reduceIte] at ha1; split at ha1 <;> omega
            have h1 := hb.2.2.2.2.2.2.2.1 hfs.1
            have h2 := (hb.2.2.2.2.2.2.2.2.1 hfs.2).1
            omega
          · split
            · rw [codeCost_eq]; omega
            · omega
      have hss_le_us : ∀ j < n, savS j ≤ usOf j := by
        intro j hj
        dsimp only [savS, usOf]
        simp only [hj, ↓reduceDIte]
        by_cases h52 : (options.val[j]'hj).code = 52#u8
        · have hnb : isBonus options os fs ss j = false := by
            rw [Bool.eq_false_iff]; intro ht; exact ((hisBonus_iff j hj).mp ht).1 h52
          have ha0z : a0 j = 0 := by simp [a0, initAssign, hnb]
          simp [h52, ha0z]
        · simp only [h52, ne_eq, not_false_eq_true, ↓reduceIte]
          have hb := hitem j hj h52
          split
          · rename_i ha2
            have hbon : isBonus options os fs ss j = true := by
              by_contra hnb; simp [a0, initAssign, Bool.eq_false_iff.mpr hnb] at ha2
            have hfs : codeCount fs (ofW (options.val[j]'hj).code) = 0 ∧ codeCount ss (ofW (options.val[j]'hj).code) > 0 := by
              have hj' : j < options.val.length := hj
              simp only [a0, initAssign, hj', ↓reduceDIte, hbon, ↓reduceIte] at ha2
              by_cases hc1 : codeCount fs (ofW (options.val[j]'hj).code) > 0 ∧ codeCount ss (ofW (options.val[j]'hj).code) = 0
              · simp [hc1] at ha2
              · simp only [hc1, ↓reduceIte] at ha2
                by_cases hc2 : codeCount fs (ofW (options.val[j]'hj).code) = 0 ∧ codeCount ss (ofW (options.val[j]'hj).code) > 0
                · exact hc2
                · simp only [hc2, ↓reduceIte] at ha2; omega
            have h1 := (hb.2.2.2.2.2.2.1 hfs.1).1
            have h2 := hb.2.2.2.2.2.2.2.2.2 hfs.2
            omega
          · split
            · rw [codeCost_eq]; omega
            · omega
      have hbound_f : natSum savF n ≤ f' + if ef = 1 then f_cap - f' else f_cap - f' - 2 := by
        by_cases hef1 : ef = 1
        · simp only [hef1, ↓reduceIte]
          have := le_trans (natSum_le _ _ n hsf_le_uf) huf_sum; omega
        · simp only [hef1, ↓reduceIte]
          have hef0 : ef = 0 := by omega
          have hall_short := (assignHasLong_eq_zero_iff options a' 1 n (le_refl _)).mp hef0
          by_cases hex : ∃ (j : Nat) (hj : j < n), isBonus options os fs ss j = false ∧
              (options.val[j]'hj).code ≠ 52#u8 ∧ codeLen fs (ofW (options.val[j]'hj).code) > 0
          · obtain ⟨j, hj, hnb, h52, hlf⟩ := hex
            have hnf : codeCount fs (ofW (options.val[j]'hj).code) > 0 := by
              have := codeLen_le_mul fs (ofW (options.val[j]'hj).code) hfs255; omega
            have ha0z : a0 j = 0 := by simp [a0, initAssign, hnb]
            have hslack : savF j + 2 ≤ ufOf j := by
              simp only [savF, ufOf, hj, ↓reduceDIte, ha0z, Nat.zero_ne_one, ↓reduceIte, hnb, h52, ne_eq, not_false_eq_true, and_self]
              rw [codeCost_eq]; omega
            have := natSum_le_add_slack savF ufOf n j 2 hj hsf_le_uf hslack
            omega
          · push Not at hex
            have hle_f' : natSum savF n ≤ f' := by
              rw [hf'_eq, assignSum_eq_natSum _ _ _ _ (le_refl _)]
              apply natSum_le; intro j hj
              have hj' : j < options.val.length := hj
              dsimp only [savF]; simp only [hj, hj', ↓reduceDIte, ha'_eq j]
              by_cases ha1 : a0 j = 1
              · simp only [ha1, ↓reduceIte]
                have hbon : isBonus options os fs ss j = true := by
                  by_contra hnb; simp [a0, initAssign, Bool.eq_false_iff.mpr hnb] at ha1
                have h52 := ((hisBonus_iff j hj).mp hbon).1
                have hle255 := hall_short j hj (by rw [ha'_eq j]; exact ha1)
                exact hbon_short_le j hj h52 hle255
              · simp only [ha1, ↓reduceIte]
                split
                · rename_i hcond
                  have h0 := hex j hj hcond.1 hcond.2; omega
                · omega
            omega
      have hbound_s : natSum savS n ≤ s' + if es = 1 then s_cap - s' else s_cap - s' - 2 := by
        by_cases hes1 : es = 1
        · simp only [hes1, ↓reduceIte]
          have := le_trans (natSum_le _ _ n hss_le_us) hus_sum; omega
        · simp only [hes1, ↓reduceIte]
          have hes0 : es = 0 := by omega
          have hall_short := (assignHasLong_eq_zero_iff options a' 2 n (le_refl _)).mp hes0
          by_cases hex : ∃ (j : Nat) (hj : j < n), isBonus options os fs ss j = false ∧
              (options.val[j]'hj).code ≠ 52#u8 ∧ codeLen ss (ofW (options.val[j]'hj).code) > 0
          · obtain ⟨j, hj, hnb, h52, hls⟩ := hex
            have hns : codeCount ss (ofW (options.val[j]'hj).code) > 0 := by
              have := codeLen_le_mul ss (ofW (options.val[j]'hj).code) hss255; omega
            have ha0z : a0 j = 0 := by simp [a0, initAssign, hnb]
            have hslack : savS j + 2 ≤ usOf j := by
              simp only [savS, usOf, hj, ↓reduceDIte, ha0z, OfNat.zero_ne_ofNat, ↓reduceIte, hnb, h52, ne_eq, not_false_eq_true, and_self]
              rw [codeCost_eq]; omega
            have := natSum_le_add_slack savS usOf n j 2 hj hss_le_us hslack
            omega
          · push Not at hex
            have hle_s' : natSum savS n ≤ s' := by
              rw [hs'_eq, assignSum_eq_natSum _ _ _ _ (le_refl _)]
              apply natSum_le; intro j hj
              have hj' : j < options.val.length := hj
              dsimp only [savS]; simp only [hj, hj', ↓reduceDIte, ha'_eq j]
              by_cases ha2 : a0 j = 2
              · simp only [ha2, ↓reduceIte]
                have hbon : isBonus options os fs ss j = true := by
                  by_contra hnb; simp [a0, initAssign, Bool.eq_false_iff.mpr hnb] at ha2
                have h52 := ((hisBonus_iff j hj).mp hbon).1
                have hle255 := hall_short j hj (by rw [ha'_eq j]; exact ha2)
                exact hbon_short_le j hj h52 hle255
              · simp only [ha2, ↓reduceIte]
                split
                · rename_i hcond
                  have h0 := hex j hj hcond.1 hcond.2; omega
                · omega
            omega
      omega
    | cons k1 ks_rest =>
      have hk1_mem : k1 ∈ ks := by rw [hks_cases]; exact List.mem_cons_self
      have hk1_lt : k1 < n := hks_lt k1 hk1_mem
      have hs1 := hsplit_slack k1 hk1_mem
      cases ks_rest with
      | cons k2 _ =>
        -- Subcase 1c: ≥ 2 items in ks -> slack ≥ 4!
        have hk2_mem : k2 ∈ ks := by rw [hks_cases]; exact List.mem_cons_of_mem _ List.mem_cons_self
        have hk2_lt : k2 < n := hks_lt k2 hk2_mem
        have hne12 : k1 ≠ k2 := by
          rw [hks_cases, List.nodup_cons] at hks_nd
          intro h; subst h; exact hks_nd.1 List.mem_cons_self
        have hs2 := hsplit_slack k2 hk2_mem
        have hle4 := natSum_le_add_slack2 savOf (fun j => ufOf j + usOf j) n k1 k2 2 2
          hk1_lt hk2_lt hne12 hsav_le_tot hs1 hs2
        rw [natSum_add] at hle4
        split <;> split <;> omega
      | nil =>
        -- Subcase 1b: exactly 1 item k1 in ks -> slack ≥ 2!
        have hle2 := natSum_le_add_slack savOf (fun j => ufOf j + usOf j) n k1 2 hk1_lt hsav_le_tot hs1
        rw [natSum_add] at hle2
        by_cases he : ef = 1 ∨ es = 1
        · rcases he with h1 | h2
          · simp only [h1, ↓reduceIte]; split <;> omega
          · simp only [h2, ↓reduceIte]; split <;> omega
        · have hef0 : ef = 0 := by omega
          have hes0 : es = 0 := by omega
          have hall_f := (assignHasLong_eq_zero_iff options a' 1 n (le_refl _)).mp hef0
          have hall_s := (assignHasLong_eq_zero_iff options a' 2 n (le_refl _)).mp hes0
          by_cases hex : ∃ (j : Nat) (hj : j < n), isBonus options os fs ss j = false ∧
              (options.val[j]'hj).code ≠ 52#u8 ∧
              (codeLen fs (ofW (options.val[j]'hj).code) > 0 ∨ codeLen ss (ofW (options.val[j]'hj).code) > 0)
          · obtain ⟨j, hj, hnb, h52, htouch⟩ := hex
            have hne : k1 ≠ j := by
              intro h; subst h
              have hbon := ((hks_mem_iff k1).mp hk1_mem).2.1
              rw [hnb] at hbon; cases hbon
            have hsj := hnonbon_slack j hj hnb h52 htouch
            have hle4 := natSum_le_add_slack2 savOf (fun i => ufOf i + usOf i) n k1 j 2 2
              hk1_lt hj hne hsav_le_tot hs1 hsj
            rw [natSum_add] at hle4
            simp only [hef0, hes0, Nat.zero_ne_one, ↓reduceIte]; omega
          · push Not at hex
            -- No non-bonus item touches file or sname, and every assigned bonus item has len ≤ 255!
            have hle_fs : natSum savOf n ≤ f' + s' := by
              rw [hf'_eq, hs'_eq, assignSum_eq_natSum _ _ _ _ (le_refl _), assignSum_eq_natSum _ _ _ _ (le_refl _), ← natSum_add]
              apply natSum_le; intro j hj
              have hj' : j < options.val.length := hj
              simp only [hj', ↓reduceDIte]
              by_cases h52 : (options.val[j]'hj).code = 52#u8
              · simp [savOf, hj, h52]
              · by_cases hbon : isBonus options os fs ss j = true
                · have ha12 := hbon_assigned j hj hbon (by rw [hrem_eq]; simp)
                  rcases ha12 with h1 | h2
                  · have hle255 := hall_f j hj h1
                    have := hbon_short_le j hj h52 hle255
                    simp [h1]; omega
                  · have hle255 := hall_s j hj h2
                    have := hbon_short_le j hj h52 hle255
                    simp [h2]; omega
                · have hnb : isBonus options os fs ss j = false := Bool.eq_false_iff.mpr hbon
                  have ⟨hlf0, hls0⟩ := hex j hj hnb h52
                  have hb := hitem j hj h52
                  have hnot : ¬ (((options.val[j]'hj).len.val = 0 ∧ codeCount os (ofW (options.val[j]'hj).code) = 0) ∨
                      ((options.val[j]'hj).len.val > 0 ∧ chunkRem (options.val[j]'hj).len.val ≤
                        codeLen fs (ofW (options.val[j]'hj).code) + codeLen ss (ofW (options.val[j]'hj).code))) := by
                    intro h; exact hbon ((hisBonus_iff j hj).mpr ⟨h52, h⟩)
                  have hsav0 : savOf j = 0 := by
                    by_cases hL0 : (options.val[j]'hj).len.val = 0
                    · have hno : codeCount os (ofW (options.val[j]'hj).code) > 0 := by
                        by_contra h0; exact hnot (Or.inl ⟨hL0, by omega⟩)
                      exact hb.2.1 hL0 hno
                    · have hlt : codeLen fs (ofW (options.val[j]'hj).code) + codeLen ss (ofW (options.val[j]'hj).code) <
                          chunkRem (options.val[j]'hj).len.val := by
                        by_contra hge; exact hnot (Or.inr ⟨by omega, by omega⟩)
                      have := hb.2.2.2.1 (by omega) hlt; omega
                  omega
            simp only [hef0, hes0, Nat.zero_ne_one, ↓reduceIte]; omega
  | cons k rem_rest =>
    -- Case 2: rem = k :: rem_rest -> single-split witness at skip = k!
    right
    have hk_rem : k ∈ rem := by rw [hrem_eq]; exact List.mem_cons_self
    obtain ⟨hk_ks, ha'_k, hk_nofit⟩ := hrem_spec k hk_rem
    obtain ⟨hko, hbon_k, hfk_pos, hsk_pos⟩ := (hks_mem_iff k).mp hk_ks
    have ⟨h52_k, hcond_k⟩ := (hisBonus_iff k hko).mp hbon_k
    have hbk := hitem k hko h52_k
    have huf_k_ge : 2 ≤ ufOf k := by
      simp only [ufOf, hko, ↓reduceDIte, h52_k, ne_eq, not_false_eq_true, ↓reduceIte]; have := hbk.2.2.2.2.2.2.2.1 hfk_pos; omega
    have hus_k_ge : 2 ≤ usOf k := by
      simp only [usOf, hko, ↓reduceDIte, h52_k, ne_eq, not_false_eq_true, ↓reduceIte]; have := hbk.2.2.2.2.2.2.2.2.2 hsk_pos; omega
    have hf2 : 2 ≤ f_cap := le_trans huf_k_ge (le_trans (hnat_mem_le ufOf k hko) huf_sum)
    have hs2 : 2 ≤ s_cap := le_trans hus_k_ge (le_trans (hnat_mem_le usOf k hko) hus_sum)
    have hcr_k_le : chunkRem (options.val[k]'hko).len.val ≤ f_cap + s_cap - 4 := by
      have h1 := hbk.2.2.2.2.2.2.2.1 hfk_pos
      have h2 := hbk.2.2.2.2.2.2.2.2.2 hsk_pos
      have hu1 : codeCost fs (ofW (options.val[k]'hko).code) ≤ f_cap := by
        have h := le_trans (hnat_mem_le ufOf k hko) huf_sum
        simp only [ufOf, hko, ↓reduceDIte, h52_k, ne_eq, not_false_eq_true, ↓reduceIte] at h; omega
      have hu2 : codeCost ss (ofW (options.val[k]'hko).code) ≤ s_cap := by
        have h := le_trans (hnat_mem_le usOf k hko) hus_sum
        simp only [usOf, hko, ↓reduceDIte, h52_k, ne_eq, not_false_eq_true, ↓reduceIte] at h; omega
      rcases hcond_k with ⟨hL0, _⟩ | ⟨_, hge⟩
      · rw [hL0]; simp [chunkRem]
      · omega
    have hreach : DpReach options k f_cap s_cap n ef es f' s' := by
      rw [hf'_eq, hs'_eq]
      exact dpReach_of_assign options k f_cap s_cap a' ha'_k ha'_52 ha'_val (by omega) (by omega)
    refine ⟨hf2, hs2, k, hko, ef, es, f', s', h52_k, hcr_k_le, hreach, le_trans hneed ?_⟩
    change natSum savOf n ≤ _
    -- Prove rem_f + rem_s ≥ chunkRem L_k + 4!
    have hrem_sum : (f_cap - f') + (s_cap - s') ≥ chunkRem (options.val[k]'hko).len.val + 4 := by
      -- For every j < n: (assigned weight of j) ≤ ufOf j + usOf j, and at j = k assigned weight = 0 while ufOf k + usOf k ≥ chunkRem L_k + 4!
      have hle_each : ∀ j < n,
          (if h : j < n then if a' j = 1 then chunkRem (options.val[j]'h).len.val + 2 else 0 else 0) +
          (if h : j < n then if a' j = 2 then chunkRem (options.val[j]'h).len.val + 2 else 0 else 0) ≤
          ufOf j + usOf j := by
        intro j hj
        simp only [hj, ↓reduceDIte]
        by_cases hjk : j ∈ ks
        · obtain ⟨_, hbon, hfpos, hspos⟩ := (hks_mem_iff j).mp hjk
          have ⟨h52, hcond⟩ := (hisBonus_iff j hj).mp hbon
          have hb := hitem j hj h52
          have h1 := hb.2.2.2.2.2.2.2.1 hfpos
          have h2 := hb.2.2.2.2.2.2.2.2.2 hspos
          simp only [ufOf, usOf, hj, ↓reduceDIte, h52, ne_eq, not_false_eq_true, ↓reduceIte]
          have hcr_w : chunkRem (options.val[j]'hj).len.val + 2 ≤
              codeCost fs (ofW (options.val[j]'hj).code) + codeCost ss (ofW (options.val[j]'hj).code) := by
            rcases hcond with ⟨hL0, _⟩ | ⟨_, hge⟩
            · rw [hL0]; simp [chunkRem]; omega
            · omega
          rcases ha'_val j hj with h0 | h1' | h2'
          · simp [h0]
          · simp [h1']; omega
          · simp [h2']; omega
        · rw [ha'_oth j hjk]
          by_cases hbon : isBonus options os fs ss j = true
          · have ⟨h52, hcond⟩ := (hisBonus_iff j hj).mp hbon
            have hb := hitem j hj h52
            have hj' : j < options.val.length := hj
            simp only [ufOf, usOf, hj, hj', ↓reduceDIte, h52, ne_eq, not_false_eq_true, ↓reduceIte, a0, initAssign, hbon]
            by_cases hc1 : codeCount fs (ofW (options.val[j]'hj).code) > 0 ∧ codeCount ss (ofW (options.val[j]'hj).code) = 0
            · have hls0 := (hb.2.2.2.2.2.2.2.2.1 hc1.2).1
              have hlf2 := hb.2.2.2.2.2.2.2.1 hc1.1
              simp only [hc1, and_self, ↓reduceIte, show (1 : Nat) ≠ 2 by decide]
              rcases hcond with ⟨hL0, _⟩ | ⟨_, hge⟩
              · rw [hL0]; simp [chunkRem]; omega
              · omega
            · simp only [hc1, ↓reduceIte]
              by_cases hc2 : codeCount fs (ofW (options.val[j]'hj).code) = 0 ∧ codeCount ss (ofW (options.val[j]'hj).code) > 0
              · have hlf0 := (hb.2.2.2.2.2.2.1 hc2.1).1
                have hls2 := hb.2.2.2.2.2.2.2.2.2 hc2.2
                simp only [hc2, and_self, ↓reduceIte, show (2 : Nat) ≠ 1 by decide]
                rcases hcond with ⟨hL0, _⟩ | ⟨_, hge⟩
                · rw [hL0]; simp [chunkRem]; omega
                · omega
              · simp [hc2]
          · have hnb : isBonus options os fs ss j = false := Bool.eq_false_iff.mpr hbon
            simp [a0, initAssign, hnb]
      have hk_slack :
          ((if h : k < n then if a' k = 1 then chunkRem (options.val[k]'h).len.val + 2 else 0 else 0) +
           (if h : k < n then if a' k = 2 then chunkRem (options.val[k]'h).len.val + 2 else 0 else 0)) +
          (chunkRem (options.val[k]'hko).len.val + 4) ≤ ufOf k + usOf k := by
        simp only [hko, ↓reduceDIte, ha'_k, Nat.zero_ne_one, OfNat.zero_ne_ofNat, ↓reduceIte,
          ufOf, usOf, h52_k, ne_eq, not_false_eq_true]
        have h1 := hbk.2.2.2.2.2.2.2.1 hfk_pos
        have h2 := hbk.2.2.2.2.2.2.2.2.2 hsk_pos
        rcases hcond_k with ⟨hL0, _⟩ | ⟨_, hge⟩
        · rw [hL0]; simp [chunkRem]; omega
        · omega
      have hsum_le := natSum_le_add_slack _ (fun j => ufOf j + usOf j) n k
        (chunkRem (options.val[k]'hko).len.val + 4) hko hle_each hk_slack
      rw [natSum_add, natSum_add, ← assignSum_eq_natSum _ _ _ _ (le_refl _),
          ← assignSum_eq_natSum _ _ _ _ (le_refl _), ← hf'_eq, ← hs'_eq] at hsum_le
      omega
    have ⟨hnf_f, hnf_s⟩ := hk_nofit hko
    set rk := chunkRem (options.val[k]'hko).len.val
    -- Evaluate splitItemAlloc on the true-split branch!
    have hrf_ge2 : 2 ≤ f_cap - f' := by omega
    have hrs_ge2 : 2 ≤ s_cap - s' := by omega
    have hnot_gt : ¬ (rk > (f_cap - f' - 2) + (s_cap - s' - 2)) := by omega
    have hnot_f : ¬ (f_cap - f' ≥ rk + 2) := by omega
    have hnot_s : ¬ (s_cap - s' ≥ rk + 2) := by omega
    have hsk_slack := hsplit_slack k hk_ks
    have hle2 := natSum_le_add_slack savOf (fun j => ufOf j + usOf j) n k 2 hko hsav_le_tot hsk_slack
    rw [natSum_add] at hle2
    -- Analyze splitItemAlloc explicitly in both cases of (ef == 1) && !(es == 1)
    by_cases hcond_e : ((ef == 1) && !(es == 1)) = true
    · -- ef = 1, es = 0 -> bs = rem_s, bf = rk + 4 - rem_s (so rem_s - bs = 0 and ef = 1 -> ZERO penalty!)
      have hef1 : ef = 1 := by simp at hcond_e; exact hcond_e.1
      have hbf_le : rk + 4 - (s_cap - s') ≤ f_cap - f' := by omega
      have hsp_eq : splitItemAlloc (options.val[k]'hko).len.val (f_cap - f') (s_cap - s') (ef == 1) (es == 1) =
          some (rk + 4 - (s_cap - s'), s_cap - s') := by
        unfold splitItemAlloc
        dsimp only
        change (if rk > (f_cap - f' - 2) + (s_cap - s' - 2) then none
          else if ((ef == 1) && !(es == 1)) = true then
            if s_cap - s' ≥ rk + 2 then some (0, rk + 2)
            else if s_cap - s' ≥ 2 ∧ f_cap - f' ≥ 2 then
              if rk + 4 - (s_cap - s') ≤ f_cap - f' then some (rk + 4 - (s_cap - s'), s_cap - s') else none
            else none
          else _) = _
        simp only [hnot_gt, hcond_e, hnot_s, hrs_ge2, hrf_ge2, and_self, hbf_le, ↓reduceIte]
      unfold stateTotalGain
      dsimp only
      rw [hsp_eq]
      simp only [hef1, true_or, ↓reduceIte, Nat.sub_self]
      omega
    · -- else branch: bf = rem_f, bs = rk + 4 - rem_f (so rem_f - bf = 0!)
      have hcond_f : ((ef == 1) && !(es == 1)) = false := Bool.eq_false_iff.mpr hcond_e
      have hbs_le : rk + 4 - (f_cap - f') ≤ s_cap - s' := by omega
      have hsp_eq : splitItemAlloc (options.val[k]'hko).len.val (f_cap - f') (s_cap - s') (ef == 1) (es == 1) =
          some (f_cap - f', rk + 4 - (f_cap - f')) := by
        unfold splitItemAlloc
        dsimp only
        change (if rk > (f_cap - f' - 2) + (s_cap - s' - 2) then none
          else if ((ef == 1) && !(es == 1)) = true then _
          else if f_cap - f' ≥ rk + 2 then some (rk + 2, 0)
            else if f_cap - f' ≥ 2 ∧ s_cap - s' ≥ 2 then
              if rk + 4 - (f_cap - f') ≤ s_cap - s' then some (f_cap - f', rk + 4 - (f_cap - f')) else none
            else none) = _
        simp only [hnot_gt, hcond_f, Bool.false_eq_true, hnot_f, hrf_ge2, hrs_ge2, and_self, hbs_le, ↓reduceIte]
      simp only [stateTotalGain, hsp_eq, Nat.sub_self]
      -- Note: (if ... then 0 else 0 - 2) = 0!
      have hz0 : (if ef = 1 ∨ f_cap - f' ≥ 2 ∧ (options.val[k]'hko).len.val > 255 then 0 else 0 - 2) = 0 := by
        split <;> rfl
      rw [hz0, Nat.add_zero]
      by_cases hno_pen : es = 1 ∨ (rk + 4 - (f_cap - f') ≥ 2 ∧ (options.val[k]'hko).len.val > 255)
      · simp only [hno_pen, ↓reduceIte]; omega
      · -- es = 0 (hence ef = 0 too, since ¬ (ef = 1 ∧ es = 0)!) AND L_k ≤ 255!
        have hes0 : es = 0 := by omega
        have hef0 : ef = 0 := by
          by_contra hnz
          have hef1 : ef = 1 := by omega
          have : ((ef == 1) && !(es == 1)) = true := by simp [hef1, hes0]
          rw [hcond_f] at this; cases this
        have hlk255 : (options.val[k]'hko).len.val ≤ 255 := by
          by_contra hgt; push Not at hgt
          exact hno_pen (Or.inr ⟨by omega, hgt⟩)
        -- Either there is another slack ≥ 2 item (another k2 ∈ ks, or a non-bonus item touching file/sname),
        -- OR every bonus item is short and every non-bonus item has sav = 0!
        by_cases hother_k : ∃ k2 ∈ ks, k2 ≠ k
        · obtain ⟨k2, hk2_mem, hne2⟩ := hother_k
          have hk2_lt := hks_lt k2 hk2_mem
          have hs2 := hsplit_slack k2 hk2_mem
          have hle4 := natSum_le_add_slack2 savOf (fun j => ufOf j + usOf j) n k k2 2 2
            hko hk2_lt (Ne.symm hne2) hsav_le_tot hsk_slack hs2
          rw [natSum_add] at hle4
          simp only [hno_pen, ↓reduceIte]; omega
        · by_cases hother_nb : ∃ (j : Nat) (hj : j < n), isBonus options os fs ss j = false ∧
              (options.val[j]'hj).code ≠ 52#u8 ∧
              (codeLen fs (ofW (options.val[j]'hj).code) > 0 ∨ codeLen ss (ofW (options.val[j]'hj).code) > 0)
          · obtain ⟨j, hj, hnb, h52, htouch⟩ := hother_nb
            have hne : k ≠ j := by intro h; subst h; rw [hnb] at hbon_k; cases hbon_k
            have hsj := hnonbon_slack j hj hnb h52 htouch
            have hle4 := natSum_le_add_slack2 savOf (fun i => ufOf i + usOf i) n k j 2 2
              hko hj hne hsav_le_tot hsk_slack hsj
            rw [natSum_add] at hle4
            simp only [hno_pen, ↓reduceIte]; omega
          · push Not at hother_k hother_nb
            -- Every k2 ∈ ks equals k, so rem = [k], and every j ≠ k in B is assigned 1 or 2 with len ≤ 255!
            have hall_f := (assignHasLong_eq_zero_iff options a' 1 n (le_refl _)).mp hef0
            have hall_s := (assignHasLong_eq_zero_iff options a' 2 n (le_refl _)).mp hes0
            have hsum_short : natSum savOf n ≤ f' + s' + (rk + 2) := by
              have hle_j : ∀ j < n, savOf j ≤
                  (if h : j < n then if a' j = 1 then chunkRem (options.val[j]'h).len.val + 2 else 0 else 0) +
                  (if h : j < n then if a' j = 2 then chunkRem (options.val[j]'h).len.val + 2 else 0 else 0) +
                  (if j = k then rk + 2 else 0) := by
                intro j hj
                simp only [hj, ↓reduceDIte]
                by_cases hjk : j = k
                · subst hjk
                  simp only [↓reduceIte]
                  have := hbon_short_le j hj h52_k hlk255; omega
                · simp only [hjk, ↓reduceIte, Nat.add_zero]
                  by_cases h52 : (options.val[j]'hj).code = 52#u8
                  · simp [savOf, hj, h52]
                  · by_cases hbon : isBonus options os fs ss j = true
                    · have hnr : j ∉ rem := by
                        intro hm; exact hjk (hother_k j (hrem_spec j hm).1)
                      rcases hbon_assigned j hj hbon hnr with h1 | h2
                      · have := hbon_short_le j hj h52 (hall_f j hj h1); simp [h1]; omega
                      · have := hbon_short_le j hj h52 (hall_s j hj h2); simp [h2]; omega
                    · have hnb : isBonus options os fs ss j = false := Bool.eq_false_iff.mpr hbon
                      have ⟨hlf0, hls0⟩ := hother_nb j hj hnb h52
                      have hb := hitem j hj h52
                      have hnot : ¬ (((options.val[j]'hj).len.val = 0 ∧ codeCount os (ofW (options.val[j]'hj).code) = 0) ∨
                          ((options.val[j]'hj).len.val > 0 ∧ chunkRem (options.val[j]'hj).len.val ≤
                            codeLen fs (ofW (options.val[j]'hj).code) + codeLen ss (ofW (options.val[j]'hj).code))) := by
                        intro h; exact hbon ((hisBonus_iff j hj).mpr ⟨h52, h⟩)
                      have hsav0 : savOf j = 0 := by
                        by_cases hL0 : (options.val[j]'hj).len.val = 0
                        · have hno : codeCount os (ofW (options.val[j]'hj).code) > 0 := by
                            by_contra h0; exact hnot (Or.inl ⟨hL0, by omega⟩)
                          exact hb.2.1 hL0 hno
                        · have hlt : codeLen fs (ofW (options.val[j]'hj).code) + codeLen ss (ofW (options.val[j]'hj).code) <
                              chunkRem (options.val[j]'hj).len.val := by
                            by_contra hge; exact hnot (Or.inr ⟨by omega, by omega⟩)
                          have := hb.2.2.2.1 (by omega) hlt; omega
                      omega
              have hsum1 := natSum_le savOf _ n hle_j
              rw [natSum_add, natSum_add, ← assignSum_eq_natSum _ _ _ _ (le_refl _),
                  ← assignSum_eq_natSum _ _ _ _ (le_refl _), ← hf'_eq, ← hs'_eq] at hsum1
              have hind : natSum (fun j => if j = k then rk + 2 else 0) n = rk + 2 := by
                suffices ∀ m, natSum (fun j => if j = k then rk + 2 else 0) m = if k < m then rk + 2 else 0 by
                  rw [this n]; simp [hko]
                intro m; induction m with
                | zero => simp [natSum_zero]
                | succ m ihm =>
                  rw [natSum_succ, ihm]
                  by_cases hkm : k = m
                  · subst hkm; simp
                  · by_cases hlt : k < m
                    · have : k < m + 1 := by omega
                      have hne : m ≠ k := Ne.symm hkm
                      simp [hne, hlt, this]
                    · have : ¬ k < m + 1 := by omega
                      have hne : m ≠ k := Ne.symm hkm
                      simp [hne, hlt, this]
              rw [hind] at hsum1; exact hsum1
            simp only [hno_pen, ↓reduceIte]; omega

end DhcpEncode
