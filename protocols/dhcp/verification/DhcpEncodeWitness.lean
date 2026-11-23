import DhcpEncode
import DhcpEncodePackComplete

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind

namespace DhcpEncode

/-! ## Wire-cost accounting and combinatorial DP witness

Given a conforming wire encoding `b` of a message whose options are listed in `options`,
extracts per-code wire-cost statistics for the three areas (`os`, `fs`, `ss`) and
constructs a winning `DpReach` witness for `pack_overload_complete`. -/

/-! ### `Dhcp.scan` wire-cost and code bounds -/

private theorem hasPrefix_eq_decide' (n : Nat) (xs : List UInt8) :
    Dhcp.hasPrefix n xs = decide (n ≤ xs.length) := by
  simp only [Dhcp.hasPrefix, List.length_take]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  omega

theorem scan_cost_le (bs : Dhcp.Bytes) :
    ((Dhcp.scan bs).insts.map (fun p => p.2.length + 2)).sum +
      (match (Dhcp.scan bs).stop with | .ended _ => 1 | _ => 0) ≤ bs.length := by
  induction bs using Dhcp.scan.induct with
  | case1 => simp [scan_nil]
  | case2 rest ih => rw [scan_pad]; simp only [List.length_cons]; omega
  | case3 rest => rw [scan_end]; simp
  | case4 c h0 h255 => rw [scan_cut c h0 h255]; simp
  | case5 c h0 h255 l rest hpre ih =>
    have hle : l.toNat ≤ rest.length := by
      rw [hasPrefix_eq_decide', decide_eq_true_eq] at hpre; exact hpre
    rw [scan_option c l rest h0 h255]
    simp only [hle, ↓reduceIte, List.map_cons, List.sum_cons, List.length_take, List.length_cons]
    have hdrop : (rest.drop l.toNat).length = rest.length - l.toNat := List.length_drop
    omega
  | case6 c h0 h255 l rest hpre =>
    have hlt : ¬ l.toNat ≤ rest.length := by
      rw [hasPrefix_eq_decide', decide_eq_true_eq] at hpre; exact hpre
    rw [scan_option c l rest h0 h255]
    simp [hlt]

theorem scan_inst_codes (bs : Dhcp.Bytes) :
    ∀ p ∈ (Dhcp.scan bs).insts, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.2.length ≤ 255 := by
  induction bs using Dhcp.scan.induct with
  | case1 => simp [scan_nil]
  | case2 rest ih => rw [scan_pad]; exact ih
  | case3 rest => rw [scan_end]; simp
  | case4 c h0 h255 => rw [scan_cut c h0 h255]; simp
  | case5 c h0 h255 l rest hpre ih =>
    have hle : l.toNat ≤ rest.length := by
      rw [hasPrefix_eq_decide', decide_eq_true_eq] at hpre; exact hpre
    rw [scan_option c l rest h0 h255]
    simp only [hle, ↓reduceIte]
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · refine ⟨h0, h255, ?_⟩
      simp only [List.length_take]; have := l.toNat_lt; omega
    · exact ih p hp
  | case6 c h0 h255 l rest hpre =>
    have hlt : ¬ l.toNat ≤ rest.length := by
      rw [hasPrefix_eq_decide', decide_eq_true_eq] at hpre; exact hpre
    rw [scan_option c l rest h0 h255]
    simp [hlt]

/-! ### Per-code counts, lengths, and TLV costs -/

def codeCount (insts : List (UInt8 × Dhcp.Bytes)) (c : UInt8) : Nat :=
  (insts.filter (fun p => p.1 == c)).length

def codeLen (insts : List (UInt8 × Dhcp.Bytes)) (c : UInt8) : Nat :=
  ((insts.filter (fun p => p.1 == c)).map (fun p => p.2.length)).sum

def codeCost (insts : List (UInt8 × Dhcp.Bytes)) (c : UInt8) : Nat :=
  ((insts.filter (fun p => p.1 == c)).map (fun p => p.2.length + 2)).sum

theorem codeCost_eq (insts : List (UInt8 × Dhcp.Bytes)) (c : UInt8) :
    codeCost insts c = codeLen insts c + 2 * codeCount insts c := by
  unfold codeCost codeLen codeCount
  induction (insts.filter (fun p => p.1 == c)) with
  | nil => simp
  | cons p rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem codeCount_append (a b : List (UInt8 × Dhcp.Bytes)) (c : UInt8) :
    codeCount (a ++ b) c = codeCount a c + codeCount b c := by
  simp [codeCount, List.filter_append]

theorem codeLen_append (a b : List (UInt8 × Dhcp.Bytes)) (c : UInt8) :
    codeLen (a ++ b) c = codeLen a c + codeLen b c := by
  simp [codeLen, List.filter_append, List.map_append, List.sum_append]

theorem codeCost_append (a b : List (UInt8 × Dhcp.Bytes)) (c : UInt8) :
    codeCost (a ++ b) c = codeCost a c + codeCost b c := by
  simp [codeCost, List.filter_append, List.map_append, List.sum_append]

theorem codeLen_le_mul (insts : List (UInt8 × Dhcp.Bytes)) (c : UInt8)
    (hall : ∀ p ∈ insts, p.2.length ≤ 255) :
    codeLen insts c ≤ 255 * codeCount insts c := by
  unfold codeLen codeCount
  induction insts with
  | nil => simp
  | cons p rest ih =>
    have hp := hall p (List.mem_cons_self)
    have hrest := ih (fun q hq => hall q (List.mem_cons_of_mem _ hq))
    simp only [List.filter_cons]
    split
    · simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    · exact hrest

private theorem joinAll_length : ∀ (vs : List Dhcp.Bytes) (v : Dhcp.Bytes),
    joinAll vs = some v → 1 ≤ vs.length ∧ (vs.map List.length).sum = v.length := by
  intro vs
  induction vs with
  | nil => intro v h; simp [joinAll] at h
  | cons x rest ih =>
    intro v h
    simp only [joinAll] at h
    cases hr : joinAll rest with
    | none =>
      rw [hr, joinO_none_right, Option.some.injEq] at h
      subst h
      have hnil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons y ys =>
          simp only [joinAll, joinO] at hr
          cases hys : joinAll ys <;> rw [hys] at hr <;> cases hr
      subst hnil; simp
    | some v' =>
      rw [hr, joinO] at h
      simp only [Option.some.injEq] at h
      subst h
      have ⟨h1, h2⟩ := ih v' hr
      simp only [List.length_cons, List.map_cons, List.sum_cons, List.length_append]
      omega

theorem collect_some_stats (insts : List (UInt8 × Dhcp.Bytes)) (c : UInt8) (v : Dhcp.Bytes)
    (h : Dhcp.collect insts c = some v) :
    1 ≤ codeCount insts c ∧ codeLen insts c = v.length := by
  rw [collect_eq] at h
  have ⟨h1, h2⟩ := joinAll_length _ v h
  unfold codeCount codeLen
  rw [List.length_map] at h1
  rw [List.map_map] at h2
  exact ⟨h1, h2⟩

theorem minTlvCost_le_codeCost (insts : List (UInt8 × Dhcp.Bytes)) (c : UInt8) (v : Dhcp.Bytes)
    (hall : ∀ p ∈ insts, p.2.length ≤ 255)
    (h : Dhcp.collect insts c = some v) :
    minTlvCost v.length ≤ codeCost insts c := by
  have ⟨hcnt, hlen⟩ := collect_some_stats insts c v h
  have hmul := codeLen_le_mul insts c hall
  have hcost := codeCost_eq insts c
  unfold minTlvCost
  split
  · omega
  · omega

theorem sum_codeCost_le_total (cs : List UInt8) (hnd : cs.Nodup)
    (insts : List (UInt8 × Dhcp.Bytes)) :
    (cs.map (codeCost insts)).sum ≤ (insts.map (fun p => p.2.length + 2)).sum := by
  induction insts with
  | nil =>
    have : ∀ l : List UInt8, (l.map (codeCost [])).sum = 0 := by
      intro l; induction l with | nil => rfl | cons _ _ ih => simp [codeCost, ih]
    simp [this]
  | cons p rest ih =>
    have hcc : ∀ c, codeCost (p :: rest) c = (if p.1 = c then p.2.length + 2 else 0) + codeCost rest c := by
      intro c; unfold codeCost; simp only [List.filter_cons]
      by_cases h : p.1 = c
      · simp [h]
      · have hb : (p.1 == c) = false := beq_eq_false_iff_ne.mpr h
        simp [h, hb]
    have hstep : ∀ l : List UInt8, l.Nodup →
        (l.map (codeCost (p :: rest))).sum =
          (l.map (codeCost rest)).sum + if p.1 ∈ l then p.2.length + 2 else 0 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a rest_cs ihl =>
        intro hnd'
        rw [List.nodup_cons] at hnd'
        have hih := ihl hnd'.2
        simp only [List.map_cons, List.sum_cons, List.mem_cons, hcc a]
        by_cases hpa : p.1 = a
        · have hnot : p.1 ∉ rest_cs := fun hm => hnd'.1 (hpa ▸ hm)
          simp only [hpa, ↓reduceIte, true_or]
          simp only [hnot, ↓reduceIte] at hih
          omega
        · simp only [hpa, ↓reduceIte, false_or]
          omega
    rw [hstep cs hnd]
    simp only [List.map_cons, List.sum_cons]
    split <;> omega

/-! ### Per-item saving bounds when `lf + ls ≤ 186` -/

theorem item_saving_bounds {L no lo uo nf lf uf ns ls us : Nat}
    (hsum_l : lo + lf + ls = L)
    (hcnt_pos : 1 ≤ no + nf + ns)
    (hlo_mul : lo ≤ 255 * no)
    (hlf_mul : lf ≤ 255 * nf)
    (hls_mul : ls ≤ 255 * ns)
    (huo : uo = lo + 2 * no)
    (huf : uf = lf + 2 * nf)
    (hus : us = ls + 2 * ns)
    (hsmall : lf + ls ≤ 186) :
    let sav := minTlvCost L - uo
    sav ≤ lf + ls + 2 ∧
    (L = 0 → no > 0 → sav = 0) ∧
    (L = 0 → no = 0 → sav = 2 ∧ 1 ≤ nf + ns) ∧
    (L > 0 → lf + ls < chunkRem L → sav ≤ lf + ls) ∧
    (L ≤ 255 → sav ≤ chunkRem L + 2) ∧
    (L > 0 → chunkRem L ≤ lf + ls → 1 ≤ nf + ns) ∧
    (nf = 0 → lf = 0 ∧ uf = 0) ∧
    (nf > 0 → lf + 2 ≤ uf) ∧
    (ns = 0 → ls = 0 ∧ us = 0) ∧
    (ns > 0 → ls + 2 ≤ us) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by omega, by omega, by omega, by omega⟩
  · -- sav ≤ lf + ls + 2
    unfold minTlvCost
    by_cases h0 : L = 0
    · simp only [h0, ↓reduceIte]; omega
    · simp only [h0, ↓reduceIte]
      by_cases hle255 : L ≤ 255
      · have : (L - 1) / 255 = 0 := by omega
        omega
      · have hgt : 255 < L := by omega
        have hlo_gt : 255 * ((L - 1) / 255 - 1) < lo := by omega
        have hno_ge : (L - 1) / 255 ≤ no := by omega
        omega
  · -- L = 0 → no > 0 → sav = 0
    intro h0 hno; subst h0; unfold minTlvCost; simp only [↓reduceIte]; omega
  · -- L = 0 → no = 0 → sav = 2 ∧ 1 ≤ nf + ns
    intro h0 hno; subst h0; unfold minTlvCost; simp only [↓reduceIte]; omega
  · -- L > 0 → lf + ls < chunkRem L → sav ≤ lf + ls
    intro hpos hlt
    have h0 : L ≠ 0 := by omega
    have hcr : chunkRem L = (L - 1) % 255 + 1 := by unfold chunkRem; simp [h0]
    have hlo_gt : 255 * ((L - 1) / 255) < lo := by omega
    have hno_ge : (L - 1) / 255 + 1 ≤ no := by omega
    unfold minTlvCost; simp only [h0, ↓reduceIte]; omega
  · -- L ≤ 255 → sav ≤ chunkRem L + 2
    intro hle
    by_cases h0 : L = 0
    · subst h0; unfold minTlvCost chunkRem; simp only [↓reduceIte]; omega
    · have hcr : chunkRem L = L := by unfold chunkRem; simp [h0]; omega
      unfold minTlvCost; simp only [h0, ↓reduceIte]
      have : (L - 1) / 255 = 0 := by omega
      omega
  · -- L > 0 → chunkRem L ≤ lf + ls → 1 ≤ nf + ns
    intro hpos hge
    have hcr := chunkRem_pos hpos
    omega

/-! ### Building `DpReach` from any valid assignment `assign : Nat → Nat` -/

private def assignSum (options : Slice dhcp.OptionEntry) (assign : Nat → Nat) (target : Nat) (m : Nat) : Nat :=
  (List.range m).foldl (fun acc j =>
    if h : j < options.val.length then
      if assign j = target then acc + (chunkRem (options.val[j]'h).len.val + 2) else acc
    else acc) 0

private def assignHasLong (options : Slice dhcp.OptionEntry) (assign : Nat → Nat) (target : Nat) (m : Nat) : Nat :=
  (List.range m).foldl (fun acc j =>
    if h : j < options.val.length then
      if assign j = target then bitOr1 acc (if (options.val[j]'h).len.val > 255 then 1 else 0) else acc
    else acc) 0

private theorem assignSum_zero (options : Slice dhcp.OptionEntry) (assign : Nat → Nat) (t : Nat) :
    assignSum options assign t 0 = 0 := rfl

private theorem assignSum_succ (options : Slice dhcp.OptionEntry) (assign : Nat → Nat) (t m : Nat)
    (hm : m < options.val.length) :
    assignSum options assign t (m + 1) = assignSum options assign t m +
      if assign m = t then chunkRem (options.val[m]'hm).len.val + 2 else 0 := by
  unfold assignSum
  rw [List.range_succ, List.foldl_append]
  dsimp only [List.foldl]
  simp only [hm, ↓reduceDIte]
  split <;> omega

private theorem assignHasLong_zero (options : Slice dhcp.OptionEntry) (assign : Nat → Nat) (t : Nat) :
    assignHasLong options assign t 0 = 0 := rfl

private theorem assignHasLong_succ (options : Slice dhcp.OptionEntry) (assign : Nat → Nat) (t m : Nat)
    (hm : m < options.val.length) :
    assignHasLong options assign t (m + 1) =
      if assign m = t then
        bitOr1 (assignHasLong options assign t m) (if (options.val[m]'hm).len.val > 255 then 1 else 0)
      else assignHasLong options assign t m := by
  unfold assignHasLong
  rw [List.range_succ, List.foldl_append]
  dsimp only [List.foldl]
  simp only [hm, ↓reduceDIte]

private theorem assignHasLong_lt2 (options : Slice dhcp.OptionEntry) (assign : Nat → Nat) (t m : Nat)
    (hm : m ≤ options.val.length) :
    assignHasLong options assign t m < 2 := by
  induction m with
  | zero => simp [assignHasLong_zero]
  | succ m ih =>
    rw [assignHasLong_succ _ _ _ _ (by omega)]
    split
    · exact bitOr1_lt _ _
    · exact ih (by omega)

private theorem assignHasLong_eq_zero_iff (options : Slice dhcp.OptionEntry) (assign : Nat → Nat) (t m : Nat)
    (hm : m ≤ options.val.length) :
    assignHasLong options assign t m = 0 ↔
      ∀ j (hj : j < m), assign j = t → (options.val[j]'(by omega)).len.val ≤ 255 := by
  induction m with
  | zero => simp [assignHasLong_zero]
  | succ m ih =>
    rw [assignHasLong_succ _ _ _ _ (by omega)]
    have hih := ih (by omega)
    have hlt2 := assignHasLong_lt2 options assign t m (by omega)
    constructor
    · intro hz j hj ha
      by_cases hjm : j = m
      · subst hjm
        simp only [ha, ↓reduceIte] at hz
        unfold bitOr1 at hz
        by_contra hgt; push Not at hgt
        simp only [hgt, ↓reduceIte, or_true] at hz; omega
      · by_cases hma : assign m = t
        · simp only [hma, ↓reduceIte] at hz
          unfold bitOr1 at hz
          have h0 : assignHasLong options assign t m = 0 := by
            by_cases h1 : assignHasLong options assign t m = 1
            · simp only [h1, true_or, ↓reduceIte] at hz; omega
            · omega
          exact hih.mp h0 j (by omega) ha
        · simp only [hma, ↓reduceIte] at hz
          exact hih.mp hz j (by omega) ha
    · intro hall
      have h0 : assignHasLong options assign t m = 0 :=
        hih.mpr (fun j hj ha => hall j (by omega) ha)
      by_cases hma : assign m = t
      · simp only [hma, ↓reduceIte, h0]
        have hle := hall m (by omega) hma
        have hnot : ¬ (options.val[m]'(by omega)).len.val > 255 := by omega
        simp [bitOr1, hnot]
      · simp only [hma, ↓reduceIte, h0]

private theorem assignSum_mono (options : Slice dhcp.OptionEntry) (assign : Nat → Nat) (t m1 m2 : Nat)
    (hle : m1 ≤ m2) (hm2 : m2 ≤ options.val.length) :
    assignSum options assign t m1 ≤ assignSum options assign t m2 := by
  induction m2 with
  | zero =>
    have hm1 : m1 = 0 := by omega
    rw [hm1]
  | succ m2 ih =>
    by_cases h : m1 = m2 + 1
    · subst h; exact le_refl _
    · rw [assignSum_succ _ _ _ _ (by omega)]
      have := ih (by omega) (by omega); omega

theorem dpReach_of_assign (options : Slice dhcp.OptionEntry) (skip f_cap s_cap : Nat)
    (assign : Nat → Nat)
    (hskip : assign skip = 0)
    (h52 : ∀ j (hj : j < options.val.length), (options.val[j]'hj).code = 52#u8 → assign j = 0)
    (hval : ∀ j < options.val.length, assign j = 0 ∨ assign j = 1 ∨ assign j = 2)
    (hf : assignSum options assign 1 options.val.length ≤ f_cap)
    (hs : assignSum options assign 2 options.val.length ≤ s_cap) :
    DpReach options skip f_cap s_cap options.val.length
      (assignHasLong options assign 1 options.val.length)
      (assignHasLong options assign 2 options.val.length)
      (assignSum options assign 1 options.val.length)
      (assignSum options assign 2 options.val.length) := by
  suffices h : ∀ m (hm : m ≤ options.val.length),
      DpReach options skip f_cap s_cap m
        (assignHasLong options assign 1 m)
        (assignHasLong options assign 2 m)
        (assignSum options assign 1 m)
        (assignSum options assign 2 m) from h options.val.length (le_refl _)
  intro m
  induction m with
  | zero =>
    intro _
    simp [assignHasLong_zero, assignSum_zero, DpReach]
  | succ m ih =>
    intro hm
    have hlt : m < options.val.length := by omega
    have hprev := ih (by omega)
    rw [DpReach]
    rw [assignHasLong_succ _ _ _ _ hlt, assignHasLong_succ _ _ _ _ hlt,
        assignSum_succ _ _ _ _ hlt, assignSum_succ _ _ _ _ hlt]
    by_cases hsk : m = skip ∨ (options.val[m]'hlt).code = 52#u8
    · have ha0 : assign m = 0 := by
        rcases hsk with rfl | hc52
        · exact hskip
        · exact h52 m hlt hc52
      left
      simp only [ha0, Nat.zero_ne_one, OfNat.zero_ne_ofNat, ↓reduceIte, Nat.add_zero]
      exact hprev
    · have hne_skip : m ≠ skip := fun h => hsk (Or.inl h)
      have hne_52 : (options.val[m]'hlt).code ≠ 52#u8 := fun h => hsk (Or.inr h)
      rcases hval m hlt with h0 | h1 | h2
      · left
        simp only [h0, Nat.zero_ne_one, OfNat.zero_ne_ofNat, ↓reduceIte, Nat.add_zero]
        exact hprev
      · right
        have hf_le : assignSum options assign 1 m + (chunkRem (options.val[m]'hlt).len.val + 2) ≤ f_cap := by
          have hm_le := assignSum_mono options assign 1 (m + 1) options.val.length hm (le_refl _)
          rw [assignSum_succ _ _ _ _ hlt] at hm_le
          simp only [h1, ↓reduceIte] at hm_le; omega
        have hs_le : assignSum options assign 2 m ≤ s_cap :=
          le_trans (assignSum_mono options assign 2 m options.val.length (by omega) (le_refl _)) hs
        simp only [h1, ↓reduceIte, show (1 : Nat) ≠ 2 by decide, Nat.add_zero]
        refine ⟨hlt, hne_skip, hne_52, Or.inl ⟨assignHasLong options assign 1 m,
          assignHasLong_lt2 options assign 1 m (by omega), rfl, by omega, hf_le, hs_le, ?_⟩⟩
        simpa [Nat.add_sub_cancel] using hprev
      · right
        have hs_le : assignSum options assign 2 m + (chunkRem (options.val[m]'hlt).len.val + 2) ≤ s_cap := by
          have hm_le := assignSum_mono options assign 2 (m + 1) options.val.length hm (le_refl _)
          rw [assignSum_succ _ _ _ _ hlt] at hm_le
          simp only [h2, ↓reduceIte] at hm_le; omega
        have hf_le : assignSum options assign 1 m ≤ f_cap :=
          le_trans (assignSum_mono options assign 1 m options.val.length (by omega) (le_refl _)) hf
        simp only [h2, ↓reduceIte, show (2 : Nat) ≠ 1 by decide, Nat.add_zero]
        refine ⟨hlt, hne_skip, hne_52, Or.inr ⟨assignHasLong options assign 2 m,
          assignHasLong_lt2 options assign 2 m (by omega), rfl, by omega, hf_le, hs_le, ?_⟩⟩
        simpa [Nat.add_sub_cancel] using hprev

/-! ### Greedy assignment from `(os, fs, ss)` and main combinatorial witness theorem -/

private def isBonus (options : Slice dhcp.OptionEntry) (os fs ss : List (UInt8 × Dhcp.Bytes))
    (j : Nat) : Bool :=
  if h : j < options.val.length then
    ((options.val[j]'h).code != 52#u8) &&
    ((decide ((options.val[j]'h).len.val = 0) && decide (codeCount os (ofW (options.val[j]'h).code) = 0)) ||
     (decide ((options.val[j]'h).len.val > 0) &&
      decide (chunkRem (options.val[j]'h).len.val ≤
        codeLen fs (ofW (options.val[j]'h).code) + codeLen ss (ofW (options.val[j]'h).code))))
  else false

/-- Initial assignment before moving any `B_split` items:
file-only bonus items -> 1, sname-only bonus items -> 2, everything else -> 0. -/
private def initAssign (options : Slice dhcp.OptionEntry) (os fs ss : List (UInt8 × Dhcp.Bytes))
    (j : Nat) : Nat :=
  if h : j < options.val.length then
    if isBonus options os fs ss j = true then
      if codeCount fs (ofW (options.val[j]'h).code) > 0 ∧ codeCount ss (ofW (options.val[j]'h).code) = 0 then 1
      else if codeCount fs (ofW (options.val[j]'h).code) = 0 ∧ codeCount ss (ofW (options.val[j]'h).code) > 0 then 2
      else 0
    else 0
  else 0

/-- Initial two-area bonus items (`B_split`). -/
private def initSplit (options : Slice dhcp.OptionEntry) (os fs ss : List (UInt8 × Dhcp.Bytes)) : List Nat :=
  (List.range options.val.length).filter (fun j =>
    if h : j < options.val.length then
      isBonus options os fs ss j &&
      decide (codeCount fs (ofW (options.val[j]'h).code) > 0) &&
      decide (codeCount ss (ofW (options.val[j]'h).code) > 0)
    else false)

/-- Greedy step over a list of candidate `B_split` indices: moves `k` into file (1) if it fits
in `f_cap`, else into sname (2) if it fits in `s_cap`, else leaves it in `remSplit`. -/
private def greedyMove (options : Slice dhcp.OptionEntry) (f_cap s_cap : Nat) :
    List Nat → (Nat → Nat) → Nat → Nat → (Nat → Nat) × Nat × Nat × List Nat
  | [], assign, f, s => (assign, f, s, [])
  | k :: ks, assign, f, s =>
    if h : k < options.val.length then
      let w := chunkRem (options.val[k]'h).len.val + 2
      if f + w ≤ f_cap then
        greedyMove options f_cap s_cap ks (fun j => if j = k then 1 else assign j) (f + w) s
      else if s + w ≤ s_cap then
        greedyMove options f_cap s_cap ks (fun j => if j = k then 2 else assign j) f (s + w)
      else
        let (a', f', s', rem) := greedyMove options f_cap s_cap ks assign f s
        (a', f', s', k :: rem)
    else
      greedyMove options f_cap s_cap ks assign f s

private theorem assignSum_update_zero (options : Slice dhcp.OptionEntry) (assign : Nat → Nat)
    (k t v m : Nat) (hk : k < m) (hm : m ≤ options.val.length)
    (hz : assign k = 0) (ht : t = 1 ∨ t = 2) :
    assignSum options (fun j => if j = k then v else assign j) t m =
      assignSum options assign t m +
        if v = t then chunkRem (options.val[k]'(by omega)).len.val + 2 else 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [assignSum_succ _ _ _ _ (by omega), assignSum_succ _ _ _ _ (by omega)]
    by_cases hkm : k = m
    · subst hkm
      have heq : assignSum options (fun j => if j = k then v else assign j) t k =
          assignSum options assign t k := by
        suffices ∀ r (hr : r ≤ k),
            assignSum options (fun j => if j = k then v else assign j) t r = assignSum options assign t r from
          this k (le_refl _)
        intro r; induction r with
        | zero => intro _; rfl
        | succ r ihr =>
          intro hr
          rw [assignSum_succ _ _ _ _ (by omega), assignSum_succ _ _ _ _ (by omega), ihr (by omega)]
          have hne : r ≠ k := by omega
          simp [hne]
      rw [heq, hz]
      have h0ne : (0 : Nat) ≠ t := by omega
      simp only [↓reduceIte, h0ne, Nat.add_zero]
    · have hih := ih (by omega) (by omega)
      have hne : m ≠ k := Ne.symm hkm
      simp only [hne, ↓reduceIte]
      omega

/-- Prefix sum of a function over `[0 .. m)`. -/
def natSum (f : Nat → Nat) (m : Nat) : Nat :=
  ((List.range m).map f).sum

theorem natSum_zero (f : Nat → Nat) : natSum f 0 = 0 := rfl

theorem natSum_succ (f : Nat → Nat) (m : Nat) :
    natSum f (m + 1) = natSum f m + f m := by
  simp [natSum, List.range_succ, List.map_append, List.sum_append]

theorem natSum_le (f g : Nat → Nat) (m : Nat) (h : ∀ j < m, f j ≤ g j) :
    natSum f m ≤ natSum g m := by
  induction m with
  | zero => exact le_refl _
  | succ m ih =>
    rw [natSum_succ, natSum_succ]
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h m (by omega)
    omega

theorem natSum_add (f g : Nat → Nat) (m : Nat) :
    natSum (fun j => f j + g j) m = natSum f m + natSum g m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [natSum_succ, natSum_succ, natSum_succ, ih]; omega

private theorem natSum_le_add_slack (f g : Nat → Nat) (m k d : Nat)
    (hk : k < m) (hle : ∀ j < m, f j ≤ g j) (hslack : f k + d ≤ g k) :
    natSum f m + d ≤ natSum g m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [natSum_succ, natSum_succ]
    by_cases hkm : k = m
    · subst hkm
      have h1 := natSum_le f g k (fun j hj => hle j (by omega))
      omega
    · have h1 := ih (by omega) (fun j hj => hle j (by omega))
      have h2 := hle m (by omega)
      omega

private theorem natSum_le_add_slack2 (f g : Nat → Nat) (m k1 k2 d1 d2 : Nat)
    (hk1 : k1 < m) (hk2 : k2 < m) (hne : k1 ≠ k2)
    (hle : ∀ j < m, f j ≤ g j) (hs1 : f k1 + d1 ≤ g k1) (hs2 : f k2 + d2 ≤ g k2) :
    natSum f m + d1 + d2 ≤ natSum g m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [natSum_succ, natSum_succ]
    by_cases h1 : k1 = m
    · subst h1
      have hrest := natSum_le_add_slack f g k1 k2 d2 (by omega) (fun j hj => hle j (by omega)) hs2
      omega
    · by_cases h2 : k2 = m
      · subst h2
        have hrest := natSum_le_add_slack f g k2 k1 d1 (by omega) (fun j hj => hle j (by omega)) hs1
        omega
      · have hrest := ih (by omega) (by omega) (fun j hj => hle j (by omega))
        have hm := hle m (by omega)
        omega

private theorem assignSum_eq_natSum (options : Slice dhcp.OptionEntry) (assign : Nat → Nat)
    (t m : Nat) (hm : m ≤ options.val.length) :
    assignSum options assign t m =
      natSum (fun j => if h : j < options.val.length then
        if assign j = t then chunkRem (options.val[j]'h).len.val + 2 else 0 else 0) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [assignSum_succ _ _ _ _ (by omega), natSum_succ, ih (by omega)]
    simp [show m < options.val.length by omega]

private theorem greedyMove_spec (options : Slice dhcp.OptionEntry) (f_cap s_cap : Nat)
    (ks : List Nat) (hk_nd : ks.Nodup) (hk_lt : ∀ k ∈ ks, k < options.val.length)
    (assign : Nat → Nat) (f s : Nat)
    (hf_eq : f = assignSum options assign 1 options.val.length)
    (hs_eq : s = assignSum options assign 2 options.val.length)
    (hf_le : f ≤ f_cap) (hs_le : s ≤ s_cap)
    (hzero : ∀ k ∈ ks, assign k = 0)
    (hval : ∀ j < options.val.length, assign j = 0 ∨ assign j = 1 ∨ assign j = 2) :
    let r := greedyMove options f_cap s_cap ks assign f s
    let a' := r.1; let f' := r.2.1; let s' := r.2.2.1; let rem := r.2.2.2
    f' = assignSum options a' 1 options.val.length ∧
    s' = assignSum options a' 2 options.val.length ∧
    f' ≤ f_cap ∧ s' ≤ s_cap ∧
    (∀ j < options.val.length, a' j = 0 ∨ a' j = 1 ∨ a' j = 2) ∧
    (∀ j, j ∉ ks → a' j = assign j) ∧
    (∀ k ∈ rem, k ∈ ks ∧ a' k = 0 ∧
      ∀ (hk : k < options.val.length),
        f_cap - f' < chunkRem (options.val[k]'hk).len.val + 2 ∧
        s_cap - s' < chunkRem (options.val[k]'hk).len.val + 2) ∧
    (∀ k ∈ ks, k ∉ rem → a' k = 1 ∨ a' k = 2) := by
  induction ks generalizing assign f s with
  | nil =>
    simp only [greedyMove]
    exact ⟨hf_eq, hs_eq, hf_le, hs_le, hval, fun _ _ => trivial, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | cons k ks ih =>
    rw [List.nodup_cons] at hk_nd
    have hk_o : k < options.val.length := hk_lt k List.mem_cons_self
    have hks_lt : ∀ x ∈ ks, x < options.val.length := fun x hx => hk_lt x (List.mem_cons_of_mem _ hx)
    have hkz : assign k = 0 := hzero k List.mem_cons_self
    have hksz : ∀ x ∈ ks, assign x = 0 := fun x hx => hzero x (List.mem_cons_of_mem _ hx)
    simp only [greedyMove, hk_o, ↓reduceDIte]
    set w := chunkRem (options.val[k]'hk_o).len.val + 2
    by_cases hfit_f : f + w ≤ f_cap
    · simp only [hfit_f, ↓reduceIte]
      set a1 := fun j => if j = k then 1 else assign j
      have hf1 : f + w = assignSum options a1 1 options.val.length := by
        rw [assignSum_update_zero options assign k 1 1 options.val.length hk_o (le_refl _) hkz (Or.inl rfl)]
        simp [hf_eq, w]
      have hs1 : s = assignSum options a1 2 options.val.length := by
        rw [assignSum_update_zero options assign k 2 1 options.val.length hk_o (le_refl _) hkz (Or.inr rfl)]
        simp [hs_eq]
      have hrec := ih hk_nd.2 hks_lt a1 (f + w) s hf1 hs1 hfit_f hs_le
        (fun x hx => by have hne : x ≠ k := fun h => hk_nd.1 (h ▸ hx); simp [a1, hne, hksz x hx])
        (fun j hj => by dsimp only [a1]; by_cases hjk : j = k <;> simp [hjk]; exact hval j hj)
      obtain ⟨rf, rs, rfl_le, rsl_le, rval, roth, rrem, rmov⟩ := hrec
      refine ⟨rf, rs, rfl_le, rsl_le, rval, ?_, ?_, ?_⟩
      · intro j hj
        have hne : j ≠ k := fun h => hj (h ▸ List.mem_cons_self)
        have hnk : j ∉ ks := fun h => hj (List.mem_cons_of_mem _ h)
        rw [roth j hnk]; simp [a1, hne]
      · intro x hx
        have ⟨h1, h2, h3⟩ := rrem x hx
        exact ⟨List.mem_cons_of_mem _ h1, h2, h3⟩
      · intro x hx hnr
        rcases List.mem_cons.mp hx with rfl | hx'
        · rw [roth x hk_nd.1]; simp [a1]
        · exact rmov x hx' hnr
    · simp only [hfit_f, ↓reduceIte]
      by_cases hfit_s : s + w ≤ s_cap
      · simp only [hfit_s, ↓reduceIte]
        set a1 := fun j => if j = k then 2 else assign j
        have hf1 : f = assignSum options a1 1 options.val.length := by
          rw [assignSum_update_zero options assign k 1 2 options.val.length hk_o (le_refl _) hkz (Or.inl rfl)]
          simp [hf_eq]
        have hs1 : s + w = assignSum options a1 2 options.val.length := by
          rw [assignSum_update_zero options assign k 2 2 options.val.length hk_o (le_refl _) hkz (Or.inr rfl)]
          simp [hs_eq, w]
        have hrec := ih hk_nd.2 hks_lt a1 f (s + w) hf1 hs1 hf_le hfit_s
          (fun x hx => by have hne : x ≠ k := fun h => hk_nd.1 (h ▸ hx); simp [a1, hne, hksz x hx])
          (fun j hj => by dsimp only [a1]; by_cases hjk : j = k <;> simp [hjk]; exact hval j hj)
        obtain ⟨rf, rs, rfl_le, rsl_le, rval, roth, rrem, rmov⟩ := hrec
        refine ⟨rf, rs, rfl_le, rsl_le, rval, ?_, ?_, ?_⟩
        · intro j hj
          have hne : j ≠ k := fun h => hj (h ▸ List.mem_cons_self)
          have hnk : j ∉ ks := fun h => hj (List.mem_cons_of_mem _ h)
          rw [roth j hnk]; simp [a1, hne]
        · intro x hx
          have ⟨h1, h2, h3⟩ := rrem x hx
          exact ⟨List.mem_cons_of_mem _ h1, h2, h3⟩
        · intro x hx hnr
          rcases List.mem_cons.mp hx with rfl | hx'
          · rw [roth x hk_nd.1]; simp [a1]
          · exact rmov x hx' hnr
      · simp only [hfit_s, ↓reduceIte]
        have hrec := ih hk_nd.2 hks_lt assign f s hf_eq hs_eq hf_le hs_le hksz hval
        obtain ⟨rf, rs, rfl_le, rsl_le, rval, roth, rrem, rmov⟩ := hrec
        -- Note f' ≥ f and s' ≥ s since greedyMove only turns 0s into 1s or 2s!
        have hf_mono : f ≤ (greedyMove options f_cap s_cap ks assign f s).2.1 := by
          rw [rf]
          conv_lhs => rw [hf_eq]
          rw [assignSum_eq_natSum _ _ _ _ (le_refl _), assignSum_eq_natSum _ _ _ _ (le_refl _)]
          apply natSum_le
          intro j hj
          simp only [hj, ↓reduceDIte]
          by_cases hjk : j ∈ ks
          · rw [hksz j hjk]; simp
          · rw [roth j hjk]
        have hs_mono : s ≤ (greedyMove options f_cap s_cap ks assign f s).2.2.1 := by
          rw [rs]
          conv_lhs => rw [hs_eq]
          rw [assignSum_eq_natSum _ _ _ _ (le_refl _), assignSum_eq_natSum _ _ _ _ (le_refl _)]
          apply natSum_le
          intro j hj
          simp only [hj, ↓reduceDIte]
          by_cases hjk : j ∈ ks
          · rw [hksz j hjk]; simp
          · rw [roth j hjk]
        refine ⟨rf, rs, rfl_le, rsl_le, rval, ?_, ?_, ?_⟩
        · intro j hj
          exact roth j (fun h => hj (List.mem_cons_of_mem _ h))
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · refine ⟨List.mem_cons_self, ?_, ?_⟩
            · rw [roth x hk_nd.1]; exact hkz
            · intro _
              dsimp only [w] at hfit_f hfit_s ⊢
              cases hgm : greedyMove options f_cap s_cap ks assign f s with
              | mk a1 rest1 =>
                cases rest1 with
                | mk f1 rest2 =>
                  cases rest2 with
                  | mk s1 rem1 =>
                    rw [hgm] at hf_mono hs_mono rfl_le rsl_le
                    dsimp only at hf_mono hs_mono rfl_le rsl_le ⊢
                    exact ⟨by omega, by omega⟩
          · have ⟨h1, h2, h3⟩ := rrem x hx'
            exact ⟨List.mem_cons_of_mem _ h1, h2, h3⟩
        · intro x hx hnr
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact absurd List.mem_cons_self hnr
          · exact rmov x hx' (fun h => hnr (List.mem_cons_of_mem _ h))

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
