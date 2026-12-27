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


namespace DhcpEncodeWitnessInternal
/-! ### Building `DpReach` from any valid assignment `assign : Nat → Nat` -/

def assignSum (options : Slice dhcp.OptionEntry) (assign : Nat → Nat) (target : Nat) (m : Nat) : Nat :=
  (List.range m).foldl (fun acc j =>
    if h : j < options.val.length then
      if assign j = target then acc + (chunkRem (options.val[j]'h).len.val + 2) else acc
    else acc) 0


end DhcpEncodeWitnessInternal
open DhcpEncodeWitnessInternal

namespace DhcpEncodeWitnessInternal
def assignHasLong (options : Slice dhcp.OptionEntry) (assign : Nat → Nat) (target : Nat) (m : Nat) : Nat :=
  (List.range m).foldl (fun acc j =>
    if h : j < options.val.length then
      if assign j = target then bitOr1 acc (if (options.val[j]'h).len.val > 255 then 1 else 0) else acc
    else acc) 0


end DhcpEncodeWitnessInternal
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


namespace DhcpEncodeWitnessInternal
theorem assignHasLong_lt2 (options : Slice dhcp.OptionEntry) (assign : Nat → Nat) (t m : Nat)
    (hm : m ≤ options.val.length) :
    assignHasLong options assign t m < 2 := by
  induction m with
  | zero => simp [assignHasLong_zero]
  | succ m ih =>
    rw [assignHasLong_succ _ _ _ _ (by omega)]
    split
    · exact bitOr1_lt _ _
    · exact ih (by omega)


end DhcpEncodeWitnessInternal

namespace DhcpEncodeWitnessInternal
theorem assignHasLong_eq_zero_iff (options : Slice dhcp.OptionEntry) (assign : Nat → Nat) (t m : Nat)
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


end DhcpEncodeWitnessInternal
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


namespace DhcpEncodeWitnessInternal
/-! ### Greedy assignment from `(os, fs, ss)` and main combinatorial witness theorem -/

def isBonus (options : Slice dhcp.OptionEntry) (os fs ss : List (UInt8 × Dhcp.Bytes))
    (j : Nat) : Bool :=
  if h : j < options.val.length then
    ((options.val[j]'h).code != 52#u8) &&
    ((decide ((options.val[j]'h).len.val = 0) && decide (codeCount os (ofW (options.val[j]'h).code) = 0)) ||
     (decide ((options.val[j]'h).len.val > 0) &&
      decide (chunkRem (options.val[j]'h).len.val ≤
        codeLen fs (ofW (options.val[j]'h).code) + codeLen ss (ofW (options.val[j]'h).code))))
  else false


end DhcpEncodeWitnessInternal

namespace DhcpEncodeWitnessInternal
/-- Initial assignment before moving any `B_split` items:
file-only bonus items -> 1, sname-only bonus items -> 2, everything else -> 0. -/
def initAssign (options : Slice dhcp.OptionEntry) (os fs ss : List (UInt8 × Dhcp.Bytes))
    (j : Nat) : Nat :=
  if h : j < options.val.length then
    if isBonus options os fs ss j = true then
      if codeCount fs (ofW (options.val[j]'h).code) > 0 ∧ codeCount ss (ofW (options.val[j]'h).code) = 0 then 1
      else if codeCount fs (ofW (options.val[j]'h).code) = 0 ∧ codeCount ss (ofW (options.val[j]'h).code) > 0 then 2
      else 0
    else 0
  else 0


end DhcpEncodeWitnessInternal

namespace DhcpEncodeWitnessInternal
/-- Initial two-area bonus items (`B_split`). -/
def initSplit (options : Slice dhcp.OptionEntry) (os fs ss : List (UInt8 × Dhcp.Bytes)) : List Nat :=
  (List.range options.val.length).filter (fun j =>
    if h : j < options.val.length then
      isBonus options os fs ss j &&
      decide (codeCount fs (ofW (options.val[j]'h).code) > 0) &&
      decide (codeCount ss (ofW (options.val[j]'h).code) > 0)
    else false)


end DhcpEncodeWitnessInternal

namespace DhcpEncodeWitnessInternal
/-- Greedy step over a list of candidate `B_split` indices: moves `k` into file (1) if it fits
in `f_cap`, else into sname (2) if it fits in `s_cap`, else leaves it in `remSplit`. -/
def greedyMove (options : Slice dhcp.OptionEntry) (f_cap s_cap : Nat) :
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


end DhcpEncodeWitnessInternal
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


namespace DhcpEncodeWitnessInternal
theorem natSum_le_add_slack (f g : Nat → Nat) (m k d : Nat)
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


end DhcpEncodeWitnessInternal

namespace DhcpEncodeWitnessInternal
theorem natSum_le_add_slack2 (f g : Nat → Nat) (m k1 k2 d1 d2 : Nat)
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


end DhcpEncodeWitnessInternal

namespace DhcpEncodeWitnessInternal
theorem assignSum_eq_natSum (options : Slice dhcp.OptionEntry) (assign : Nat → Nat)
    (t m : Nat) (hm : m ≤ options.val.length) :
    assignSum options assign t m =
      natSum (fun j => if h : j < options.val.length then
        if assign j = t then chunkRem (options.val[j]'h).len.val + 2 else 0 else 0) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [assignSum_succ _ _ _ _ (by omega), natSum_succ, ih (by omega)]
    simp [show m < options.val.length by omega]


end DhcpEncodeWitnessInternal

namespace DhcpEncodeWitnessInternal
theorem greedyMove_spec (options : Slice dhcp.OptionEntry) (f_cap s_cap : Nat)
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


end DhcpEncodeWitnessInternal

end DhcpEncode
