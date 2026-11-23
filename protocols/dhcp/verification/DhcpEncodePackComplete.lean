import DhcpEncodePackDP

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind

namespace DhcpEncode

/-! ## Completeness of `expand_long`, `greedy_fill`, `finish_alloc`, and `pack_overload`

Connects a winning `DpReach` state to `dhcp.pack_overload` returning `ok (true, af', as_')`
with `allocatedCosts` fitting in `(65266, f_cap, s_cap)`. -/

private theorem bind_ok₂ {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  rw [bind_ok]; rfl

private theorem bind_ok₃ {α β γ δ : Type} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ) :
    (do let (x, y, z) ← ok (a, b, c); f x y z) = f a b c := by
  rw [bind_ok]; rfl

private theorem bind_ok₄ {α β γ δ ε : Type} (a : α) (b : β) (c : γ) (d : δ)
    (f : α → β → γ → δ → Result ε) :
    (do let (x, y, z, w) ← ok (a, b, c, d); f x y z w) = f a b c d := by
  rw [bind_ok]; rfl

/-! ### Per-item option-area savings -/

def itemSaving (len fi si : Nat) : Nat :=
  minTlvCost len - allocOptCost len fi si

theorem minTlvCost_mono {a b : Nat} (h : a ≤ b) : minTlvCost a ≤ minTlvCost b := by
  unfold minTlvCost; split <;> split <;> omega

theorem minTlvCost_sub_ge {a b : Nat} (hb : 0 < b) (h : b ≤ a) :
    a - b ≤ minTlvCost a - minTlvCost b := by
  unfold minTlvCost
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  simp only [ha0, hb0, ↓reduceIte]
  have hdiv : (b - 1) / 255 ≤ (a - 1) / 255 := Nat.div_le_div_right (by omega)
  omega

theorem allocOptCost_le_minTlvCost (len fi si : Nat) :
    allocOptCost len fi si ≤ minTlvCost len := by
  unfold allocOptCost allocSplit
  dsimp only
  split
  · exact minTlvCost_mono (by omega)
  · omega

theorem allocFileCost_le (len fi si : Nat) : allocFileCost len fi si ≤ fi := by
  unfold allocFileCost allocSplit; dsimp only; split <;> omega

theorem allocSnameCost_le (len fi si : Nat) : allocSnameCost len fi si ≤ si := by
  unfold allocSnameCost allocSplit; dsimp only; split <;> omega

theorem itemSaving_zero (len : Nat) : itemSaving len 0 0 = 0 := by
  unfold itemSaving allocOptCost allocSplit minTlvCost
  dsimp only
  by_cases h0 : len = 0
  · simp [h0]
  · have hpos : 0 < len := by omega
    simp [h0, hpos]

theorem itemSaving_of_eq_chunkRem {len fi si : Nat}
    (hsum : (fi - 2) + (si - 2) = chunkRem len) (hpos : 2 ≤ fi ∨ 2 ≤ si) :
    itemSaving len fi si = chunkRem len + 2 := by
  have hcr_le := chunkRem_le_self len
  have hdf : min len (fi - 2) = fi - 2 := Nat.min_eq_right (by omega)
  have hds : min (len - (fi - 2)) (si - 2) = si - 2 := Nat.min_eq_right (by omega)
  unfold itemSaving allocOptCost allocSplit
  dsimp only
  rw [hdf, hds]
  have hol : len - (fi - 2) - (si - 2) = len - chunkRem len := by omega
  rw [hol]
  by_cases h0 : len = 0
  · subst h0
    have hcr0 : chunkRem 0 = 0 := rfl
    rw [hcr0]
    have hfalse : ¬ (0 < 0 - 0 ∨ (0 = 0 ∧ fi < 2 ∧ si < 2)) := by omega
    rw [ite_eq_right hfalse]
    rfl
  · by_cases hle : len ≤ 255
    · have hcr : chunkRem len = len := by unfold chunkRem; simp [h0]; omega
      rw [hcr]
      have hfalse : ¬ (0 < len - len ∨ (len = 0 ∧ fi < 2 ∧ si < 2)) := by omega
      rw [ite_eq_right hfalse]
      unfold minTlvCost
      simp only [h0, ↓reduceIte]
      have : (len - 1) / 255 = 0 := by omega
      omega
    · have hgt : 255 < len := by omega
      have hcr : chunkRem len = (len - 1) % 255 + 1 := by unfold chunkRem; simp [h0]
      have hpos_ol : 0 < len - chunkRem len := by omega
      simp only [hpos_ol, true_or, ↓reduceIte]
      unfold minTlvCost
      have hne1 : len - chunkRem len ≠ 0 := by omega
      simp only [h0, hne1, ↓reduceIte]
      omega

theorem itemSaving_dp_file (len : Nat) : itemSaving len (chunkRem len + 2) 0 = chunkRem len + 2 :=
  itemSaving_of_eq_chunkRem (by omega) (Or.inl (by omega))

theorem itemSaving_dp_sname (len : Nat) : itemSaving len 0 (chunkRem len + 2) = chunkRem len + 2 :=
  itemSaving_of_eq_chunkRem (by omega) (Or.inr (by omega))

theorem itemSaving_expand_general {len fi si df ds : Nat}
    (hgt : 255 < len)
    (hfi : df > 0 → 2 ≤ fi) (hsi : ds > 0 → 2 ≤ si)
    (hbase : (fi - 2) + (si - 2) = chunkRem len)
    (hsmall : (fi + df - 2) + (si + ds - 2) ≤ 186) :
    itemSaving len (fi + df) (si + ds) = itemSaving len fi si + df + ds := by
  have h0 : len ≠ 0 := by omega
  have hcr : chunkRem len = (len - 1) % 255 + 1 := by unfold chunkRem; simp [h0]
  have hpos : 2 ≤ fi ∨ 2 ≤ si := by
    by_contra h; push Not at h; omega
  have hbase_sav := itemSaving_of_eq_chunkRem hbase hpos
  rw [hbase_sav]
  have hsum_new : (fi + df - 2) + (si + ds - 2) = chunkRem len + df + ds := by
    by_cases hdf0 : df = 0 <;> by_cases hds0 : ds = 0
    · omega
    · have := hsi (by omega); omega
    · have := hfi (by omega); omega
    · have := hfi (by omega); have := hsi (by omega); omega
  have h1 : min len (fi + df - 2) = fi + df - 2 := Nat.min_eq_right (by omega)
  have h2 : min (len - (fi + df - 2)) (si + ds - 2) = si + ds - 2 := Nat.min_eq_right (by omega)
  unfold itemSaving allocOptCost allocSplit
  dsimp only
  rw [h1, h2]
  have hol : len - (fi + df - 2) - (si + ds - 2) = len - chunkRem len - df - ds := by omega
  have hpos_ol : 0 < len - chunkRem len - df - ds := by omega
  rw [hol]
  simp only [hpos_ol, true_or, ↓reduceIte]
  unfold minTlvCost
  have hne1 : len - chunkRem len - df - ds ≠ 0 := by omega
  simp only [h0, hne1, ↓reduceIte]
  omega

theorem itemSaving_greedy_file_empty {si : Nat} (hsi : si < 2) :
    itemSaving 0 2 si = itemSaving 0 0 si + 2 := by
  unfold itemSaving allocOptCost allocSplit minTlvCost; dsimp only; simp [hsi]

theorem itemSaving_greedy_file_full {len si rf : Nat}
    (hrem_pos : 0 < len - (si - 2)) (hle : len - (si - 2) ≤ rf - 2) :
    itemSaving len (len - (si - 2) + 2) si ≥ itemSaving len 0 si + (len - (si - 2) + 2) := by
  have h0 : len ≠ 0 := by omega
  have h1 : min len (len - (si - 2) + 2 - 2) = len - (si - 2) := Nat.min_eq_right (by omega)
  have h2 : min (len - (len - (si - 2))) (si - 2) = si - 2 := Nat.min_eq_right (by omega)
  have h3 : min len (0 - 2) = 0 := by simp
  have h4 : min (len - 0) (si - 2) = si - 2 := Nat.min_eq_right (by omega)
  unfold itemSaving allocOptCost allocSplit
  dsimp only
  rw [h1, h2, h3, h4]
  have hzero : len - (len - (si - 2)) - (si - 2) = 0 := by omega
  have hnot : ¬ (0 < 0 ∨ (len = 0 ∧ len - (si - 2) + 2 < 2 ∧ si < 2)) := by omega
  rw [hzero]
  simp only [hnot, ↓reduceIte, Nat.sub_zero, hrem_pos, true_or]
  have hle_c := minTlvCost_mono (a := len - (si - 2)) (b := len) (by omega)
  have hge_c : len - (si - 2) + 2 ≤ minTlvCost (len - (si - 2)) := by
    unfold minTlvCost
    have : len - (si - 2) ≠ 0 := by omega
    simp only [this, ↓reduceIte]; omega
  omega

theorem itemSaving_greedy_file_part {len si rf : Nat}
    (hrf : 3 ≤ rf) (hgt : rf - 2 < len - (si - 2)) :
    itemSaving len rf si ≥ itemSaving len 0 si + (rf - 2) := by
  have h1 : min len (rf - 2) = rf - 2 := Nat.min_eq_right (by omega)
  have h2 : min (len - (rf - 2)) (si - 2) = si - 2 := Nat.min_eq_right (by omega)
  have h3 : min len (0 - 2) = 0 := by simp
  have h4 : min (len - 0) (si - 2) = si - 2 := Nat.min_eq_right (by omega)
  unfold itemSaving allocOptCost allocSplit
  dsimp only
  rw [h1, h2, h3, h4]
  have hpos1 : 0 < len - (rf - 2) - (si - 2) := by omega
  have hpos0 : 0 < len - 0 - (si - 2) := by omega
  simp only [hpos1, hpos0, true_or, ↓reduceIte]
  have hsub := minTlvCost_sub_ge (a := len - 0 - (si - 2)) (b := len - (rf - 2) - (si - 2)) hpos1 (by omega)
  have hle0 := minTlvCost_mono (a := len - 0 - (si - 2)) (b := len) (by omega)
  have hle1 := minTlvCost_mono (a := len - (rf - 2) - (si - 2)) (b := len - 0 - (si - 2)) (by omega)
  omega

theorem itemSaving_greedy_sname_empty {fi : Nat} (hfi : fi < 2) :
    itemSaving 0 fi 2 = itemSaving 0 fi 0 + 2 := by
  unfold itemSaving allocOptCost allocSplit minTlvCost; dsimp only; simp [hfi]

theorem itemSaving_greedy_sname_full {len fi rs : Nat}
    (hrem_pos : 0 < len - (fi - 2)) (hle : len - (fi - 2) ≤ rs - 2) :
    itemSaving len fi (len - (fi - 2) + 2) ≥ itemSaving len fi 0 + (len - (fi - 2) + 2) := by
  have h0 : len ≠ 0 := by omega
  have h1 : min len (fi - 2) = fi - 2 := Nat.min_eq_right (by omega)
  have h2 : min (len - (fi - 2)) (len - (fi - 2) + 2 - 2) = len - (fi - 2) := by simp
  have h3 : min (len - (fi - 2)) (0 - 2) = 0 := by simp
  unfold itemSaving allocOptCost allocSplit
  dsimp only
  rw [h1, h2, h3]
  have hzero : len - (fi - 2) - (len - (fi - 2)) = 0 := by omega
  have hnot : ¬ (0 < 0 ∨ (len = 0 ∧ fi < 2 ∧ len - (fi - 2) + 2 < 2)) := by omega
  rw [hzero]
  simp only [hnot, ↓reduceIte, Nat.sub_zero, hrem_pos, true_or]
  have hle_c := minTlvCost_mono (a := len - (fi - 2)) (b := len) (by omega)
  have hge_c : len - (fi - 2) + 2 ≤ minTlvCost (len - (fi - 2)) := by
    unfold minTlvCost
    have : len - (fi - 2) ≠ 0 := by omega
    simp only [this, ↓reduceIte]; omega
  omega

theorem itemSaving_greedy_sname_part {len fi rs : Nat}
    (hrs : 3 ≤ rs) (hgt : rs - 2 < len - (fi - 2)) :
    itemSaving len fi rs ≥ itemSaving len fi 0 + (rs - 2) := by
  have h1 : min len (fi - 2) = fi - 2 := Nat.min_eq_right (by omega)
  have h2 : min (len - (fi - 2)) (rs - 2) = rs - 2 := Nat.min_eq_right (by omega)
  have h3 : min (len - (fi - 2)) (0 - 2) = 0 := by simp
  unfold itemSaving allocOptCost allocSplit
  dsimp only
  rw [h1, h2, h3]
  have hpos1 : 0 < len - (fi - 2) - (rs - 2) := by omega
  have hpos0 : 0 < len - (fi - 2) - 0 := by omega
  simp only [hpos1, hpos0, true_or, ↓reduceIte]
  have hsub := minTlvCost_sub_ge (a := len - (fi - 2) - 0) (b := len - (fi - 2) - (rs - 2)) hpos1 (by omega)
  have hle0 := minTlvCost_mono (a := len - (fi - 2) - 0) (b := len) (by omega)
  have hle1 := minTlvCost_mono (a := len - (fi - 2) - (rs - 2)) (b := len - (fi - 2) - 0) (by omega)
  omega

/-! ### Aggregated costs and savings over `[0 .. n)` -/

def baseOptCost (options : Slice dhcp.OptionEntry) (n : Nat) : Nat :=
  (List.range n).foldl (fun acc j =>
    if h : j < options.val.length then
      let oe := options.val[j]'h
      if oe.code != 52#u8 then acc + minTlvCost oe.len.val else acc
    else acc) 0

def totalSaving (options : Slice dhcp.OptionEntry) (af as_ : Array U8 256#usize) (n : Nat) : Nat :=
  (List.range n).foldl (fun acc j =>
    if h : j < options.val.length then
      let oe := options.val[j]'h
      if oe.code != 52#u8 then
        acc + itemSaving oe.len.val (af.val.getD j 0#u8).val (as_.val.getD j 0#u8).val
      else acc
    else acc) 0

theorem baseOptCost_zero (options : Slice dhcp.OptionEntry) : baseOptCost options 0 = 0 := rfl

theorem baseOptCost_succ (options : Slice dhcp.OptionEntry) (n : Nat) (hn : n < options.val.length) :
    baseOptCost options (n + 1) = baseOptCost options n +
      if (options.val[n]'hn).code != 52#u8 then minTlvCost (options.val[n]'hn).len.val else 0 := by
  unfold baseOptCost
  rw [List.range_succ, List.foldl_append]
  dsimp only [List.foldl]
  simp only [hn, ↓reduceDIte]
  split <;> omega

theorem totalSaving_zero (options : Slice dhcp.OptionEntry) (af as_ : Array U8 256#usize) :
    totalSaving options af as_ 0 = 0 := rfl

theorem totalSaving_succ (options : Slice dhcp.OptionEntry) (af as_ : Array U8 256#usize)
    (n : Nat) (hn : n < options.val.length) :
    totalSaving options af as_ (n + 1) = totalSaving options af as_ n +
      if (options.val[n]'hn).code != 52#u8 then
        itemSaving (options.val[n]'hn).len.val (af.val.getD n 0#u8).val (as_.val.getD n 0#u8).val
      else 0 := by
  unfold totalSaving
  rw [List.range_succ, List.foldl_append]
  dsimp only [List.foldl]
  simp only [hn, ↓reduceDIte]
  split <;> omega

theorem totalSaving_eq_of_eq (options : Slice dhcp.OptionEntry) (af1 as1 af2 as2 : Array U8 256#usize)
    (n : Nat) (hn : n ≤ options.val.length)
    (h : ∀ j < n, af1.val.getD j 0#u8 = af2.val.getD j 0#u8 ∧ as1.val.getD j 0#u8 = as2.val.getD j 0#u8) :
    totalSaving options af1 as1 n = totalSaving options af2 as2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [totalSaving_succ _ _ _ n (by omega), totalSaving_succ _ _ _ n (by omega),
        ih (by omega) (fun j hj => h j (by omega)), (h n (by omega)).1, (h n (by omega)).2]

theorem totalSaving_update_at (options : Slice dhcp.OptionEntry)
    (af as_ af' as_' : Array U8 256#usize) (k : Nat) (n : Nat)
    (hk : k < n) (hn : n ≤ options.val.length)
    (h52 : (options.val[k]'(by omega)).code ≠ 52#u8)
    (hother : ∀ j < n, j ≠ k → af'.val.getD j 0#u8 = af.val.getD j 0#u8 ∧ as_'.val.getD j 0#u8 = as_.val.getD j 0#u8) :
    totalSaving options af' as_' n +
      itemSaving (options.val[k]'(by omega)).len.val (af.val.getD k 0#u8).val (as_.val.getD k 0#u8).val =
    totalSaving options af as_ n +
      itemSaving (options.val[k]'(by omega)).len.val (af'.val.getD k 0#u8).val (as_'.val.getD k 0#u8).val := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [totalSaving_succ _ _ _ n (by omega), totalSaving_succ _ _ _ n (by omega)]
    by_cases hkn : k = n
    · subst hkn
      have hpre := totalSaving_eq_of_eq options af' as_' af as_ k (by omega)
        (fun j hj => hother j (by omega) (by omega))
      have hb : ((options.val[k]'(by omega)).code != 52#u8) = true := bne_iff_ne.mpr h52
      rw [hpre, hb]; simp only [↓reduceIte]; omega
    · have hot := hother n (by omega) (Ne.symm hkn)
      have hih := ih (by omega) (by omega) h52 (fun j hj hjk => hother j (by omega) hjk)
      rw [hot.1, hot.2]; omega

/-- Prefix version of `allocatedCosts` matching `baseOptCost` and `totalSaving`. -/
private def allocCostsPrefix (options : Slice dhcp.OptionEntry)
    (af as_ : Array U8 256#usize) (n : Nat) : Nat × Nat × Nat :=
  (List.range n).foldl (fun acc d =>
    if h : d < options.val.length then
      let e := options.val[d]'h
      if e.code != 52#u8 then
        let fi := (af.val.getD d 0#u8).val
        let si := (as_.val.getD d 0#u8).val
        (acc.1 + allocOptCost e.len.val fi si,
         acc.2.1 + allocFileCost e.len.val fi si,
         acc.2.2 + allocSnameCost e.len.val fi si)
      else acc
    else acc) (0, 0, 0)

private theorem allocCostsPrefix_full (options : Slice dhcp.OptionEntry) (af as_ : Array U8 256#usize) :
    allocCostsPrefix options af as_ options.val.length = allocatedCosts options af as_ 0 := by
  unfold allocCostsPrefix allocatedCosts
  simp

private theorem allocCostsPrefix_succ (options : Slice dhcp.OptionEntry) (af as_ : Array U8 256#usize)
    (n : Nat) (hn : n < options.val.length) :
    let p := allocCostsPrefix options af as_ n
    let e := options.val[n]'hn
    allocCostsPrefix options af as_ (n + 1) =
      if e.code != 52#u8 then
        let fi := (af.val.getD n 0#u8).val
        let si := (as_.val.getD n 0#u8).val
        (p.1 + allocOptCost e.len.val fi si,
         p.2.1 + allocFileCost e.len.val fi si,
         p.2.2 + allocSnameCost e.len.val fi si)
      else p := by
  unfold allocCostsPrefix
  rw [List.range_succ, List.foldl_append]
  dsimp only [List.foldl]
  simp only [hn, ↓reduceDIte]

theorem allocatedCosts_rel (options : Slice dhcp.OptionEntry) (af as_ : Array U8 256#usize) :
    (allocatedCosts options af as_ 0).1 + totalSaving options af as_ options.val.length =
      baseOptCost options options.val.length ∧
    (allocatedCosts options af as_ 0).2.1 ≤ sumPrefix af options.val.length ∧
    (allocatedCosts options af as_ 0).2.2 ≤ sumPrefix as_ options.val.length ∧
    ((allocatedCosts options af as_ 0).1 = 0 ↔
      ∀ j (hj : j < options.val.length), (options.val[j]'hj).code ≠ 52#u8 →
        allocOptCost (options.val[j]'hj).len.val (af.val.getD j 0#u8).val (as_.val.getD j 0#u8).val = 0) := by
  rw [← allocCostsPrefix_full]
  suffices h : ∀ n (hn : n ≤ options.val.length),
      (allocCostsPrefix options af as_ n).1 + totalSaving options af as_ n = baseOptCost options n ∧
      (allocCostsPrefix options af as_ n).2.1 ≤ sumPrefix af n ∧
      (allocCostsPrefix options af as_ n).2.2 ≤ sumPrefix as_ n ∧
      ((allocCostsPrefix options af as_ n).1 = 0 ↔
        ∀ j (hj : j < n), (options.val[j]'(by omega)).code ≠ 52#u8 →
          allocOptCost (options.val[j]'(by omega)).len.val (af.val.getD j 0#u8).val (as_.val.getD j 0#u8).val = 0) by
    exact h options.val.length (le_refl _)
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨rfl, le_refl _, le_refl _, ⟨fun _ j hj => by omega, fun _ => rfl⟩⟩
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    have hlt : n < options.val.length := by omega
    rw [allocCostsPrefix_succ options af as_ n hlt, totalSaving_succ options af as_ n hlt,
        baseOptCost_succ options n hlt, sumPrefix_succ af n, sumPrefix_succ as_ n]
    set e := options.val[n]'hlt
    cases h52 : (e.code != 52#u8) with
    | true =>
      have hne52 : e.code ≠ 52#u8 := bne_iff_ne.mp h52
      simp only [↓reduceIte]
      have hle := allocOptCost_le_minTlvCost e.len.val (af.val.getD n 0#u8).val (as_.val.getD n 0#u8).val
      have hfl := allocFileCost_le e.len.val (af.val.getD n 0#u8).val (as_.val.getD n 0#u8).val
      have hsl := allocSnameCost_le e.len.val (af.val.getD n 0#u8).val (as_.val.getD n 0#u8).val
      refine ⟨by unfold itemSaving; omega, by omega, by omega, ?_⟩
      constructor
      · intro hz j hj hc
        by_cases hjn : j = n
        · subst hjn; dsimp only [e] at hz; omega
        · exact h4.mp (by omega) j (by omega) hc
      · intro hall
        have hn0 := hall n (by omega) hne52
        have hpre0 := h4.mpr (fun j hj hc => hall j (by omega) hc)
        dsimp only [e]; omega
    | false =>
      have heq52 : e.code = 52#u8 := by
        by_contra h; exact absurd (bne_iff_ne.mpr h) (by rw [h52]; decide)
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨by omega, by omega, by omega, ?_⟩
      constructor
      · intro hz j hj hc
        by_cases hjn : j = n
        · subst hjn; exact absurd heq52 hc
        · exact h4.mp hz j (by omega) hc
      · intro hall
        exact h4.mpr (fun j hj hc => hall j (by omega) hc)

/-! ### `expand_long` specification -/

/-- State after DP backtracking + optional split item (input to `expand_long`). -/
structure PreExpandOk (options : Slice dhcp.OptionEntry)
    (af as_ : Array U8 256#usize) (rem_f rem_s f_cap s_cap : Nat) : Prop where
  items : ∀ j (hj : j < options.val.length),
    let oe := options.val[j]'hj
    let fj := (af.val.getD j 0#u8).val
    let sj := (as_.val.getD j 0#u8).val
    if oe.code = 52#u8 then fj = 0 ∧ sj = 0
    else
      (fj = 0 ∧ sj = 0) ∨
      ((fj = 0 ∨ 2 ≤ fj) ∧ (sj = 0 ∨ 2 ≤ sj) ∧ (2 ≤ fj ∨ 2 ≤ sj) ∧
        (fj - 2) + (sj - 2) = chunkRem oe.len.val)
  sum_f : sumPrefix af options.val.length + rem_f = f_cap
  sum_s : sumPrefix as_ options.val.length + rem_s = s_cap

/-- State invariant preserved by `expand_long_loop` up to index `i`. -/
structure ExpandInv (options : Slice dhcp.OptionEntry)
    (af as_ : Array U8 256#usize) (rem_f rem_s f_cap s_cap i : Nat) : Prop where
  items : ∀ j (hj : j < options.val.length),
    let oe := options.val[j]'hj
    let fj := (af.val.getD j 0#u8).val
    let sj := (as_.val.getD j 0#u8).val
    if oe.code = 52#u8 then fj = 0 ∧ sj = 0
    else if j < i then
      (fj = 0 ∧ sj = 0) ∨
      ((fj = 0 ∨ 2 ≤ fj) ∧ (sj = 0 ∨ 2 ≤ sj) ∧ (2 ≤ fj ∨ 2 ≤ sj) ∧
        chunkRem oe.len.val ≤ (fj - 2) + (sj - 2))
    else
      (fj = 0 ∧ sj = 0) ∨
      ((fj = 0 ∨ 2 ≤ fj) ∧ (sj = 0 ∨ 2 ≤ sj) ∧ (2 ≤ fj ∨ 2 ≤ sj) ∧
        (fj - 2) + (sj - 2) = chunkRem oe.len.val)
  sum_f : sumPrefix af options.val.length + rem_f = f_cap
  sum_s : sumPrefix as_ options.val.length + rem_s = s_cap
  no_long_f : rem_f > 0 → ∀ j (_hj : j < i) (hjo : j < options.val.length),
    (options.val[j]'hjo).len.val > 255 → (af.val.getD j 0#u8).val = 0
  no_long_s : rem_s > 0 → ∀ j (_hj : j < i) (hjo : j < options.val.length),
    (options.val[j]'hjo).len.val > 255 → (as_.val.getD j 0#u8).val = 0

theorem sumPrefix_getD_le (a : Array U8 256#usize) (n j : Nat) (hj : j < n) :
    (a.val.getD j 0#u8).val ≤ sumPrefix a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumPrefix_succ]
    by_cases hjn : j = n
    · subst hjn; omega
    · have := ih (by omega); omega

private theorem expand_long_loop_spec (options : Slice dhcp.OptionEntry)
    (f_cap s_cap : Nat) (hn : options.val.length ≤ 256)
    (hf_cap : f_cap ≤ 127) (hs_cap : s_cap ≤ 63) :
    ∀ k (rem_f rem_s : Usize) (af as_ : Array U8 256#usize) (i : Usize),
      options.val.length - i.val = k → i.val ≤ options.val.length →
      ExpandInv options af as_ rem_f.val rem_s.val f_cap s_cap i.val →
      ∃ rem_f' rem_s' af' as_',
        dhcp.expand_long_loop options rem_f rem_s af as_ i = ok (rem_f', rem_s', af', as_') ∧
        ExpandInv options af' as_' rem_f'.val rem_s'.val f_cap s_cap options.val.length ∧
        rem_f'.val ≤ rem_f.val ∧ rem_s'.val ≤ rem_s.val ∧
        totalSaving options af' as_' options.val.length + rem_f'.val + rem_s'.val =
          totalSaving options af as_ options.val.length + rem_f.val + rem_s.val ∧
        (∀ j < options.val.length,
          (af.val.getD j 0#u8).val ≤ (af'.val.getD j 0#u8).val ∧
          (as_.val.getD j 0#u8).val ≤ (as_'.val.getD j 0#u8).val) := by
  intro k
  induction k with
  | zero =>
    intro rem_f rem_s af as_ i hk hi hinv
    rw [dhcp.expand_long_loop]
    have heq : i.val = options.val.length := by omega
    have hnot : ¬ (i < Slice.len options) := by change ¬ (i.val < options.val.length); omega
    simp only [hnot, ↓reduceIte]
    exact ⟨rem_f, rem_s, af, as_, rfl, heq ▸ hinv, le_refl _, le_refl _, rfl, fun _ _ => ⟨le_refl _, le_refl _⟩⟩
  | succ k ih =>
    intro rem_f rem_s af as_ i hk hi hinv
    have hlt : i.val < options.val.length := by omega
    have hlt_u : i < Slice.len options := hlt
    rw [dhcp.expand_long_loop]
    simp only [hlt_u, ↓reduceIte, slice_idx options i hlt, bind_ok]
    set oe := options.val[i.val]'hlt
    obtain ⟨i_next, hinext, hinextv⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hinextv' : i_next.val = i.val + 1 := by simpa using hinextv
    have hfi_le : (af.val.getD i.val 0#u8).val ≤ sumPrefix af options.val.length :=
      sumPrefix_getD_le af options.val.length i.val hlt
    have hsi_le : (as_.val.getD i.val 0#u8).val ≤ sumPrefix as_ options.val.length :=
      sumPrefix_getD_le as_ options.val.length i.val hlt
    have hitem_i := hinv.items i.val hlt
    have hsum_f := hinv.sum_f
    have hsum_s := hinv.sum_s
    -- Helper when neither af nor as_ changes at index i
    have hnoop : (rem_f.val > 0 → oe.len.val > 255 → (af.val.getD i.val 0#u8).val = 0) →
        (rem_s.val > 0 → oe.len.val > 255 → (as_.val.getD i.val 0#u8).val = 0) →
        ExpandInv options af as_ rem_f.val rem_s.val f_cap s_cap (i.val + 1) := by
      intro hnf hns
      refine ⟨fun j hj => ?_, hsum_f, hsum_s, ?_, ?_⟩
      · have hj0 := hinv.items j hj
        by_cases h52 : (options.val[j]'hj).code = 52#u8
        · simpa [h52] using hj0
        · simp only [h52, ↓reduceIte] at hj0 ⊢
          by_cases hlt1 : j < i.val
          · have hlt2 : j < i.val + 1 := by omega
            simpa [hlt1, hlt2] using hj0
          · by_cases hji : j = i.val
            · subst hji
              have h1 : ¬ (i.val < i.val) := by omega
              have h2 : i.val < i.val + 1 := by omega
              simp only [h1, ↓reduceIte] at hj0
              simp only [h2, ↓reduceIte]
              rcases hj0 with h0 | ⟨hf0, hs0, hp, heq⟩
              · exact Or.inl h0
              · exact Or.inr ⟨hf0, hs0, hp, by omega⟩
            · have h1 : ¬ (j < i.val) := by omega
              have h2 : ¬ (j < i.val + 1) := by omega
              simpa [h1, h2] using hj0
      · intro hrf j hj hjo hgt
        by_cases hji : j = i.val
        · subst hji; exact hnf hrf hgt
        · exact hinv.no_long_f hrf j (by omega) hjo hgt
      · intro hrs j hj hjo hgt
        by_cases hji : j = i.val
        · subst hji; exact hns hrs hgt
        · exact hinv.no_long_s hrs j (by omega) hjo hgt
    by_cases hgt : oe.len > 255#usize
    · have hgt' : oe.len.val > 255 := hgt
      simp only [hgt, ↓reduceIte, array_idx af i (by simp; omega), bind_ok]
      set fi8 := af.val[i.val]'(by rw [af.property]; simp; omega)
      have hfi8_eq : fi8 = af.val.getD i.val 0#u8 := by
        rw [List.getD_eq_getElem _ _ (by rw [af.property]; simp; omega)]
      by_cases hrf : (rem_f > 0#usize) && (fi8 >= 2#u8)
      · simp only [hrf, ↓reduceIte, lift, bind_ok]
        have hrf' : 0 < rem_f.val ∧ 2 ≤ fi8.val := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrf
          exact ⟨hrf.1, hrf.2⟩
        have hne52 : (options.val[i.val]'hlt).code ≠ 52#u8 := by
          intro h52; simp only [h52, ↓reduceIte, ← hfi8_eq] at hitem_i; omega
        have hnot_lt : ¬ (i.val < i.val) := by omega
        simp only [hne52, hnot_lt, ↓reduceIte, ← hfi8_eq] at hitem_i
        have hbase : (fi8.val = 0 ∨ 2 ≤ fi8.val) ∧
            ((as_.val.getD i.val 0#u8).val = 0 ∨ 2 ≤ (as_.val.getD i.val 0#u8).val) ∧
            (2 ≤ fi8.val ∨ 2 ≤ (as_.val.getD i.val 0#u8).val) ∧
            (fi8.val - 2) + ((as_.val.getD i.val 0#u8).val - 2) = chunkRem oe.len.val := by
          rcases hitem_i with h0 | h1
          · omega
          · exact h1
        have hrf8v : (UScalar.cast .U8 rem_f).val = rem_f.val := cast_u8_of_usize_val rem_f (by omega)
        obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec (U8.add_spec (x := fi8) (y := UScalar.cast .U8 rem_f) (by scalar_tac))
        have hi4v' : i4.val = fi8.val + rem_f.val := by simpa [hrf8v] using hi4v
        obtain ⟨_, back, hmut, _, hback⟩ := array_index_mut_ok af i (by simp; omega)
        rw [hi4, bind_ok, hmut, bind_ok₂, array_idx as_ i (by simp; omega), bind_ok]
        set si8 := as_.val[i.val]'(by rw [as_.property]; simp; omega)
        have hsi8_eq : si8 = as_.val.getD i.val 0#u8 := by
          rw [List.getD_eq_getElem _ _ (by rw [as_.property]; simp; omega)]
        set af1 := back i4
        have haf1v : af1.val = af.val.set i.val i4 := hback i4
        have haf1_i : af1.val.getD i.val 0#u8 = i4 := by
          rw [List.getD_eq_getElem _ _ (by rw [af1.property]; simp; omega)]; simp [haf1v]
        have haf1_other : ∀ j < 256, j ≠ i.val → af1.val.getD j 0#u8 = af.val.getD j 0#u8 := by
          intro j hj hne
          rw [List.getD_eq_getElem _ _ (by rw [af1.property]; simp; omega),
              List.getD_eq_getElem _ _ (by rw [af.property]; simp; omega)]
          simp only [haf1v]; exact List.getElem_set_ne (Ne.symm hne) _
        have hsum_f1 : sumPrefix af1 options.val.length = f_cap := by
          have := sumPrefix_update_lt af af1 i i4 options.val.length hlt hn haf1v
          rw [← hfi8_eq] at this; omega
        by_cases hrs : (rem_s > 0#usize) && (si8 >= 2#u8)
        · simp only [hrs, ↓reduceIte]
          have hrs' : 0 < rem_s.val ∧ 2 ≤ si8.val := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hrs
            exact ⟨hrs.1, hrs.2⟩
          have hrs8v : (UScalar.cast .U8 rem_s).val = rem_s.val := cast_u8_of_usize_val rem_s (by omega)
          obtain ⟨i7, hi7, hi7v⟩ := Library.ok_of_spec (U8.add_spec (x := si8) (y := UScalar.cast .U8 rem_s) (by scalar_tac))
          have hi7v' : i7.val = si8.val + rem_s.val := by simpa [hrs8v] using hi7v
          obtain ⟨as1, has1, has1v⟩ := array_update_ok as_ i i7 (by simp; omega)
          rw [hi7, bind_ok, has1, bind_ok, hinext, bind_ok]
          have has1_i : as1.val.getD i.val 0#u8 = i7 := by
            rw [List.getD_eq_getElem _ _ (by rw [as1.property]; simp; omega)]; simp [has1v]
          have has1_other : ∀ j < 256, j ≠ i.val → as1.val.getD j 0#u8 = as_.val.getD j 0#u8 := by
            intro j hj hne
            rw [List.getD_eq_getElem _ _ (by rw [as1.property]; simp; omega),
                List.getD_eq_getElem _ _ (by rw [as_.property]; simp; omega)]
            simp only [has1v]; exact List.getElem_set_ne (Ne.symm hne) _
          have hsum_s1 : sumPrefix as1 options.val.length = s_cap := by
            have := sumPrefix_update_lt as_ as1 i i7 options.val.length hlt hn has1v
            rw [← hsi8_eq] at this; omega
          have hinv1 : ExpandInv options af1 as1 0 0 f_cap s_cap (i.val + 1) := by
            refine ⟨fun j hj => ?_, by omega, by omega, fun h => by omega, fun h => by omega⟩
            by_cases hji : j = i.val
            · subst hji
              simp only [hne52, Nat.lt_succ_self, ↓reduceIte, haf1_i, has1_i, hi4v', hi7v']
              exact Or.inr ⟨Or.inr (by omega), Or.inr (by omega), Or.inl (by omega), by dsimp only [oe] at hbase; rw [← hsi8_eq] at hbase; omega⟩
            · have hj0 := hinv.items j hj
              rw [haf1_other j (by omega) hji, has1_other j (by omega) hji]
              by_cases h52 : (options.val[j]'hj).code = 52#u8
              · simpa [h52] using hj0
              · simp only [h52, ↓reduceIte] at hj0 ⊢
                by_cases hlt1 : j < i.val
                · have hlt2 : j < i.val + 1 := by omega
                  simpa [hlt1, hlt2] using hj0
                · have h2 : ¬ (j < i.val + 1) := by omega
                  simpa [hlt1, h2] using hj0
          obtain ⟨rf', rs', af', as_', hrec, hinv', hrfm, hrsm, hsav', hmon'⟩ :=
            ih 0#usize 0#usize af1 as1 i_next (by omega) (by omega) (by simpa [hinextv'] using hinv1)
          refine ⟨rf', rs', af', as_', hrec, hinv', by simp at hrfm; omega, by simp at hrsm; omega, ?_, ?_⟩
          · have hdt := totalSaving_update_at options af as_ af1 as1 i.val options.val.length hlt (le_refl _) hne52
              (fun j hj hne => ⟨haf1_other j (by omega) hne, has1_other j (by omega) hne⟩)
            have hfi8_le : fi8.val ≤ sumPrefix af options.val.length := by rwa [hfi8_eq]
            have hsi8_le : si8.val ≤ sumPrefix as_ options.val.length := by rwa [hsi8_eq]
            have hexp := itemSaving_expand_general (len := oe.len.val) (fi := fi8.val) (si := si8.val)
              (df := rem_f.val) (ds := rem_s.val) hgt' (fun _ => hrf'.2) (fun _ => hrs'.2)
              (by rw [← hsi8_eq] at hbase; exact hbase.2.2.2) (by omega)
            dsimp only [oe] at hexp
            rw [haf1_i, has1_i, hi4v', hi7v', ← hfi8_eq, ← hsi8_eq] at hdt
            simp only [UScalar.ofNatCore_val_eq] at hsav'
            omega
          · intro j hj
            have hm := hmon' j hj
            by_cases hji : j = i.val
            · subst hji; rw [haf1_i, has1_i, hi4v', hi7v'] at hm; rw [← hfi8_eq, ← hsi8_eq]; omega
            · rw [haf1_other j (by omega) hji, has1_other j (by omega) hji] at hm; exact hm
        · simp only [hrs, Bool.false_eq_true, ↓reduceIte, hinext, bind_ok]
          have hns : rem_s.val > 0 → (as_.val.getD i.val 0#u8).val = 0 := by
            intro hpos
            have hlt2 : si8.val < 2 := by
              by_contra hge
              apply hrs; simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by change 0 < rem_s.val; omega, by change 2 ≤ si8.val; omega⟩
            rw [hsi8_eq] at hlt2; rcases hbase.2.1 with h0 | h2 <;> [exact h0; omega]
          have hinv1 : ExpandInv options af1 as_ 0 rem_s.val f_cap s_cap (i.val + 1) := by
            refine ⟨fun j hj => ?_, by omega, hsum_s, fun h => by omega, ?_⟩
            · by_cases hji : j = i.val
              · subst hji
                simp only [hne52, Nat.lt_succ_self, ↓reduceIte, haf1_i, hi4v']
                exact Or.inr ⟨Or.inr (by omega), hbase.2.1, Or.inl (by omega), by dsimp only [oe] at hbase; omega⟩
              · have hj0 := hinv.items j hj
                rw [haf1_other j (by omega) hji]
                by_cases h52 : (options.val[j]'hj).code = 52#u8
                · simpa [h52] using hj0
                · simp only [h52, ↓reduceIte] at hj0 ⊢
                  by_cases hlt1 : j < i.val
                  · have hlt2 : j < i.val + 1 := by omega
                    simpa [hlt1, hlt2] using hj0
                  · have h2 : ¬ (j < i.val + 1) := by omega
                    simpa [hlt1, h2] using hj0
            · intro hrs_pos j hj hjo hjgt
              by_cases hji : j = i.val
              · subst hji; exact hns hrs_pos
              · exact hinv.no_long_s hrs_pos j (by omega) hjo hjgt
          obtain ⟨rf', rs', af', as_', hrec, hinv', hrfm, hrsm, hsav', hmon'⟩ :=
            ih 0#usize rem_s af1 as_ i_next (by omega) (by omega) (by simpa [hinextv'] using hinv1)
          refine ⟨rf', rs', af', as_', hrec, hinv', by simp at hrfm; omega, hrsm, ?_, ?_⟩
          · have hdt := totalSaving_update_at options af as_ af1 as_ i.val options.val.length hlt (le_refl _) hne52
              (fun j hj hne => ⟨haf1_other j (by omega) hne, rfl⟩)
            have hfi8_le : fi8.val ≤ sumPrefix af options.val.length := by rwa [hfi8_eq]
            have hsi8_le : si8.val ≤ sumPrefix as_ options.val.length := by rwa [hsi8_eq]
            have hexp := itemSaving_expand_general (len := oe.len.val) (fi := fi8.val) (si := si8.val)
              (df := rem_f.val) (ds := 0) hgt' (fun _ => hrf'.2) (fun h => by omega)
              (by rw [← hsi8_eq] at hbase; exact hbase.2.2.2) (by omega)
            dsimp only [oe] at hexp
            rw [haf1_i, hi4v', ← hfi8_eq, ← hsi8_eq] at hdt
            simp only [UScalar.ofNatCore_val_eq, Nat.add_zero] at hsav' hexp
            omega
          · intro j hj
            have hm := hmon' j hj
            by_cases hji : j = i.val
            · subst hji; rw [haf1_i, hi4v'] at hm; rw [← hfi8_eq]; omega
            · rw [haf1_other j (by omega) hji] at hm; exact hm
      · simp only [hrf, Bool.false_eq_true, ↓reduceIte, array_idx as_ i (by simp; omega), bind_ok]
        set si8 := as_.val[i.val]'(by rw [as_.property]; simp; omega)
        have hsi8_eq : si8 = as_.val.getD i.val 0#u8 := by
          rw [List.getD_eq_getElem _ _ (by rw [as_.property]; simp; omega)]
        have hnf : rem_f.val > 0 → (af.val.getD i.val 0#u8).val = 0 := by
          intro hpos
          have hlt2 : fi8.val < 2 := by
            by_contra hge
            apply hrf; simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨by change 0 < rem_f.val; omega, by change 2 ≤ fi8.val; omega⟩
          rw [← hfi8_eq]
          by_cases h52 : (options.val[i.val]'hlt).code = 52#u8
          · simp only [h52, ↓reduceIte, ← hfi8_eq] at hitem_i; exact hitem_i.1
          · have hnot_lt : ¬ (i.val < i.val) := by omega
            simp only [h52, hnot_lt, ↓reduceIte, ← hfi8_eq] at hitem_i
            rcases hitem_i with h0 | h1
            · exact h0.1
            · rcases h1.1 with h0 | h2 <;> [exact h0; omega]
        by_cases hrs : (rem_s > 0#usize) && (si8 >= 2#u8)
        · simp only [hrs, ↓reduceIte, lift, bind_ok]
          have hrs' : 0 < rem_s.val ∧ 2 ≤ si8.val := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hrs
            exact ⟨hrs.1, hrs.2⟩
          have hne52 : (options.val[i.val]'hlt).code ≠ 52#u8 := by
            intro h52; simp only [h52, ↓reduceIte, ← hsi8_eq] at hitem_i; omega
          have hnot_lt : ¬ (i.val < i.val) := by omega
          simp only [hne52, hnot_lt, ↓reduceIte, ← hfi8_eq, ← hsi8_eq] at hitem_i
          have hbase : (fi8.val = 0 ∨ 2 ≤ fi8.val) ∧ (si8.val = 0 ∨ 2 ≤ si8.val) ∧
              (2 ≤ fi8.val ∨ 2 ≤ si8.val) ∧ (fi8.val - 2) + (si8.val - 2) = chunkRem oe.len.val := by
            rcases hitem_i with h0 | h1
            · omega
            · exact h1
          have hrs8v : (UScalar.cast .U8 rem_s).val = rem_s.val := cast_u8_of_usize_val rem_s (by omega)
          obtain ⟨i5, hi5, hi5v⟩ := Library.ok_of_spec (U8.add_spec (x := si8) (y := UScalar.cast .U8 rem_s) (by scalar_tac))
          have hi5v' : i5.val = si8.val + rem_s.val := by simpa [hrs8v] using hi5v
          obtain ⟨as1, has1, has1v⟩ := array_update_ok as_ i i5 (by simp; omega)
          rw [hi5, bind_ok, has1, bind_ok, hinext, bind_ok]
          have has1_i : as1.val.getD i.val 0#u8 = i5 := by
            rw [List.getD_eq_getElem _ _ (by rw [as1.property]; simp; omega)]; simp [has1v]
          have has1_other : ∀ j < 256, j ≠ i.val → as1.val.getD j 0#u8 = as_.val.getD j 0#u8 := by
            intro j hj hne
            rw [List.getD_eq_getElem _ _ (by rw [as1.property]; simp; omega),
                List.getD_eq_getElem _ _ (by rw [as_.property]; simp; omega)]
            simp only [has1v]; exact List.getElem_set_ne (Ne.symm hne) _
          have hsum_s1 : sumPrefix as1 options.val.length = s_cap := by
            have := sumPrefix_update_lt as_ as1 i i5 options.val.length hlt hn has1v
            rw [← hsi8_eq] at this; omega
          have hinv1 : ExpandInv options af as1 rem_f.val 0 f_cap s_cap (i.val + 1) := by
            refine ⟨fun j hj => ?_, hsum_f, by omega, ?_, fun h => by omega⟩
            · by_cases hji : j = i.val
              · subst hji
                simp only [hne52, Nat.lt_succ_self, ↓reduceIte, has1_i, hi5v', ← hfi8_eq]
                exact Or.inr ⟨hbase.1, Or.inr (by omega), Or.inr (by omega), by omega⟩
              · have hj0 := hinv.items j hj
                rw [has1_other j (by omega) hji]
                by_cases h52 : (options.val[j]'hj).code = 52#u8
                · simpa [h52] using hj0
                · simp only [h52, ↓reduceIte] at hj0 ⊢
                  by_cases hlt1 : j < i.val
                  · have hlt2 : j < i.val + 1 := by omega
                    simpa [hlt1, hlt2] using hj0
                  · have h2 : ¬ (j < i.val + 1) := by omega
                    simpa [hlt1, h2] using hj0
            · intro hrf_pos j hj hjo hjgt
              by_cases hji : j = i.val
              · subst hji; exact hnf hrf_pos
              · exact hinv.no_long_f hrf_pos j (by omega) hjo hjgt
          obtain ⟨rf', rs', af', as_', hrec, hinv', hrfm, hrsm, hsav', hmon'⟩ :=
            ih rem_f 0#usize af as1 i_next (by omega) (by omega) (by simpa [hinextv'] using hinv1)
          refine ⟨rf', rs', af', as_', hrec, hinv', hrfm, by simp at hrsm; omega, ?_, ?_⟩
          · have hdt := totalSaving_update_at options af as_ af as1 i.val options.val.length hlt (le_refl _) hne52
              (fun j hj hne => ⟨rfl, has1_other j (by omega) hne⟩)
            have hfi8_le : fi8.val ≤ sumPrefix af options.val.length := by rwa [hfi8_eq]
            have hsi8_le : si8.val ≤ sumPrefix as_ options.val.length := by rwa [hsi8_eq]
            have hexp := itemSaving_expand_general (len := oe.len.val) (fi := fi8.val) (si := si8.val)
              (df := 0) (ds := rem_s.val) hgt' (fun h => by omega) (fun _ => hrs'.2) hbase.2.2.2 (by omega)
            dsimp only [oe] at hexp
            rw [has1_i, hi5v', ← hfi8_eq, ← hsi8_eq] at hdt
            simp only [UScalar.ofNatCore_val_eq, Nat.add_zero] at hsav' hexp
            omega
          · intro j hj
            have hm := hmon' j hj
            by_cases hji : j = i.val
            · subst hji; rw [has1_i, hi5v'] at hm; rw [← hsi8_eq]; omega
            · rw [has1_other j (by omega) hji] at hm; exact hm
        · simp only [hrs, Bool.false_eq_true, ↓reduceIte, hinext, bind_ok]
          have hns : rem_s.val > 0 → (as_.val.getD i.val 0#u8).val = 0 := by
            intro hpos
            have hlt2 : si8.val < 2 := by
              by_contra hge
              apply hrs; simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by change 0 < rem_s.val; omega, by change 2 ≤ si8.val; omega⟩
            rw [← hsi8_eq]
            by_cases h52 : (options.val[i.val]'hlt).code = 52#u8
            · simp only [h52, ↓reduceIte, ← hsi8_eq] at hitem_i; exact hitem_i.2
            · have hnot_lt : ¬ (i.val < i.val) := by omega
              simp only [h52, hnot_lt, ↓reduceIte, ← hsi8_eq] at hitem_i
              rcases hitem_i with h0 | h1
              · exact h0.2
              · rcases h1.2.1 with h0 | h2 <;> [exact h0; omega]
          exact ih rem_f rem_s af as_ i_next (by omega) (by omega)
            (by simpa [hinextv'] using hnoop (fun h _ => hnf h) (fun h _ => hns h))
    · have hle255 : ¬ (oe.len.val > 255) := hgt
      simp only [hgt, ↓reduceIte, hinext, bind_ok]
      exact ih rem_f rem_s af as_ i_next (by omega) (by omega)
        (by simpa [hinextv'] using hnoop (fun _ h => absurd h hle255) (fun _ h => absurd h hle255))

/-! ### `greedy_fill` specification -/

/-- State invariant preserved by `greedy_fill_loop` up to index `i`. -/
structure GreedyInv (options : Slice dhcp.OptionEntry)
    (af as_ : Array U8 256#usize) (rem_f rem_s f_cap s_cap i : Nat) : Prop where
  sum_f : sumPrefix af options.val.length + rem_f = f_cap
  sum_s : sumPrefix as_ options.val.length + rem_s = s_cap
  rem_zero_f : rem_f > 0 → ∀ j (_hj : i ≤ j) (hjo : j < options.val.length),
    let oe := options.val[j]'hjo
    let fj := (af.val.getD j 0#u8).val
    let sj := (as_.val.getD j 0#u8).val
    oe.code ≠ 52#u8 →
      allocOptCost oe.len.val fj sj > 0 → fj = 0
  rem_zero_s : rem_s > 0 → ∀ j (_hj : i ≤ j) (hjo : j < options.val.length),
    let oe := options.val[j]'hjo
    let fj := (af.val.getD j 0#u8).val
    let sj := (as_.val.getD j 0#u8).val
    oe.code ≠ 52#u8 →
      allocOptCost oe.len.val fj sj > 0 → sj = 0
  leftover_tight : ∀ j (_hj : j < i) (hjo : j < options.val.length),
    let oe := options.val[j]'hjo
    oe.code ≠ 52#u8 →
      allocOptCost oe.len.val (af.val.getD j 0#u8).val (as_.val.getD j 0#u8).val > 0 →
      rem_f ≤ 2 ∧ rem_s ≤ 2

private theorem greedyInv_of_expandInv (options : Slice dhcp.OptionEntry)
    (af as_ : Array U8 256#usize) (rem_f rem_s f_cap s_cap : Nat)
    (hinv : ExpandInv options af as_ rem_f rem_s f_cap s_cap options.val.length) :
    GreedyInv options af as_ rem_f rem_s f_cap s_cap 0 := by
  refine ⟨hinv.sum_f, hinv.sum_s, ?_, ?_, fun j hj => by omega⟩
  · dsimp only; intro hrf j _ hjo h52 hpos
    by_cases hgt : (options.val[j]'hjo).len.val > 255
    · exact hinv.no_long_f hrf j hjo hjo hgt
    · have hitem := hinv.items j hjo
      simp only [h52, hjo, ↓reduceIte] at hitem
      rcases hitem with h0 | ⟨_, _, h2, hge⟩
      · exact h0.1
      · exfalso
        have hcr : chunkRem (options.val[j]'hjo).len.val = (options.val[j]'hjo).len.val := by
          unfold chunkRem; split <;> omega
        unfold allocOptCost allocSplit at hpos; dsimp only at hpos
        split at hpos <;> omega
  · dsimp only; intro hrs j _ hjo h52 hpos
    by_cases hgt : (options.val[j]'hjo).len.val > 255
    · exact hinv.no_long_s hrs j hjo hjo hgt
    · have hitem := hinv.items j hjo
      simp only [h52, hjo, ↓reduceIte] at hitem
      rcases hitem with h0 | ⟨_, _, h2, hge⟩
      · exact h0.2
      · exfalso
        have hcr : chunkRem (options.val[j]'hjo).len.val = (options.val[j]'hjo).len.val := by
          unfold chunkRem; split <;> omega
        unfold allocOptCost allocSplit at hpos; dsimp only at hpos
        split at hpos <;> omega

private theorem greedy_file_step (options : Slice dhcp.OptionEntry)
    (f_cap s_cap : Nat) (hn : options.val.length ≤ 256)
    (hf_cap : f_cap ≤ 127)
    (rem_f rem_s : Usize) (af as_ : Array U8 256#usize) (i : Usize)
    (hlt : i.val < options.val.length)
    (hinv : GreedyInv options af as_ rem_f.val rem_s.val f_cap s_cap i.val)
    (hne52 : (options.val[i.val]'hlt).code ≠ 52#u8)
    (used rem_l : Usize)
    (husedv' : used.val = ((af.val.getD i.val 0#u8).val - 2) + ((as_.val.getD i.val 0#u8).val - 2))
    (hremlv : rem_l.val = (options.val[i.val]'hlt).len.val - used.val) :
    let oe := options.val[i.val]'hlt
    let fi8 := af.val[i.val]'(by rw [af.property]; simp; omega)
    let si8 := as_.val[i.val]'(by rw [as_.property]; simp; omega)
    let af_u : Usize := UScalar.cast .Usize fi8
    let as_u : Usize := UScalar.cast .Usize si8
    ∃ (rem_f2 : Usize) (af2 : Array U8 256#usize) (rem_l1 : Usize) (me1 : Bool),
      (if ((af_u = 0#usize) && (rem_f >= 2#usize)) && (((rem_l > 0#usize) &&
        (rem_f >= 3#usize)) || ((oe.len = 0#usize) && (¬ ((oe.len =
        0#usize) && ((af_u >= 2#usize) || (as_u >= 2#usize))))))
      then do
        let i6 ← rem_f - 2#usize
        if rem_l <= i6 then do
          let i7 ← rem_l + 2#usize
          let a ← Array.update af i (UScalar.cast .U8 i7)
          let rem_f3 ← rem_f - i7
          let b ← if oe.len = 0#usize then ok true
            else ok ((oe.len = 0#usize) && ((af_u >= 2#usize) || (as_u >= 2#usize)))
          ok (rem_f3, a, 0#usize, b)
        else do
          let a ← Array.update af i (UScalar.cast .U8 rem_f)
          let rem_l2 ← rem_l - i6
          ok (0#usize, a, rem_l2, (oe.len = 0#usize) && ((af_u >= 2#usize) || (as_u >= 2#usize)))
      else
        ok (rem_f, af, rem_l, (oe.len = 0#usize) && ((af_u >= 2#usize) || (as_u >= 2#usize)))) =
        ok (rem_f2, af2, rem_l1, me1) ∧
      rem_f2.val ≤ rem_f.val ∧
      fi8.val ≤ (af2.val.getD i.val 0#u8).val ∧
      sumPrefix af2 options.val.length + rem_f2.val = f_cap ∧
      (∀ j < 256, j ≠ i.val → af2.val.getD j 0#u8 = af.val.getD j 0#u8) ∧
      rem_l1.val = oe.len.val - ((af2.val.getD i.val 0#u8).val - 2) - (si8.val - 2) ∧
      (oe.len.val = 0 → (me1 = true ↔ (2 ≤ (af2.val.getD i.val 0#u8).val ∨ 2 ≤ si8.val))) ∧
      (allocOptCost oe.len.val (af2.val.getD i.val 0#u8).val si8.val > 0 → rem_f2.val ≤ 2) ∧
      totalSaving options af2 as_ options.val.length + (rem_f2.val - 2) ≥
        totalSaving options af as_ options.val.length + (rem_f.val - 2) := by
  dsimp only
  set oe := options.val[i.val]'hlt
  set fi8 := af.val[i.val]'(by rw [af.property]; simp; omega)
  set si8 := as_.val[i.val]'(by rw [as_.property]; simp; omega)
  have hfi8_eq : fi8 = af.val.getD i.val 0#u8 := by
    rw [List.getD_eq_getElem _ _ (by rw [af.property]; simp; omega)]
  have hsi8_eq : si8 = as_.val.getD i.val 0#u8 := by
    rw [List.getD_eq_getElem _ _ (by rw [as_.property]; simp; omega)]
  set af_u : Usize := UScalar.cast .Usize fi8
  set as_u : Usize := UScalar.cast .Usize si8
  have hafuv : af_u.val = fi8.val := cast_usize_of_u8_val fi8
  have hasuv : as_u.val = si8.val := cast_usize_of_u8_val si8
  have hsum_f := hinv.sum_f
  rw [← hfi8_eq, ← hsi8_eq] at husedv'
  split
  · rename_i hfc
    have hfc' : fi8.val = 0 ∧ 2 ≤ rem_f.val ∧
        ((0 < rem_l.val ∧ 3 ≤ rem_f.val) ∨ (oe.len.val = 0 ∧ fi8.val < 2 ∧ si8.val < 2)) := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hfc
      have hfi0 : fi8.val = 0 := by
        have h1 := (usize_eq_iff _ _).mp hfc.1.1; simp [hafuv] at h1; exact h1
      refine ⟨hfi0, hfc.1.2, ?_⟩
      rcases hfc.2 with h1 | ⟨h0, hnot⟩
      · exact Or.inl ⟨h1.1, h1.2⟩
      · have h0v : oe.len.val = 0 := by have := (usize_eq_iff _ _).mp h0; simpa using this
        refine Or.inr ⟨h0v, by omega, ?_⟩
        by_contra hge
        exact hnot ⟨h0, Or.inr (by change 2 ≤ as_u.val; omega)⟩
    obtain ⟨i6, hi6, hi6v⟩ := Library.ok_of_spec (Usize.sub_spec (x := rem_f) (y := 2#usize) (by scalar_tac))
    have hi6v' : i6.val = rem_f.val - 2 := by simpa using hi6v.1
    rw [hi6, bind_ok]
    by_cases hle : rem_l <= i6
    · have hle' : rem_l.val ≤ rem_f.val - 2 := by have : rem_l.val ≤ i6.val := hle; omega
      simp only [hle, ↓reduceIte]
      obtain ⟨i7, hi7, hi7v⟩ := Library.ok_of_spec (Usize.add_spec (x := rem_l) (y := 2#usize) (by scalar_tac))
      have hi7v' : i7.val = rem_l.val + 2 := by simpa using hi7v
      have hi8v : (UScalar.cast .U8 i7).val = rem_l.val + 2 := by
        rw [cast_u8_of_usize_val i7 (by omega), hi7v']
      obtain ⟨af2, haf2, haf2v⟩ := array_update_ok af i (UScalar.cast .U8 i7) (by simp; omega)
      obtain ⟨rf3, hrf3, hrf3v⟩ := Library.ok_of_spec (Usize.sub_spec (x := rem_f) (y := i7) (by scalar_tac))
      have hrf3v' : rf3.val = rem_f.val - (rem_l.val + 2) := by simpa [hi7v'] using hrf3v.1
      have haf2_i : (af2.val.getD i.val 0#u8).val = rem_l.val + 2 := by
        rw [List.getD_eq_getElem _ _ (by rw [af2.property]; simp; omega)]
        simp [haf2v, hi8v]
      have haf2_other : ∀ j < 256, j ≠ i.val → af2.val.getD j 0#u8 = af.val.getD j 0#u8 := by
        intro j hj hne
        rw [List.getD_eq_getElem _ _ (by rw [af2.property]; simp; omega),
            List.getD_eq_getElem _ _ (by rw [af.property]; simp; omega)]
        simp only [haf2v]; exact List.getElem_set_ne (Ne.symm hne) _
      have hsum2 : sumPrefix af2 options.val.length + rf3.val = f_cap := by
        have := sumPrefix_update_lt af af2 i (UScalar.cast .U8 i7) options.val.length hlt hn haf2v
        rw [← hfi8_eq] at this; omega
      have hdt := totalSaving_update_at options af as_ af2 as_ i.val options.val.length hlt (le_refl _) hne52
        (fun j hj hne => ⟨haf2_other j (by omega) hne, rfl⟩)
      rw [← hfi8_eq, ← hsi8_eq, haf2_i] at hdt
      have hsav_ge : itemSaving oe.len.val (rem_l.val + 2) si8.val ≥
          itemSaving oe.len.val fi8.val si8.val + (rem_l.val + 2) := by
        rw [hfc'.1]
        rcases hfc'.2.2 with ⟨hpos, _⟩ | ⟨h0, _, hsi2⟩
        · have hreml_eq : rem_l.val = oe.len.val - (si8.val - 2) := by omega
          rw [hreml_eq]
          exact itemSaving_greedy_file_full (rf := rem_f.val) (by omega) (by omega)
        · have hr0 : rem_l.val = 0 := by omega
          rw [h0, hr0]; simp only [Nat.zero_add]
          have := itemSaving_greedy_file_empty hsi2; omega
      have hcost0 : allocOptCost oe.len.val (af2.val.getD i.val 0#u8).val si8.val = 0 := by
        rw [haf2_i]; unfold allocOptCost allocSplit; dsimp only
        split
        · omega
        · rfl
      have hb_ok : ∃ me1 : Bool,
          (if oe.len = 0#usize then ok true
           else ok ((oe.len = 0#usize) && ((af_u >= 2#usize) || (as_u >= 2#usize)))) = ok me1 ∧
          (oe.len.val = 0 → (me1 = true ↔ (2 ≤ (af2.val.getD i.val 0#u8).val ∨ 2 ≤ si8.val))) := by
        by_cases h0 : oe.len = 0#usize
        · exact ⟨true, by simp [h0], fun _ => by rw [haf2_i]; simp⟩
        · have h0' : oe.len.val ≠ 0 := fun h => h0 ((usize_eq_iff _ _).mpr (by simpa using h))
          exact ⟨((oe.len = 0#usize) && ((af_u >= 2#usize) || (as_u >= 2#usize))), by simp [h0], fun h => absurd h h0'⟩
      obtain ⟨me1, hme1, hme1_iff⟩ := hb_ok
      rw [hi7, bind_ok, haf2, bind_ok, hrf3, bind_ok, hme1, bind_ok]
      dsimp only [oe] at hsav_ge
      refine ⟨rf3, af2, 0#usize, me1, rfl, by omega, by omega, hsum2, haf2_other, by rw [haf2_i]; simp; omega,
        hme1_iff, fun hpos => by omega, by omega⟩
    · have hgt' : rem_f.val - 2 < rem_l.val := by have : ¬ (rem_l.val ≤ i6.val) := hle; omega
      have hrf3 : 3 ≤ rem_f.val := by
        rcases hfc'.2.2 with ⟨_, h3⟩ | ⟨h0, _, _⟩
        · exact h3
        · omega
      simp only [hle, ↓reduceIte]
      have hi7v : (UScalar.cast .U8 rem_f).val = rem_f.val := cast_u8_of_usize_val rem_f (by omega)
      obtain ⟨af2, haf2, haf2v⟩ := array_update_ok af i (UScalar.cast .U8 rem_f) (by simp; omega)
      obtain ⟨rl2, hrl2, hrl2v⟩ := Library.ok_of_spec (Usize.sub_spec (x := rem_l) (y := i6) (by scalar_tac))
      have hrl2v' : rl2.val = rem_l.val - (rem_f.val - 2) := by simpa [hi6v'] using hrl2v.1
      have haf2_i : (af2.val.getD i.val 0#u8).val = rem_f.val := by
        rw [List.getD_eq_getElem _ _ (by rw [af2.property]; simp; omega)]
        simp [haf2v, hi7v]
      have haf2_other : ∀ j < 256, j ≠ i.val → af2.val.getD j 0#u8 = af.val.getD j 0#u8 := by
        intro j hj hne
        rw [List.getD_eq_getElem _ _ (by rw [af2.property]; simp; omega),
            List.getD_eq_getElem _ _ (by rw [af.property]; simp; omega)]
        simp only [haf2v]; exact List.getElem_set_ne (Ne.symm hne) _
      have hsum2 : sumPrefix af2 options.val.length + 0 = f_cap := by
        have := sumPrefix_update_lt af af2 i (UScalar.cast .U8 rem_f) options.val.length hlt hn haf2v
        rw [← hfi8_eq] at this; omega
      have hdt := totalSaving_update_at options af as_ af2 as_ i.val options.val.length hlt (le_refl _) hne52
        (fun j hj hne => ⟨haf2_other j (by omega) hne, rfl⟩)
      rw [← hfi8_eq, ← hsi8_eq, haf2_i] at hdt
      have hsav_ge : itemSaving oe.len.val rem_f.val si8.val ≥
          itemSaving oe.len.val fi8.val si8.val + (rem_f.val - 2) := by
        rw [hfc'.1]
        exact itemSaving_greedy_file_part hrf3 (by omega)
      dsimp only [oe] at hsav_ge
      rw [haf2, bind_ok, hrl2, bind_ok]
      refine ⟨0#usize, af2, rl2, _, rfl, by simp, by omega, by simpa using hsum2, haf2_other,
        by rw [haf2_i, hrl2v']; omega, fun h0 => by omega, fun _ => by simp, by simp; omega⟩
  · rename_i hfc_not
    refine ⟨rem_f, af, rem_l, _, rfl, le_refl _, by rw [← hfi8_eq], hsum_f, fun _ _ _ => rfl,
      by rw [← hfi8_eq]; omega, ?_, ?_, le_refl _⟩
    · intro h0
      have h0' : oe.len = 0#usize := (usize_eq_iff _ _).mpr h0
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, h0', true_and, ← hfi8_eq]
      constructor
      · rintro (h | h)
        · exact Or.inl (by change 2 ≤ af_u.val at h; omega)
        · exact Or.inr (by change 2 ≤ as_u.val at h; omega)
      · rintro (h | h)
        · exact Or.inl (by change 2 ≤ af_u.val; omega)
        · exact Or.inr (by change 2 ≤ as_u.val; omega)
    · intro hpos
      by_contra hgt2
      have hrf3 : 3 ≤ rem_f.val := by omega
      have hfi0 : fi8.val = 0 := by
        dsimp only [oe] at hpos
        rw [hfi8_eq]; exact hinv.rem_zero_f (by omega) i.val (le_refl _) hlt hne52 (by rwa [← hsi8_eq])
      apply hfc_not
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨⟨(usize_eq_iff _ _).mpr (by simpa [hafuv] using hfi0), by change 2 ≤ rem_f.val; omega⟩, ?_⟩
      by_cases hreml : 0 < rem_l.val
      · exact Or.inl ⟨hreml, by change 3 ≤ rem_f.val; omega⟩
      · right
        rw [← hfi8_eq] at hpos
        unfold allocOptCost allocSplit at hpos; dsimp only at hpos
        have hcond : oe.len.val = 0 ∧ fi8.val < 2 ∧ si8.val < 2 := by
          split at hpos
          · rename_i hor; rcases hor with h1 | h2
            · omega
            · exact h2
          · omega
        refine ⟨(usize_eq_iff _ _).mpr hcond.1, ?_⟩
        intro ht
        rcases ht.2 with h1 | h2
        · have : 2 ≤ af_u.val := h1; omega
        · have : 2 ≤ as_u.val := h2; omega

private theorem greedy_sname_step (options : Slice dhcp.OptionEntry)
    (f_cap s_cap : Nat) (hn : options.val.length ≤ 256)
    (hs_cap : s_cap ≤ 63)
    (rem_f rem_s rem_f2 rem_l1 : Usize) (af af2 as_ : Array U8 256#usize) (i : Usize)
    (me1 : Bool) (hlt : i.val < options.val.length)
    (hinv : GreedyInv options af as_ rem_f.val rem_s.val f_cap s_cap i.val)
    (hne52 : (options.val[i.val]'hlt).code ≠ 52#u8)
    (hfi_mono : (af.val.getD i.val 0#u8).val ≤ (af2.val.getD i.val 0#u8).val)
    (hreml1 : rem_l1.val = (options.val[i.val]'hlt).len.val - ((af2.val.getD i.val 0#u8).val - 2) - ((as_.val.getD i.val 0#u8).val - 2))
    (hme1_iff : (options.val[i.val]'hlt).len.val = 0 → (me1 = true ↔ (2 ≤ (af2.val.getD i.val 0#u8).val ∨ 2 ≤ (as_.val.getD i.val 0#u8).val)))
    (htight_f : allocOptCost (options.val[i.val]'hlt).len.val (af2.val.getD i.val 0#u8).val (as_.val.getD i.val 0#u8).val > 0 → rem_f2.val ≤ 2) :
    let oe := options.val[i.val]'hlt
    let si8 := as_.val[i.val]'(by rw [as_.property]; simp; omega)
    let as_u : Usize := UScalar.cast .Usize si8
    ∃ (rem_s2 : Usize) (as2 : Array U8 256#usize),
      (if ((as_u = 0#usize) && (rem_s >= 2#usize)) && (((rem_l1 > 0#usize) &&
        (rem_s >= 3#usize)) || ((oe.len = 0#usize) && (¬ me1)))
      then do
        let i7 ← rem_s - 2#usize
        if rem_l1 <= i7 then do
          let i8 ← rem_l1 + 2#usize
          let a1 ← Array.update as_ i (UScalar.cast .U8 i8)
          let rem_s2 ← rem_s - i8
          ok (rem_s2, a1)
        else do
          let a1 ← Array.update as_ i (UScalar.cast .U8 rem_s)
          ok (0#usize, a1)
      else ok (rem_s, as_)) = ok (rem_s2, as2) ∧
      rem_s2.val ≤ rem_s.val ∧
      sumPrefix as2 options.val.length + rem_s2.val = s_cap ∧
      (∀ j < 256, j ≠ i.val → as2.val.getD j 0#u8 = as_.val.getD j 0#u8) ∧
      (allocOptCost oe.len.val (af2.val.getD i.val 0#u8).val (as2.val.getD i.val 0#u8).val > 0 →
        rem_f2.val ≤ 2 ∧ rem_s2.val ≤ 2) ∧
      totalSaving options af2 as2 options.val.length + (rem_s2.val - 2) ≥
        totalSaving options af2 as_ options.val.length + (rem_s.val - 2) := by
  dsimp only
  set oe := options.val[i.val]'hlt
  set fi8 := af.val[i.val]'(by rw [af.property]; simp; omega)
  set si8 := as_.val[i.val]'(by rw [as_.property]; simp; omega)
  have hfi8_eq : fi8 = af.val.getD i.val 0#u8 := by
    rw [List.getD_eq_getElem _ _ (by rw [af.property]; simp; omega)]
  have hsi8_eq : si8 = as_.val.getD i.val 0#u8 := by
    rw [List.getD_eq_getElem _ _ (by rw [as_.property]; simp; omega)]
  set as_u : Usize := UScalar.cast .Usize si8
  have hasuv : as_u.val = si8.val := cast_usize_of_u8_val si8
  have hsum_s := hinv.sum_s
  rw [← hfi8_eq] at hfi_mono
  rw [← hsi8_eq] at hreml1 hme1_iff htight_f
  split
  · rename_i hsc
    have hsc' : si8.val = 0 ∧ 2 ≤ rem_s.val ∧
        ((0 < rem_l1.val ∧ 3 ≤ rem_s.val) ∨ (oe.len.val = 0 ∧ me1 = false)) := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hsc
      have hsi0 : si8.val = 0 := by
        have h1 := (usize_eq_iff _ _).mp hsc.1.1; simp [hasuv] at h1; exact h1
      refine ⟨hsi0, hsc.1.2, ?_⟩
      rcases hsc.2 with h1 | ⟨h0, hnot⟩
      · exact Or.inl ⟨h1.1, h1.2⟩
      · have h0v : oe.len.val = 0 := by have := (usize_eq_iff _ _).mp h0; simpa using this
        exact Or.inr ⟨h0v, Bool.eq_false_iff.mpr hnot⟩
    obtain ⟨i7, hi7, hi7v⟩ := Library.ok_of_spec (Usize.sub_spec (x := rem_s) (y := 2#usize) (by scalar_tac))
    have hi7v' : i7.val = rem_s.val - 2 := by simpa using hi7v.1
    rw [hi7, bind_ok]
    by_cases hle : rem_l1 <= i7
    · have hle' : rem_l1.val ≤ rem_s.val - 2 := by have : rem_l1.val ≤ i7.val := hle; omega
      simp only [hle, ↓reduceIte]
      obtain ⟨i8, hi8, hi8v⟩ := Library.ok_of_spec (Usize.add_spec (x := rem_l1) (y := 2#usize) (by scalar_tac))
      have hi8v' : i8.val = rem_l1.val + 2 := by simpa using hi8v
      have hi9v : (UScalar.cast .U8 i8).val = rem_l1.val + 2 := by
        rw [cast_u8_of_usize_val i8 (by omega), hi8v']
      obtain ⟨as2, has2, has2v⟩ := array_update_ok as_ i (UScalar.cast .U8 i8) (by simp; omega)
      obtain ⟨rs2, hrs2, hrs2v⟩ := Library.ok_of_spec (Usize.sub_spec (x := rem_s) (y := i8) (by scalar_tac))
      have hrs2v' : rs2.val = rem_s.val - (rem_l1.val + 2) := by simpa [hi8v'] using hrs2v.1
      have has2_i : (as2.val.getD i.val 0#u8).val = rem_l1.val + 2 := by
        rw [List.getD_eq_getElem _ _ (by rw [as2.property]; simp; omega)]
        simp [has2v, hi9v]
      have has2_other : ∀ j < 256, j ≠ i.val → as2.val.getD j 0#u8 = as_.val.getD j 0#u8 := by
        intro j hj hne
        rw [List.getD_eq_getElem _ _ (by rw [as2.property]; simp; omega),
            List.getD_eq_getElem _ _ (by rw [as_.property]; simp; omega)]
        simp only [has2v]; exact List.getElem_set_ne (Ne.symm hne) _
      have hsum2 : sumPrefix as2 options.val.length + rs2.val = s_cap := by
        have := sumPrefix_update_lt as_ as2 i (UScalar.cast .U8 i8) options.val.length hlt hn has2v
        rw [← hsi8_eq] at this; omega
      have hdt := totalSaving_update_at options af2 as_ af2 as2 i.val options.val.length hlt (le_refl _) hne52
        (fun j hj hne => ⟨rfl, has2_other j (by omega) hne⟩)
      rw [← hsi8_eq, has2_i] at hdt
      have hsav_ge : itemSaving oe.len.val (af2.val.getD i.val 0#u8).val (rem_l1.val + 2) ≥
          itemSaving oe.len.val (af2.val.getD i.val 0#u8).val si8.val + (rem_l1.val + 2) := by
        rw [hsc'.1]
        rcases hsc'.2.2 with ⟨hpos, _⟩ | ⟨h0, hme_f⟩
        · have hreml1_eq : rem_l1.val = oe.len.val - ((af2.val.getD i.val 0#u8).val - 2) := by omega
          rw [hreml1_eq]
          exact itemSaving_greedy_sname_full (rs := rem_s.val) (by omega) (by omega)
        · have hfi2 : (af2.val.getD i.val 0#u8).val < 2 := by
            by_contra hge
            have := (hme1_iff h0).mpr (Or.inl (by omega))
            rw [hme_f] at this; cases this
          have hr0 : rem_l1.val = 0 := by omega
          rw [h0, hr0]; simp only [Nat.zero_add]
          have := itemSaving_greedy_sname_empty hfi2; omega
      have hcost0 : allocOptCost oe.len.val (af2.val.getD i.val 0#u8).val (as2.val.getD i.val 0#u8).val = 0 := by
        rw [has2_i]; unfold allocOptCost allocSplit; dsimp only
        split
        · omega
        · rfl
      dsimp only [oe] at hsav_ge
      rw [hi8, bind_ok, has2, bind_ok, hrs2, bind_ok]
      refine ⟨rs2, as2, rfl, by omega, hsum2, has2_other, fun hpos => by omega, by omega⟩
    · have hgt' : rem_s.val - 2 < rem_l1.val := by have : ¬ (rem_l1.val ≤ i7.val) := hle; omega
      have hrs3 : 3 ≤ rem_s.val := by
        rcases hsc'.2.2 with ⟨_, h3⟩ | ⟨h0, _⟩
        · exact h3
        · omega
      simp only [hle, ↓reduceIte]
      have hi8v : (UScalar.cast .U8 rem_s).val = rem_s.val := cast_u8_of_usize_val rem_s (by omega)
      obtain ⟨as2, has2, has2v⟩ := array_update_ok as_ i (UScalar.cast .U8 rem_s) (by simp; omega)
      have has2_i : (as2.val.getD i.val 0#u8).val = rem_s.val := by
        rw [List.getD_eq_getElem _ _ (by rw [as2.property]; simp; omega)]
        simp [has2v, hi8v]
      have has2_other : ∀ j < 256, j ≠ i.val → as2.val.getD j 0#u8 = as_.val.getD j 0#u8 := by
        intro j hj hne
        rw [List.getD_eq_getElem _ _ (by rw [as2.property]; simp; omega),
            List.getD_eq_getElem _ _ (by rw [as_.property]; simp; omega)]
        simp only [has2v]; exact List.getElem_set_ne (Ne.symm hne) _
      have hsum2 : sumPrefix as2 options.val.length + 0 = s_cap := by
        have := sumPrefix_update_lt as_ as2 i (UScalar.cast .U8 rem_s) options.val.length hlt hn has2v
        rw [← hsi8_eq] at this; omega
      have hdt := totalSaving_update_at options af2 as_ af2 as2 i.val options.val.length hlt (le_refl _) hne52
        (fun j hj hne => ⟨rfl, has2_other j (by omega) hne⟩)
      rw [← hsi8_eq, has2_i] at hdt
      have hsav_ge : itemSaving oe.len.val (af2.val.getD i.val 0#u8).val rem_s.val ≥
          itemSaving oe.len.val (af2.val.getD i.val 0#u8).val si8.val + (rem_s.val - 2) := by
        rw [hsc'.1]
        exact itemSaving_greedy_sname_part hrs3 (by omega)
      have htight_f' : rem_f2.val ≤ 2 := by
        have hpos_pre : allocOptCost oe.len.val (af2.val.getD i.val 0#u8).val si8.val > 0 := by
          unfold allocOptCost allocSplit; dsimp only
          have : 0 < oe.len.val - min oe.len.val ((af2.val.getD i.val 0#u8).val - 2) -
              min (oe.len.val - min oe.len.val ((af2.val.getD i.val 0#u8).val - 2)) (si8.val - 2) := by omega
          simp only [this, true_or, ↓reduceIte]; unfold minTlvCost; split <;> omega
        exact htight_f hpos_pre
      dsimp only [oe] at hsav_ge
      rw [has2, bind_ok]
      refine ⟨0#usize, as2, rfl, by simp, by simpa using hsum2, has2_other,
        fun _ => ⟨htight_f', by simp⟩, by simp; omega⟩
  · rename_i hsc_not
    refine ⟨rem_s, as_, rfl, le_refl _, hsum_s, fun _ _ _ => rfl, ?_, le_refl _⟩
    intro hpos
    rw [← hsi8_eq] at hpos
    refine ⟨htight_f hpos, ?_⟩
    by_contra hgt2
    have hrs3 : 3 ≤ rem_s.val := by omega
    have hpos_orig : allocOptCost oe.len.val fi8.val si8.val > 0 := by
      unfold allocOptCost allocSplit at hpos ⊢; dsimp only at hpos ⊢
      split at hpos
      · rename_i hor
        have hor' : 0 < oe.len.val - min oe.len.val (fi8.val - 2) -
            min (oe.len.val - min oe.len.val (fi8.val - 2)) (si8.val - 2) ∨
            (oe.len.val = 0 ∧ fi8.val < 2 ∧ si8.val < 2) := by
          rcases hor with h1 | h2
          · exact Or.inl (by omega)
          · exact Or.inr ⟨h2.1, by omega, h2.2.2⟩
        simp only [hor', ↓reduceIte]; unfold minTlvCost; split <;> omega
      · omega
    have hsi0 : si8.val = 0 := by
      dsimp only [oe] at hpos_orig
      rw [hsi8_eq]; exact hinv.rem_zero_s (by omega) i.val (le_refl _) hlt hne52 (by rwa [← hfi8_eq, ← hsi8_eq])
    apply hsc_not
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨⟨(usize_eq_iff _ _).mpr (by simpa [hasuv] using hsi0), by change 2 ≤ rem_s.val; omega⟩, ?_⟩
    by_cases hrl1 : 0 < rem_l1.val
    · exact Or.inl ⟨hrl1, by change 3 ≤ rem_s.val; omega⟩
    · right
      unfold allocOptCost allocSplit at hpos; dsimp only at hpos
      have hcond : oe.len.val = 0 ∧ (af2.val.getD i.val 0#u8).val < 2 ∧ si8.val < 2 := by
        split at hpos
        · rename_i hor; rcases hor with h1 | h2
          · omega
          · exact h2
        · omega
      refine ⟨(usize_eq_iff _ _).mpr hcond.1, ?_⟩
      intro hme_t
      have := (hme1_iff hcond.1).mp hme_t
      omega

private theorem greedy_fill_loop_spec (options : Slice dhcp.OptionEntry)
    (f_cap s_cap : Nat) (hn : options.val.length ≤ 256)
    (hf_cap : f_cap ≤ 127) (hs_cap : s_cap ≤ 63) :
    ∀ k (rem_f rem_s : Usize) (af as_ : Array U8 256#usize) (i : Usize),
      options.val.length - i.val = k → i.val ≤ options.val.length →
      GreedyInv options af as_ rem_f.val rem_s.val f_cap s_cap i.val →
      ∃ af' as_' rem_f' rem_s',
        dhcp.greedy_fill_loop options rem_f rem_s af as_ i = ok (af', as_') ∧
        GreedyInv options af' as_' rem_f' rem_s' f_cap s_cap options.val.length ∧
        totalSaving options af' as_' options.val.length + (rem_f' - 2) + (rem_s' - 2) ≥
          totalSaving options af as_ options.val.length + (rem_f.val - 2) + (rem_s.val - 2) := by
  intro k
  induction k with
  | zero =>
    intro rem_f rem_s af as_ i hk hi hinv
    rw [dhcp.greedy_fill_loop]
    have heq : i.val = options.val.length := by omega
    have hnot : ¬ (i < Slice.len options) := by change ¬ (i.val < options.val.length); omega
    simp only [hnot, ↓reduceIte]
    exact ⟨af, as_, rem_f.val, rem_s.val, rfl, heq ▸ hinv, le_refl _⟩
  | succ k ih =>
    intro rem_f rem_s af as_ i hk hi hinv
    have hlt : i.val < options.val.length := by omega
    have hlt_u : i < Slice.len options := hlt
    rw [dhcp.greedy_fill_loop]
    simp only [hlt_u, ↓reduceIte, slice_idx options i hlt, bind_ok]
    set oe := options.val[i.val]'hlt
    obtain ⟨i_next, hinext, hinextv⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hinextv' : i_next.val = i.val + 1 := by simpa using hinextv
    have hstep : ∃ rem_f1 rem_s1 af1 as1,
        (if oe.code != 52#u8 then do
          let i2 ← Array.index_usize af i
          let af_u ← lift (UScalar.cast .Usize i2)
          let i3 ← Array.index_usize as_ i
          let as_u ← lift (UScalar.cast .Usize i3)
          let i4 ← dhcp.area_cap af_u
          let i5 ← dhcp.area_cap as_u
          let used ← i4 + i5
          let rem_l ← lift (core.num.Usize.saturating_sub oe.len used)
          let (rem_f2, alloc_f2, rem_l1, moved_empty) ←
            if ((af_u = 0#usize) && (rem_f >= 2#usize)) && (((rem_l > 0#usize) &&
              (rem_f >= 3#usize)) || ((oe.len = 0#usize) && (¬ ((oe.len =
              0#usize) && ((af_u >= 2#usize) || (as_u >= 2#usize))))))
            then do
              let i6 ← rem_f - 2#usize
              if rem_l <= i6 then do
                let i7 ← rem_l + 2#usize
                let i8 ← lift (UScalar.cast .U8 i7)
                let a ← Array.update af i i8
                let rem_f3 ← rem_f - i7
                let b ← if oe.len = 0#usize then ok true
                  else ok ((oe.len = 0#usize) && ((af_u >= 2#usize) || (as_u >= 2#usize)))
                ok (rem_f3, a, 0#usize, b)
              else do
                let i7 ← lift (UScalar.cast .U8 rem_f)
                let a ← Array.update af i i7
                let rem_l2 ← rem_l - i6
                ok (0#usize, a, rem_l2, (oe.len = 0#usize) && ((af_u >= 2#usize) || (as_u >= 2#usize)))
            else
              ok (rem_f, af, rem_l, (oe.len = 0#usize) && ((af_u >= 2#usize) || (as_u >= 2#usize)))
          let (i6, a) ←
            if ((as_u = 0#usize) && (rem_s >= 2#usize)) && (((rem_l1 > 0#usize) &&
              (rem_s >= 3#usize)) || ((oe.len = 0#usize) && (¬ moved_empty)))
            then do
              let i7 ← rem_s - 2#usize
              if rem_l1 <= i7 then do
                let i8 ← rem_l1 + 2#usize
                let i9 ← lift (UScalar.cast .U8 i8)
                let a1 ← Array.update as_ i i9
                let rem_s2 ← rem_s - i8
                ok (rem_s2, a1)
              else do
                let i8 ← lift (UScalar.cast .U8 rem_s)
                let a1 ← Array.update as_ i i8
                ok (0#usize, a1)
            else ok (rem_s, as_)
          ok (rem_f2, i6, alloc_f2, a)
        else ok (rem_f, rem_s, af, as_)) = ok (rem_f1, rem_s1, af1, as1) ∧
        GreedyInv options af1 as1 rem_f1.val rem_s1.val f_cap s_cap (i.val + 1) ∧
        totalSaving options af1 as1 options.val.length + (rem_f1.val - 2) + (rem_s1.val - 2) ≥
          totalSaving options af as_ options.val.length + (rem_f.val - 2) + (rem_s.val - 2) := by
      cases h52 : (oe.code != 52#u8) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have heq52 : oe.code = 52#u8 := by
          by_contra h; exact absurd (bne_iff_ne.mpr h) (by rw [h52]; decide)
        refine ⟨rem_f, rem_s, af, as_, rfl, ?_, le_refl _⟩
        refine ⟨hinv.sum_f, hinv.sum_s,
          fun h j hj hjo => hinv.rem_zero_f h j (by omega) hjo,
          fun h j hj hjo => hinv.rem_zero_s h j (by omega) hjo,
          fun j hj hjo hc hp => ?_⟩
        by_cases hji : j = i.val
        · subst hji; exact absurd heq52 hc
        · exact hinv.leftover_tight j (by omega) hjo hc hp
      | true =>
        have hne52 : oe.code ≠ 52#u8 := bne_iff_ne.mp h52
        simp only [↓reduceIte, array_idx af i (by simp; omega), array_idx as_ i (by simp; omega), lift, bind_ok]
        set fi8 := af.val[i.val]'(by rw [af.property]; simp; omega)
        set si8 := as_.val[i.val]'(by rw [as_.property]; simp; omega)
        have hfi8_eq : fi8 = af.val.getD i.val 0#u8 := by
          rw [List.getD_eq_getElem _ _ (by rw [af.property]; simp; omega)]
        have hsi8_eq : si8 = as_.val.getD i.val 0#u8 := by
          rw [List.getD_eq_getElem _ _ (by rw [as_.property]; simp; omega)]
        set af_u : Usize := UScalar.cast .Usize fi8
        set as_u : Usize := UScalar.cast .Usize si8
        have hafuv : af_u.val = fi8.val := cast_usize_of_u8_val fi8
        have hasuv : as_u.val = si8.val := cast_usize_of_u8_val si8
        obtain ⟨i4, hi4, hi4v⟩ := area_cap_spec af_u
        obtain ⟨i5, hi5, hi5v⟩ := area_cap_spec as_u
        have hi4_le : i4.val ≤ 255 := by have := u8_lt fi8; omega
        have hi5_le : i5.val ≤ 255 := by have := u8_lt si8; omega
        obtain ⟨used, hused, husedv⟩ := Library.ok_of_spec (Usize.add_spec (x := i4) (y := i5) (by scalar_tac))
        have husedv' : used.val = (fi8.val - 2) + (si8.val - 2) := by
          have : used.val = i4.val + i5.val := by simpa using husedv
          omega
        set rem_l : Usize := core.num.Usize.saturating_sub oe.len used
        have hremlv : rem_l.val = oe.len.val - used.val := by
          simp only [rem_l, core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val]
          have hlt_b : oe.len.val - used.val < 2 ^ System.Platform.numBits := by
            have := oe.len.hmax; simp only [UScalarTy.numBits] at this; omega
          exact Nat.mod_eq_of_lt hlt_b
        have hsum_f := hinv.sum_f
        have hsum_s := hinv.sum_s
        rw [hi4, bind_ok, hi5, bind_ok, hused, bind_ok]
        obtain ⟨rem_f2, af2, rem_l1, me1, hf_eq, hrf2_le, hfi_mono, hsum_f2, haf2_other, hreml1, hme1_iff, htight_f, hsav_f⟩ :=
          greedy_file_step options f_cap s_cap hn hf_cap rem_f rem_s af as_ i hlt hinv hne52 used rem_l
            (by rw [← hfi8_eq, ← hsi8_eq]; exact husedv') hremlv
        dsimp only [oe, fi8, si8, af_u, as_u, rem_l] at hf_eq ⊢
        rw [hf_eq, bind_ok₄]
        obtain ⟨rem_s2, as2, hs_eq, hrs2_le, hsum_s2, has2_other, htight_i, hsav_s⟩ :=
          greedy_sname_step options f_cap s_cap hn hs_cap rem_f rem_s rem_f2 rem_l1 af af2 as_ i me1 hlt hinv hne52
            (by rw [← hfi8_eq]; exact hfi_mono)
            (by rw [← hsi8_eq]; exact hreml1)
            (by rw [← hsi8_eq]; exact hme1_iff)
            (by rw [← hsi8_eq]; exact htight_f)
        rw [hs_eq, bind_ok₂]
        refine ⟨rem_f2, rem_s2, af2, as2, rfl, ?_, by omega⟩
        refine ⟨hsum_f2, hsum_s2, ?_, ?_, ?_⟩
        · dsimp only; intro hrf2 j hj hjo hc hp
          rw [haf2_other j (by omega) (by omega), has2_other j (by omega) (by omega)] at hp
          rw [haf2_other j (by omega) (by omega)]
          exact hinv.rem_zero_f (by omega) j (by omega) hjo hc hp
        · dsimp only; intro hrs2 j hj hjo hc hp
          rw [haf2_other j (by omega) (by omega), has2_other j (by omega) (by omega)] at hp
          rw [has2_other j (by omega) (by omega)]
          exact hinv.rem_zero_s (by omega) j (by omega) hjo hc hp
        · dsimp only; intro j hj hjo hc hp
          by_cases hji : j = i.val
          · subst hji; exact htight_i hp
          · rw [haf2_other j (by omega) hji, has2_other j (by omega) hji] at hp
            have hlt_old := hinv.leftover_tight j (by omega) hjo hc hp
            omega
    obtain ⟨rem_f1, rem_s1, af1, as1, hst, hinv1, hsav1⟩ := hstep
    rw [hst, bind_ok₄, hinext, bind_ok]
    obtain ⟨af', as_', rf', rs', hrec, hinv', hsav'⟩ :=
      ih rem_f1 rem_s1 af1 as1 i_next (by omega) (by omega) (by simpa [hinextv'] using hinv1)
    exact ⟨af', as_', rf', rs', hrec, hinv', by omega⟩

/-! ### `finish_alloc`, `try_pack_with_skip`, and `pack_overload` completeness -/

theorem finish_alloc_spec (options : Slice dhcp.OptionEntry)
    (skip f_cap s_cap : Usize) (win : dhcp.DpWin) (af as_ : Array U8 256#usize)
    (hn : options.val.length ≤ 256)
    (hf_cap : f_cap.val ≤ 127) (hs_cap : s_cap.val ≤ 63)
    (hbt : BacktrackOk options skip.val win af as_ options.val.length)
    (hwf : win.f.val ≤ f_cap.val) (hws : win.s.val ≤ s_cap.val)
    (hskip_ok : ∀ (h : skip.val < options.val.length),
      (options.val[skip.val]'h).code ≠ 52#u8) :
    ∃ af' as_',
      dhcp.finish_alloc options skip win f_cap s_cap af as_ = ok (af', as_') ∧
      (allocatedCosts options af' as_' 0).2.1 ≤ f_cap.val ∧
      (allocatedCosts options af' as_' 0).2.2 ≤ s_cap.val ∧
      ((allocatedCosts options af' as_' 0).1 = 0 ∨
        totalSaving options af' as_' options.val.length ≥
          stateTotalGain (win.f.val + win.s.val) win.ef.val win.es.val
            (f_cap.val - win.f.val) (s_cap.val - win.s.val)
            (if h : skip.val < options.val.length then some (options.val[skip.val]'h).len.val else none)) := by
  unfold dhcp.finish_alloc
  obtain ⟨rem_f, hrf, hrfv⟩ := Library.ok_of_spec (Usize.sub_spec (x := f_cap) (y := win.f) (by scalar_tac))
  obtain ⟨rem_s, hrs, hrsv⟩ := Library.ok_of_spec (Usize.sub_spec (x := s_cap) (y := win.s) (by scalar_tac))
  have hrfv' : rem_f.val = f_cap.val - win.f.val := by simpa using hrfv.1
  have hrsv' : rem_s.val = s_cap.val - win.s.val := by simpa using hrsv.1
  rw [hrf, bind_ok, hrs, bind_ok]
  -- Initial totalSaving from BacktrackOk equals win.f + win.s!
  have hsav0 : totalSaving options af as_ options.val.length = win.f.val + win.s.val := by
    suffices h : ∀ m (hm : m ≤ options.val.length),
        totalSaving options af as_ m = sumPrefix af m + sumPrefix as_ m by
      rw [h options.val.length (le_refl _), hbt.sum_f, hbt.sum_s]
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hlt : m < options.val.length := by omega
      rw [totalSaving_succ options af as_ m hlt, sumPrefix_succ af m, sumPrefix_succ as_ m, ih (by omega)]
      have hitem := hbt.items m hlt hlt
      by_cases h52 : (options.val[m]'hlt).code = 52#u8
      · have h52b : ((options.val[m]'hlt).code != 52#u8) = false := by simp [h52]
        simp only [h52, or_true, ↓reduceIte] at hitem
        simp only [h52b, Bool.false_eq_true, ↓reduceIte]; omega
      · have h52b : ((options.val[m]'hlt).code != 52#u8) = true := bne_iff_ne.mpr h52
        simp only [h52b, ↓reduceIte]
        by_cases hsk : m = skip.val
        · simp only [hsk, true_or, ↓reduceIte] at hitem
          rw [← hsk] at hitem
          rw [hitem.1, hitem.2, itemSaving_zero]; omega
        · simp only [hsk, h52, or_self, ↓reduceIte] at hitem
          rcases hitem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2, itemSaving_zero]; omega
          · rw [h1, h2, itemSaving_dp_file]; omega
          · rw [h1, h2, itemSaving_dp_sname]; omega
  -- Continuation after the optional split item
  set targetGain := stateTotalGain (win.f.val + win.s.val) win.ef.val win.es.val
    (f_cap.val - win.f.val) (s_cap.val - win.s.val)
    (if h : skip.val < options.val.length then some (options.val[skip.val]'h).len.val else none)
  have hcont : ∀ (af1 as1 : Array U8 256#usize) (rem_f1 rem_s1 : Usize),
      ExpandInv options af1 as1 rem_f1.val rem_s1.val f_cap.val s_cap.val 0 →
      totalSaving options af1 as1 options.val.length +
        (if ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (af1.val.getD j 0#u8).val
         then rem_f1.val else rem_f1.val - 2) +
        (if ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (as1.val.getD j 0#u8).val
         then rem_s1.val else rem_s1.val - 2) ≥ targetGain →
      ∃ af' as_',
        (do
          let (rem_f2, rem_s2, alloc_f2, alloc_s2) ← dhcp.expand_long options rem_f1 rem_s1 af1 as1
          dhcp.greedy_fill options rem_f2 rem_s2 alloc_f2 alloc_s2) = ok (af', as_') ∧
        (allocatedCosts options af' as_' 0).2.1 ≤ f_cap.val ∧
        (allocatedCosts options af' as_' 0).2.2 ≤ s_cap.val ∧
        ((allocatedCosts options af' as_' 0).1 = 0 ∨
          totalSaving options af' as_' options.val.length ≥ targetGain) := by
    intro af1 as1 rem_f1 rem_s1 hinv1 hbound1
    unfold dhcp.expand_long
    obtain ⟨rem_f2, rem_s2, af2, as2, hexp, hinv2, hrf_le, hrs_le, hsav2, hmon2⟩ :=
      expand_long_loop_spec options f_cap.val s_cap.val hn hf_cap hs_cap
        options.val.length rem_f1 rem_s1 af1 as1 0#usize (by simp) (by simp) hinv1
    rw [hexp, bind_ok₄]
    have hphi2 : totalSaving options af2 as2 options.val.length + (rem_f2.val - 2) + (rem_s2.val - 2) ≥ targetGain := by
      have hf_zero : (∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (af1.val.getD j 0#u8).val) →
          rem_f2.val = 0 := by
        rintro ⟨j, hj, hgt, ha⟩
        by_contra hpos
        have h0 := hinv2.no_long_f (by omega) j hj hj hgt
        have hm := (hmon2 j hj).1
        omega
      have hs_zero : (∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (as1.val.getD j 0#u8).val) →
          rem_s2.val = 0 := by
        rintro ⟨j, hj, hgt, ha⟩
        by_contra hpos
        have h0 := hinv2.no_long_s (by omega) j hj hj hgt
        have hm := (hmon2 j hj).2
        omega
      by_cases hf : ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (af1.val.getD j 0#u8).val <;>
      by_cases hs : ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (as1.val.getD j 0#u8).val
      · have h1 := hf_zero hf; have h2 := hs_zero hs
        simp only [hf, hs, ↓reduceIte] at hbound1; omega
      · have h1 := hf_zero hf
        simp only [hf, hs, ↓reduceIte] at hbound1; omega
      · have h2 := hs_zero hs
        simp only [hf, hs, ↓reduceIte] at hbound1; omega
      · simp only [hf, hs, ↓reduceIte] at hbound1; omega
    unfold dhcp.greedy_fill
    obtain ⟨af3, as3, rf3, rs3, hgr, hinv3, hsav3⟩ :=
      greedy_fill_loop_spec options f_cap.val s_cap.val hn hf_cap hs_cap
        options.val.length rem_f2 rem_s2 af2 as2 0#usize (by simp) (by simp)
        (greedyInv_of_expandInv options af2 as2 rem_f2.val rem_s2.val f_cap.val s_cap.val hinv2)
    have hrel := allocatedCosts_rel options af3 as3
    refine ⟨af3, as3, hgr, by have := hinv3.sum_f; omega, by have := hinv3.sum_s; omega, ?_⟩
    by_cases h0 : (allocatedCosts options af3 as3 0).1 = 0
    · exact Or.inl h0
    · right
      have hex : ∃ (j : Nat) (hj : j < options.val.length),
          (options.val[j]'hj).code ≠ 52#u8 ∧
          allocOptCost (options.val[j]'hj).len.val (af3.val.getD j 0#u8).val (as3.val.getD j 0#u8).val > 0 := by
        by_contra hall
        push Not at hall
        apply h0
        rw [hrel.2.2.2]
        intro j hj hc
        have := hall j hj hc; omega
      obtain ⟨j, hj, hc, hpos⟩ := hex
      have htight := hinv3.leftover_tight j hj hj hc hpos
      omega
  have hinv_base : ExpandInv options af as_ rem_f.val rem_s.val f_cap.val s_cap.val 0 := by
    refine ⟨fun j hj => ?_, by rw [hbt.sum_f, hrfv']; omega, by rw [hbt.sum_s, hrsv']; omega,
      fun _ j hj => by omega, fun _ j hj => by omega⟩
    have hitem := hbt.items j hj hj
    by_cases h52 : (options.val[j]'hj).code = 52#u8
    · simp only [h52, or_true, ↓reduceIte] at hitem; simp only [h52, ↓reduceIte]; exact hitem
    · simp only [h52, Nat.not_lt_zero, ↓reduceIte]
      by_cases hsk : j = skip.val
      · simp only [hsk, true_or, ↓reduceIte] at hitem; rw [← hsk] at hitem; exact Or.inl hitem
      · simp only [hsk, h52, or_self, ↓reduceIte] at hitem
        rcases hitem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨Or.inr (by omega), Or.inl h2, Or.inl (by omega), by omega⟩
        · exact Or.inr ⟨Or.inl h1, Or.inr (by omega), Or.inr (by omega), by omega⟩
  dsimp only
  by_cases hsk : skip < Slice.len options
  · have hsk' : skip.val < options.val.length := hsk
    have hne52 : (options.val[skip.val]'hsk').code ≠ 52#u8 := hskip_ok hsk'
    simp only [hsk, ↓reduceIte, slice_idx options skip hsk', bind_ok]
    set oe := options.val[skip.val]'hsk'
    have hef_eq : decide (win.ef = 1#usize) = (win.ef.val == 1) := by
      rw [Bool.eq_iff_iff]; simp [usize_eq_iff]
    have hes_eq : decide (win.es = 1#usize) = (win.es.val == 1) := by
      rw [Bool.eq_iff_iff]; simp [usize_eq_iff]
    obtain ⟨o, ho, hov⟩ := split_item_alloc_spec oe.len rem_f rem_s
      (decide (win.ef = 1#usize)) (decide (win.es = 1#usize)) (by omega) (by omega)
    rw [hef_eq, hes_eq, hrfv', hrsv'] at hov
    rw [ho, bind_ok]
    cases o with
    | none =>
      simp only [Option.map_none] at hov
      dsimp only [oe] at hov
      have htg0 : targetGain = 0 := by
        simp only [targetGain, hsk', ↓reduceDIte, stateTotalGain, ← hov]
      dsimp only
      rw [bind_ok₄]
      exact hcont af as_ rem_f rem_s hinv_base (by omega)
    | some p =>
      obtain ⟨bf, bs⟩ := p
      simp only [Option.map_some] at hov
      have hbd := splitItemAlloc_bounds hov.symm
      have hbf8 : (UScalar.cast .U8 bf).val = bf.val := cast_u8_of_usize_val bf (by omega)
      have hbs8 : (UScalar.cast .U8 bs).val = bs.val := cast_u8_of_usize_val bs (by omega)
      obtain ⟨af1, haf1, haf1v⟩ := array_update_ok af skip (UScalar.cast .U8 bf) (by simp; omega)
      obtain ⟨as1, has1, has1v⟩ := array_update_ok as_ skip (UScalar.cast .U8 bs) (by simp; omega)
      obtain ⟨rf2, hrf2, hrf2v⟩ := Library.ok_of_spec (Usize.sub_spec (x := rem_f) (y := bf) (by scalar_tac))
      obtain ⟨rs2, hrs2, hrs2v⟩ := Library.ok_of_spec (Usize.sub_spec (x := rem_s) (y := bs) (by scalar_tac))
      have hrf2v' : rf2.val = rem_f.val - bf.val := by simpa using hrf2v.1
      have hrs2v' : rs2.val = rem_s.val - bs.val := by simpa using hrs2v.1
      have hsk_z := hbt.items skip.val hsk' hsk'
      simp only [true_or, ↓reduceIte] at hsk_z
      have haf1_i : (af1.val.getD skip.val 0#u8).val = bf.val := by
        rw [List.getD_eq_getElem _ _ (by rw [af1.property]; simp; omega)]; simp [haf1v, hbf8]
      have has1_i : (as1.val.getD skip.val 0#u8).val = bs.val := by
        rw [List.getD_eq_getElem _ _ (by rw [as1.property]; simp; omega)]; simp [has1v, hbs8]
      have haf1_other : ∀ j < 256, j ≠ skip.val → af1.val.getD j 0#u8 = af.val.getD j 0#u8 := by
        intro j hj hne
        rw [List.getD_eq_getElem _ _ (by rw [af1.property]; simp; omega),
            List.getD_eq_getElem _ _ (by rw [af.property]; simp; omega)]
        simp only [haf1v]; exact List.getElem_set_ne (Ne.symm hne) _
      have has1_other : ∀ j < 256, j ≠ skip.val → as1.val.getD j 0#u8 = as_.val.getD j 0#u8 := by
        intro j hj hne
        rw [List.getD_eq_getElem _ _ (by rw [as1.property]; simp; omega),
            List.getD_eq_getElem _ _ (by rw [as_.property]; simp; omega)]
        simp only [has1v]; exact List.getElem_set_ne (Ne.symm hne) _
      have hsum_f1 : sumPrefix af1 options.val.length + rf2.val = f_cap.val := by
        have := sumPrefix_update_lt af af1 skip (UScalar.cast .U8 bf) options.val.length hsk' hn haf1v
        rw [hbt.sum_f] at this; omega
      have hsum_s1 : sumPrefix as1 options.val.length + rs2.val = s_cap.val := by
        have := sumPrefix_update_lt as_ as1 skip (UScalar.cast .U8 bs) options.val.length hsk' hn has1v
        rw [hbt.sum_s] at this; omega
      have hsav1 : totalSaving options af1 as1 options.val.length =
          win.f.val + win.s.val + (chunkRem oe.len.val + 2) := by
        have hdt := totalSaving_update_at options af as_ af1 as1 skip.val options.val.length hsk' (le_refl _) hne52
          (fun j hj hne => ⟨haf1_other j (by omega) hne, has1_other j (by omega) hne⟩)
        rw [hsk_z.1, hsk_z.2, itemSaving_zero, haf1_i, has1_i,
            itemSaving_of_eq_chunkRem hbd.2.2.2.2.1 hbd.2.2.2.2.2, hsav0] at hdt
        omega
      have hlong_f : (win.ef.val = 1 ∨ (bf.val ≥ 2 ∧ oe.len.val > 255)) →
          ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (af1.val.getD j 0#u8).val := by
        rintro (hef1 | ⟨hbf2, hgt255⟩)
        · obtain ⟨j, _, hj, _, hnsk, hl, ha⟩ := hbt.ef_wit hef1
          exact ⟨j, hj, hl, by rw [haf1_other j (by omega) hnsk]; exact ha⟩
        · exact ⟨skip.val, hsk', hgt255, by rw [haf1_i]; exact hbf2⟩
      have hlong_s : (win.es.val = 1 ∨ (bs.val ≥ 2 ∧ oe.len.val > 255)) →
          ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (as1.val.getD j 0#u8).val := by
        rintro (hes1 | ⟨hbs2, hgt255⟩)
        · obtain ⟨j, _, hj, _, hnsk, hl, ha⟩ := hbt.es_wit hes1
          exact ⟨j, hj, hl, by rw [has1_other j (by omega) hnsk]; exact ha⟩
        · exact ⟨skip.val, hsk', hgt255, by rw [has1_i]; exact hbs2⟩
      dsimp only [oe] at hov
      have htg_eq : targetGain = (win.f.val + win.s.val) + (chunkRem oe.len.val + 2) +
          (if win.ef.val = 1 ∨ (bf.val ≥ 2 ∧ oe.len.val > 255) then rf2.val else rf2.val - 2) +
          (if win.es.val = 1 ∨ (bs.val ≥ 2 ∧ oe.len.val > 255) then rs2.val else rs2.val - 2) := by
        simp only [targetGain, hsk', ↓reduceDIte, stateTotalGain, ← hov, hrf2v', hrs2v', hrfv', hrsv']; rfl
      have hbound : totalSaving options af1 as1 options.val.length +
          (if ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (af1.val.getD j 0#u8).val
           then rf2.val else rf2.val - 2) +
          (if ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (as1.val.getD j 0#u8).val
           then rs2.val else rs2.val - 2) ≥ targetGain := by
        rw [hsav1, htg_eq]
        have h1 : (if win.ef.val = 1 ∨ (bf.val ≥ 2 ∧ oe.len.val > 255) then rf2.val else rf2.val - 2) ≤
            (if ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (af1.val.getD j 0#u8).val
             then rf2.val else rf2.val - 2) := by
          split
          · rename_i hc; simp only [hlong_f hc, ↓reduceIte]; omega
          · split <;> omega
        have h2 : (if win.es.val = 1 ∨ (bs.val ≥ 2 ∧ oe.len.val > 255) then rs2.val else rs2.val - 2) ≤
            (if ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (as1.val.getD j 0#u8).val
             then rs2.val else rs2.val - 2) := by
          split
          · rename_i hc; simp only [hlong_s hc, ↓reduceIte]; omega
          · split <;> omega
        omega
      have hinv1 : ExpandInv options af1 as1 rf2.val rs2.val f_cap.val s_cap.val 0 := by
        refine ⟨fun j hj => ?_, hsum_f1, hsum_s1, fun _ j hj => by omega, fun _ j hj => by omega⟩
        by_cases hji : j = skip.val
        · subst hji
          dsimp only [oe] at hne52
          simp only [hne52, Nat.not_lt_zero, ↓reduceIte, haf1_i, has1_i]
          exact Or.inr ⟨hbd.2.2.1, hbd.2.2.2.1, hbd.2.2.2.2.2, hbd.2.2.2.2.1⟩
        · rw [haf1_other j (by omega) hji, has1_other j (by omega) hji]
          exact hinv_base.items j hj
      dsimp only
      simp only [lift, bind_ok]
      change ∃ af' as_',
        (do
          let (alloc_f1, alloc_s1, rem_f1, rem_s1) ← (do
            let a ← Array.update af skip (UScalar.cast .U8 bf)
            let a1 ← Array.update as_ skip (UScalar.cast .U8 bs)
            let rem_f2 ← rem_f - bf
            let rem_s2 ← rem_s - bs
            ok (a, a1, rem_f2, rem_s2))
          let (rem_f2, rem_s2, alloc_f2, alloc_s2) ← dhcp.expand_long options rem_f1 rem_s1 alloc_f1 alloc_s1
          dhcp.greedy_fill options rem_f2 rem_s2 alloc_f2 alloc_s2) = ok (af', as_') ∧ _
      rw [haf1, bind_ok, has1, bind_ok, hrf2, bind_ok, hrs2, bind_ok, bind_ok₄]
      exact hcont af1 as1 rf2 rs2 hinv1 hbound
  · have hsk' : ¬ (skip.val < options.val.length) := hsk
    simp only [hsk, ↓reduceIte]
    have htg_eq : targetGain = (win.f.val + win.s.val) +
        (if win.ef.val = 1 then rem_f.val else rem_f.val - 2) +
        (if win.es.val = 1 then rem_s.val else rem_s.val - 2) := by
      simp only [targetGain, hsk', ↓reduceDIte, stateTotalGain, hrfv', hrsv']
    have hbound : totalSaving options af as_ options.val.length +
        (if ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (af.val.getD j 0#u8).val
         then rem_f.val else rem_f.val - 2) +
        (if ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (as_.val.getD j 0#u8).val
         then rem_s.val else rem_s.val - 2) ≥ targetGain := by
      rw [hsav0, htg_eq]
      have h1 : (if win.ef.val = 1 then rem_f.val else rem_f.val - 2) ≤
          (if ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (af.val.getD j 0#u8).val
           then rem_f.val else rem_f.val - 2) := by
        split
        · rename_i hc
          obtain ⟨j, _, hj, _, _, hl, ha⟩ := hbt.ef_wit hc
          have hex : ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (af.val.getD j 0#u8).val :=
            ⟨j, hj, hl, ha⟩
          simp only [hex, ↓reduceIte]; omega
        · split <;> omega
      have h2 : (if win.es.val = 1 then rem_s.val else rem_s.val - 2) ≤
          (if ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (as_.val.getD j 0#u8).val
           then rem_s.val else rem_s.val - 2) := by
        split
        · rename_i hc
          obtain ⟨j, _, hj, _, _, hl, ha⟩ := hbt.es_wit hc
          have hex : ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (as_.val.getD j 0#u8).val :=
            ⟨j, hj, hl, ha⟩
          simp only [hex, ↓reduceIte]; omega
        · split <;> omega
      omega
    rw [bind_ok₄]
    exact hcont af as_ rem_f rem_s hinv_base hbound

theorem try_pack_with_skip_spec (options : Slice dhcp.OptionEntry)
    (skip f_cap s_cap need : Usize) (af as_ : Array U8 256#usize)
    (hn : options.val.length ≤ 256)
    (hf_cap : f_cap.val ≤ 127) (hs_cap : s_cap.val ≤ 63)
    (hskip_ok : ∀ (h : skip.val < options.val.length),
      (options.val[skip.val]'h).code ≠ 52#u8) :
    ∃ b af' as_',
      dhcp.try_pack_with_skip options skip f_cap s_cap need af as_ = ok (b, af', as_') ∧
      (b = true →
        (allocatedCosts options af' as_' 0).2.1 ≤ f_cap.val ∧
        (allocatedCosts options af' as_' 0).2.2 ≤ s_cap.val ∧
        ((allocatedCosts options af' as_' 0).1 = 0 ∨
          (allocatedCosts options af' as_' 0).1 + need.val ≤ baseOptCost options options.val.length)) ∧
      (b = false →
        ∀ ef es f s,
          DpReach options skip.val f_cap.val s_cap.val options.val.length ef es f s →
          stateTotalGain (f + s) ef es (f_cap.val - f) (s_cap.val - s)
            (if h : skip.val < options.val.length then some (options.val[skip.val]'h).len.val else none) < need.val) := by
  unfold dhcp.try_pack_with_skip
  set dp0 := Array.repeat 32768#usize 255#u8
  set next0 := Array.repeat 32768#usize 255#u8
  obtain ⟨dp1, next1, hdp1, hm1⟩ := dp_prefix_spec options skip (Slice.len options) f_cap s_cap dp0 next0 (le_refl _) hf_cap hs_cap
  dsimp only
  rw [hdp1, bind_ok₂]
  have hsplit_ok : ∃ sl : Option Usize,
      (if skip < Slice.len options then do
        let oe ← Slice.index_usize options skip
        ok (some oe.len)
      else ok none) = ok sl ∧
      sl.map UScalar.val =
        (if h : skip.val < options.val.length then some (options.val[skip.val]'h).len.val else none) := by
    by_cases hsk : skip < Slice.len options
    · have hsk' : skip.val < options.val.length := hsk
      exact ⟨some (options.val[skip.val]'hsk').len, by simp [hsk, slice_idx options skip hsk'], by simp [hsk']⟩
    · have hsk' : ¬ (skip.val < options.val.length) := hsk
      exact ⟨none, by simp [hsk], by simp [hsk']⟩
  obtain ⟨sl, hsl, hsl_map⟩ := hsplit_ok
  rw [hsl, bind_ok]
  obtain ⟨ow, how, how_spec⟩ := find_win_spec dp1 _ hm1 f_cap s_cap need sl hf_cap hs_cap
  rw [how, bind_ok]
  cases ow with
  | none =>
    refine ⟨false, af, as_, rfl, (fun h => by cases h), ?_⟩
    intro _ ef es f s hreach
    have hbnd := dpReach_bounds options skip.val f_cap.val s_cap.val options.val.length ef es f s hreach
    have hlt := how_spec ef es f s hbnd.1 hbnd.2.1 hbnd.2.2.1 hbnd.2.2.2 hreach
    rwa [hsl_map] at hlt
  | some cur =>
    obtain ⟨hef, hes, hwf, hws, hreach, hcurg, hgain⟩ := how_spec
    rw [hsl_map] at hgain
    obtain ⟨s1, hs1, hs1v⟩ := slice_fill_ok (Array.to_slice af) 0#u8
    obtain ⟨s3, hs3, hs3v⟩ := slice_fill_ok (Array.to_slice as_) 0#u8
    have hsl1 : s1.val.length = (256#usize).val := by
      rw [hs1v, List.length_replicate, Array.val_to_slice, af.property]
    have hsl3 : s3.val.length = (256#usize).val := by
      rw [hs3v, List.length_replicate, Array.val_to_slice, as_.property]
    dsimp only
    rw [Array.to_slice_mut, lift, bind_ok₂, hs1, bind_ok, Array.to_slice_mut, lift, bind_ok₂, hs3, bind_ok]
    set af1 := Array.from_slice af s1
    set as1 := Array.from_slice as_ s3
    have haf1v : af1.val = List.replicate 256 0#u8 := by
      rw [Array.from_slice_val af s1 hsl1, hs1v, Array.val_to_slice, af.property]; rfl
    have has1v : as1.val = List.replicate 256 0#u8 := by
      rw [Array.from_slice_val as_ s3 hsl3, hs3v, Array.val_to_slice, as_.property]; rfl
    have hzero : ∀ j < options.val.length, af1.val.getD j 0#u8 = 0#u8 ∧ as1.val.getD j 0#u8 = 0#u8 := by
      intro j hj
      constructor
      · rw [haf1v, List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
      · rw [has1v, List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
    obtain ⟨af2, as2, hbt_r, -, hbt⟩ := try_pack_with_skip_loop_spec options skip f_cap s_cap hn hf_cap hs_cap
      options.val.length (Slice.len options) af1 as1 dp1 next1 cur rfl (le_refl _) hzero hreach hcurg
    rw [hbt_r, bind_ok₂]
    obtain ⟨af3, as3, hfin, hfc3, hsc3, hor3⟩ := finish_alloc_spec options skip f_cap s_cap cur af2 as2
      hn hf_cap hs_cap hbt hwf hws hskip_ok
    rw [hfin, bind_ok₂]
    refine ⟨true, af3, as3, rfl, fun _ => ?_, fun h => by cases h⟩
    refine ⟨hfc3, hsc3, ?_⟩
    rcases hor3 with h0 | hge
    · exact Or.inl h0
    · right
      have hrel := (allocatedCosts_rel options af3 as3).1
      omega

private theorem pack_overload_loop_spec (options : Slice dhcp.OptionEntry)
    (f_cap s_cap need : Usize) (hn : options.val.length ≤ 256)
    (hf_cap : f_cap.val ≤ 127) (hs_cap : s_cap.val ≤ 63)
    (hf2 : 2 ≤ f_cap.val) (hs2 : 2 ≤ s_cap.val) :
    ∀ rem (k : Usize) (af as_ : Array U8 256#usize),
      options.val.length - k.val = rem → k.val ≤ options.val.length →
      ∃ b af' as_',
        dhcp.pack_overload_loop options f_cap s_cap need af as_ (Slice.len options) k = ok (b, af', as_') ∧
        (b = true →
          (allocatedCosts options af' as_' 0).2.1 ≤ f_cap.val ∧
          (allocatedCosts options af' as_' 0).2.2 ≤ s_cap.val ∧
          ((allocatedCosts options af' as_' 0).1 = 0 ∨
            (allocatedCosts options af' as_' 0).1 + need.val ≤ baseOptCost options options.val.length)) ∧
        (b = false →
          ∀ j (_hj : k.val ≤ j) (hjo : j < options.val.length),
            (options.val[j]'hjo).code ≠ 52#u8 →
            chunkRem (options.val[j]'hjo).len.val ≤ f_cap.val + s_cap.val - 4 →
            ∀ ef es f s,
              DpReach options j f_cap.val s_cap.val options.val.length ef es f s →
              stateTotalGain (f + s) ef es (f_cap.val - f) (s_cap.val - s)
                (some (options.val[j]'hjo).len.val) < need.val) := by
  intro rem
  induction rem with
  | zero =>
    intro k af as_ hrem hk
    rw [dhcp.pack_overload_loop]
    have hnot : ¬ (k < Slice.len options) := by change ¬ (k.val < options.val.length); omega
    simp only [hnot, ↓reduceIte]
    exact ⟨false, af, as_, rfl, (fun h => by cases h), fun _ j hj hjo => by omega⟩
  | succ rem ih =>
    intro k af as_ hrem hk
    have hlt : k.val < options.val.length := by omega
    have hlt_u : k < Slice.len options := hlt
    rw [dhcp.pack_overload_loop]
    simp only [hlt_u, ↓reduceIte, slice_idx options k hlt, bind_ok]
    set oe := options.val[k.val]'hlt
    obtain ⟨cr, hcr, hcrv⟩ := chunk_rem_spec oe.len
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec (x := f_cap) (y := s_cap) (by scalar_tac))
    have hi1v' : i1.val = f_cap.val + s_cap.val := by simpa using hi1v
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.sub_spec (x := i1) (y := 4#usize) (by scalar_tac))
    have hi2v' : i2.val = f_cap.val + s_cap.val - 4 := by simpa [hi1v'] using hi2v.1
    obtain ⟨k1, hk1, hk1v⟩ := Library.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have hk1v' : k1.val = k.val + 1 := by simpa using hk1v
    rw [hcr, bind_ok, hi1, bind_ok, hi2, bind_ok]
    by_cases hcond : (oe.code != 52#u8) && (cr <= i2)
    · have hcond' : oe.code ≠ 52#u8 ∧ chunkRem oe.len.val ≤ f_cap.val + s_cap.val - 4 := by
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hcond
        exact ⟨hcond.1, by have : cr.val ≤ i2.val := hcond.2; omega⟩
      simp only [hcond, ↓reduceIte]
      obtain ⟨b, af1, as1, htry, htrue, hfalse⟩ :=
        try_pack_with_skip_spec options k f_cap s_cap need af as_ hn hf_cap hs_cap (fun _ => hcond'.1)
      rw [htry, bind_ok₃]
      cases b with
      | true =>
        simp only [↓reduceIte]
        exact ⟨true, af1, as1, rfl, htrue, fun h => by cases h⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hk1, bind_ok]
        obtain ⟨b', af', as_', hrec, htrue', hfalse'⟩ := ih k1 af1 as1 (by omega) (by omega)
        refine ⟨b', af', as_', hrec, htrue', fun hbf j hj hjo hc hle ef es f s hr => ?_⟩
        by_cases hjk : j = k.val
        · subst hjk
          have := hfalse rfl ef es f s hr
          simpa [hlt] using this
        · exact hfalse' hbf j (by omega) hjo hc hle ef es f s hr
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, hk1, bind_ok]
      have hnot' : oe.code = 52#u8 ∨ f_cap.val + s_cap.val - 4 < chunkRem oe.len.val := by
        by_contra h; push Not at h
        apply hcond
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
        exact ⟨h.1, by change cr.val ≤ i2.val; omega⟩
      obtain ⟨b', af', as_', hrec, htrue', hfalse'⟩ := ih k1 af as_ (by omega) (by omega)
      refine ⟨b', af', as_', hrec, htrue', fun hbf j hj hjo hc hle ef es f s hr => ?_⟩
      by_cases hjk : j = k.val
      · subst hjk
        dsimp only [oe] at hnot'
        rcases hnot' with h52 | hgt
        · exact absurd h52 hc
        · omega
      · exact hfalse' hbf j (by omega) hjo hc hle ef es f s hr

/-- Full completeness theorem for `dhcp.pack_overload`: if either the no-split DP or
any single-split DP has a reachable state achieving total gain `≥ need`, then
`dhcp.pack_overload` succeeds and produces an allocation fitting within `(f_cap, s_cap)`
and reducing the options-area cost by at least `need` (or to `0`). -/
theorem pack_overload_complete (options : Slice dhcp.OptionEntry)
    (f_cap s_cap need : Usize) (af as_ : Array U8 256#usize)
    (hn : options.val.length ≤ 256)
    (hf_cap : f_cap.val ≤ 127) (hs_cap : s_cap.val ≤ 63)
    (hwit :
      (∃ ef es f s,
        DpReach options options.val.length f_cap.val s_cap.val options.val.length ef es f s ∧
        need.val ≤ stateTotalGain (f + s) ef es (f_cap.val - f) (s_cap.val - s) none) ∨
      (2 ≤ f_cap.val ∧ 2 ≤ s_cap.val ∧
       ∃ (k : Nat) (hk : k < options.val.length) (ef es f s : Nat),
        (options.val[k]'hk).code ≠ 52#u8 ∧
        chunkRem (options.val[k]'hk).len.val ≤ f_cap.val + s_cap.val - 4 ∧
        DpReach options k f_cap.val s_cap.val options.val.length ef es f s ∧
        need.val ≤ stateTotalGain (f + s) ef es (f_cap.val - f) (s_cap.val - s)
          (some (options.val[k]'hk).len.val))) :
    ∃ af' as_',
      dhcp.pack_overload options f_cap s_cap need af as_ = ok (true, af', as_') ∧
      (allocatedCosts options af' as_' 0).2.1 ≤ f_cap.val ∧
      (allocatedCosts options af' as_' 0).2.2 ≤ s_cap.val ∧
      ((allocatedCosts options af' as_' 0).1 = 0 ∨
        (allocatedCosts options af' as_' 0).1 + need.val ≤ baseOptCost options options.val.length) := by
  unfold dhcp.pack_overload
  obtain ⟨b1, af1, as1, htry1, htrue1, hfalse1⟩ :=
    try_pack_with_skip_spec options (Slice.len options) f_cap s_cap need af as_ hn hf_cap hs_cap
      (fun h => by simp at h)
  dsimp only
  rw [htry1, bind_ok₃]
  cases b1 with
  | true =>
    simp only [↓reduceIte]
    exact ⟨af1, as1, rfl, htrue1 rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hnot_nosplit : ¬ ∃ ef es f s,
        DpReach options options.val.length f_cap.val s_cap.val options.val.length ef es f s ∧
        need.val ≤ stateTotalGain (f + s) ef es (f_cap.val - f) (s_cap.val - s) none := by
      rintro ⟨ef, es, f, s, hr, hge⟩
      have hlt := hfalse1 rfl ef es f s hr
      simp at hlt; omega
    rcases hwit with hns | ⟨hf2, hs2, k, hk, ef, es, f, s, hc, hle, hr, hge⟩
    · exact absurd hns hnot_nosplit
    · have hnot_small : ((f_cap < 2#usize) || (s_cap < 2#usize)) = false := by
        rw [Bool.eq_false_iff]; intro ht
        simp only [Bool.or_eq_true, decide_eq_true_eq] at ht
        rcases ht with h1 | h2
        · have : f_cap.val < 2 := h1; omega
        · have : s_cap.val < 2 := h2; omega
      simp only [hnot_small, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨b2, af2, as2, hloop, htrue2, hfalse2⟩ :=
        pack_overload_loop_spec options f_cap s_cap need hn hf_cap hs_cap hf2 hs2
          options.val.length 0#usize af1 as1 (by simp) (by simp)
      cases b2 with
      | true => exact ⟨af2, as2, hloop, htrue2 rfl⟩
      | false =>
        exfalso
        have hlt := hfalse2 rfl k (by simp) hk hc hle ef es f s hr
        omega

end DhcpEncode
