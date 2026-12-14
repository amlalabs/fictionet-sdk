import DhcpEncodePackDP

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind

namespace DhcpEncode


namespace DhcpEncodePackCompleteInternal
/-! ## Completeness of `expand_long`, `greedy_fill`, `finish_alloc`, and `pack_overload`

Connects a winning `DpReach` state to `dhcp.pack_overload` returning `ok (true, af', as_')`
with `allocatedCosts` fitting in `(65266, f_cap, s_cap)`. -/

theorem bind_ok₂ {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  rw [bind_ok]; rfl


end DhcpEncodePackCompleteInternal
open DhcpEncodePackCompleteInternal

namespace DhcpEncodePackCompleteInternal
theorem bind_ok₃ {α β γ δ : Type} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ) :
    (do let (x, y, z) ← ok (a, b, c); f x y z) = f a b c := by
  rw [bind_ok]; rfl


end DhcpEncodePackCompleteInternal

namespace DhcpEncodePackCompleteInternal
theorem bind_ok₄ {α β γ δ ε : Type} (a : α) (b : β) (c : γ) (d : δ)
    (f : α → β → γ → δ → Result ε) :
    (do let (x, y, z, w) ← ok (a, b, c, d); f x y z w) = f a b c d := by
  rw [bind_ok]; rfl


end DhcpEncodePackCompleteInternal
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


namespace DhcpEncodePackCompleteInternal
theorem expand_long_loop_spec (options : Slice dhcp.OptionEntry)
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


end DhcpEncodePackCompleteInternal

end DhcpEncode
