import DhcpOrder.Move

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind DhcpEncode

namespace DhcpOrder

open DhcpOrderInternal

/-- Relating `loop1Codes` (starting from empty `seen`) to `Dhcp.normalizePrl`. -/
private theorem loop1Codes_eq_normalizePrl (prl : List U8) :
    (loop1Codes prl (prl.contains 1#u8) (prl.contains 3#u8) (fun _ => false) prl).map ofW =
      Dhcp.normalizePrl (prl.map ofW) := by
  have hdedup_step : ∀ (rem : List U8) (has1 has3 : Bool) (seen : U8 → Bool),
      (has1 = true → seen 1#u8 = true ∨ 1#u8 ∈ rem) →
      (has1 = true → seen 3#u8 = true → seen 1#u8 = true) →
      (seen 1#u8 = false → 1#u8 ∈ rem → has1 = true) →
      loop1Codes prl has1 has3 seen rem =
        let d := (rem.filter (fun x => !seen x)).eraseDups
        if has1 = true ∧ !seen 1#u8 = true ∧ 3#u8 ∈ d then
          match d.idxOf? 1#u8, d.idxOf? 3#u8 with
          | some i1, some i3 =>
            if i3 < i1 then
              let w1 := d.filter (· != 1#u8)
              let p3 := w1.idxOf 3#u8
              w1.take p3 ++ [1#u8] ++ w1.drop p3
            else d
          | _, _ => d
        else d := by
    intro rem
    induction rem with
    | nil =>
      intro has1 has3 seen _ _ _
      simp [loop1Codes]
    | cons c rest ih =>
      intro has1 has3 seen hhas1 h31 hmem1
      unfold loop1Codes
      by_cases hsc : seen c = true
      · simp only [hsc, ↓reduceIte]
        have hhas1' : has1 = true → seen 1#u8 = true ∨ 1#u8 ∈ rest := by
          intro h; rcases hhas1 h with hs | hm
          · exact Or.inl hs
          · rcases List.mem_cons.mp hm with rfl | hm'
            · exact Or.inl hsc
            · exact Or.inr hm'
        rw [ih has1 has3 seen hhas1' h31 (fun hs hm => hmem1 hs (List.mem_cons_of_mem _ hm))]
        simp [hsc]
      · have hsc_f : seen c = false := Bool.eq_false_iff.mpr hsc
        simp only [hsc_f, Bool.false_eq_true, ↓reduceIte]
        set seen1 := fun x => if x = c then true else seen x
        have hd_cons : (((c :: rest).filter (fun x => !seen x)).eraseDups) =
            c :: (rest.filter (fun x => !seen1 x)).eraseDups := by
          have hf_cons : (c :: rest).filter (fun x => !seen x) = c :: rest.filter (fun x => !seen x) := by
            simp [hsc_f]
          rw [hf_cons, List.eraseDups_cons]
          congr 1
          rw [List.filter_filter]
          congr 1
          apply List.filter_congr; intro x _
          by_cases hx : x = c <;> simp [seen1, hx]
        set d' := (rest.filter (fun x => !seen1 x)).eraseDups
        have hc_not_d' : c ∉ d' := by
          intro hm
          have hf := List.mem_filter.mp (List.mem_eraseDups.mp hm)
          simp [seen1] at hf
        by_cases hc3 : c = 3#u8 ∧ has1 = true ∧ (!seen1 1#u8) = true
        · obtain ⟨rfl, rfl, hc3_s⟩ := hc3
          have h1ne3 : (1#u8 : U8) ≠ 3#u8 := by decide
          have hs1_f : seen 1#u8 = false := by
            have := hc3_s; simp [seen1, h1ne3] at this; exact this
          conv_lhs => simp only [h1ne3, hs1_f, Bool.not_false, and_self, ↓reduceIte]
          have h1_in_rest : 1#u8 ∈ rest := by
            rcases hhas1 rfl with hs | hm
            · rw [hs1_f] at hs; cases hs
            · rcases List.mem_cons.mp hm with heq | hm'
              · exact absurd heq h1ne3
              · exact hm'
          have h1_in_d' : 1#u8 ∈ d' := by
            rw [List.mem_eraseDups, List.mem_filter]
            exact ⟨h1_in_rest, by simp [seen1, h1ne3, hs1_f]⟩
          set seen2 := fun x => if x = 1#u8 then true else seen1 x
          have hih := ih true has3 seen2 (fun _ => Or.inl (by simp [seen2]))
            (fun _ _ => by simp [seen2]) (fun hs _ => by simp [seen2] at hs)
          dsimp only at hih
          split at hih
          · exfalso; rename_i hbad; simp [seen2] at hbad
          rw [hih, hd_cons]
          have h3_in_cd : 3#u8 ∈ 3#u8 :: d' := List.mem_cons_self
          have hcond_rhs : true = true ∧ !seen 1#u8 = true ∧ 3#u8 ∈ 3#u8 :: d' := ⟨rfl, by simp [hs1_f], h3_in_cd⟩
          split
          swap
          · exfalso; rename_i hno; exact hno hcond_rhs
          have hi3 : (3#u8 :: d').idxOf? 3#u8 = some 0 := by simp [List.idxOf?_cons]
          obtain ⟨i1, hi1⟩ := idxOf?_eq_some_of_mem (List.mem_cons_of_mem (3#u8) h1_in_d')
          have hi1_pos : 0 < i1 := by
            simp only [List.idxOf?_cons, beq_eq_false_iff_ne.mpr (Ne.symm h1ne3), Bool.false_eq_true, ↓reduceIte] at hi1
            cases hq : d'.idxOf? 1#u8 with
            | none => simp [hq] at hi1
            | some j => simp [hq] at hi1; omega
          rw [hi1, hi3]
          simp only [hi1_pos, ↓reduceIte]
          have hw1 : (3#u8 :: d').filter (· != 1#u8) = 3#u8 :: d'.filter (· != 1#u8) := by
            simp [Ne.symm h1ne3]
          rw [hw1]
          have hp3 : (3#u8 :: d'.filter (· != 1#u8)).idxOf 3#u8 = 0 := by simp
          rw [hp3]
          simp only [List.take_zero, List.nil_append, List.singleton_append, List.drop_zero, List.cons.injEq, true_and]
          have hfilt : (rest.filter (fun x => !seen2 x)) = (rest.filter (fun x => !seen1 x)).filter (· != 1#u8) := by
            rw [List.filter_filter]; apply List.filter_congr; intro x _
            by_cases hx : x = 1#u8 <;> simp [seen2, hx]
          have her_filt : ∀ (l : List U8) (p : U8 → Bool), (l.filter p).eraseDups = l.eraseDups.filter p := by
            intro l p
            induction hlen : l.length using Nat.strongRecOn generalizing l with
            | ind n ihn =>
              cases l with
              | nil => rfl
              | cons y ys =>
                cases hp : p y with
                | true =>
                  simp only [List.filter_cons, hp, ↓reduceIte, List.eraseDups_cons]
                  congr 1
                  rw [← ihn (ys.filter (fun b => !(b == y))).length
                    (by simp at hlen; have := List.length_filter_le (fun b => !(b == y)) ys; omega) _ rfl]
                  congr 1
                  rw [List.filter_filter, List.filter_filter]
                  apply List.filter_congr; intro z _; exact Bool.and_comm _ _
                | false =>
                  simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.eraseDups_cons]
                  rw [← ihn (ys.filter (fun b => !(b == y))).length
                    (by simp at hlen; have := List.length_filter_le (fun b => !(b == y)) ys; omega) _ rfl]
                  congr 1
                  rw [List.filter_filter]
                  apply List.filter_congr; intro z _
                  by_cases hzy : z = y
                  · subst hzy; simp [hp]
                  · simp [hzy]
          rw [hfilt, her_filt]
        · have hc3_lhs : ¬ (c = 3#u8 ∧ has1 = true ∧ (!(if 1#u8 = c then true else seen 1#u8)) = true) := hc3
          simp only [hc3_lhs, ↓reduceIte]
          have hnot_hc1 : ¬ (c = 1#u8 ∧ has3 = true ∧ seen1 3#u8 = true) := by
            rintro ⟨rfl, -, hs3⟩
            have h1ne3 : (3#u8 : U8) ≠ 1#u8 := by decide
            have hs3' : seen 3#u8 = true := by simpa [seen1, h1ne3] using hs3
            have hh1 : has1 = true := hmem1 hsc_f List.mem_cons_self
            have hs1 : seen 1#u8 = true := h31 hh1 hs3'
            rw [hsc_f] at hs1; cases hs1
          dsimp only [seen1] at hnot_hc1
          simp only [hnot_hc1, ↓reduceIte]
          have hhas1' : has1 = true → seen1 1#u8 = true ∨ 1#u8 ∈ rest := by
            intro h; rcases hhas1 h with hs | hm
            · exact Or.inl (by by_cases h1 : (1#u8 : U8) = c <;> simp [seen1, h1, hs])
            · rcases List.mem_cons.mp hm with rfl | hm'
              · exact Or.inl (by simp [seen1])
              · exact Or.inr hm'
          have h31' : has1 = true → seen1 3#u8 = true → seen1 1#u8 = true := by
            intro hh1 hs3
            by_cases hceq3 : c = 3#u8
            · subst hceq3
              by_contra h1f
              have : !seen1 1#u8 = true := by
                cases h : seen1 1#u8 with | true => exact absurd h h1f | false => rfl
              exact hc3 ⟨rfl, hh1, this⟩
            · have hs3' : seen 3#u8 = true := by simpa [seen1, Ne.symm hceq3] using hs3
              have hs1 := h31 hh1 hs3'
              by_cases h1 : (1#u8 : U8) = c <;> simp [seen1, h1, hs1]
          have hmem1' : seen1 1#u8 = false → 1#u8 ∈ rest → has1 = true := by
            intro hs1 hm
            have hs1' : seen 1#u8 = false := by
              by_cases h1 : (1#u8 : U8) = c
              · simp [seen1, h1] at hs1
              · simpa [seen1, h1] using hs1
            exact hmem1 hs1' (List.mem_cons_of_mem _ hm)
          rw [ih has1 has3 seen1 hhas1' h31' hmem1', hd_cons]
          dsimp only
          have hd'_eq : (rest.filter (fun x => !seen1 x)).eraseDups = d' := rfl
          rw [hd'_eq]
          by_cases hc1 : c = 1#u8
          · subst hc1
            have hnot_s1 : ¬ (has1 = true ∧ !seen1 1#u8 = true ∧ 3#u8 ∈ d') := by simp [seen1]
            simp only [hnot_s1, ↓reduceIte]
            by_cases hcond : has1 = true ∧ !seen 1#u8 = true ∧ 3#u8 ∈ 1#u8 :: d'
            · simp only [hcond]
              have hi1 : (1#u8 :: d').idxOf? 1#u8 = some 0 := by simp [List.idxOf?_cons]
              rw [hi1]
              cases (1#u8 :: d').idxOf? 3#u8 with
              | none => rfl
              | some i3 => simp
            · simp only [hcond, ↓reduceIte]
          · have hs1_eq : seen1 1#u8 = seen 1#u8 := by simp [seen1, Ne.symm hc1]
            have hne3 : c = 3#u8 → ¬ (has1 = true ∧ !seen 1#u8 = true) := by
              intro h3 ⟨h1, hs1⟩
              have hs1b : (!seen1 1#u8) = true := by
                rw [hs1_eq]; cases h : seen 1#u8 with | true => simp [h] at hs1 | false => rfl
              exact hc3 ⟨h3, h1, hs1b⟩
            by_cases hcond : has1 = true ∧ !seen 1#u8 = true ∧ 3#u8 ∈ d'
            · have hcne3 : c ≠ 3#u8 := fun h3 => hne3 h3 ⟨hcond.1, hcond.2.1⟩
              have hcond' : has1 = true ∧ !seen1 1#u8 = true ∧ 3#u8 ∈ d' := by
                rw [hs1_eq]; exact hcond
              have hcond_c : has1 = true ∧ !seen 1#u8 = true ∧ 3#u8 ∈ c :: d' :=
                ⟨hcond.1, hcond.2.1, List.mem_cons_of_mem _ hcond.2.2⟩
              simp only [hcond', hcond_c]
              have hi1_cons : (c :: d').idxOf? 1#u8 = (d'.idxOf? 1#u8).map (· + 1) := by
                simp [List.idxOf?_cons, beq_eq_false_iff_ne.mpr hc1]
              have hi3_cons : (c :: d').idxOf? 3#u8 = (d'.idxOf? 3#u8).map (· + 1) := by
                simp [List.idxOf?_cons, beq_eq_false_iff_ne.mpr hcne3]
              rw [hi1_cons, hi3_cons]
              cases h1q : d'.idxOf? 1#u8 with
              | none => rfl
              | some i1 =>
                cases h3q : d'.idxOf? 3#u8 with
                | none => rfl
                | some i3 =>
                  simp only [Option.map_some, Nat.add_lt_add_iff_right]
                  by_cases hlt : i3 < i1
                  · simp only [hlt, ↓reduceIte]
                    have hw1 : (c :: d').filter (· != 1#u8) = c :: d'.filter (· != 1#u8) := by
                      simp [hc1]
                    rw [hw1]
                    have hp3 : (c :: d'.filter (· != 1#u8)).idxOf 3#u8 = (d'.filter (· != 1#u8)).idxOf 3#u8 + 1 := by
                      simp only [List.idxOf_cons, beq_eq_false_iff_ne.mpr hcne3, Bool.false_eq_true, ↓reduceIte]
                    rw [hp3]
                    simp [List.take_succ_cons, List.drop_succ_cons]
                  · simp [hlt]
            · have hcond' : ¬ (has1 = true ∧ !seen1 1#u8 = true ∧ 3#u8 ∈ d') := by
                rw [hs1_eq]; exact hcond
              have hcond_c : ¬ (has1 = true ∧ !seen 1#u8 = true ∧ 3#u8 ∈ c :: d') := by
                rintro ⟨h1, hs1, hm⟩
                rcases List.mem_cons.mp hm with h3 | hm'
                · exact hne3 h3.symm ⟨h1, hs1⟩
                · exact hcond ⟨h1, hs1, hm'⟩
              simp only [hcond', hcond_c, ↓reduceIte]
  have hmain := hdedup_step prl (prl.contains 1#u8) (prl.contains 3#u8) (fun _ => false)
    (fun h => Or.inr (List.elem_iff.mp h)) (fun _ h => by cases h)
    (fun _ hm => List.elem_iff.mpr hm)
  have htf : ((!decide (false = true)) = true) = True := by decide
  simp only [Bool.not_false, List.filter_true, htf, true_and] at hmain
  rw [hmain]
  -- Now map `ofW` through `eraseDups`, `idxOf?`, `filter`, `take`, `drop` (using `ofW` injectivity!)
  have hofW_inj : Function.Injective ofW := fun a b h => UScalar.eq_of_val_eq (by simpa [ofW, UInt8.ext_iff] using h)
  have hmap_er : ∀ (l : List U8), (l.map ofW).eraseDups = l.eraseDups.map ofW := by
    intro l
    induction hlen : l.length using Nat.strongRecOn generalizing l with
    | ind n ih =>
      cases l with
      | nil => rfl
      | cons x xs =>
        simp only [List.map_cons, List.eraseDups_cons]
        congr 1
        rw [List.filter_map]
        have hf : xs.filter ((fun b => !(b == ofW x)) ∘ ofW) = xs.filter (fun b => !(b == x)) := by
          apply List.filter_congr; intro y _; simp only [Function.comp_apply]
          rw [Bool.eq_iff_iff]; simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
          exact ⟨fun h he => h (congrArg ofW he), fun h he => h (hofW_inj he)⟩
        rw [hf]
        exact ih _ (by simp at hlen; have := List.length_filter_le (fun b => !(b == x)) xs; omega) _ rfl
  have hmap_idx : ∀ (l : List U8) (x : U8), (l.map ofW).idxOf? (ofW x) = l.idxOf? x := by
    intro l x
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons, List.idxOf?_cons]
      have hbeq : (ofW y == ofW x) = (y == x) := by
        rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact ⟨fun h => hofW_inj h, congrArg ofW⟩
      rw [hbeq, ih]
  have hmap_idxN : ∀ (l : List U8) (x : U8), (l.map ofW).idxOf (ofW x) = l.idxOf x := by
    intro l x
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons]
      by_cases h : y = x
      · subst h; simp
      · have h' : ofW y ≠ ofW x := fun he => h (hofW_inj he)
        simp only [List.idxOf_cons, beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h',
          Bool.false_eq_true, ↓reduceIte, ih]
  have hmap_filt : ∀ (l : List U8) (x : U8),
      (l.map ofW).filter (· != ofW x) = (l.filter (· != x)).map ofW := by
    intro l x
    rw [List.filter_map]
    exact congrArg (List.map ofW) (List.filter_congr fun y _ => by
      simp only [Function.comp_apply]
      rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]
      exact ⟨fun h he => h (congrArg ofW he), fun h he => h (hofW_inj he)⟩)
  unfold Dhcp.normalizePrl
  rw [hmap_er prl]
  dsimp only
  have h1of : ofW 1#u8 = 1 := rfl
  have h3of : ofW 3#u8 = 3 := rfl
  rw [← h1of, ← h3of, hmap_idx, hmap_idx]
  by_cases hcond : prl.contains 1#u8 = true ∧ 3#u8 ∈ prl.eraseDups
  · simp only [hcond, and_self, ↓reduceIte]
    cases hi1 : prl.eraseDups.idxOf? 1#u8 with
    | none => rfl
    | some i1 =>
      cases hi3 : prl.eraseDups.idxOf? 3#u8 with
      | none => rfl
      | some i3 =>
        by_cases hlt : i3 < i1
        · dsimp only
          simp only [hlt, ↓reduceIte, hmap_filt, hmap_idxN, List.map_append, List.map_take,
            List.map_drop, List.map_singleton]
        · simp [hlt]
  · simp only [hcond, ↓reduceIte]
    cases hi1 : prl.eraseDups.idxOf? 1#u8 with
    | none => rfl
    | some i1 =>
      cases hi3 : prl.eraseDups.idxOf? 3#u8 with
      | none => rfl
      | some i3 =>
        exfalso
        apply hcond
        have hm1 : 1#u8 ∈ prl.eraseDups := mem_of_idxOf?_eq_some hi1
        have hm3 : 3#u8 ∈ prl.eraseDups := mem_of_idxOf?_eq_some hi3
        exact ⟨List.elem_iff.mpr (List.mem_eraseDups.mp hm1), hm3⟩

/-- Running `emitCode` across a `Nodup` sequence of target codes `cs` places all matching
elements of `l` (whose codes are `Nodup`) at the front in `cs` order. -/
private theorem foldl_emitCode_spec :
    ∀ (cs : List U8) (l : List dhcp.OptionEntry) (dst : Nat),
      cs.Nodup → (l.map (·.code)).Nodup → dst ≤ l.length →
      (∀ c ∈ cs, ∀ e ∈ l.take dst, e.code ≠ c) →
      let (l', dst') := cs.foldl (fun st c => emitCode st.1 st.2 c) (l, dst)
      l'.Perm l ∧ dst ≤ dst' ∧ dst' ≤ l'.length ∧
      l'.take dst = l.take dst ∧
      ((l'.drop dst).take (dst' - dst)).map (·.code) = cs.filter (fun c => (l.drop dst).any (fun e => e.code == c)) ∧
      (∀ c ∈ cs, ∀ e ∈ l'.drop dst', e.code ≠ c) := by
  intro cs
  induction cs with
  | nil =>
    intro l dst _ _ hdst _
    simp [List.Perm.refl, hdst]
  | cons c rest ih =>
    intro l dst hnd_cs hnd_l hdst hdisj
    simp only [List.nodup_cons] at hnd_cs
    simp only [List.foldl_cons]
    have hstep : emitCode l dst c =
        match (l.drop dst).findIdx? (fun e => e.code == c) with
        | none => (l, dst)
        | some rel => if h : dst + rel < l.length then (moveTo l dst (dst + rel) h, dst + 1) else (l, dst) := rfl
    rw [hstep]
    cases hf : (l.drop dst).findIdx? (fun e => e.code == c) with
    | none =>
      have hc_not_drop : (l.drop dst).any (fun e => e.code == c) = false := by
        rw [List.any_eq_false]
        intro x hx; simp [List.findIdx?_eq_none_iff.mp hf x hx]
      have hdisj' : ∀ x ∈ rest, ∀ e ∈ l.take dst, e.code ≠ x :=
        fun x hx e he => hdisj x (List.mem_cons_of_mem _ hx) e he
      have hih := ih l dst hnd_cs.2 hnd_l hdst hdisj'
      simp only [List.filter_cons, hc_not_drop, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, fun x hx e he => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · have hm : e ∈ l := hih.1.subset (List.mem_of_mem_drop he)
        have hsp : l = l.take dst ++ l.drop dst := (List.take_append_drop _ _).symm
        rw [hsp] at hm
        rcases List.mem_append.mp hm with h1 | h2
        · exact hdisj x List.mem_cons_self e h1
        · exact fun heq => by
            have := List.findIdx?_eq_none_iff.mp hf e h2
            simp [heq] at this
      · exact hih.2.2.2.2.2 x hx' e he
    | some rel =>
      have hrel_lt : rel < (l.drop dst).length := (List.findIdx?_eq_some_iff_getElem.mp hf).1
      have hidx_lt : dst + rel < l.length := by rw [List.length_drop] at hrel_lt; omega
      have hcode_eq : (l[dst + rel]'hidx_lt).code = c := by
        have h1 := (List.findIdx?_eq_some_iff_getElem.mp hf).2.1
        simpa [List.getElem_drop] using h1
      simp only [hidx_lt, ↓reduceDIte]
      set l1 := moveTo l dst (dst + rel) hidx_lt
      have hperm1 : l1.Perm l := moveTo_perm l dst (dst + rel) (by omega) hidx_lt
      have hlen1 : l1.length = l.length := moveTo_length l dst (dst + rel) (by omega) hidx_lt
      have hnd1 : (l1.map (·.code)).Nodup := (hperm1.map (·.code)).nodup_iff.mpr hnd_l
      have htake1 : l1.take dst = l.take dst := by
        unfold l1 moveTo
        rw [List.append_assoc, List.append_assoc, List.take_append_of_le_length (by simp; omega), List.take_take]
        simp
      have hget_dst : l1[dst]'(by omega) = l[dst + rel]'hidx_lt := by
        rw [getElem_moveTo l dst (dst + rel) (by omega) hidx_lt dst (by omega)]
        simp
      have htake1_succ : l1.take (dst + 1) = l.take dst ++ [l[dst + rel]'hidx_lt] := by
        rw [List.take_succ_eq_append_getElem (by omega), htake1, hget_dst]
      have hdisj' : ∀ x ∈ rest, ∀ e ∈ l1.take (dst + 1), e.code ≠ x := by
        intro x hx e he
        rw [htake1_succ] at he
        rcases List.mem_append.mp he with h1 | h2
        · exact hdisj x (List.mem_cons_of_mem _ hx) e h1
        · simp only [List.mem_singleton] at h2; subst h2
          rw [hcode_eq]; exact fun heq => hnd_cs.1 (heq ▸ hx)
      have hih := ih l1 (dst + 1) hnd_cs.2 hnd1 (by omega) hdisj'
      dsimp only at hih
      have hc_in_drop : (l.drop dst).any (fun e => e.code == c) = true := by
        rw [List.any_eq_true]
        refine ⟨l[dst + rel]'hidx_lt, ?_, by simp [hcode_eq]⟩
        have : l[dst + rel]'hidx_lt = (l.drop dst)[rel]'hrel_lt := by simp [List.getElem_drop]
        rw [this]; exact List.getElem_mem hrel_lt
      have hdrop_any_eq : ∀ x ∈ rest,
          (l1.drop (dst + 1)).any (fun e => e.code == x) = (l.drop dst).any (fun e => e.code == x) := by
        intro x hx
        have hdrop_perm : l1.drop dst |>.Perm (l.drop dst) := by
          have h1 : l1.take dst ++ l1.drop dst = l1 := List.take_append_drop _ _
          have h2 : l.take dst ++ l.drop dst = l := List.take_append_drop _ _
          rw [← h1, ← h2, htake1] at hperm1
          exact (List.perm_append_left_iff _).mp hperm1
        have hdrop_cons : l1.drop dst = l[dst + rel]'hidx_lt :: l1.drop (dst + 1) := by
          rw [List.drop_eq_getElem_cons (by omega), hget_dst]
        have hxne : c ≠ x := fun heq => hnd_cs.1 (heq ▸ hx)
        rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
        constructor
        · rintro ⟨e, he, hbe⟩
          exact ⟨e, hdrop_perm.subset (by rw [hdrop_cons]; exact List.mem_cons_of_mem _ he), hbe⟩
        · rintro ⟨e, he, hbe⟩
          have hm := hdrop_perm.symm.subset he
          rw [hdrop_cons] at hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · simp only [beq_iff_eq, hcode_eq] at hbe; exact absurd hbe hxne
          · exact ⟨e, hm', hbe⟩
      have hfilt_eq : rest.filter (fun x => (l1.drop (dst + 1)).any (fun e => e.code == x)) =
          rest.filter (fun x => (l.drop dst).any (fun e => e.code == x)) :=
        List.filter_congr (fun x hx => hdrop_any_eq x hx)
      set st' := rest.foldl (fun st c => emitCode st.1 st.2 c) (l1, dst + 1)
      have hst'_take_dst : st'.1.take dst = l.take dst := by
        have h1 := hih.2.2.2.1
        have := congrArg (List.take dst) h1
        rw [List.take_take, List.take_take, Nat.min_eq_left (by omega), htake1] at this
        exact this
      have hst'_get_dst : st'.1[dst]'(by have := hih.2.1; have := hih.2.2.1; omega) = l[dst + rel]'hidx_lt := by
        have h1 := hih.2.2.2.1
        have := congrArg (fun xs => xs[dst]?) h1
        have hlen_st : dst < st'.1.length := by have := hih.2.1; have := hih.2.2.1; omega
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
          List.getElem?_eq_getElem hlen_st, List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
        rw [this, hget_dst]
      have hsplit_mid : (st'.1.drop dst).take (st'.2 - dst) =
          (l[dst + rel]'hidx_lt) :: (st'.1.drop (dst + 1)).take (st'.2 - (dst + 1)) := by
        have h1 : st'.2 - dst = (st'.2 - (dst + 1)) + 1 := by have := hih.2.1; omega
        rw [List.drop_eq_getElem_cons (by have := hih.2.1; have := hih.2.2.1; omega),
          hst'_get_dst, h1, List.take_succ_cons]
      refine ⟨hih.1.trans hperm1, by have := hih.2.1; omega, hih.2.2.1, hst'_take_dst, ?_, ?_⟩
      · rw [hsplit_mid, List.map_cons, hcode_eq, hih.2.2.2.2.1, hfilt_eq]
        simp [hc_in_drop]
      · intro x hx e he
        rcases List.mem_cons.mp hx with rfl | hx'
        · -- e is in st'.1.drop st'.2, while st'.1[dst] has code c and st'.1 has Nodup codes!
          intro heq
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
          rw [List.length_drop] at hj
          rw [List.getElem_drop] at heq
          have hnd_st : (st'.1.map (·.code)).Nodup := (hih.1.map (·.code)).nodup_iff.mpr hnd1
          rw [List.nodup_iff_injective_getElem] at hnd_st
          have hpos := hih.2.1
          have hinj := @hnd_st ⟨st'.2 + j, by simp; omega⟩ ⟨dst, by simp; omega⟩ (by
            simp only [List.getElem_map, hst'_get_dst, hcode_eq]; exact heq)
          simp at hinj; omega
        · exact hih.2.2.2.2.2 x hx' e he

/-- Main specification of `order_reply_options`: returns a permutation of `options` with
code 1 before code 3 (when both exist) and requested options in `Dhcp.normalizePrl (wire prl)`
order. -/
theorem order_reply_options_spec (prl : Slice U8) (options : Slice dhcp.OptionEntry)
    (hnodup : (options.val.map (·.code)).Nodup) :
    ∃ options', dhcp.order_reply_options prl options = ok options' ∧
      options'.val.Perm options.val ∧
      ((options'.val.map (fun e => ofW e.code)).filter (fun c => (Dhcp.normalizePrl (wire prl)).contains c) =
        (Dhcp.normalizePrl (wire prl)).filter (fun c => (options'.val.map (fun e => ofW e.code)).contains c)) ∧
      (∀ i1 i3 (h1 : i1 < options'.val.length) (h3 : i3 < options'.val.length),
        options'.val[i1].code = 1#u8 → options'.val[i3].code = 3#u8 → i1 < i3) := by
  unfold dhcp.order_reply_options
  rw [order_loop0_spec prl prl.val.length false false 0#usize (by simp) (by simp), bind_ok₂]
  have h0u : (0#usize).val = 0 := rfl
  simp only [Bool.false_or, h0u, List.drop_zero]
  set has1 := prl.val.contains 1#u8
  set has3 := prl.val.contains 3#u8
  obtain ⟨o1, ho1, ho1v⟩ := loop1_exec prl has1 has3 prl.val.length options
    (Array.repeat 256#usize false) 0#usize 0#usize (by simp) (by simp) (by simp)
  rw [ho1, bind_ok]
  have hseen0 : (fun c : U8 => (Array.repeat 256#usize false).val[c.val]'(by rw [(Array.repeat 256#usize false).property]; have := u8_lt c; simp; omega)) =
      (fun _ => false) := by
    funext c; simp only [Array.repeat_val, List.getElem_replicate]
  rw [hseen0, h0u, List.drop_zero] at ho1v
  set cs := loop1Codes prl.val has1 has3 (fun _ => false) prl.val
  have hcs_map : cs.map ofW = Dhcp.normalizePrl (wire prl) := loop1Codes_eq_normalizePrl prl.val
  have hnorm_nd : (Dhcp.normalizePrl (wire prl)).Nodup := normalizePrl_nodup (wire prl)
  have hcs_nd : cs.Nodup := by
    have hnd : (cs.map ofW).Nodup := by rw [hcs_map]; exact hnorm_nd
    exact List.Nodup.of_map ofW hnd
  have hfold := foldl_emitCode_spec cs options.val 0 hcs_nd hnodup (Nat.zero_le _) (by simp)
  set st := cs.foldl (fun st c => emitCode st.1 st.2 c) (options.val, 0)
  have ho1_eq : o1.val = st.1 := ho1v
  have ho1_perm : o1.val.Perm options.val := ho1_eq ▸ hfold.1
  have ho1_nd : (o1.val.map (·.code)).Nodup := (ho1_perm.map (·.code)).nodup_iff.mpr hnodup
  have hst_dst : st.2 ≤ o1.val.length := by rw [ho1_eq]; exact hfold.2.2.1
  have hst_pre : (o1.val.take st.2).map (·.code) = cs.filter (fun c => options.val.any (fun e => e.code == c)) := by
    simpa [ho1_eq] using hfold.2.2.2.2.1
  have hst_suf : ∀ c ∈ cs, ∀ e ∈ o1.val.drop st.2, e.code ≠ c := by
    simpa [ho1_eq] using hfold.2.2.2.2.2
  have ho1_filter_eq :
      (o1.val.map (·.code)).filter (fun c => cs.contains c) =
        cs.filter (fun c => (o1.val.map (·.code)).contains c) := by
    have hsp : o1.val = o1.val.take st.2 ++ o1.val.drop st.2 := (List.take_append_drop _ _).symm
    have hpre_all : ((o1.val.take st.2).map (·.code)).filter (fun c => cs.contains c) = (o1.val.take st.2).map (·.code) := by
      apply List.filter_eq_self.mpr
      intro c hc; rw [hst_pre, List.mem_filter] at hc; exact List.elem_iff.mpr hc.1
    have hsuf_nil : ((o1.val.drop st.2).map (·.code)).filter (fun c => cs.contains c) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro c hc
      rw [List.mem_map] at hc; obtain ⟨e, he, rfl⟩ := hc
      intro hmem
      exact hst_suf e.code (List.elem_iff.mp hmem) e he rfl
    conv_lhs => rw [hsp, List.map_append, List.filter_append, hpre_all, hsuf_nil, List.append_nil]
    rw [hst_pre]
    apply List.filter_congr
    intro c _
    rw [Bool.eq_iff_iff, List.any_eq_true, List.elem_iff, List.mem_map]
    constructor
    · rintro ⟨e, he, hbe⟩
      exact ⟨e, ho1_perm.symm.subset he, by simpa using hbe⟩
    · rintro ⟨e, he, hce⟩
      exact ⟨e, ho1_perm.subset he, by simp [hce]⟩
  -- Helper: lift filter equation across `ofW`
  have lift_filter : ∀ (l : List dhcp.OptionEntry),
      (l.map (·.code)).filter (fun c => cs.contains c) = cs.filter (fun c => (l.map (·.code)).contains c) →
      (l.map (fun e => ofW e.code)).filter (fun c => (Dhcp.normalizePrl (wire prl)).contains c) =
        (Dhcp.normalizePrl (wire prl)).filter (fun c => (l.map (fun e => ofW e.code)).contains c) := by
    intro l heq
    have hofW_inj : Function.Injective ofW := fun a b h => UScalar.eq_of_val_eq (by simpa [ofW, UInt8.ext_iff] using h)
    have h1 : (l.map (fun e => ofW e.code)).filter (fun c => (Dhcp.normalizePrl (wire prl)).contains c) =
        ((l.map (·.code)).filter (fun c => cs.contains c)).map ofW := by
      have hm : l.map (fun e => ofW e.code) = (l.map (·.code)).map ofW := by simp [List.map_map]
      rw [hm, ← hcs_map, List.filter_map]
      exact congrArg (List.map ofW) (List.filter_congr fun x _ => by
        simp only [Function.comp_apply]
        rw [Bool.eq_iff_iff, List.elem_iff, List.elem_iff, List.mem_map]
        exact ⟨fun ⟨y, hy, hyx⟩ => hofW_inj hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩)
    have h2 : (Dhcp.normalizePrl (wire prl)).filter (fun c => (l.map (fun e => ofW e.code)).contains c) =
        (cs.filter (fun c => (l.map (·.code)).contains c)).map ofW := by
      rw [← hcs_map, List.filter_map]
      exact congrArg (List.map ofW) (List.filter_congr fun x _ => by
        simp only [Function.comp_apply]
        rw [Bool.eq_iff_iff, List.elem_iff, List.elem_iff, List.mem_map, List.mem_map]
        exact ⟨fun ⟨e, he, heq⟩ => ⟨e, he, hofW_inj heq⟩, fun ⟨e, he, heq⟩ => ⟨e, he, congrArg ofW heq⟩⟩)
    rw [h1, h2, heq]
  -- Final 1-before-3 adjustment
  obtain ⟨idx1, hidx1, -, hle1, hne1, hfound1⟩ := find_option_spec o1 0#usize 1#u8 (by simp)
  obtain ⟨idx3, hidx3, -, hle3, hne3, hfound3⟩ := find_option_spec o1 0#usize 3#u8 (by simp)
  rw [hidx1, bind_ok, hidx3, bind_ok]
  by_cases hswap_cond : ((idx1 < Slice.len o1) && (idx3 < Slice.len o1)) && (idx3 < idx1)
  · have hlt1 : idx1.val < o1.val.length := by
      have h1 := (Bool.and_eq_true _ _).mp hswap_cond
      have h2 := (Bool.and_eq_true _ _).mp h1.1
      exact decide_eq_true_eq.mp h2.1
    have hlt3 : idx3.val < o1.val.length := by
      have h1 := (Bool.and_eq_true _ _).mp hswap_cond
      have h2 := (Bool.and_eq_true _ _).mp h1.1
      exact decide_eq_true_eq.mp h2.2
    have h3lt1 : idx3.val < idx1.val := by
      have h1 := (Bool.and_eq_true _ _).mp hswap_cond
      exact decide_eq_true_eq.mp h1.2
    simp only [hswap_cond, ↓reduceIte]
    obtain ⟨o2, ho2, ho2v⟩ := move_option_to_spec o1 idx3 idx1 (by omega) hlt1
    have ho2_perm : o2.val.Perm o1.val := ho2v ▸ moveTo_perm o1.val idx3.val idx1.val (by omega) hlt1
    have ho2_nd : (o2.val.map (·.code)).Nodup := (ho2_perm.map (·.code)).nodup_iff.mpr ho1_nd
    have h1_not_cs : 1#u8 ∉ cs := by
      -- If both 1 ∈ cs and 3 ∈ cs, then 1 precedes 3 in `normalizePrl` so in `o1`, contradicting `idx3 < idx1`!
      -- If 1 ∈ cs and 3 ∉ cs, then 1 is in `o1.take st.2` and 3 is in `o1.drop st.2`, so `idx1 < st.2 ≤ idx3`, contradicting `idx3 < idx1`!
      intro h1in
      have h1_lt_dst : idx1.val < st.2 := by
        by_contra hge
        have hm : o1.val[idx1.val]'hlt1 ∈ o1.val.drop st.2 := by
          have : o1.val[idx1.val]'hlt1 = (o1.val.drop st.2)[idx1.val - st.2]'(by rw [List.length_drop]; omega) := by
            simp [List.getElem_drop, (by omega : st.2 + (idx1.val - st.2) = idx1.val)]
          rw [this]; exact List.getElem_mem _
        exact hst_suf 1#u8 h1in _ hm (hfound1 hlt1)
      by_cases h3in : 3#u8 ∈ cs
      · -- Both 1 and 3 are in cs, and 1 precedes 3 in `Dhcp.normalizePrl`, so `idx1 < idx3`!
        have h1_before_3_norm :
            (Dhcp.normalizePrl (wire prl)).idxOf 1 < (Dhcp.normalizePrl (wire prl)).idxOf 3 := by
          unfold Dhcp.normalizePrl
          dsimp only
          have h1m : (1 : UInt8) ∈ (wire prl).eraseDups := by
            have h1' : (1 : UInt8) ∈ Dhcp.normalizePrl (wire prl) := by
              rw [← hcs_map]; exact List.mem_map.mpr ⟨1#u8, h1in, rfl⟩
            unfold Dhcp.normalizePrl at h1'; dsimp only at h1'
            cases ha : (wire prl).eraseDups.idxOf? 1 with
            | none => simp [ha] at h1'; exact List.mem_eraseDups.mpr h1'
            | some _ => exact mem_of_idxOf?_eq_some ha
          have h3m : (3 : UInt8) ∈ (wire prl).eraseDups := by
            have h3' : (3 : UInt8) ∈ Dhcp.normalizePrl (wire prl) := by
              rw [← hcs_map]; exact List.mem_map.mpr ⟨3#u8, h3in, rfl⟩
            unfold Dhcp.normalizePrl at h3'; dsimp only at h3'
            cases ha : (wire prl).eraseDups.idxOf? 1 with
            | none => simp [ha] at h3'; exact List.mem_eraseDups.mpr h3'
            | some i1 =>
              cases hb : (wire prl).eraseDups.idxOf? 3 with
              | none => simp [ha, hb] at h3'; exact List.mem_eraseDups.mpr h3'
              | some _ => exact mem_of_idxOf?_eq_some hb
          obtain ⟨i1, hi1⟩ := idxOf?_eq_some_of_mem h1m
          obtain ⟨i3, hi3⟩ := idxOf?_eq_some_of_mem h3m
          rw [hi1, hi3]
          have h1ne3 : (1 : UInt8) ≠ 3 := by decide
          by_cases hlt : i3 < i1
          · simp only [hlt, ↓reduceIte]
            set w1 := (wire prl).eraseDups.filter (· != 1)
            have h3w1 : (3 : UInt8) ∈ w1 := List.mem_filter.mpr ⟨h3m, by decide⟩
            have h1nw1 : (1 : UInt8) ∉ w1 := by simp [w1]
            have hp3_lt : w1.idxOf 3 < w1.length := List.idxOf_lt_length_iff.mpr h3w1
            have hidx1_eq : (w1.take (w1.idxOf 3) ++ [1] ++ w1.drop (w1.idxOf 3)).idxOf 1 = w1.idxOf 3 := by
              rw [List.append_assoc, idxOf_append_not_mem _ _ 1 (fun h => h1nw1 (List.mem_of_mem_take h))]
              simp [List.length_take, Nat.min_eq_left (by omega : w1.idxOf 3 ≤ w1.length)]
            have hidx3_eq : (w1.take (w1.idxOf 3) ++ [1] ++ w1.drop (w1.idxOf 3)).idxOf 3 = w1.idxOf 3 + 1 := by
              have h3nt : (3 : UInt8) ∉ w1.take (w1.idxOf 3) := by
                intro hm
                obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hm
                rw [List.length_take, Nat.min_eq_left (by omega)] at hj
                rw [List.getElem_take] at hje
                have := idxOf_le_getElem (l := w1) (a := (3 : UInt8)) (i := j) (by omega) hje
                omega
              rw [List.append_assoc, idxOf_append_not_mem _ _ 3 h3nt, List.singleton_append,
                List.idxOf_cons_ne _ h1ne3]
              have hhead : w1.drop (w1.idxOf 3) = 3 :: w1.drop (w1.idxOf 3 + 1) := by
                rw [List.drop_eq_getElem_cons hp3_lt, List.getElem_idxOf]
              rw [hhead]
              simp [List.length_take, Nat.min_eq_left (by omega : w1.idxOf 3 ≤ w1.length)]
            omega
          · simp only [hlt, ↓reduceIte]
            have heq1 : (wire prl).eraseDups.idxOf 1 = i1 := idxOf_of_idxOf?_some hi1
            have heq3 : (wire prl).eraseDups.idxOf 3 = i3 := idxOf_of_idxOf?_some hi3
            have hne : i1 ≠ i3 := by
              intro h; subst h
              obtain ⟨_, g1⟩ := getElem_of_idxOf?_some hi1
              obtain ⟨_, g3⟩ := getElem_of_idxOf?_some hi3
              rw [g1] at g3; exact h1ne3 g3
            omega
        -- In `o1.val.take st.2`, both `idx3 < idx1 < st.2` have codes 3 and 1, so in `(o1.val.take st.2).map (·.code) = cs.filter ...`, 3 appears BEFORE 1!
        -- Contradicting `h1_before_3_norm`!
        have h3_in_take : (o1.val.take st.2).map (fun e => ofW e.code) =
            (Dhcp.normalizePrl (wire prl)).filter (fun c => (options.val.map (fun e => ofW e.code)).contains c) := by
          have h1 := congrArg (List.map ofW) hst_pre
          rw [List.map_map] at h1
          have h2 : (cs.filter (fun c => options.val.any (fun e => e.code == c))).map ofW =
              (Dhcp.normalizePrl (wire prl)).filter (fun c => (options.val.map (fun e => ofW e.code)).contains c) := by
            rw [← hcs_map, List.filter_map]
            exact congrArg (List.map ofW) (List.filter_congr fun x _ => by
              simp only [Function.comp_apply]
              rw [Bool.eq_iff_iff, List.any_eq_true, List.elem_iff, List.mem_map]
              exact ⟨fun ⟨e, he, hbe⟩ => ⟨e, he, congrArg ofW (by simpa using hbe)⟩,
                fun ⟨e, he, heq⟩ => ⟨e, he, by
                  have : e.code = x := UScalar.eq_of_val_eq (by simpa [ofW, UInt8.ext_iff] using heq)
                  simp [this]⟩⟩)
          exact h1.trans h2
        -- In `l = (Dhcp.normalizePrl (wire prl))`, `idxOf 1 < idxOf 3`, so in any sublist `l.filter p` containing both 1 and 3, `idxOf 1 < idxOf 3`!
        have hfilt_order : ∀ (l : List UInt8) (p : UInt8 → Bool),
            l.Nodup → (1 : UInt8) ∈ l.filter p → (3 : UInt8) ∈ l.filter p →
            l.idxOf 1 < l.idxOf 3 → (l.filter p).idxOf 1 < (l.filter p).idxOf 3 := by
          intro l p
          induction l with
          | nil => intro _ h1; simp at h1
          | cons x xs ih =>
            intro hnd hm1 hm3 hlt
            simp only [List.nodup_cons] at hnd
            by_cases hx1 : x = 1
            · subst hx1
              have hp1 : p 1 = true := (List.mem_filter.mp hm1).2
              simp only [List.filter_cons, hp1, ↓reduceIte, List.idxOf_cons_self]
              rw [List.idxOf_cons_ne _ (by decide : (1 : UInt8) ≠ 3)]; omega
            · by_cases hx3 : x = 3
              · subst hx3; simp [List.idxOf_cons_self] at hlt
              · rw [List.idxOf_cons_ne _ hx1, List.idxOf_cons_ne _ hx3] at hlt
                have hm1' : (1 : UInt8) ∈ xs.filter p := by
                  simp only [List.filter_cons] at hm1
                  split at hm1
                  · rcases List.mem_cons.mp hm1 with h | h
                    · exact absurd h.symm hx1
                    · exact h
                  · exact hm1
                have hm3' : (3 : UInt8) ∈ xs.filter p := by
                  simp only [List.filter_cons] at hm3
                  split at hm3
                  · rcases List.mem_cons.mp hm3 with h | h
                    · exact absurd h.symm hx3
                    · exact h
                  · exact hm3
                have hrec := ih hnd.2 hm1' hm3' (by omega)
                simp only [List.filter_cons]
                split
                · rw [List.idxOf_cons_ne _ hx1, List.idxOf_cons_ne _ hx3]; omega
                · exact hrec
        set mlist := (o1.val.take st.2).map (fun e => ofW e.code)
        have hlen_m : mlist.length = st.2 := by simp [mlist, List.length_take, Nat.min_eq_left hst_dst]
        have hm_1 : mlist[idx1.val]'(by omega) = 1 := by
          simp [mlist, List.getElem_take, hfound1 hlt1]; rfl
        have hm_3 : mlist[idx3.val]'(by omega) = 3 := by
          simp [mlist, List.getElem_take, hfound3 hlt3]; rfl
        have hnd_m : mlist.Nodup := by
          rw [h3_in_take]; exact hnorm_nd.filter _
        have hidx1_m : mlist.idxOf 1 = idx1.val := by
          have := idxOf_getElem_of_nodup hnd_m idx1.val (by omega)
          simpa [hm_1] using this
        have hidx3_m : mlist.idxOf 3 = idx3.val := by
          have := idxOf_getElem_of_nodup hnd_m idx3.val (by omega)
          simpa [hm_3] using this
        have hord := hfilt_order (Dhcp.normalizePrl (wire prl))
          (fun c => (options.val.map (fun e => ofW e.code)).contains c) hnorm_nd
          (by rw [← h3_in_take, ← hm_1]; exact List.getElem_mem _)
          (by rw [← h3_in_take, ← hm_3]; exact List.getElem_mem _) h1_before_3_norm
        rw [← h3_in_take, hidx1_m, hidx3_m] at hord
        omega
      · -- 1 ∈ cs and 3 ∉ cs: impossible because `idx3 < idx1 < st.2` means `o1[idx3].code = 3 ∈ (o1.take st.2).map code ⊆ cs`!
        have hm : 3#u8 ∈ (o1.val.take st.2).map (·.code) := by
          rw [List.mem_map]
          refine ⟨o1.val[idx3.val]'hlt3, ?_, hfound3 hlt3⟩
          have : o1.val[idx3.val]'hlt3 = (o1.val.take st.2)[idx3.val]'(by rw [List.length_take, Nat.min_eq_left hst_dst]; omega) := by
            simp [List.getElem_take]
          rw [this]; exact List.getElem_mem _
        rw [hst_pre, List.mem_filter] at hm
        exact h3in hm.1
    -- Since `1#u8 ∉ cs`, moving `o1[idx1]` (whose code is 1) does not change `(map code).filter (cs.contains ·)`!
    have ho2_filt : (o2.val.map (·.code)).filter (fun c => cs.contains c) =
        (o1.val.map (·.code)).filter (fun c => cs.contains c) := by
      have h1f : cs.contains 1#u8 = false := by
        cases h : cs.contains 1#u8
        · rfl
        · exact absurd (List.elem_iff.mp h) h1_not_cs
      have hsp1 : o1.val = o1.val.take idx3.val ++ (o1.val.drop idx3.val).take (idx1.val - idx3.val) ++
          [o1.val[idx1.val]'hlt1] ++ o1.val.drop (idx1.val + 1) := by
        have ha : (o1.val.drop idx3.val).take (idx1.val - idx3.val) ++ (o1.val.drop idx3.val).drop (idx1.val - idx3.val) = o1.val.drop idx3.val :=
          List.take_append_drop _ _
        have hb : (o1.val.drop idx3.val).drop (idx1.val - idx3.val) = o1.val[idx1.val]'hlt1 :: o1.val.drop (idx1.val + 1) := by
          rw [List.drop_drop, (by omega : idx3.val + (idx1.val - idx3.val) = idx1.val), List.drop_eq_getElem_cons hlt1]
        rw [List.append_assoc, List.append_assoc, List.singleton_append, ← hb, ha, List.take_append_drop]
      rw [ho2v]
      conv_rhs => rw [hsp1]
      unfold moveTo
      simp only [List.map_append, List.map_singleton, List.filter_append, List.filter_cons,
        List.filter_nil, hfound1 hlt1, h1f, Bool.false_eq_true, ↓reduceIte,
        List.nil_append, List.append_assoc]
    have ho2_contains_eq : ∀ c, (o2.val.map (·.code)).contains c = (o1.val.map (·.code)).contains c := by
      intro c; rw [Bool.eq_iff_iff, List.elem_iff, List.elem_iff]
      exact (ho2_perm.map (·.code)).mem_iff
    refine ⟨o2, ho2, ho2_perm.trans ho1_perm, ?_, ?_⟩
    · apply lift_filter
      rw [ho2_filt, ho1_filter_eq]
      exact List.filter_congr (fun c _ => (ho2_contains_eq c).symm)
    · -- In o2, index `idx3` holds code 1, and index `idx3 + 1` holds code 3!
      intro i1 i3 hi1 hi3 hc1 hc3
      have hlen2 : o2.val.length = o1.val.length := by rw [ho2v]; exact moveTo_length _ _ _ (by omega) hlt1
      have ho2_1 : (o2.val[idx3.val]'(by omega)).code = 1#u8 := by
        have : o2.val[idx3.val]'(by omega) = o1.val[idx1.val]'hlt1 := by
          simp only [ho2v, getElem_moveTo o1.val idx3.val idx1.val (by omega) hlt1 idx3.val (by omega),
            Nat.lt_irrefl, ↓reduceIte]
        rw [this]; exact hfound1 hlt1
      have ho2_3 : (o2.val[idx3.val + 1]'(by omega)).code = 3#u8 := by
        have : o2.val[idx3.val + 1]'(by omega) = o1.val[idx3.val]'hlt3 := by
          simp only [ho2v, getElem_moveTo o1.val idx3.val idx1.val (by omega) hlt1 (idx3.val + 1) (by omega),
            (by omega : idx3.val + 1 ≤ idx1.val), ↓reduceIte, Nat.add_sub_cancel]
          split <;> [omega; (split <;> [omega; rfl])]
        rw [this]; exact hfound3 hlt3
      rw [List.nodup_iff_injective_getElem] at ho2_nd
      have he1 := @ho2_nd ⟨i1, by simp; omega⟩ ⟨idx3.val, by simp; omega⟩ (by simp [hc1, ho2_1])
      have he3 := @ho2_nd ⟨i3, by simp; omega⟩ ⟨idx3.val + 1, by simp; omega⟩ (by simp [hc3, ho2_3])
      simp at he1 he3; omega
  · simp only [hswap_cond, Bool.false_eq_true, ↓reduceIte]
    refine ⟨o1, rfl, ho1_perm, lift_filter o1.val ho1_filter_eq, ?_⟩
    intro i1 i3 hi1 hi3 hc1 hc3
    have hlt1 : idx1.val < o1.val.length := by
      by_contra hge
      exact hne1 i1 hi1 (Nat.zero_le _) (by omega) hc1
    have hlt3 : idx3.val < o1.val.length := by
      by_contra hge
      exact hne3 i3 hi3 (Nat.zero_le _) (by omega) hc3
    have hnot3lt1 : ¬ idx3.val < idx1.val := by
      intro hlt
      apply hswap_cond
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hlt1, hlt3⟩, hlt⟩
    rw [List.nodup_iff_injective_getElem] at ho1_nd
    have he1 := @ho1_nd ⟨i1, by simp; omega⟩ ⟨idx1.val, by simp; omega⟩ (by simp [hc1, hfound1 hlt1])
    have he3 := @ho1_nd ⟨i3, by simp; omega⟩ ⟨idx3.val, by simp; omega⟩ (by simp [hc3, hfound3 hlt3])
    simp at he1 he3
    have hne : i1 ≠ i3 := by intro h; subst h; rw [hc1] at hc3; cases hc3
    omega

theorem order_reply_options_total_perm (prl : Slice U8) (options : Slice dhcp.OptionEntry) :
    ∃ options', dhcp.order_reply_options prl options = ok options' ∧
      options'.val.Perm options.val := by
  unfold dhcp.order_reply_options
  rw [order_loop0_spec prl prl.val.length false false 0#usize (by simp) (by simp), bind_ok₂]
  obtain ⟨o1, ho1, ho1v⟩ := loop1_exec prl _ _ prl.val.length options
    (Array.repeat 256#usize false) 0#usize 0#usize (by simp) (by simp) (by simp)
  rw [ho1, bind_ok]
  have hfold_perm : ∀ (cs : List U8) (l : List dhcp.OptionEntry) (dst : Nat),
      dst ≤ l.length → (cs.foldl (fun st c => emitCode st.1 st.2 c) (l, dst)).1.Perm l := by
    intro cs
    induction cs with
    | nil => intro l dst _; exact List.Perm.refl _
    | cons c rest ih =>
      intro l dst hd
      simp only [List.foldl_cons]
      have hstep : emitCode l dst c =
          match (l.drop dst).findIdx? (fun e => e.code == c) with
          | none => (l, dst)
          | some rel => if h : dst + rel < l.length then (moveTo l dst (dst + rel) h, dst + 1) else (l, dst) := rfl
      rw [hstep]
      cases hf : (l.drop dst).findIdx? (fun e => e.code == c) with
      | none => exact ih l dst hd
      | some rel =>
        by_cases hlt : dst + rel < l.length
        · simp only [hlt, ↓reduceDIte]
          have hp1 := moveTo_perm l dst (dst + rel) (by omega) hlt
          have hl1 := moveTo_length l dst (dst + rel) (by omega) hlt
          exact (ih _ (dst + 1) (by omega)).trans hp1
        · simp only [hlt, ↓reduceDIte]
          exact ih l dst hd
  have hp1 : o1.val.Perm options.val := by rw [ho1v]; exact hfold_perm _ _ 0 (Nat.zero_le _)
  obtain ⟨idx1, hidx1, -, hle1, -, -⟩ := find_option_spec o1 0#usize 1#u8 (by simp)
  obtain ⟨idx3, hidx3, -, hle3, -, -⟩ := find_option_spec o1 0#usize 3#u8 (by simp)
  rw [hidx1, bind_ok, hidx3, bind_ok]
  by_cases hsw : ((idx1 < Slice.len o1) && (idx3 < Slice.len o1)) && (idx3 < idx1)
  · have hlt1 : idx1.val < o1.val.length := by
      have h1 := (Bool.and_eq_true _ _).mp hsw; exact decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp h1.1).1
    have h31 : idx3.val < idx1.val := by
      have h1 := (Bool.and_eq_true _ _).mp hsw; exact decide_eq_true_eq.mp h1.2
    simp only [hsw, ↓reduceIte]
    obtain ⟨o2, ho2, ho2v⟩ := move_option_to_spec o1 idx3 idx1 (by omega) hlt1
    exact ⟨o2, ho2, (ho2v ▸ moveTo_perm o1.val idx3.val idx1.val (by omega) hlt1).trans hp1⟩
  · simp only [hsw, Bool.false_eq_true, ↓reduceIte]
    exact ⟨o1, rfl, hp1⟩

end DhcpOrder
