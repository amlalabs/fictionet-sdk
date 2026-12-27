module

public import DomainNamesProofs.Lemmas.SyntaxFacts

@[expose] public section

namespace DomainNameMatchFacts

open DomainNames Wire Aeneas.Std

def labelMatch (first : Bool) (pattern reference : Label) : Bool :=
  if pattern == [byte 42] then first else caseEqual pattern reference

def namesMatch : Bool → Name → Name → Bool
  | _, [], [] => true
  | first, p :: ps, r :: rs => labelMatch first p r && namesMatch false ps rs
  | _, _, _ => false

theorem foldCase_val (b : Wire.Byte) :
    (foldCase b).val = if 65 ≤ b.val ∧ b.val ≤ 90 then b.val + 32 else b.val := by
  unfold foldCase
  split
  · rename_i h
    rw [byte_val, Nat.mod_eq_of_lt (by omega)]
  · rfl

theorem alnum_fold (b : Wire.Byte) : alnum (foldCase b) = alnum b := by
  apply Bool.eq_iff_iff.mpr
  simp only [alnum, letter, digit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    foldCase_val]
  split <;> omega

theorem foldCase_low_literal (b : Wire.Byte) (n : Nat) (hn : n < 65) :
    foldCase b = byte n ↔ b = byte n := by
  have hm : n % 256 = n := Nat.mod_eq_of_lt (by omega)
  constructor
  · intro he
    apply UScalar.eq_of_val_eq
    have hv := congrArg UScalar.val he
    rw [foldCase_val, byte_val, hm] at hv
    rw [byte_val, hm]
    split at hv <;> omega
  · intro he
    subst b
    unfold foldCase
    simp only [byte_val, hm]
    have hh : ¬ (65 ≤ n ∧ n ≤ 90) := by omega
    simp only [hh, ↓reduceIte]

theorem canonical_nostar (s : Bytes) :
    byte 42 ∉ canonical s ↔ byte 42 ∉ s := by
  simp only [canonical, List.mem_map, not_exists, not_and]
  constructor
  · intro h hm
    exact h (byte 42) hm (by decide +kernel)
  · intro h b hb he
    exact h ((foldCase_low_literal b 42 (by omega)).mp he ▸ hb)

theorem expansion_literal (pattern reference : Bytes) (h : byte 42 ∉ pattern) :
    StarExpansion pattern reference ↔ pattern = reference := by
  constructor
  · intro hx
    induction hx with
    | nil => rfl
    | @literal c ps ns hc hx ih =>
      have hn : byte 42 ∉ ps := fun hm => h (by simp [hm])
      rw [ih hn]
    | star hx => exact False.elim (h (by simp))
  · intro he
    subst reference
    exact StarExpansion.identity pattern h

theorem hostLabel_nostar (s : Label) (h : hostLabel s = true) : byte 42 ∉ s := by
  intro hm
  have ha : s.all (fun b => alnum b || b.val == 45) = true := by
    simp only [hostLabel, Bool.and_eq_true] at h
    exact h.1.1.2
  have hf := List.all_eq_true.mp ha (byte 42) hm
  have hn : (alnum (byte 42) || (byte 42).val == 45) = false := by decide +kernel
  rw [hn] at hf
  cases hf

theorem foldCase_low_value (b : Wire.Byte) (n : Nat) (hn : n < 65) :
    (foldCase b).val = n ↔ b.val = n := by
  rw [foldCase_val]
  split <;> omega

theorem hostLabel_canonical (s : Label) : hostLabel (canonical s) = hostLabel s := by
  have hc : (fun b => alnum (foldCase b) || (foldCase b).val == 45) =
      (fun b => alnum b || b.val == 45) := by
    funext b
    rw [alnum_fold]
    congr 1
    exact Bool.eq_iff_iff.mpr (by simpa using foldCase_low_value b 45 (by omega))
  have ha : (fun b => alnum (foldCase b)) = alnum := funext alnum_fold
  simp only [hostLabel, labelValid, canonical, List.length_map, List.all_map,
    List.head?_map, List.getLast?_map, Option.any_map, Function.comp_def, hc, ha]

theorem hostLabel_caseEqual (p r : Label) (h : caseEqual p r = true) :
    hostLabel p = hostLabel r := by
  have he : canonical p = canonical r := by simpa [caseEqual] using h
  rw [← hostLabel_canonical p, he, hostLabel_canonical]

theorem namesMatch_literal (p r : Name) (hr : r.all hostLabel = true) :
    namesMatch false p r = sameName p r := by
  induction p generalizing r with
  | nil => cases r <;> simp [namesMatch, sameName]
  | cons l ls ih =>
    cases r with
    | nil => simp [namesMatch, sameName]
    | cons k ks =>
      have hpairs : hostLabel k = true ∧ ks.all hostLabel = true := by
        simpa only [List.all_cons, Bool.and_eq_true] using hr
      have hk : hostLabel k = true := hpairs.1
      have ht : ks.all hostLabel = true := hpairs.2
      have hs : caseEqual [byte 42] k = false := by
        apply Bool.eq_false_iff.mpr
        intro he
        have hh := hostLabel_caseEqual [byte 42] k he
        have hf : hostLabel [byte 42] = false := by decide +kernel
        rw [hf, hk] at hh
        cases hh
      by_cases hp : l = [byte 42]
      · subst l
        have hn : canonical [byte 42] ≠ canonical k := by
          simpa [caseEqual] using hs
        simp [namesMatch, labelMatch, sameName, hn]
      · simp only [namesMatch, labelMatch, beq_eq_false_iff_ne.mpr hp,
          Bool.false_eq_true, ↓reduceIte, ih ks ht, sameName, List.map_cons,
          List.cons_beq_cons, caseEqual]

theorem labels_rebuild (s : Bytes) : List.intercalate [byte 46] (labels s) = s := by
  induction s with
  | nil => simp [labels]
  | cons b s ih =>
    have hn := DomainNameSyntaxFacts.labels_nonempty s
    cases hl : labels s with
    | nil => exact False.elim (hn hl)
    | cons l ls =>
      rw [DomainNameSyntaxFacts.labels_cons, hl]
      by_cases hb : b.val = 46
      · have he : b = byte 46 := UScalar.eq_of_val_eq (by simpa only [byte_val] using hb)
        simp only [hb, beq_self_eq_true, ↓reduceIte, List.intercalate_cons_cons,
          List.nil_append, List.singleton_append]
        simpa only [hl, he] using congrArg (List.cons b) ih
      · simp only [beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true, ↓reduceIte]
        rw [List.intercalate_cons_cons_left]
        simpa only [hl] using congrArg (List.cons b) ih

theorem labels_canonical (s : Bytes) :
    labels (canonical s) = (labels s).map canonical := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    change labels (foldCase b :: canonical s) = (labels (b :: s)).map canonical
    rw [DomainNameSyntaxFacts.labels_cons, DomainNameSyntaxFacts.labels_cons, ih]
    have hd : ((foldCase b).val == 46) = (b.val == 46) := by
      apply Bool.eq_iff_iff.mpr
      simpa using foldCase_low_value b 46 (by omega)
    rw [hd]
    split
    · simp [canonical]
    · cases hl : labels s <;> simp [canonical]

theorem caseEqual_labels (p r : Bytes) : caseEqual p r = sameName (labels p) (labels r) := by
  apply Bool.eq_iff_iff.mpr
  simp only [caseEqual, sameName, beq_iff_eq]
  constructor
  · intro he
    have hh := congrArg labels he
    simpa only [labels_canonical] using hh
  · intro he
    have hh : labels (canonical p) = labels (canonical r) := by
      simpa only [labels_canonical] using he
    have hr := congrArg (fun ls => List.intercalate [byte 46] ls) hh
    simpa only [labels_rebuild] using hr

theorem labels_member (s : Bytes) (c : Wire.Byte) (hc : c.val ≠ 46) :
    c ∈ s ↔ ∃ l ∈ labels s, c ∈ l := by
  induction s with
  | nil => simp [labels]
  | cons b s ih =>
    have hn := DomainNameSyntaxFacts.labels_nonempty s
    cases hl : labels s with
    | nil => exact False.elim (hn hl)
    | cons l ls =>
      by_cases hb : b.val = 46
      · have hcb : c ≠ b := by intro he; subst c; exact hc hb
        simpa [DomainNameSyntaxFacts.labels_cons, hb, hl, hcb] using ih
      · simp only [hl] at ih
        simp [DomainNameSyntaxFacts.labels_cons, hb, hl, ih, or_assoc]

theorem later_positions (ls : Name) (start : Nat) (hstart : 0 < start) :
    (ls.zipIdx start).all (fun li => !(li.1.contains (byte 42)) ||
      ((li.2 == 0) && (li.1 == [byte 42]) && !aLabel li.1)) =
      ls.all (fun l => !(l.contains (byte 42))) := by
  induction ls generalizing start with
  | nil => rfl
  | cons l ls ih =>
    have hz : (start == 0) = false := by simp [show start ≠ 0 by omega]
    simp only [List.zipIdx_cons, List.all_cons, hz, Bool.false_and, Bool.or_false]
    rw [ih (start + 1) (by omega)]

theorem wildcardPosition_cons (l : Label) (ls : Name) :
    WildcardPosition wholeLeftmost (l :: ls) =
      ((!(l.contains (byte 42)) || l == [byte 42]) &&
        ls.all (fun tail => !(tail.contains (byte 42)))) := by
  simp only [WildcardPosition, wholeLeftmost, List.zipIdx_cons, List.all_cons,
    Bool.false_or, Bool.true_and, beq_self_eq_true]
  rw [later_positions ls 1 (by omega)]
  by_cases hl : l = [byte 42]
  · subst l
    have ha : aLabel [byte 42] = false := by decide +kernel
    simp [ha]
  · simp only [beq_eq_false_iff_ne.mpr hl, Bool.false_and, Bool.or_false]

theorem namesMatch_valid (first : Bool) (ps rs : Name)
    (hr : rs.all hostLabel = true) (hm : namesMatch first ps rs = true) :
    ps.all labelValid = true := by
  induction ps generalizing first rs with
  | nil => rfl
  | cons p ps ih =>
    cases rs with
    | nil => simp [namesMatch] at hm
    | cons r rs =>
      have hr' : hostLabel r = true ∧ rs.all hostLabel = true := by
        simpa only [List.all_cons, Bool.and_eq_true] using hr
      have hm' : labelMatch first p r = true ∧ namesMatch false ps rs = true := by
        simpa only [namesMatch, Bool.and_eq_true] using hm
      have hp : labelValid p = true := by
        by_cases hs : p = [byte 42]
        · subst p
          decide +kernel
        · have hc : caseEqual p r = true := by simpa [labelMatch, hs] using hm'.1
          have hh : hostLabel p = true := (hostLabel_caseEqual p r hc).trans hr'.1
          simp only [hostLabel, Bool.and_eq_true] at hh
          exact hh.1.1.1
      simp only [List.all_cons, hp, Bool.true_and]
      exact ih false rs hr'.2 hm'.2

theorem hostLabels_sameName (ps rs : Name) (h : sameName ps rs = true) :
    ps.all hostLabel = rs.all hostLabel := by
  have he : ps.map canonical = rs.map canonical := by simpa [sameName] using h
  calc
    ps.all hostLabel = (ps.map canonical).all hostLabel := by
      simp only [List.all_map, Function.comp_def, hostLabel_canonical]
    _ = (rs.map canonical).all hostLabel := congrArg (fun ns => ns.all hostLabel) he
    _ = rs.all hostLabel := by
      simp only [List.all_map, Function.comp_def, hostLabel_canonical]

theorem namesMatch_first (ps rs : Name) (h : namesMatch false ps rs = true) :
    namesMatch true ps rs = true := by
  cases ps with
  | nil => cases rs <;> simp [namesMatch] at *
  | cons p ps =>
    cases rs with
    | nil => simp [namesMatch] at h
    | cons r rs =>
      by_cases hp : p = [byte 42]
      · simp [namesMatch, labelMatch, hp] at h
      · simpa [namesMatch, labelMatch, hp] using h

theorem hostLabels_nostar (ls : Name) (h : ls.all hostLabel = true) :
    ls.all (fun l => !(l.contains (byte 42))) = true := by
  apply List.all_eq_true.mpr
  intro l hl
  simpa using hostLabel_nostar l (List.all_eq_true.mp h l hl)

theorem expansions_literal (ps rs : Name)
    (hp : ps.all (fun l => !(l.contains (byte 42))) = true) :
    ps.Forall₂ (fun p r => StarExpansion (canonical p) (canonical r)) rs ↔
      ps.map canonical = rs.map canonical := by
  induction ps generalizing rs with
  | nil => cases rs <;> simp
  | cons p ps ih =>
    have hh := List.all_eq_true.mp hp
    have hhead : byte 42 ∉ p := by simpa using hh p (by simp)
    have htail : ps.all (fun l => !(l.contains (byte 42))) = true := by
      apply List.all_eq_true.mpr
      intro l hl
      exact hh l (List.mem_cons_of_mem p hl)
    have hn : byte 42 ∉ canonical p := (canonical_nostar p).mpr hhead
    cases rs with
    | nil => simp
    | cons r rs =>
      simp only [List.forall₂_cons, expansion_literal _ _ hn, ih rs htail,
        List.map_cons, List.cons.injEq]

theorem wildcard_head (l : Label) (ls : Name)
    (hw : WildcardPosition wholeLeftmost (l :: ls) = true)
    (hm : ∃ p ∈ l :: ls, byte 42 ∈ p) :
    l = [byte 42] ∧ ls.all (fun tail => !(tail.contains (byte 42))) = true := by
  rw [wildcardPosition_cons] at hw
  have hp : (!(l.contains (byte 42)) || l == [byte 42]) = true ∧
      ls.all (fun tail => !(tail.contains (byte 42))) = true := by
    simpa only [Bool.and_eq_true] using hw
  refine ⟨?_, hp.2⟩
  obtain ⟨p, hmem, hs⟩ := hm
  rcases List.mem_cons.mp hmem with he | ht
  · subst p
    have hor := hp.1
    simp only [Bool.or_eq_true] at hor
    rcases hor with hn | he
    · have hf : byte 42 ∉ l := by simpa using hn
      exact False.elim (hf hs)
    · exact beq_iff_eq.mp he
  · have hf : byte 42 ∉ p := by simpa using List.all_eq_true.mp hp.2 p ht
    exact False.elim (hf hs)

theorem matched_nameValid (p r : Bytes) (hp : p.length ≤ 253)
    (hr : (labels r).all hostLabel = true)
    (hm : namesMatch true (labels p) (labels r) = true) :
    nameValid (labels p) = true := by
  have hv := namesMatch_valid true (labels p) (labels r) hr hm
  simp only [nameValid, hv, Bool.true_and, DomainNameSyntaxFacts.labels_wire_length,
    decide_eq_true_eq]
  omega

theorem nameValid_text_length (p : Bytes) (h : nameValid (labels p) = true) :
    p.length ≤ 253 := by
  simp only [nameValid, Bool.and_eq_true, decide_eq_true_eq,
    DomainNameSyntaxFacts.labels_wire_length] at h
  omega

theorem dnsIdMatch_wholeLeftmost (p r : Bytes) :
    dnsIdMatch wholeLeftmost p r ↔
      hostName r = true ∧ p.length ≤ 253 ∧ namesMatch true (labels p) (labels r) = true := by
  constructor
  · rintro ⟨hr, hplain | hwild⟩
    · have hrLabels : (labels r).all hostLabel = true := by
        simp only [hostName, Bool.and_eq_true] at hr
        exact hr.2
      have hpValid : nameValid (labels p) = true := by
        simp only [hostName, Bool.and_eq_true] at hplain
        exact hplain.1.1
      refine ⟨hr, nameValid_text_length p hpValid, namesMatch_first _ _ ?_⟩
      rw [namesMatch_literal _ _ hrLabels, ← caseEqual_labels]
      exact hplain.2
    · rcases hwild with ⟨hv, hpos, hstar, hexp | hspan⟩
      · have hrLabels : (labels r).all hostLabel = true := by
          simp only [hostName, Bool.and_eq_true] at hr
          exact hr.2
        refine ⟨hr, nameValid_text_length p hv, ?_⟩
        cases hp : labels p with
        | nil => exact False.elim (DomainNameSyntaxFacts.labels_nonempty p hp)
        | cons l ls =>
          cases hh : labels r with
          | nil => exact False.elim (DomainNameSyntaxFacts.labels_nonempty r hh)
          | cons k ks =>
            have hrTail : ks.all hostLabel = true := by
              simp only [hh, List.all_cons, Bool.and_eq_true] at hrLabels
              exact hrLabels.2
            have hw : WildcardPosition wholeLeftmost (l :: ls) = true := by simpa [hp] using hpos
            have hs : ∃ label ∈ l :: ls, byte 42 ∈ label := by
              simpa only [hp] using (labels_member p (byte 42) (by decide +kernel)).mp hstar
            obtain ⟨hl, hls⟩ := wildcard_head l ls hw hs
            have he : StarExpansion (canonical l) (canonical k) ∧
                ls.Forall₂ (fun a b => StarExpansion (canonical a) (canonical b)) ks := by
              simpa only [hp, hh, List.forall₂_cons] using hexp
            have ht : namesMatch false ls ks = true := by
              rw [namesMatch_literal _ _ hrTail]
              simpa only [sameName, beq_iff_eq] using (expansions_literal ls ks hls).mp he.2
            simpa [hp, hh, hl, namesMatch, labelMatch] using ht
      · simp [wholeLeftmost] at hspan
  · rintro ⟨hr, hpLen, hm⟩
    have hrLabels : (labels r).all hostLabel = true := by
      simp only [hostName, Bool.and_eq_true] at hr
      exact hr.2
    have hv := matched_nameValid p r hpLen hrLabels hm
    refine ⟨hr, ?_⟩
    cases hp : labels p with
    | nil => exact False.elim (DomainNameSyntaxFacts.labels_nonempty p hp)
    | cons l ls =>
      cases hh : labels r with
      | nil => exact False.elim (DomainNameSyntaxFacts.labels_nonempty r hh)
      | cons k ks =>
        have hrTail : ks.all hostLabel = true := by
          simp only [hh, List.all_cons, Bool.and_eq_true] at hrLabels
          exact hrLabels.2
        by_cases hl : l = [byte 42]
        · have ht : namesMatch false ls ks = true := by
            simpa [hp, hh, hl, namesMatch, labelMatch] using hm
          have hs : sameName ls ks = true := by
            rw [← namesMatch_literal _ _ hrTail]
            exact ht
          have hhost : ls.all hostLabel = true := (hostLabels_sameName ls ks hs).trans hrTail
          have hn := hostLabels_nostar ls hhost
          refine Or.inr ⟨by simpa only [hp] using hv, ?_, ?_, Or.inl ?_⟩
          · simp only [hl, wildcardPosition_cons, beq_self_eq_true,
              Bool.or_true, Bool.true_and]
            exact hn
          · apply (labels_member p (byte 42) (by decide +kernel)).mpr
            exact ⟨[byte 42], by simp [hp, hl], by simp⟩
          · rw [hl]
            apply List.Forall₂.cons
            · have hc : canonical [byte 42] = [byte 42] := by decide +kernel
              rw [hc]
              simpa using (StarExpansion.star (run := canonical k) StarExpansion.nil)
            · apply (expansions_literal ls ks hn).mpr
              simpa only [sameName, beq_iff_eq] using hs
        · have ht : namesMatch false (labels p) (labels r) = true := by
            simpa [hp, hh, namesMatch, labelMatch, hl] using hm
          have hs : sameName (labels p) (labels r) = true := by
            rw [← namesMatch_literal _ _ hrLabels]
            exact ht
          have hhost : (labels p).all hostLabel = true :=
            (hostLabels_sameName _ _ hs).trans hrLabels
          refine Or.inl ⟨by simp [hostName, hv, hhost], ?_⟩
          rw [caseEqual_labels]
          exact hs

theorem namesMatch_text_step (first : Bool) (p r : Bytes) :
    namesMatch first (labels p) (labels r) =
      (labelMatch first (p.takeWhile (fun b => b.val != 46))
        (r.takeWhile (fun b => b.val != 46)) &&
        if (p.takeWhile (fun b => b.val != 46)).length < p.length then
          if (r.takeWhile (fun b => b.val != 46)).length < r.length then
            namesMatch false
              (labels (p.drop ((p.takeWhile (fun b => b.val != 46)).length + 1)))
              (labels (r.drop ((r.takeWhile (fun b => b.val != 46)).length + 1)))
          else false
        else decide ((r.takeWhile (fun b => b.val != 46)).length = r.length)) := by
  have hpLe := (List.takeWhile_prefix (fun b : Wire.Byte => b.val != 46) (l := p)).length_le
  have hrLe := (List.takeWhile_prefix (fun b : Wire.Byte => b.val != 46) (l := r)).length_le
  have hpFull (h : ¬ (p.takeWhile (fun b => b.val != 46)).length < p.length) :
      p.takeWhile (fun b => b.val != 46) = p := by
    have he : (p.takeWhile (fun b => b.val != 46)).length = p.length := by omega
    simpa only [he, List.take_length] using
      List.prefix_iff_eq_take.mp (List.takeWhile_prefix (fun b : Wire.Byte => b.val != 46) (l := p))
  have hrFull (h : ¬ (r.takeWhile (fun b => b.val != 46)).length < r.length) :
      r.takeWhile (fun b => b.val != 46) = r := by
    have he : (r.takeWhile (fun b => b.val != 46)).length = r.length := by omega
    simpa only [he, List.take_length] using
      List.prefix_iff_eq_take.mp (List.takeWhile_prefix (fun b : Wire.Byte => b.val != 46) (l := r))
  rw [DomainNameSyntaxFacts.labels_split p, DomainNameSyntaxFacts.labels_split r]
  by_cases hp : (p.takeWhile (fun b => b.val != 46)).length < p.length
  · simp only [hp, ↓reduceIte]
    by_cases hr : (r.takeWhile (fun b => b.val != 46)).length < r.length
    · simp only [hr, ↓reduceIte, namesMatch]
    · have hf := hrFull hr
      simp only [hf]
      have hn := DomainNameSyntaxFacts.labels_nonempty
        (p.drop ((p.takeWhile (fun b => b.val != 46)).length + 1))
      cases hh : labels (p.drop ((p.takeWhile (fun b => b.val != 46)).length + 1)) with
      | nil => exact False.elim (hn hh)
      | cons l ls => simp [namesMatch]
  · have hf := hpFull hp
    simp only [hf]
    by_cases hr : (r.takeWhile (fun b => b.val != 46)).length < r.length
    · simp only [hr, ↓reduceIte]
      have he : (r.takeWhile (fun b => b.val != 46)).length ≠ r.length := by omega
      simp only [he, decide_false]
      have hn := DomainNameSyntaxFacts.labels_nonempty
        (r.drop ((r.takeWhile (fun b => b.val != 46)).length + 1))
      cases hh : labels (r.drop ((r.takeWhile (fun b => b.val != 46)).length + 1)) with
      | nil => exact False.elim (hn hh)
      | cons l ls => simp [namesMatch]
    · have hf := hrFull hr
      simp [hf, namesMatch]

end DomainNameMatchFacts
