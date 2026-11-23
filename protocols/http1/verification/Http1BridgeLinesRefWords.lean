import Http1BridgeLinesRefOctet

/-! # The lines of a section: the request-line's words

The model's search for the first two SP of a request-line (`words`) and its
judgement of them (`startFlaw`) say what `flaw` of `Http1BridgeLinesFacts`
says of the same octets (`words_flaw`). Imports no translation. -/

namespace Http1BridgeLinesModel

open Http1Spec Http1Spec.Ref Http1BridgeLinesFacts

set_option autoImplicit false

/-! ## Octets between two positions -/

theorem range_eq (w : Bytes) (a e : Nat) : range w a e = (w.drop a).take (e - a) := by
  unfold range; rw [List.drop_take]

theorem range_take_eq (w : Bytes) (a e n : Nat) (h : e ≤ n) :
    range (w.take n) a e = range w a e := by
  unfold range
  rw [List.take_take, Nat.min_eq_left h]

theorem range_length' (w : Bytes) (a e : Nat) (he : e ≤ w.length) :
    (range w a e).length = e - a := by
  simp [range, List.length_drop, List.length_take, Nat.min_eq_left he]

theorem range_append (w : Bytes) (a e f : Nat) (hae : a ≤ e) (hef : e ≤ f) :
    range w a e ++ range w e f = range w a f := by
  rw [range_eq, range_eq, range_eq]
  have hf : f - a = (e - a) + (f - e) := by omega
  rw [hf, List.take_add, List.drop_drop]
  congr 3
  omega

/-- The first `k` octets from `a`. -/
theorem range_prefix (w : Bytes) (a e k : Nat) (hk : a + k ≤ e) :
    range w a (a + k) = (range w a e).take k := by
  rw [range_eq, range_eq, List.take_take]
  congr 1
  omega

theorem range_getElem? (w : Bytes) (a e i : Nat) (hi : a + i < e) :
    (range w a e)[i]? = w[a + i]? := by
  rw [range_eq, List.getElem?_take, ite_t (by omega), List.getElem?_drop]

/-! ## Where the SP are -/

theorem sps_shift (u : Bytes) : ∀ (b k : Nat),
    ((u.zipIdx k).filter (fun p => p.1 == bSP)).map (fun p => b + p.2) = sps u (b + k) := by
  induction u with
  | nil => intro b k; simp [sps]
  | cons x u ih =>
    intro b k
    have h1 := ih b (k + 1)
    have h2 := ih (b + k) 1
    simp only [sps, List.zipIdx_cons, List.filter_cons] at h1 h2 ⊢
    by_cases hx : (x == bSP) = true
    · simp only [hx, ↓reduceIte, List.map_cons, Nat.add_zero] at h1 h2 ⊢
      rw [h1, Nat.zero_add, h2]
      simp only [Nat.add_assoc]
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      rw [h1, Nat.zero_add, h2]
      simp only [Nat.add_assoc]

theorem sps_append (u v : Bytes) (b : Nat) : sps (u ++ v) b = sps u b ++ sps v (b + u.length) := by
  unfold sps
  rw [List.zipIdx_append, List.filter_append, List.map_append, Nat.zero_add]
  congr 1
  have := sps_shift v b u.length
  unfold sps at this
  rw [this]

theorem sps_nil_of (u : Bytes) (b : Nat) (h : bSP ∉ u) : sps u b = [] := by
  unfold sps
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro p hp
  have := List.fst_mem_of_mem_zipIdx hp
  intro he
  have : p.1 = bSP := by simpa using he
  exact h (this ▸ List.fst_mem_of_mem_zipIdx hp)

theorem sps_sp (b : Nat) : sps [bSP] b = [b] := by
  simp [sps]

theorem not_mem_of_sps_nil (u : Bytes) (b : Nat) (h : sps u b = []) : bSP ∉ u := by
  intro hm
  obtain ⟨a, r, rfl⟩ := List.append_of_mem hm
  rw [show bSP :: r = [bSP] ++ r from rfl, sps_append, sps_append, sps_sp] at h
  simp at h

/-! ## The search for the SP -/

theorem lead_le' (p : Http1Spec.Byte → Bool) (l : Bytes) : lead p l ≤ l.length :=
  takeWhile_length_le p l

theorem takeWhile_stop' {α : Type} (p : α → Bool) (l : List α)
    (h : (l.takeWhile p).length < l.length) : p (l[(l.takeWhile p).length]'h) = false := by
  induction l with
  | nil => simp at h
  | cons x t ih =>
    by_cases hx : p x = true
    · simp only [List.takeWhile_cons, hx, ↓reduceIte, List.length_cons] at h ⊢
      exact ih (by omega)
    · have hx' : p x = false := by simpa using hx
      simp only [List.takeWhile_cons, hx', Bool.false_eq_true, ↓reduceIte, List.length_nil,
        List.getElem_cons_zero]

/-- The octet that stops a run of a class inside a range is outside the class. -/
theorem lead_stop (p : Http1Spec.Byte → Bool) (w : Bytes) (a e : Nat) (he : e ≤ w.length)
    (hk : a + lead p (range w a e) < e) :
    ∃ b, w[a + lead p (range w a e)]? = some b ∧ p b = false := by
  have hlt : lead p (range w a e) < (range w a e).length := by
    rw [range_length' w a e he]; omega
  have hs := takeWhile_stop' p (range w a e) hlt
  refine ⟨_, ?_, hs⟩
  rw [← range_getElem? w a e _ hk]
  exact List.getElem?_eq_getElem hlt

theorem take_length_takeWhile' (p : Http1Spec.Byte → Bool) (l : Bytes) :
    l.take (l.takeWhile p).length = l.takeWhile p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : p a = true
    · simp only [List.takeWhile_cons, ha, ↓reduceIte, List.length_cons, List.take_succ_cons, ih]
    · simp [ha]

/-- The run of a class inside a range: its octets, all in the class. -/
theorem range_lead (p : Http1Spec.Byte → Bool) (w : Bytes) (a e : Nat) (hae : a ≤ e) :
    range w a (a + lead p (range w a e)) = (range w a e).takeWhile p := by
  have hle := lead_le' p (range w a e)
  rw [range_prefix w a e _ (by
    have := range_length' w a e
    unfold range at hle ⊢
    simp at hle
    omega)]
  unfold lead
  exact take_length_takeWhile' _ _

theorem mem_takeWhile_imp' {p : Http1Spec.Byte → Bool} {l : Bytes} {x : Http1Spec.Byte}
    (h : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : p a = true
    · simp only [List.takeWhile_cons, ha, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | h
      · exact ha
      · exact ih h
    · simp [ha] at h

theorem range_one (w : Bytes) (i : Nat) (x : Http1Spec.Byte) (h : w[i]? = some x) :
    range w i (i + 1) = [x] := by
  rw [range_eq, Nat.add_sub_cancel_left]
  have hi : i < w.length := by
    rcases Nat.lt_or_ge i w.length with h1 | h1
    · exact h1
    · rw [List.getElem?_eq_none h1] at h; cases h
  rw [List.take_one, List.head?_drop, h]
  rfl

/-- What the start-line search keeps: where it stands, and the first two SP
before it, from `line` on. -/
def WS (w : Bytes) (line : Nat) (s : MS) : Prop :=
  line ≤ s.wordsAt ∧ s.spaces = min 2 (sps (range w line s.wordsAt) line).length ∧
    (1 ≤ s.spaces → s.firstSp = (sps (range w line s.wordsAt) line).getD 0 0) ∧
    (s.spaces = 2 → s.secondSp = (sps (range w line s.wordsAt) line).getD 1 0)

/-- `words` moves only the search. -/
theorem words_fields (w : Bytes) (upto : Nat) (s : MS) :
    ∃ wa sp f1 f2, words w upto s =
      { s with wordsAt := wa, spaces := sp, firstSp := f1, secondSp := f2 } := by
  generalize hn : upto - s.wordsAt = n
  induction n using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rw [words]
    by_cases hc : s.spaces < 2 ∧ s.wordsAt < upto
    · rw [ite_t hc]
      simp only []
      split
      · refine ih _ ?_ _ rfl
        dsimp only
        omega
      · exact ⟨_, _, _, _, rfl⟩
    · rw [ite_f hc]
      exact ⟨s.wordsAt, s.spaces, s.firstSp, s.secondSp, rfl⟩

/-- `words` finds the first two SP of the octets from `line` to `upto`, or
all of them when there are fewer. -/
theorem words_ws (w : Bytes) (upto line : Nat) (hu : upto ≤ w.length) :
    ∀ s : MS, WS w line s → s.wordsAt ≤ upto →
      WS w line (words w upto s) ∧ s.wordsAt ≤ (words w upto s).wordsAt ∧
        (words w upto s).wordsAt ≤ upto ∧
        ((words w upto s).spaces < 2 → (words w upto s).wordsAt = upto) := by
  intro s
  generalize hn : upto - s.wordsAt = n
  induction n using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    intro hws hwu
    rw [words]
    by_cases hc : s.spaces < 2 ∧ s.wordsAt < upto
    · rw [ite_t hc]
      simp only []
      obtain ⟨hl, hsp, h1, h2⟩ := hws
      have hle := lead_le' (· != bSP) (range w s.wordsAt upto)
      rw [range_length' w _ _ hu] at hle
      have hrun := range_lead (· != bSP) w s.wordsAt upto (by omega)
      have hnosp : bSP ∉ range w s.wordsAt (s.wordsAt + lead (· != bSP) (range w s.wordsAt upto)) := by
        rw [hrun]; intro hm; have := mem_takeWhile_imp' hm; simp at this
      have hold : (sps (range w line s.wordsAt) line).length = s.spaces := by omega
      split
      · rename_i hlt
        obtain ⟨b, hb, hpb⟩ := lead_stop (· != bSP) w s.wordsAt upto hu hlt
        have hbsp : b = bSP := by simpa using hpb
        subst hbsp
        generalize hi : s.wordsAt + lead (· != bSP) (range w s.wordsAt upto) = i at hb hnosp hlt
        have hr : range w line (i + 1) = range w line s.wordsAt ++ range w s.wordsAt i ++ [bSP] := by
          rw [← range_one w i bSP hb, range_append w line s.wordsAt i (by omega) (by omega),
            range_append w line i (i + 1) (by omega) (by omega)]
        have hsps : sps (range w line (i + 1)) line = sps (range w line s.wordsAt) line ++ [i] := by
          rw [hr, sps_append, sps_append, sps_nil_of _ _ hnosp, sps_sp]
          have h1 := range_length' w line s.wordsAt (by omega)
          have h2 := range_length' w s.wordsAt i (by omega)
          simp only [List.append_nil, List.length_append, h1, h2]
          congr 2
          omega
        have hW : WS w line { s with
            wordsAt := i + 1, spaces := s.spaces + 1,
            firstSp := if s.spaces = 0 then i else s.firstSp,
            secondSp := if s.spaces = 0 then s.secondSp else i } := by
          refine ⟨by dsimp only; omega, ?_, ?_, ?_⟩ <;> dsimp only <;> rw [hsps]
          · simp only [List.length_append, List.length_singleton]; omega
          · intro _
            by_cases h0 : s.spaces = 0
            · rw [h0] at hold
              rw [List.length_eq_zero_iff] at hold
              simp [h0, hold]
            · simp only [h0, ↓reduceIte]
              rw [h1 (by omega)]
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by omega)]
          · intro h2'
            have h0 : s.spaces = 1 := by omega
            simp only [h0, ↓reduceIte, one_ne_zero]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
            simp [hold, h0]
        have := ih (upto - (i + 1)) (by omega) _ rfl hW (by dsimp only; omega)
        dsimp only at this ⊢
        exact ⟨this.1, by omega, this.2.2⟩
      · rename_i hge
        have hi : s.wordsAt + lead (· != bSP) (range w s.wordsAt upto) = upto := by omega
        have hr : range w line upto = range w line s.wordsAt ++ range w s.wordsAt upto := by
          rw [range_append w line s.wordsAt upto (by omega) (by omega)]
        have hsps : sps (range w line upto) line = sps (range w line s.wordsAt) line := by
          rw [hr, sps_append, sps_nil_of (range w s.wordsAt upto) _ (by rw [hi] at hnosp; exact hnosp),
            List.append_nil]
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> dsimp only <;> rw [hi]
        · omega
        · rw [hsps]; exact hsp
        · rw [hsps]; exact h1
        · rw [hsps]; exact h2
        · omega
        · intro _; rfl
    · rw [ite_f hc]
      refine ⟨hws, le_refl _, hwu, fun h => ?_⟩
      by_contra hne
      exact hc ⟨h, by omega⟩

/-! ## A request-line's flaw, from where its SP are -/

theorem split_first_sp (y : Bytes) (h : bSP ∈ y) : ∃ a b, y = a ++ bSP :: b ∧ bSP ∉ a := by
  induction y with
  | nil => simp at h
  | cons x y ih =>
    by_cases hx : x = bSP
    · exact ⟨[], y, by simp [hx], by simp⟩
    · have hy : bSP ∈ y := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hx
        · exact h
      obtain ⟨a, b, rfl, ha⟩ := ih hy
      refine ⟨x :: a, b, rfl, ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun he => hx he.symm, ha⟩

theorem sp_cases (y : Bytes) :
    bSP ∉ y ∨ (∃ a b, y = a ++ bSP :: b ∧ bSP ∉ a ∧ bSP ∉ b) ∨
      (∃ a c d, y = a ++ bSP :: (c ++ bSP :: d) ∧ bSP ∉ a ∧ bSP ∉ c) := by
  by_cases h : bSP ∈ y
  · obtain ⟨a, b, rfl, ha⟩ := split_first_sp y h
    by_cases hb : bSP ∈ b
    · obtain ⟨c, d, rfl, hc⟩ := split_first_sp b hb
      exact Or.inr (Or.inr ⟨a, c, d, rfl, ha, hc⟩)
    · exact Or.inr (Or.inl ⟨a, b, rfl, ha, hb⟩)
  · exact Or.inl h

theorem takeWhile_nsp_all (y : Bytes) (h : bSP ∉ y) : y.takeWhile (· != bSP) = y := by
  induction y with
  | nil => rfl
  | cons x y ih =>
    have hx : x ≠ bSP := fun he => h (he ▸ List.mem_cons_self ..)
    have hy : bSP ∉ y := fun hm => h (List.mem_cons_of_mem _ hm)
    simp [hx, ih hy]

theorem dropWhile_nsp_all (y : Bytes) (h : bSP ∉ y) : y.dropWhile (· != bSP) = [] := by
  induction y with
  | nil => rfl
  | cons x y ih =>
    have hx : x ≠ bSP := fun he => h (he ▸ List.mem_cons_self ..)
    have hy : bSP ∉ y := fun hm => h (List.mem_cons_of_mem _ hm)
    simp [hx, ih hy]

theorem takeWhile_nsp_sp (a r : Bytes) (h : bSP ∉ a) :
    (a ++ bSP :: r).takeWhile (· != bSP) = a := by
  induction a with
  | nil => simp
  | cons x a ih =>
    have hx : x ≠ bSP := fun he => h (he ▸ List.mem_cons_self ..)
    have ha : bSP ∉ a := fun hm => h (List.mem_cons_of_mem _ hm)
    simp [hx, ih ha]

theorem dropWhile_nsp_sp (a r : Bytes) (h : bSP ∉ a) :
    (a ++ bSP :: r).dropWhile (· != bSP) = bSP :: r := by
  induction a with
  | nil => simp
  | cons x a ih =>
    have hx : x ≠ bSP := fun he => h (he ▸ List.mem_cons_self ..)
    have ha : bSP ∉ a := fun hm => h (List.mem_cons_of_mem _ hm)
    simp [hx, ih ha]

/-- Where the first CR of a line's octets `y` from `line` is: `none` when
there is none; otherwise a position before which `y` has no CR, and which
holds a CR when inside `y`. -/
def CrOk (y : Bytes) (line : Nat) : Option Nat → Prop
  | none => bCR ∉ y
  | some c => line ≤ c ∧ bCR ∉ y.take (c - line) ∧ (c - line < y.length → y[c - line]? = some bCR)

theorem noCr_none (y : Bytes) (line K : Nat) (hcr : CrOk y line none) :
    (y.take K).contains bCR = false := by
  simp only [CrOk] at hcr
  have : bCR ∉ y.take K := fun hm => hcr (List.mem_of_mem_take hm)
  simp [this]

theorem noCr_some (y : Bytes) (line K P c : Nat) (hcr : CrOk y line (some c))
    (hKy : K ≤ y.length) (hP : line + K = P + 1) :
    decide (c > P) = !(y.take K).contains bCR := by
  obtain ⟨hl, hno, hat⟩ := hcr
  by_cases hc : c - line ≥ K
  · have : bCR ∉ y.take K := by
      intro hm
      apply hno
      have hp : y.take K <+: y.take (c - line) := by
        rw [List.prefix_take_iff]
        exact ⟨List.take_prefix _ _, by simp; omega⟩
      exact hp.subset hm
    simp only [this, List.contains_eq_mem, decide_false, Bool.not_false]
    simp; omega
  · have hin := hat (by omega)
    have : bCR ∈ y.take K := by
      rw [List.mem_iff_getElem?]
      refine ⟨c - line, ?_⟩
      rw [List.getElem?_take, ite_t (by omega), hin]
    simp only [List.contains_eq_mem, this, decide_true, Bool.not_true]
    simp; omega

theorem range_drop_line (w : Bytes) (line upto k : Nat) (hk : line + k ≤ upto) :
    range w line (line + k) = (range w line upto).take k :=
  range_prefix w line upto k hk

theorem take_method (w : Bytes) (line upto M : Nat) (y : Bytes) (hY : range w line upto = y)
    (hM : line + M + 1 ≤ upto) : range w line (line + M + 1) = y.take (M + 1) := by
  rw [show line + M + 1 = line + (M + 1) by omega, range_drop_line w line upto _ (by omega), hY]

theorem tok_eq (line : Nat) (a : Bytes) : (line + a.length != line && a.all isTchar) = tokenB a := by
  unfold tokenB
  cases a with
  | nil => simp
  | cons x a => simp

/-- The model's judgement of a request-line from where its first two SP
are is the reference's `flaw` of its octets. -/
theorem startFlaw_eq (B : LB) (w : Bytes) (s : MS) (line upto : Nat) (cr : Option Nat)
    (hu : upto ≤ w.length) (hl : line ≤ upto)
    (hsp : s.spaces = min 2 (sps (range w line upto) line).length)
    (h1 : 1 ≤ s.spaces → s.firstSp = (sps (range w line upto) line).getD 0 0)
    (h2 : s.spaces = 2 → s.secondSp = (sps (range w line upto) line).getD 1 0)
    (hcr : CrOk (range w line upto) line cr) :
    startFlaw B w s line upto cr = flaw B (range w line upto) := by
  have hy := range_length' w line upto hu
  generalize hY : range w line upto = y at hy hsp h1 h2 hcr
  unfold startFlaw flaw
  rcases sp_cases y with hn | ⟨a, b, rfl, ha, hb⟩ | ⟨a, c, d, rfl, ha, hc⟩
  · -- no SP
    have hs0 : s.spaces = 0 := by rw [hsp, sps_nil_of _ _ hn]; simp
    rw [takeWhile_nsp_all y hn, dropWhile_nsp_all y hn]
    simp only [hs0, ↓reduceIte]
    by_cases hM : upto - line > B.maxMethod
    · have hM' : y.length > B.maxMethod := by omega
      simp only [hM, hM', ↓reduceIte]
      rw [take_method w line upto B.maxMethod y hY (by omega)]
    · have hM' : ¬ y.length > B.maxMethod := by omega
      simp only [hM, hM', ↓reduceIte]
  · -- one SP
    have hsps : sps (a ++ bSP :: b) line = [line + a.length] := by
      rw [show a ++ bSP :: b = a ++ ([bSP] ++ b) from rfl, sps_append, sps_append, sps_sp,
        sps_nil_of a _ ha, sps_nil_of b _ hb]
      simp
    rw [hsps] at hsp h1 h2
    have hs1 : s.spaces = 1 := by rw [hsp]; simp
    have hf1 : s.firstSp = line + a.length := by rw [h1 (by omega)]; simp
    rw [takeWhile_nsp_sp a b ha, dropWhile_nsp_sp a b ha]
    simp only [List.length_append, List.length_cons] at hy
    simp only [hs1, hf1, Nat.one_ne_zero, ↓reduceIte]
    by_cases hM : a.length > B.maxMethod
    · have hM' : line + a.length - line > B.maxMethod := by omega
      simp only [hM, hM', ↓reduceIte]
      rw [take_method w line upto B.maxMethod _ hY (by omega), List.take_append_of_le_length (by omega)]
    · have hM' : ¬ line + a.length - line > B.maxMethod := by omega
      simp only [hM, hM', ↓reduceIte]
      rw [takeWhile_nsp_all b hb, dropWhile_nsp_all b hb]
      by_cases hT : b.length > B.maxTarget
      · have hT' : upto - (line + a.length) - 1 > B.maxTarget := by omega
        simp only [hT, hT', ↓reduceIte]
        have hrm : range w line (line + a.length) = a := by
          rw [range_drop_line w line upto _ (by omega), hY]; simp
        rw [hrm, tok_eq]
        cases cr with
        | none => simp only [noCr_none (a ++ bSP :: b) line _ hcr, Bool.not_false]
        | some c0 =>
          simp only [noCr_some (a ++ bSP :: b) line (a.length + B.maxTarget + 2)
            (line + a.length + B.maxTarget + 1) c0 hcr (by simp; omega) (by omega)]
      · have hT' : ¬ upto - (line + a.length) - 1 > B.maxTarget := by omega
        simp only [hT, hT', ↓reduceIte]
  · -- two SP or more
    have hsps : sps (a ++ bSP :: (c ++ bSP :: d)) line =
        (line + a.length) :: (line + a.length + 1 + c.length) ::
          sps d (line + a.length + 1 + c.length + 1) := by
      rw [show a ++ bSP :: (c ++ bSP :: d) = a ++ ([bSP] ++ (c ++ ([bSP] ++ d))) from rfl,
        sps_append, sps_append, sps_sp, sps_append, sps_append, sps_sp, sps_nil_of a _ ha,
        sps_nil_of c _ hc]
      simp only [List.nil_append, List.cons_append, List.length_singleton]
    rw [hsps] at hsp h1 h2
    have hs2 : s.spaces = 2 := by rw [hsp]; simp
    have hf1 : s.firstSp = line + a.length := by rw [h1 (by omega)]; simp
    have hf2 : s.secondSp = line + a.length + 1 + c.length := by rw [h2 hs2]; simp
    rw [takeWhile_nsp_sp a _ ha, dropWhile_nsp_sp a _ ha]
    simp only [List.length_append, List.length_cons] at hy
    simp only [hs2, hf1, hf2, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
    by_cases hM : a.length > B.maxMethod
    · have hM' : line + a.length - line > B.maxMethod := by omega
      simp only [hM, hM', ↓reduceIte]
      rw [take_method w line upto B.maxMethod _ hY (by omega), List.take_append_of_le_length (by omega)]
    · have hM' : ¬ line + a.length - line > B.maxMethod := by omega
      simp only [hM, hM', ↓reduceIte]
      rw [takeWhile_nsp_sp c d hc, dropWhile_nsp_sp c d hc]
      by_cases hT : c.length > B.maxTarget
      · have hT' : line + a.length + 1 + c.length - (line + a.length) - 1 > B.maxTarget := by omega
        simp only [hT, hT', ↓reduceIte]
        have hrm : range w line (line + a.length) = a := by
          rw [range_drop_line w line upto _ (by omega), hY]; simp
        rw [hrm, tok_eq]
        cases cr with
        | none => simp only [noCr_none (a ++ bSP :: (c ++ bSP :: d)) line _ hcr, Bool.not_false]
        | some c0 =>
          simp only [noCr_some (a ++ bSP :: (c ++ bSP :: d)) line (a.length + B.maxTarget + 2)
            (line + a.length + B.maxTarget + 1) c0 hcr (by simp; omega) (by omega)]
      · have hT' : ¬ line + a.length + 1 + c.length - (line + a.length) - 1 > B.maxTarget := by
          omega
        simp only [hT, hT', ↓reduceIte]
        by_cases hV : d.length > 8
        · have hV' : upto - (line + a.length + 1 + c.length) - 1 > 8 := by omega
          simp only [hV, hV', ↓reduceIte]
        · have hV' : ¬ upto - (line + a.length + 1 + c.length) - 1 > 8 := by omega
          simp only [hV, hV', ↓reduceIte]

/-- After `words` up to `upto`, the SP it holds are the first two of the
octets from `line` to `upto`. -/
theorem words_full (w : Bytes) (upto line : Nat) (hu : upto ≤ w.length) (s : MS)
    (hws : WS w line s) (hwu : s.wordsAt ≤ upto) :
    (words w upto s).spaces = min 2 (sps (range w line upto) line).length ∧
      (1 ≤ (words w upto s).spaces →
        (words w upto s).firstSp = (sps (range w line upto) line).getD 0 0) ∧
      ((words w upto s).spaces = 2 →
        (words w upto s).secondSp = (sps (range w line upto) line).getD 1 0) := by
  obtain ⟨⟨hl, hsp, h1, h2⟩, hge, hle, hfull⟩ := words_ws w upto line hu s hws hwu
  generalize words w upto s = s' at hl hsp h1 h2 hge hle hfull ⊢
  by_cases h2' : s'.spaces = 2
  · have hr := range_append w line s'.wordsAt upto hl hle
    rw [← hr, sps_append]
    generalize sps (range w line s'.wordsAt) line = P at hsp h1 h2
    have hP : 2 ≤ P.length := by omega
    refine ⟨by simp; omega, fun h => ?_, fun h => ?_⟩
    · rw [h1 h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
    · rw [h2 h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
  · have hw := hfull (by omega)
    rw [hw] at hsp h1 h2
    exact ⟨hsp, h1, h2⟩

/-- `words` then `startFlaw` on a request-line read from `line` to `upto`
is `flaw` of those octets. -/
theorem words_flaw (B : LB) (w : Bytes) (upto line : Nat) (hu : upto ≤ w.length) (s : MS)
    (hws : WS w line s) (hwu : s.wordsAt ≤ upto) (cr : Option Nat)
    (hcr : CrOk (range w line upto) line cr) :
    startFlaw B w (words w upto s) line upto cr = flaw B (range w line upto) := by
  obtain ⟨h1, h2, h3⟩ := words_full w upto line hu s hws hwu
  exact startFlaw_eq B w _ line upto cr hu (by have := hws.1; omega) h1 h2 h3 hcr

end Http1BridgeLinesModel
