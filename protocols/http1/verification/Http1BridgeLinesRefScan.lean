import Http1BridgeLinesRefJudge

/-! # The lines of a section: the model computes the reference

`scan` of `Http1BridgeLinesModel`, from a scanner `Ready` after the octets
`q` and on any octets `w` that extend them, finds what `ref` of
`Http1BridgeLinesFacts` finds on `w`: the same verdict, start-line row and
field-line rows (`scan_ref`). When it answers `more`, nothing in `w` settles
the section and the scanner is `Ready` after `w`, so the same holds for the
next octets. From `MS.new` (`ready_new`) it holds for octets given whole or
in any pieces. Imports no translation. -/

namespace Http1BridgeLinesModel

open Http1Spec Http1Spec.Ref Http1BridgeLinesFacts
open Http1Bridge (fieldByte wordByte)

set_option autoImplicit false

/-! ## The loop -/

/-- What the loop of `lines` gives. -/
def LoopOut (B : LB) (w : Bytes) (s : MS) (r : Out × MS) : Prop :=
  (r.1 = .bareLF ∧ BareAt B w r.2 ∧ s.pos ≤ r.2.pos) ∨
    (Final B w r ∧ r.1 ≠ .bareLF ∧ s.pos ≤ r.2.pos ∧ r.2.pos ≤ w.length) ∨
    (r.1 = .more ∧ first B w = none ∧ Ready B w r.2 ∧ r.2.pos = w.length ∧
      foundOf B r = refRows B w)

theorem loop_ref (B : LB) (hB : Shape B) (w : Bytes) (L : Nat) (hL : B.maxSection < 3 * L) :
    ∀ (n : Nat) (s : MS), Inv B w s → muM w s < n → LoopOut B w s (loop B w L n s) := by
  intro n
  induction n with
  | zero => intro s _ h; omega
  | succ n ih =>
    intro s hinv hmu
    have hle := hinv.1.1
    unfold loop
    simp only []
    by_cases hge : s.pos ≥ window B w s
    · rw [ite_t hge]
      rcases judge_ref B hB w s hinv hge with ⟨h1, h2, h3⟩ | h
      · right; left
        exact ⟨h1, h2, by omega, by omega⟩
      · right; right; exact h
    · rw [ite_f hge]
      rcases adv_ref B hB w L hL s hinv (by omega) with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
        ⟨h1, h2, h3⟩
      · generalize advance B w L s (window B w s) = r at h1 h2 h3 h4 ⊢
        obtain ⟨o, s'⟩ := r
        simp only at h1 h2 h3 h4
        subst h1
        simp only []
        rcases ih s' h2 (by omega) with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3, k4⟩ | k
        · left; exact ⟨k1, k2, by omega⟩
        · right; left; exact ⟨k1, k2, by omega, k4⟩
        · right; right; exact k
      · generalize advance B w L s (window B w s) = r at h1 h2 h3 h4 ⊢
        obtain ⟨o, s'⟩ := r
        have hm : o ≠ .more := h1.1
        right; left
        cases o <;> first | exact absurd rfl hm | exact ⟨h1, h2, h3, h4⟩
      · generalize advance B w L s (window B w s) = r at h1 h2 h3 ⊢
        obtain ⟨o, s'⟩ := r
        simp only at h1
        subst h1
        left
        exact ⟨rfl, h2, h3⟩

/-- What `lines` gives. -/
def LinesOut (B : LB) (w : Bytes) (s : MS) (r : Out × MS) : Prop :=
  (Final B w r ∧ s.pos ≤ r.2.pos ∧ r.2.pos ≤ w.length) ∨
    (r.1 = .more ∧ first B w = none ∧ Ready B w r.2 ∧ r.2.pos = w.length ∧
      foundOf B r = refRows B w)

theorem linesF_ref (B : LB) (hB : Shape B) (w : Bytes) (L : Nat) (hL : B.maxSection < 3 * L)
    (n : Nat) (s : MS) (hinv : Inv B w s) (hmu : muM w s < n) :
    LinesOut B w s (linesF B w L n s) := by
  rw [linesF_eq]
  rcases loop_ref B hB w L hL n s hinv hmu with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | h
  · generalize loop B w L n s = r at h1 h2 h3 ⊢
    obtain ⟨o, s'⟩ := r
    simp only at h1 h2 h3
    subst h1
    simp only []
    obtain ⟨k1, k2⟩ := bare_ref B w s' h2
    left
    exact ⟨k1, by omega, by have := h2.1.1; omega⟩
  · generalize loop B w L n s = r at h1 h2 h3 h4 ⊢
    obtain ⟨o, s'⟩ := r
    left
    cases o <;> first | exact absurd rfl h2 | exact ⟨h1, h3, h4⟩
  · generalize loop B w L n s = r at h ⊢
    obtain ⟨o, s'⟩ := r
    have h1 := h.1
    simp only at h1
    subst h1
    right; exact h

/-! ## From one scan to the next -/

theorem lastOk_of_noDec (B : LB) (q : Bytes) (hn : NoDec B q q.length) : LastOk B q := by
  intro ls l h hst hl
  have hq : 1 ≤ q.length := by
    have := split_length _ _ _ h
    have h2 := off_snoc_length ls l
    simp at this h2 ⊢; omega
  have hv := hn q.length hq le_rfl
  rw [List.take_length] at hv
  have hvc : verdictAt B q = closeVerdict B ls l q.length := by
    unfold verdictAt; rw [h]; simp
  rw [hvc] at hv
  unfold closeVerdict at hv
  rw [hst] at hv
  have hl' : l.isEmpty = false := by cases l <;> simp_all
  simp only [↓reduceIte, hl', Bool.false_eq_true] at hv
  cases ho : Http1BridgeLinesFacts.lineOver B ls l
  · rfl
  · rw [ho] at hv; simp at hv

/-- A scanner ready after `q`, given octets that extend them. -/
theorem inv_of_ready (B : LB) (q w : Bytes) (s : MS) (hq : q <+: w) (hr : Ready B q s) :
    Inv B w s := by
  obtain ⟨habs, hn, _, hb, hsp, hi5, hrw⟩ := hr
  have hpos : s.pos = q.length := by
    rw [abs_iff] at habs; obtain ⟨_, _, _, hp, _⟩ := habs; exact hp
  have hw : w.take s.pos = q := by rw [hpos]; exact (List.prefix_iff_eq_take.mp hq).symm
  refine ⟨⟨by rw [hpos]; exact hq.length_le, by rw [hw]; exact habs, by rw [hw]; exact Or.inl hn,
    hsp, hi5, hrw, by rw [hw]; exact lastOk_of_noDec B q hn⟩, fun hbare hlc => ?_⟩
  rw [hw] at hlc
  exact absurd hlc (hb hbare)

theorem lead_mem_drop (p : Http1Spec.Byte → Bool) (w : Bytes) (a j : Nat)
    (hj : j < lead p (w.drop a)) : ∃ x, w[a + j]? = some x ∧ p x = true := by
  have hle := lead_le' p (w.drop a)
  have hlt : j < ((w.drop a).takeWhile p).length := hj
  refine ⟨((w.drop a).takeWhile p)[j], ?_, mem_takeWhile_imp' (List.getElem_mem hlt)⟩
  have hpre := List.takeWhile_prefix (p := p) (l := w.drop a)
  rw [← List.getElem?_drop, List.getElem?_eq_getElem (hlt.trans_le hpre.length_le),
    ← List.IsPrefix.getElem hpre hlt]

/-- A request-line with no flaw at `u1` has none at any `u2` up to `quiet`:
the word in progress passes no limit up to there. -/
theorem startFlaw_quiet (B : LB) (w : Bytes) (s : MS) (u1 u2 : Nat)
    (h1 : startFlaw B w s s.line u1 none = none) (hsp : s.spaces ≤ 2)
    (hq : u2 ≤ (if s.spaces = 0 then s.line + B.maxMethod
      else if s.spaces = 1 then s.firstSp + B.maxTarget + 1 else s.secondSp + 9)) :
    startFlaw B w s s.line u2 none = none := by
  unfold startFlaw at h1 ⊢
  rcases (by omega : s.spaces = 0 ∨ s.spaces = 1 ∨ s.spaces = 2) with h | h | h <;>
    simp only [h, ↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at h1 hq ⊢
  · rw [ite_f (by omega)]
  · have hm : ¬ s.firstSp - s.line > B.maxMethod := by
      intro hm; rw [ite_t hm] at h1; split at h1 <;> cases h1
    rw [ite_f hm] at h1 ⊢
    rw [ite_f (by omega)]
  · have hm : ¬ s.firstSp - s.line > B.maxMethod := by
      intro hm; rw [ite_t hm] at h1; split at h1 <;> cases h1
    rw [ite_f hm] at h1 ⊢
    have ht : ¬ s.secondSp - s.firstSp - 1 > B.maxTarget := by
      intro ht; rw [ite_t ht] at h1; split at h1 <;> cases h1
    rw [ite_f ht] at h1 ⊢
    rw [ite_f (by omega)]

/-- The SP of a request-line up to `u`, when none after `wordsAt` is unsearched. -/
theorem sps_upto (w : Bytes) (s : MS) (u : Nat) (hws : WS w s.line s) (hwu : s.wordsAt ≤ u)
    (hno : s.spaces < 2 → bSP ∉ range w s.wordsAt u) :
    s.spaces = min 2 (sps (range w s.line u) s.line).length ∧
      (1 ≤ s.spaces → s.firstSp = (sps (range w s.line u) s.line).getD 0 0) ∧
      (s.spaces = 2 → s.secondSp = (sps (range w s.line u) s.line).getD 1 0) := by
  obtain ⟨hl, hsp, h1, h2⟩ := hws
  rw [← range_append w s.line s.wordsAt u hl hwu, sps_append]
  by_cases h2' : s.spaces = 2
  · generalize sps (range w s.line s.wordsAt) s.line = P at hsp h1 h2
    have hP : 2 ≤ P.length := by omega
    refine ⟨by simp; omega, fun h => ?_, fun h => ?_⟩
    · rw [h1 h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
    · rw [h2 h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
  · rw [sps_nil_of _ _ (hno (by omega)), List.append_nil]
    exact ⟨hsp, h1, h2⟩

theorem quiet_words (B : LB) (s : MS) (hns : s.started = false) (hwd : B.words = true) :
    quiet B s = (if s.spaces = 0 then s.line + B.maxMethod
      else if s.spaces = 1 then s.firstSp + B.maxTarget + 1 else s.secondSp + 9) := by
  unfold quiet; simp [hns, hwd]

theorem quiet_limit (B : LB) (s : MS) (h : s.started = true ∨ B.words = false) :
    quiet B s ≤ s.sect + B.maxSection := by
  unfold quiet
  rcases h with h | h
  · simp [h]
  · cases hs : s.started <;> simp [h]

theorem quiet_line (B : LB) (s : MS) (h : s.started = true) : quiet B s ≤ s.line + B.maxLine := by
  unfold quiet; simp [h]

/-- In the run the fast path of `scan` reads, no prefix settles the section. -/
theorem fast_noDec (B : LB) (hB : Shape B) (w q : Bytes) (s : MS) (hq : q <+: w)
    (hr : Ready B q s) (hph : s.phase = .plain) (hquiet : w.length ≤ quiet B s)
    (pr : Http1Spec.Byte → Bool)
    (hpr : pr = if s.started || !B.words then fieldByte else wordByte) :
    ∀ j, j ≤ lead pr (w.drop s.pos) → NoDec B (w.take (s.pos + j)) (s.pos + j) := by
  obtain ⟨habs, hn, hfr, _, hsp, _, _⟩ := hr
  have habs' := habs
  rw [abs_iff] at habs'
  obtain ⟨ls, t, hsplit, hp, hl, hph0, hlso, hwo⟩ := habs'
  have hqw : w.take s.pos = q := by rw [hp]; exact (List.prefix_iff_eq_take.mp hq).symm
  have hlen := split_length _ _ _ hsplit
  have hposw : s.pos ≤ w.length := by rw [hp]; exact hq.length_le
  have hfb : ∀ x, pr x = true → fieldByte x = true := by
    intro x hx; rw [hpr] at hx; split at hx
    · exact hx
    · unfold wordByte at hx; simp at hx; exact hx.1
  have hnocr : bCR ∉ t := by
    unfold PhaseOk at hph0; rw [hph] at hph0
    intro hm; have := List.all_eq_true.mp hph0.1 bCR hm; rw [fieldByte_cr] at this; cases this
  have hsplit' : split (w.take s.pos) = some (ls, t) := by rw [hqw]; exact hsplit
  have htr : t = range w s.line s.pos := by
    have := t_range w s.pos ls t hsplit' hposw
    rwa [show s.pos - t.length = s.line by rw [hl, hp]] at this
  -- the request-line so far has no flaw
  have hflt : s.started = false → B.words = true →
      startFlaw B w s s.line s.pos none = none ∧ WS w s.line s ∧ s.wordsAt ≤ s.pos := by
    intro hns hwd
    have hstl : started B ls = false := by rw [← hlso.2.1]; exact hns
    obtain ⟨w1, w2, w3, w4, w5⟩ := hwo hstl hwd
    have hsl : startLength s = s.pos - s.line := by unfold startLength; simp [hph]
    have hwa : s.wordsAt ≤ s.pos := by rw [hsl] at w2; omega
    have hws : WS w s.line s := by
      refine ⟨w1, ?_, ?_, ?_⟩
      · rw [← range_take_eq w _ _ s.pos hwa, hqw]; exact w3
      · rw [← range_take_eq w _ _ s.pos hwa, hqw]; exact w4
      · rw [← range_take_eq w _ _ s.pos hwa, hqw]; exact w5
    have hno : s.spaces < 2 → bSP ∉ range w s.wordsAt s.pos := by
      intro h2 hm
      apply hfr hns hwd h2
      have : range w s.wordsAt s.pos = q.drop s.wordsAt := by
        unfold range; rw [hqw]
      rw [this] at hm; exact hm
    obtain ⟨u1, u2, u3⟩ := sps_upto w s s.pos hws hwa hno
    have hfe := startFlaw_eq B w s s.line s.pos none hposw (by rw [hl, hp]; omega) u1 u2 u3
      (by rw [← htr]; exact hnocr)
    refine ⟨?_, hws, hwa⟩
    rw [hfe, ← htr]
    by_cases ht : t = []
    · rw [ht, flaw_nil]
    · have hv := hn q.length (by rw [hlen]; have := List.length_pos_iff.mpr ht; omega) le_rfl
      rw [List.take_length, verdictAt_open B q ls t hsplit ht] at hv
      unfold openVerdict at hv
      obtain ⟨hsl', _, _, _⟩ := not_started_shape B ls hstl
      have hwh := profile_words B hB hsl' hwd
      rw [hstl, hwh, ite_f (by simp), ite_t hwd] at hv
      have hot : open_ t = t := by
        unfold open_; rw [ite_f]; intro hlc
        exact hnocr (List.mem_of_getLast? (by simpa using hlc))
      rw [hot] at hv
      cases hfl : flaw B t with
      | none => rfl
      | some g => rw [hfl] at hv; cases hv
  intro j
  induction j with
  | zero =>
    intro _
    rw [Nat.add_zero, hqw, hp]; exact hn
  | succ j ih =>
    intro hj
    have hn0 := ih (by omega)
    obtain ⟨x, hx, hpx⟩ := lead_mem_drop pr w s.pos j (by omega)
    have hxf := hfb x hpx
    have hxlf : x ≠ bLF := fieldByte_ne_lf x hxf
    have hxcr : x ≠ bCR := by intro h; rw [h, fieldByte_cr] at hxf; cases hxf
    have htk : w.take (s.pos + (j + 1)) = w.take (s.pos + j) ++ [x] := by
      rw [← Nat.add_assoc]; exact take_succ_of w _ x hx
    -- the octets read so far
    have hall : ∀ y ∈ range w s.pos (s.pos + j), pr y = true := by
      intro y hy
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hy
      have hil : i < (range w s.pos (s.pos + j)).length := by
        rcases Nat.lt_or_ge i (range w s.pos (s.pos + j)).length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hi; cases hi
      rw [range_length' w _ _ (by have := lead_le' pr (w.drop s.pos); simp at this; omega)] at hil
      rw [range_getElem? w _ _ i (by omega)] at hi
      obtain ⟨y', hy', hpy'⟩ := lead_mem_drop pr w s.pos i (by omega)
      rw [hy'] at hi; cases hi; exact hpy'
    have hnolf : bLF ∉ range w s.pos (s.pos + j) := fun hm => fieldByte_ne_lf _ (hfb _ (hall _ hm)) rfl
    have hnocr' : bCR ∉ range w s.pos (s.pos + j) := by
      intro hm; have := hfb _ (hall _ hm); rw [fieldByte_cr] at this; cases this
    have htj : w.take (s.pos + j) = w.take s.pos ++ range w s.pos (s.pos + j) := by
      have := range_append w 0 s.pos (s.pos + j) (by omega) (by omega)
      simp only [range, List.drop_zero] at this
      rw [← this]; rfl
    have hsj : split (w.take (s.pos + j)) = some (ls, t ++ range w s.pos (s.pos + j)) := by
      rw [htj]; exact split_append_run _ _ ls t hsplit' hnolf
    have hjw : s.pos + j + 1 ≤ w.length := by
      have := lead_le' pr (w.drop s.pos); simp at this; omega
    have hlj : (range w s.pos (s.pos + j)).length = j := by
      rw [range_length' w _ _ (by omega)]; omega
    have hv : verdictAt B (w.take (s.pos + (j + 1))) = none := by
      rw [htk, verdictAt_other B _ x ls _ hsj hxlf]
      unfold openVerdict
      by_cases hsw : (started B ls || B.whole) = true
      · rw [ite_t hsw, ite_f]
        intro hz
        have hql : quiet B s ≤ s.sect + B.maxSection := by
          apply quiet_limit
          rcases (Bool.or_eq_true _ _).mp hsw with h | h
          · left; rw [hlso.2.1]; exact h
          · cases hs : s.started
            · right
              have hstl : started B ls = false := by rw [← hlso.2.1]; exact hs
              obtain ⟨hsl', _, _, _⟩ := not_started_shape B ls hstl
              cases hwd : B.words
              · rfl
              · rw [profile_words B hB hsl' hwd] at h; cases h
            · left; rfl
        unfold size at hz
        rw [← hlso.2.2.1] at hz
        simp only [List.length_append, List.length_singleton, hlj] at hz
        split at hz <;> omega
      · rw [ite_f hsw]
        have hns : s.started = false := by
          rw [hlso.2.1]; simp at hsw; exact hsw.1
        have hstl : started B ls = false := by rw [← hlso.2.1]; exact hns
        obtain ⟨hsl', _, _, _⟩ := not_started_shape B ls hstl
        have hwd : B.words = true := by
          cases hwd : B.words
          · have := profile_whole B hB hsl' hwd; simp [this] at hsw
          · rfl
        rw [ite_t hwd]
        have hpw : pr = wordByte := by rw [hpr]; simp [hns, hwd]
        obtain ⟨hf0, hws, hwa⟩ := hflt hns hwd
        have hy : t ++ range w s.pos (s.pos + j) ++ [x] = range w s.line (s.pos + j + 1) := by
          rw [htr, range_append w _ _ _ (by rw [hl, hp]; omega) (by omega),
            ← range_one w _ x hx, range_append w _ _ _ (by rw [hl, hp]; omega) (by omega)]
        have hot : open_ (t ++ range w s.pos (s.pos + j) ++ [x]) =
            t ++ range w s.pos (s.pos + j) ++ [x] := open_snoc_other _ x hxcr
        rw [hot, hy]
        have hno : s.spaces < 2 → bSP ∉ range w s.wordsAt (s.pos + j + 1) := by
          intro h2 hm
          rw [← range_append w _ s.pos _ hwa (by omega)] at hm
          rcases List.mem_append.mp hm with hm | hm
          · apply hfr hns hwd h2
            have : range w s.wordsAt s.pos = q.drop s.wordsAt := by
              unfold range; rw [hqw]
            rw [this] at hm; exact hm
          · rw [← range_append w _ (s.pos + j) _ (by omega) (by omega), range_one w _ x hx] at hm
            rcases List.mem_append.mp hm with hm | hm
            · have := hall _ hm; rw [hpw] at this; unfold wordByte at this; simp at this
            · have : x = bSP := by simp at hm; exact hm.symm
              rw [hpw, this] at hpx; unfold wordByte at hpx; simp at hpx
        obtain ⟨u1, u2, u3⟩ := sps_upto w s (s.pos + j + 1) hws (by omega) hno
        have hcr0 : bCR ∉ range w s.line (s.pos + j + 1) := by
          rw [← hy]
          simp only [List.mem_append, List.mem_singleton, not_or]
          exact ⟨⟨hnocr, hnocr'⟩, fun h => hxcr h.symm⟩
        rw [← startFlaw_eq B w s s.line (s.pos + j + 1) none (by omega) (by rw [hl, hp]; omega)
          u1 u2 u3 hcr0]
        rw [startFlaw_quiet B w s s.pos (s.pos + j + 1) hf0 hsp (by
          rw [← quiet_words B s hns hwd]; omega)]
        rfl
    have hn1 : NoDec B (w.take (s.pos + (j + 1))) (s.pos + j) := by
      rw [noDec_take B w _ _ (by omega)]
      rw [← noDec_take B w (s.pos + j) _ (le_refl _)]
      exact hn0
    have := noDec_succ B _ _ hn1 (by rw [List.take_take, Nat.min_eq_left (by omega)]; exact hv)
    rwa [← Nat.add_assoc]

/-! ## The scan -/

/-- What `scan` gives, from a scanner ready after `q`, on octets `w` that extend
them: the reference's verdict, start-line row and field-line rows on `w`; the
octets taken, from where it stood to the end of `w`, and the end of the
section when it ends; and, when it answers `more`, nothing in `w` settles the
section and the scanner is ready after `w`. -/
def ScanOk (B : LB) (q w : Bytes) (r : Out × MS) : Prop :=
  foundOf B r = refRows B w ∧ q.length ≤ r.2.pos ∧ r.2.pos ≤ w.length ∧
    (∀ m, (r.1 = .done m ∨ r.1 = .doneOver m) → r.2.pos = m) ∧
    (r.1 = .more → first B w = none ∧ Ready B w r.2 ∧ r.2.pos = w.length) ∧
    (r.1 ≠ .more → Halt B w r)

theorem scanOk_of_lines (B : LB) (q w : Bytes) (s : MS) (r : Out × MS) (hq : q.length ≤ s.pos)
    (hqw : q.length ≤ w.length) (h : LinesOut B w s r) : ScanOk B q w r := by
  rcases h with ⟨⟨h1, h2, h3, h6⟩, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
  · exact ⟨h2, by omega, h5, h3, fun h => absurd h h1, fun _ => h6⟩
  · exact ⟨h5, by omega, by omega, fun m hm => by rw [h1] at hm; simp at hm,
      fun _ => ⟨h2, h3, h4⟩, fun h => absurd h1 h⟩

theorem muM_le (w : Bytes) (s : MS) : muM w s ≤ 2 * w.length + 1 := by
  unfold muM; split <;> omega

/-- `scan` of `Http1BridgeLinesModel` finds what `ref` finds, on octets that
extend those the scanner is ready after: for every bounds of the decoder's
sections (`Shape`) and every row table that holds the field lines of a section
within its limit. -/
theorem scan_ref (B : LB) (hB : Shape B) (L : Nat) (hL : B.maxSection < 3 * L)
    (q w : Bytes) (s : MS) (hq : q <+: w) (hr : Ready B q s) (n : Nat)
    (hn : 2 * w.length + 2 ≤ n) : ScanOk B q w (scan B w L n s) := by
  have hr0 := hr
  obtain ⟨habs, hnq, hfr, _, hsp, hi5, hrw⟩ := hr0
  have hpos : s.pos = q.length := by
    rw [abs_iff] at habs; obtain ⟨_, _, _, hp, _⟩ := habs; exact hp
  have hinv := inv_of_ready B q w s hq hr
  have hposw : s.pos ≤ w.length := hinv.1.1
  unfold scan
  by_cases hfast : s.phase = .plain ∧ w.length ≤ quiet B s
  · rw [ite_t hfast]
    obtain ⟨hph, hquiet⟩ := hfast
    have hncr : s.phase ≠ .cr := by rw [hph]; decide
    simp only []
    generalize hpr : (if s.started || !B.words then fieldByte else wordByte) = pr
    have hrr : (if (s.started || !B.words) = true then lead fieldByte (w.drop s.pos)
        else lead wordByte (w.drop s.pos)) = lead pr (w.drop s.pos) := by
      rw [← hpr]; split <;> rfl
    rw [hrr]
    have hfb : ∀ x, pr x = true → fieldByte x = true := by
      intro x hx; rw [← hpr] at hx; split at hx
      · exact hx
      · unfold wordByte at hx; simp at hx; exact hx.1
    have hle := lead_le' pr (w.drop s.pos)
    simp only [List.length_drop] at hle
    have hnd := fast_noDec B hB w q s hq hr hph hquiet pr hpr.symm
    have hrun : Inv0 B w { s with pos := s.pos + lead pr (w.drop s.pos) } := by
      refine inv0_run B w pr (fun x h => fieldByte_ne_lf x (hfb x h)) s hncr
        (fun x t hx h => phaseOk_plain_snoc t s x hph (hfb x hx) h) _
        (fun j hj => lead_mem_drop pr w s.pos j hj) (fun j hj _ => ?_) hinv.1
      left
      have := hnd j (by omega)
      have hl : (w.take (s.pos + j)).length = s.pos + j := by simp; omega
      show NoDec B (w.take (s.pos + j)) (w.take (s.pos + j)).length
      rw [hl]; exact this
    by_cases hge : s.pos + lead pr (w.drop s.pos) ≥ w.length
    · rw [ite_t hge]
      have hpw : s.pos + lead pr (w.drop s.pos) = w.length := by omega
      have hw : w.take (s.pos + lead pr (w.drop s.pos)) = w := by rw [hpw]; exact List.take_length
      have hnw : NoDec B w w.length := by
        have := hnd _ le_rfl; rw [hw, hpw] at this; exact this
      have hfn : first B w = none := (first_none_iff B w).mpr hnw
      have habs' := hrun.2.1
      rw [abs_iff] at habs'
      obtain ⟨ls, t, hsplit, hp', hl', hph', hlso', _⟩ := habs'
      rw [hw] at hsplit
      have hlen := split_length _ _ _ hsplit
      have hready : Ready B w { s with pos := s.pos + lead pr (w.drop s.pos) } := by
        apply ready_of B w _ hrun hpw hnw
        · intro hns hwd h2 hm
          have hns' : s.started = false := hns
          have hpw' : pr = wordByte := by rw [← hpr]; simp [hns', hwd]
          have hwa : s.wordsAt ≤ q.length := by
            rw [abs_iff] at habs
            obtain ⟨ls0, t0, _, _, _, _, hlso0, hwo0⟩ := habs
            obtain ⟨_, w2, _⟩ := hwo0 (by rw [← hlso0.2.1]; exact hns') hwd
            have := startLength_le s; omega
          have hwq : w = q ++ w.drop q.length := by
            obtain ⟨u, hu⟩ := hq
            rw [← hu]; simp
          rw [hwq, List.drop_append_of_le_length hwa] at hm
          rcases List.mem_append.mp hm with hm | hm
          · exact hfr hns' hwd h2 hm
          · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
            have hil : i < (w.drop q.length).length := by
              rcases Nat.lt_or_ge i (w.drop q.length).length with h | h
              · exact h
              · rw [List.getElem?_eq_none h] at hi; cases hi
            simp only [List.length_drop] at hil
            rw [List.getElem?_drop, ← hpos] at hi
            obtain ⟨y, hy, hpy⟩ := lead_mem_drop pr w s.pos i (by omega)
            rw [hy] at hi; cases hi
            rw [hpw'] at hpy; unfold wordByte at hpy; simp at hpy
        · intro h; simp [hph] at h
      refine ⟨?_, by simp; omega, by simp; omega, fun m hm => by simp at hm, fun _ =>
        ⟨hfn, hready, by simp; omega⟩, fun h => absurd rfl h⟩
      rw [found_eq B ls _ _ hlso', refRows_of_none B w hfn]
      have hend : endVerdict B w = .more := by
        unfold endVerdict
        rw [hsplit]
        simp only
        rw [ite_f]
        intro hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hst, hov⟩ := hc
        unfold Http1BridgeLinesFacts.lineOver at hov
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hov
        have hcl : clean t ≤ t.length := takeWhile_length_le _ _
        have hql := quiet_line B s (by rw [hlso'.2.1]; exact hst)
        rw [hw] at hl'
        have : s.line = w.length - t.length := hl'
        omega
      have hlast : LastOk B w := by
        have := hrun.2.2.2.2.2.2
        rw [hw] at this; exact this
      rw [hend, linesAt_placed B w ls t _ hsplit (Or.inl rfl) hlast
        (Or.inl (verdict_none_of_noDec B w hnw))]
    · rw [ite_f hge]
      apply scanOk_of_lines B q w { s with pos := s.pos + lead pr (w.drop s.pos) } _
        (by simp; omega) (by omega)
      apply linesF_ref B hB w L hL n _ ⟨hrun, fun h => by simp [hph] at h⟩
      have := muM_le w { s with pos := s.pos + lead pr (w.drop s.pos) }
      omega
  · rw [ite_f hfast]
    apply scanOk_of_lines B q w s _ (by omega) (by omega)
    apply linesF_ref B hB w L hL n s hinv
    have := muM_le w s
    omega

end Http1BridgeLinesModel

#print axioms Http1BridgeLinesModel.scan_ref
